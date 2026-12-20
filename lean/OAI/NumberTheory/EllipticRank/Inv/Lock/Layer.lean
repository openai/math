module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Round

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

open scoped Classical

namespace Cabinet

/-- Depth truncation. -/
def trim (C : P.Cabinet) (n : ℕ) : P.Cabinet where
  tokens := C.tokens.filter fun t => t.depth ≤ n
  size := (Finset.card_filter_le ..).trans C.size
  good h := C.good (Finset.mem_filter.mp h).1
  down {f _} h := by
    obtain ⟨h,d⟩ := Finset.mem_filter.mp h
    obtain ⟨sib,arg⟩ := C.down h
    exact ⟨fun b => Finset.mem_filter.mpr ⟨sib b,d⟩,
      fun i => Finset.mem_filter.mpr ⟨arg i,(f.arg_lt i).le.trans d⟩⟩

/-- Both sides of every known fork. -/
def tasks (C : P.Cabinet) : Finset P.Task :=
  (C.tokens.image Catalog.Tok.view).toRight

variable {C : P.Cabinet} {f : P.C.Fork} {n : ℕ}

theorem task_mem {b} : (f,b) ∈ C.tasks ↔ C.Knows f := by
  simp only [tasks, Finset.mem_toRight, Finset.mem_image]
  constructor
  · rintro ⟨t,h,e⟩
    have te : t = f.child b := Catalog.Tok.unroll.injective e
    exact knows_of (te ▸ h)
  · exact fun h => ⟨_,h.child b,rfl⟩

theorem task_card (C : P.Cabinet) : C.tasks.card ≤ P.s.T^3 :=
  Finset.card_toRight_le.trans (Finset.card_image_le.trans C.size)

theorem Knows.truncate (h : C.Knows f) (d : f.depth ≤ n) :
    (C.trim n).Knows f :=
  Finset.mem_filter.mpr ⟨h,d⟩

theorem Knows.feed (h : C.Knows f) (d : f.depth ≤ n+1) :
    Feed (C.trim n) f := by
  have slots : f.src.All (· ∈ (C.trim n).tokens) :=
    fun i => Finset.mem_filter.mpr ⟨h.src i,Nat.le_of_lt_succ ((f.arg_lt i).trans_le d)⟩
  exact ⟨h.good,fits_of_lot slots⟩

/-- All members have depth at most n. -/
def Height (C : P.Cabinet) (n : ℕ) : Prop :=
  ∀ ⦃t⦄, t ∈ C.tokens → t.depth ≤ n

theorem height_J (C : P.Cabinet) : C.Height P.s.J := fun _ h => (C.good h).2

theorem height_trim (C : P.Cabinet) (n : ℕ) : (C.trim n).Height n :=
  fun _ h => (Finset.mem_filter.mp h).2

end Cabinet

namespace Mask

/-- Mask from assigning stamps to tasks. -/
def fromTask (g : P.Task → P.Stamp) : P.Mask where
  tag t := t.view.elim P.tag g
  seed _ := rfl

/-- Just for seeds (dummy stamps elsewhere). -/
def basic (P : Palette) : P.Mask :=
  fromTask fun _ => ⟨0,none,false,0,0,le_rfl⟩

theorem portfolio_congr {α : Shape P.g} (x : Bundle P.C.tokens α) {μ ν : P.Mask}
    (h : x.l.All fun t => μ.tag t = ν.tag t) : μ.portfolio x = ν.portfolio x := by
  let pack (s : x.l.I → P.Stamp) : Bundle P.W α :=
    ⟨.ofFamily (fun i => ⟨(x.l.slot i).shape,s i⟩), x.coords⟩
  exact congrArg pack (show (fun i => μ.tag (x.l.slot i)) =
    (fun i => ν.tag (x.l.slot i)) from funext h)

/-- Use μ through depth n and ν thereafter. -/
def splice (μ ν : P.Mask) (n : ℕ) : P.Mask where
  tag t := if t.depth ≤ n then μ.tag t else ν.tag t
  seed k := by simp [μ.seed]

theorem splice_input (μ ν : P.Mask) {n : ℕ} {f : P.C.Fork} (d : f.depth ≤ n+1) :
    (μ.splice ν n).portfolio f.input = μ.portfolio f.input :=
  portfolio_congr _ fun i => ite_eq_left (Nat.le_of_lt_succ ((f.arg_lt i).trans_le d))

end Mask

namespace Ready

variable {C : P.Cabinet} {μ ν : P.Mask} {x : State W} {d : ℝ}

theorem cert (r : Ready C μ x d) {f} (h : C.Knows f) (b) :
    Certified μ f b x d (μ.tag (f.child b)) :=
  ⟨r.plenty (.inl (h.child b)),r.sharp (.inl (h.child b)),r.witness h b⟩

theorem of_cert (deep : (P.s.T : ℝ)^300 ≤ d)
    (h : ∀ f, C.Knows f → ∀ b, Certified μ f b x d (μ.tag (f.child b))) :
    Ready C μ x d where
  deep := deep
  plenty {t} vt := by
    induction t using Catalog.Tok.induction with
    | seed k => exact plenty_native _ _ (μ.seed_native k)
    | child f b _ => exact (h f vt.knows b).plenty

  sharp {t} vt := by
    induction t using Catalog.Tok.induction with
    | seed k =>
      rw [μ.seed]
      exact le_trans (show P.s.dust ≤ _ by pay) (P.prec_low _)
    | child f b _ => exact (h f vt.knows b).sharp
  witness hf b := (h _ hf b).witness

theorem splice {n : ℕ} (r : Ready (C.trim n) μ x d) (height : C.Height (n+1))
    (made : ∀ f, C.Knows f → ∀ b, Certified μ f b x d (ν.tag (f.child b))) :
    Ready C (μ.splice ν n) x d := by
  refine of_cert r.deep (fun f hf b => ?_)
  have ht : f.depth ≤ n+1 := height hf
  have c : Certified μ f b x d ((μ.splice ν n).tag (f.child b)) := by
    simp only [Mask.splice,Catalog.Fork.depth_child]
    split
    · exact r.cert (hf.truncate (by assumption)) b
    · exact made f hf b
  exact ⟨c.plenty,c.sharp, by rw [μ.splice_input ν ht]; exact c.witness⟩

end Ready

namespace Tower

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ} {n : ℕ}

/-- Depth zero automatic from seed supplies. -/
theorem zero (h : C.Height 0) (x : State W) (deep : (P.s.T : ℝ)^300 ≤ d) :
    Tower C (.basic _) x d where
  nn := by pay [deep]
  below _ := Ready.of_cert deep (fun f hf => by
    have a : f.depth ≤ 0 := h hf
    unfold Catalog.Fork.depth at a
    omega)

/-- Add one depth of realizations while shrinking radius. Run a round for all
fork tasks (even shallower ones), then splice in assignments at the new depth.
All inputs are shallower, so still represented as at minting. -/
theorem layer (t : Tower (C.trim n) μ x d) (height : C.Height (n+1))
    (low : x.pot + d ≤ (P.s.R : ℝ)^100)
    (u : ℕ) (big : P.s.T^300 ≤ u) (room : u * (P.s.F : ℝ)^5 ≤ d) :
    ∃ z, x.Below (d/2) z ∧ ∃ ν, Tower C ν z u := by
  have feed (q) (m : q ∈ C.tasks) : Feed (C.trim n) q.1 := by
    have hf := Cabinet.task_mem.mp m
    exact hf.feed (height hf)
  obtain ⟨z,b,made⟩ := t.round C.tasks (by pay [C.task_card]) feed
    (fun _ m => Cabinet.task_mem.mpr (Cabinet.task_mem.mp m)) low u big room
  let g (q : P.Task) : P.Stamp :=
    if h : q ∈ C.tasks then (made q h).choose else μ.tag (q.1.child q.2)
  refine ⟨z,b,μ.splice (.fromTask g) n,Nat.cast_nonneg _,?_⟩
  intro v cv

  have r := (t.below ((b.trans cv).mono (by pay [room]))).mono
    (show _ ≤ (u : ℝ) by pay [big]) (by pay [room])
  refine r.splice height (fun f hf i => ?_)
  have m := (Cabinet.task_mem (b := i)).mpr hf
  change Certified μ f i v u (g (f,i))
  simpa only [g,dite_eq_left m] using (made (f,i) m).choose_spec v cv

end Tower

end OAI.NumberTheory.EllipticRank.Inv.Palette
