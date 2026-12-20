module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainAPI
public import OAI.NumberTheory.ShaFiniteness.Flags.Levels

/-!
# Combinatorics of finite chains
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open Finset

variable {L : Type*} [PartialOrder L] [BoundedOrder L] (c : FChain L)
variable {i j : c.ι}

theorem mono_lo : Monotone c.lo :=
  monotone_iff_forall_lt.mpr fun _ _ h => (c.le _).trans (c.disjoint h)

theorem mono_hi : Monotone c.hi :=
  monotone_iff_forall_lt.mpr fun _ _ h => (c.disjoint h).trans (c.le _)

/-- Induction along the chain. -/
theorem along {P : L → Prop} (h : P ⊥)
    (s : ∀ i, P (c.lo i) → P (c.hi i)) : P ⊤ := by
  classical
  let f (u : L) : ℝ := if P u then 1 else 0
  by_contra k
  have a : 0 ≤ f ⊤ - f ⊥ := by
    rw [← c.telesc]
    refine sum_nonneg fun i _ => ?_
    by_cases lo : P (c.lo i)
    · simp [f, lo, s i lo]
    · simpa only [f, ite_eq_right lo, sub_zero] using
        (show (0 : ℝ) ≤ if P (c.hi i) then 1 else 0 from by split <;> simp)
  norm_num [f, k, h] at a

theorem cross {u : L} (hu : u ≠ ⊥) : ∃ i, ¬ u ≤ c.lo i ∧ u ≤ c.hi i := by
  by_contra! h
  exact c.along (P := fun v => ¬ u ≤ v) (mt le_bot_iff.mp hu) h le_top

theorem empty [IsEmpty c.ι] : (⊥ : L) = ⊤ :=
  c.along (P := (⊥ = ·)) rfl isEmptyElim

theorem witness_lo (h : c.lo j ≠ ⊥) : ∃ i, i < j ∧ c.lo j = c.hi i := by
  obtain ⟨i, hi, k⟩ := c.cross h
  have lt : i < j := lt_of_not_ge (fun g => hi (c.mono_lo g))
  exact ⟨i, lt, k.antisymm (c.disjoint lt)⟩

theorem first (h : IsMin i) : c.lo i = ⊥ := by
  by_contra k
  obtain ⟨j, l, _⟩ := c.witness_lo k
  exact l.not_ge (h l.le)

theorem last (h : IsMax i) : c.hi i = ⊤ := by
  apply top_unique
  refine c.along (P := (· ≤ c.hi i)) bot_le fun j _ => ?_
  exact c.mono_hi ((le_total j i).elim id (fun e => h e))

theorem step (h : i ⋖ j) : c.hi i = c.lo j := by
  refine (c.disjoint h.lt).antisymm ?_
  by_cases b : c.lo j = ⊥
  · rw [b]; exact bot_le
  obtain ⟨k, l, e⟩ := c.witness_lo b
  exact e.trans_le (c.mono_hi (h.le_of_lt l))

theorem edge_bot : c.Edge ⊥ := .inl rfl

theorem edge_hi (i) : c.Edge (c.hi i) := .inr ⟨i, rfl⟩

theorem edge_lo (j) : c.Edge (c.lo j) := by
  by_cases b : c.lo j = ⊥
  · exact .inl b
  obtain ⟨i, _, e⟩ := c.witness_lo b
  exact .inr ⟨i, e⟩

theorem edge_top : c.Edge ⊤ :=
  c.along c.edge_bot (fun i _ => c.edge_hi i)

section
variable {c} {U : L}

theorem Edge.side (h : c.Edge U) (i) : c.hi i ≤ U ∨ U ≤ c.lo i := by
  rcases h with rfl|⟨j,rfl⟩
  · exact .inr bot_le
  exact (le_or_gt i j).imp (fun ij => c.mono_hi ij) c.disjoint

theorem aligned_of_mem (lo : c.lo i ≤ U) (hi : U ≤ c.hi i) : c.Aligned U :=
  fun _ e => (e.side i).symm.imp (fun h => h.trans lo) (fun h => hi.trans h)

theorem Edge.aligned (h : c.Edge U) : c.Aligned U := by
  rcases h with rfl|⟨i,rfl⟩
  · exact fun _ _ => .inr bot_le
  · exact aligned_of_mem (c.le i) le_rfl

theorem Aligned.mem (h : c.Aligned U) (hb : U ≠ ⊥) :
    ∃ i, c.lo i < U ∧ U ≤ c.hi i := by
  obtain ⟨i, l, r⟩ := c.cross hb
  exact ⟨i, lt_of_le_not_ge ((h (c.edge_lo i)).resolve_right l) l, r⟩

theorem edge_of_side (h : ∀ i, c.hi i ≤ U ∨ U ≤ c.lo i) : c.Edge U := by
  by_cases hb : U = ⊥
  · exact .inl hb
  obtain ⟨i, l, r⟩ := c.cross hb
  exact .inr ⟨i, r.antisymm ((h i).resolve_right l)⟩

end

theorem Aligned.inf {K : Type*} [Lattice K] [BoundedOrder K]
    {d : FChain K} {U V : K} (h : d.Aligned U) (k : d.Aligned V) : d.Aligned (U ⊓ V) := by
  intro A e
  rcases h e with l|r
  · exact (k e).imp (le_inf l) (fun r => inf_le_right.trans r)
  · exact .inr (inf_le_left.trans r)

theorem Aligned.sup {K : Type*} [Lattice K] [BoundedOrder K]
    {d : FChain K} {U V : K} (h : d.Aligned U) (k : d.Aligned V) : d.Aligned (U ⊔ V) := by
  intro A e
  rcases h e with l|r
  · exact .inl (l.trans le_sup_left)
  · exact (k e).imp (fun l => l.trans le_sup_right) (sup_le r)

/-! ## Telescoping sums over prefixes -/

variable {A : Type*} [AddCommGroup A]

section

variable {I : Type} [LinearOrder I] [Fintype I] {v : A} {f g : I → A}

private theorem telescHiSteps (step : ∀ {i j}, i ⋖ j → g i = f j)
    (first : ∀ {i}, IsMin i → f i = v) (j : I) :
    ∑ i with i ≤ j, (g i - f i) = g j - v := by
  induction j using (wellFounded_lt (α := I)).induction with
  | h j ih =>
  by_cases mj : IsMin j
  · rw [sum_eq_single_of_mem j (by simp), first mj]
    exact fun _ hi ne => (ne (mj.eq_of_le (mem_filter.mp hi).2)).elim
  obtain ⟨i, hj⟩ := not_isMin_iff.mp mj
  obtain ⟨k, _, kj⟩ := exists_le_covBy_of_lt hj
  have : ({l | l ≤ j} : Finset I) = insert j ({l | l ≤ k} : Finset I) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    exact ⟨fun lj => lj.eq_or_lt.imp_right kj.le_of_lt,
      fun h => h.elim Eq.le (fun lk => lk.trans kj.le)⟩
  rw [this, sum_insert (by simp [kj.lt.not_ge]), ih k kj.lt, step kj, sub_add_sub_cancel]

theorem telescSteps {w : A} (step : ∀ {i j}, i ⋖ j → g i = f j)
    (first : ∀ {i}, IsMin i → f i = v) (last : ∀ {i}, IsMax i → g i = w)
    (empty : IsEmpty I → v = w) :
    ∑ i, (g i - f i) = w - v := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [empty h]
  | inr h =>
    obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i : I => i) univ_nonempty
    have := telescHiSteps step first j
    rwa [filter_true_of_mem hj, last (fun {i} _ => hj i (mem_univ _))] at this

end

theorem telesc_hi (f : L → A) (j) :
    ∑ i with i ≤ j, (f (c.hi i) - f (c.lo i)) = f (c.hi j) - f ⊥ :=
  telescHiSteps (fun h => congrArg f (c.step h)) (fun h => congrArg f (c.first h)) j

theorem telesc' (f : L → A) :
    ∑ i, (f (c.hi i) - f (c.lo i)) = f ⊤ - f ⊥ :=
  telescSteps (fun h => congrArg f (c.step h)) (fun h => congrArg f (c.first h))
    (fun h => congrArg f (c.last h)) (fun _ => congrArg f c.empty)

/-- Telescoping up to any cut `U` separating the included steps from omitted ones. -/
theorem telesc_prefix (f : L → A) {p : c.ι → Prop} [DecidablePred p] {U : L}
    (l : ∀ i, p i → c.hi i ≤ U) (r : ∀ i, ¬p i → U ≤ c.lo i) :
    ∑ i with p i, (f (c.hi i) - f (c.lo i)) = f U - f ⊥ := by
  classical
  let g u := if u ≤ U then f u else f U
  have low u (h : u ≤ U) : g u = f u := ite_eq_left h
  have high u (h : U ≤ u) : g u = f U := by
    by_cases k : u ≤ U
    · rw [low u k, k.antisymm h]
    · exact ite_eq_right k
  simpa only [high _ le_top, low _ bot_le] using
    (show ∑ i with p i, (f (c.hi i) - f (c.lo i)) = g ⊤ - g ⊥ from by
      rw [← c.telesc' g, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split
      · rename_i h
        rw [low _ (l i h), low _ ((c.le i).trans (l i h))]
      · rename_i h
        rw [high _ ((r i h).trans (c.le i)), high _ (r i h), sub_self])

theorem telesc_lo (f : L → A) (j) :
    ∑ i with i < j, (f (c.hi i) - f (c.lo i)) = f (c.lo j) - f ⊥ :=
  c.telesc_prefix f (fun _ => c.disjoint) (fun _ h => c.mono_lo (not_lt.mp h))

/-! ## Constructors -/

/-- Build a chain from consecutive steps. -/
def ofSteps {I : Type} [Fintype I] [LinearOrder I] (lo hi : I → L) (le : ∀ i, lo i ≤ hi i)
    (step : ∀ {i j}, i ⋖ j → hi i = lo j) (first : ∀ {i}, IsMin i → lo i = ⊥)
    (last : ∀ {i}, IsMax i → hi i = ⊤) (empty : IsEmpty I → (⊥ : L) = ⊤) : FChain L where
  ι := I
  lo := lo
  hi := hi
  le := le
  disjoint {i j} h := by
    induction j using (wellFounded_lt (α := I)).induction with
    | h j ih =>
      obtain ⟨k, ik, kj⟩ := exists_le_covBy_of_lt h
      rw [← step kj]
      rcases ik.eq_or_lt with rfl|ik
      · exact le_rfl
      · exact (ih k kj.lt ik).trans (le k)
  telesc f := telescSteps (fun h => congrArg f (step h)) (fun h => congrArg f (first h))
    (fun h => congrArg f (last h)) (fun h => congrArg f (empty h))

/-- Chain from monotone endpoint list. -/
def ofFin {n : ℕ} (f : Fin (n+1) → L) (mono : Monotone f)
    (bot : f 0 = ⊥) (top : f (.last _) = ⊤) : FChain L where
  ι := Fin n
  lo i := f i.castSucc
  hi i := f i.succ
  le _ := mono Fin.castSucc_lt_succ.le
  disjoint h := mono h
  telesc g := (sum_rises (fun i => g (f i))).trans (by rw [bot, top])

/-- Chain consisting of the full interval alone. -/
def single (L : Type*) [PartialOrder L] [BoundedOrder L] : FChain L where
  ι := Unit
  lo _ := ⊥
  hi _ := ⊤
  le _ := bot_le
  disjoint h := (h.ne (Subsingleton.elim _ _)).elim
  telesc _ := by simp

variable {M : Type*} [PartialOrder M] [BoundedOrder M]

/-- Transport endpoints. -/
def mapOn (f : L → M) (m : MonotoneOn f {u | c.Edge u})
    (b : f ⊥ = ⊥) (t : f ⊤ = ⊤) : FChain M where
  ι := c.ι
  lo i := f (c.lo i)
  hi i := f (c.hi i)
  le i := m (c.edge_lo i) (c.edge_hi i) (c.le i)
  disjoint h := m (c.edge_hi _) (c.edge_lo _) (c.disjoint h)
  telesc g := (c.telesc (fun u => g (f u))).trans (by rw [b, t])

def map (f : L → M) (m : Monotone f) (b : f ⊥ = ⊥) (t : f ⊤ = ⊤) : FChain M :=
  c.mapOn f (m.monotoneOn _) b t

theorem edge_mapOn {f : L → M} {m b t} {v} :
    (c.mapOn f m b t).Edge v ↔ ∃ u, c.Edge u ∧ v = f u := by
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨_, c.edge_bot, b.symm⟩
    · exact ⟨_, c.edge_hi i, rfl⟩
  · rintro ⟨_,rfl|⟨i,rfl⟩,rfl⟩
    exact .inl b
    exact .inr ⟨i,rfl⟩

variable {c} {d : FChain L} {p : d.ι → c.ι}

theorem mono_of_parent (lo : ∀ i, c.lo (p i) ≤ d.lo i)
    (hi : ∀ i, d.hi i ≤ c.hi (p i)) (hd : d.Strict) : Monotone p := by
  refine monotone_iff_forall_lt.mpr fun i j ij => le_of_not_gt fun h => ?_
  exact (hd j).not_ge <| (hi j).trans <| (c.disjoint h).trans <| (lo i).trans (d.mono_lo ij.le)

theorem telesc_children (lo : ∀ i, c.lo (p i) ≤ d.lo i)
    (hi : ∀ i, d.hi i ≤ c.hi (p i)) (j) (f : L → A) :
    ∑ i with p i = j, (f (d.hi i) - f (d.lo i)) = f (c.hi j) - f (c.lo j) := by
  have h := congrArg₂ (· - ·)
    (d.telesc_prefix f (p := fun i => p i ≤ j)
      (fun i h => (hi i).trans (c.mono_hi h))
      (fun i h => (c.disjoint (not_le.mp h)).trans (lo i)))
    (d.telesc_prefix f (p := fun i => p i < j)
      (fun i h => (hi i).trans (c.disjoint h))
      (fun i h => (c.mono_lo (not_lt.mp h)).trans (lo i)))
  rw [sub_sub_sub_cancel_right] at h
  rw [← h, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (p i) j with l|e|g
  · simp [l.ne, l.le, l]
  · simp [e]
  · simp [g.ne', g.not_ge, g.not_gt]

/-- Refinement from a monotone parent assignment. -/
def Refine.of (p : d.ι → c.ι) (hp : Monotone p)
    (lo : ∀ i, c.lo (p i) ≤ d.lo i) (hi : ∀ i, d.hi i ≤ c.hi (p i)) : Refine c d :=
  ⟨p, hp, lo, hi, telesc_children lo hi⟩

theorem Refine.telesc' (r : Refine c d) (j) (f : L → A) :
    ∑ i with r.parent i = j, (f (d.hi i) - f (d.lo i)) = f (c.hi j) - f (c.lo j) :=
  telesc_children r.lo_le r.le_hi j f

def Refine.refl (c : FChain L) : Refine c c :=
  .of id monotone_id (fun _ => le_rfl) fun _ => le_rfl

def Refine.trans {e : FChain L} (r : Refine c d) (s : Refine d e) : Refine c e :=
  .of (r.parent ∘ s.parent) (r.mono.comp s.mono)
    (fun i => (r.lo_le _).trans (s.lo_le i)) fun i => (s.le_hi i).trans (r.le_hi _)

theorem Refine.edge (r : Refine c d) {u} (hu : c.Edge u) : d.Edge u :=
  edge_of_side fun i => (hu.side (r.parent i)).imp
    (fun h => (r.le_hi i).trans h) (fun h => h.trans (r.lo_le i))

/-- If the child chain is strict, refinement is equivalent to inclusion of edges. -/
theorem refine_of_edges (hd : d.Strict) (h : ∀ u, c.Edge u → d.Edge u) :
    Nonempty (Refine c d) := by
  have a (i : d.ι) : c.Aligned (d.hi i) :=
    fun _ e => (d.edge_hi i).aligned (h _ e)
  choose p hp using fun i => (a i).mem (bot_le.trans_lt (hd i)).ne'
  have lo i : c.lo (p i) ≤ d.lo i :=
    ((h _ (c.edge_lo _)).side i).resolve_left (hp i).1.not_ge
  have hi i : d.hi i ≤ c.hi (p i) := (hp i).2
  exact ⟨.of p (mono_of_parent lo hi hd) lo hi⟩

@[ext] theorem Refine.ext (r s : Refine c d) (h : ∀ i, r.parent i = s.parent i) : r = s := by
  cases r; cases s; congr; exact funext h

theorem refine_unique (hd : d.Strict) : Subsingleton (Refine c d) := by
  have le (r s : Refine c d) (i) : r.parent i ≤ s.parent i :=
    le_of_not_gt fun h => (hd i).not_ge <|
      (s.le_hi i).trans <| (c.disjoint h).trans (r.lo_le i)
  exact ⟨fun r s => Refine.ext r s fun i => (le r s i).antisymm (le s r i)⟩

variable (c)

open scoped Classical in
/-- Remove repeated cuts. -/
def strictify : FChain L where
  ι := {i // c.lo i < c.hi i}
  lo i := c.lo i
  hi i := c.hi i
  le i := i.2.le
  disjoint h := c.disjoint h
  telesc f := by
    rw [← c.telesc f]
    refine ((sum_subtype {i | c.lo i < c.hi i} (by simp)
      (fun i => f (c.hi i) - f (c.lo i))).symm.trans (sum_filter_of_ne ?_))
    exact fun i _ h => (c.le i).lt_of_ne (fun e => h (by rw [e, sub_self]))

theorem strict_strictify : c.strictify.Strict := fun i => i.2

def strictifyRefine : Refine c c.strictify :=
  .of (fun i => i.1) (fun _ _ h => h) (fun _ => le_rfl) fun _ => le_rfl

theorem edge_strictify {u} : c.strictify.Edge u ↔ c.Edge u := by
  refine ⟨?_, c.strictifyRefine.edge⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact c.edge_bot
  · exact c.edge_hi i.1

/-- Strict scoring with adjacent gaps at least one. -/
theorem exists_score : ∃ s : c.ι → ℝ, ∀ ⦃i j⦄, i < j → s j + 1 ≤ s i := by
  let e := (Fintype.orderIsoFinOfCardEq c.ι rfl).symm
  refine ⟨fun i => -((e i).val : ℝ), fun i j h => ?_⟩
  have k : ((e i).val : ℝ) + 1 ≤ (e j).val := by exact_mod_cast (show
    (e i).val + 1 ≤ (e j).val from e.strictMono h)
  linarith

theorem exists_strictAnti : ∃ s : c.ι → ℝ, StrictAnti s := by
  obtain ⟨s,hs⟩ := c.exists_score
  exact ⟨s, fun _ _ h => (lt_add_one _).trans_le (hs h)⟩

end OAI.NumberTheory.BSD.RADCOM.FChain
