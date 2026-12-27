module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
### Cell compaction

One cell puts some number of blocks in parallel, with calls packed up
to designated capacity. Given all calls of all blocks, allocate
enabled tapes to a prefix in the packed array; fill rest with idle
tapes. We needn't clip/abort -- if it doesn't fit, arbitrary
result is fine. Sum the kernel over internal calls, exposing just the
packed array.

This file proves this kernel easy, bounds magnitudes, and verifies
closing with tape weights is correct whenever the masses fit.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble

@[expose] public noncomputable section

lemma boolNat : Wired Bool.toNat := .natBits fun i => by
  cases i
  · convert Wired.id (α := Bool)
    rename_i x
    cases x <;> rfl
  · convert Wired.const (α := Bool) false
    rename_i x
    cases x <;> simp [Nat.testBit_succ]

variable {s : Size} {i : ℕ}

/-! ### Packing calls -/

namespace Pack

variable {I : Type} [Fintype I]

/-- Physical calls plus packed-array slots. -/
abbrev Pad (s : Size) (i : ℕ) (I : Type) := I ⊕ Fin (s.cap i)

def destinations (s : Size) (i : ℕ) (I : Type) (n : ℕ) : Pad s i I → Bool :=
  Sum.elim (fun _ => false) (fun j => decide (j.val < n))

lemma dest_count {n} (hn : n ≤ s.cap i) :
    ∑ a, (destinations s i I n a).toNat = n := by
  rw [Fintype.sum_sum_type]
  change (∑ _ : I, 0) + ∑ x : Fin (s.cap i), (decide (x.val < n)).toNat = _
  rw [Fin.sum_univ_eq_sum_range (fun x => (decide (x < n)).toNat) _]
  have e : {x ∈ Finset.range (s.cap i) | x < n} = Finset.range n := by
    ext; simp; omega
  simp [Bool.toNat,Bool.cond_eq_ite,e]

variable (t : I → s.Flag i)

def sources : Pad s i I → Bool := Sum.elim (fun a => (t a).1) (fun _ => false)
def payload : Pad s i I → s.Tape i := Sum.elim (fun a => eff (t a)) (fun _ => TagTape.idle _ _)
def route := matchMasks (destinations s i I (FlagTape.enabled t)) (sources t)

def move (a) := payload t (route t a)

/-- Packed tapes, when given all physical calls. -/
def tapes (j : Fin (s.cap i)) : s.Tape i := move t (.inr j)

lemma wt (fit : FlagTape.enabled t ≤ s.cap i) :
    ∏ j, (tapes t j).wt = ∏ a, (t a).wt := by
  have idle (a) : sources t a = false → payload t a = TagTape.idle _ _ := by
    cases a with
    | inl a =>
      intro e
      show eff (t a) = _
      simp [eff,show (t a).1 = false from e]
    | inr => exact fun _ => rfl
  have dead (a) : (move t (.inl a)).wt = 1 := by
    have e : sources t (route t (.inl a)) = false := by
      refine (matchMasks_spec (destinations s i I (FlagTape.enabled t)) (sources t) ?_ (.inl a)).symm
      rw [dest_count fit, Fintype.sum_sum_type]
      simp [sources,FlagTape.enabled]
    simp [move,idle _ e,TagTape.wt,TagTape.valid_idle]
  have all : ∏ a, (move t a).wt = ∏ a, (payload t a).wt :=
    Equiv.prod_comp (route t) (fun a => (payload t a).wt)
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at all
  have idlewt : (TagTape.idle (s.g i) (s.v i)).wt = 1 := _root_.ite_eq_left TagTape.valid_idle
  simpa [dead,payload,idlewt,eff_wt,tapes] using all

omit [Fintype I] in
lemma source_reads : Runs 0 (sources (s := s) (i := i) (I := I)) :=
  Reads.wired id (.pi fun
    | .inl a => (Wired.id.app a).fst
    | .inr _ => .const _)

lemma payload_reads :
    Runs (Fintype.card (Pad s i I) * (3 * (4 * s.R i))) (payload (s := s) (i := i) (I := I)) := by
  refine Reads.pi_const ?_
  rintro (a | j)
  · exact ((Reads.wired id (Wired.id.app a)).trans
      ((runs_eff s i).reads _)).mono (by simp)
  · exact (Reads.const id _).mono (Nat.zero_le _)

lemma dest_reads (hp : Fintype.card (Pad s i I) < 2^(s.R i)) :
    Runs (Fintype.card (Pad s i I) * (128 * (s.R i+1)))
      (fun t : I → s.Flag i => destinations s i I (FlagTape.enabled t)) := by
  have card : Fintype.card (Pad s i I) = Fintype.card I + s.cap i := by simp [Pad]
  have bound (t : I → s.Flag i) : FlagTape.enabled t < 2^(s.R i) :=
    (enabled_le t).trans_lt (by omega)
  have en : Reads (64*(s.R i+1)*Fintype.card I) id
      (fun t : I → s.Flag i => FlagTape.enabled t) := by
    have w : Wired (fun t : I → s.Flag i => fun a => (t a).1.toNat) :=
      .pi fun a => boolNat.comp (Wired.id.app a).fst
    exact ((Reads.wired id w).trans (Honors.nat_sum bound).reads).mono (by simp)
  refine (en.trans (Reads.pi_const (c := 64*(s.R i+1)) ?_)).mono (by trop)
  rintro (a | j)
  · exact (Reads.const _ _).mono (Nat.zero_le _)
  · have b : j.val < 2^(s.R i) := by omega
    exact ((Reads.wired _ (.pair (.const j.val) .id)).trans
      (Honors.nat_lt (fun _ => b) bound).reads).mono (by simp)

lemma runs (g : s.Going i) (small : Fintype.card I * s.R i ≤ s.B^100 * (s.cfg i).w) :
    Runs (s.n^500 * (s.cfg i).w) (tapes (s := s) (i := i) (I := I)) := by
  have card : Fintype.card (Pad s i I) = Fintype.card I + s.cap i := by simp [Pad]
  have rpos := (s.dyrVol i).pos
  have pvol : Fintype.card (Pad s i I) * s.R i ≤ s.n^200 * (s.cfg i).w := by
    trop [s.cfg_w i,s.cap_volume i,s.basic]
  have hp : Fintype.card (Pad s i I) < 2^(s.R i) := by
    refine lt_of_le_of_lt (b := s.P^8) ?_
      (s.high.trans_le (Nat.pow_le_pow_right (by decide) g.r_bits))
    trop only [pvol,g.w_total,g.ok.vol,s.basic]
  have log := (Nat.log2_lt (by have := g.cap_pos; omega)).mpr hp
  have prep := Reads.pair (dest_reads hp) (Reads.pair source_reads payload_reads)
  have match_reads := runs_matchMasks (I := Pad s i I) (s.tag_box i).thin
  have m := prep.trans (match_reads.reads _)
  refine (m.map (.pi fun j => Wired.id.app (.inr j))).mono ?_
  trop only [pvol,rpos,s.matcher,s.nbig,log]

end Pack

/-! ### Cell kernel -/

-- Nested views of arrays and payloads on the hardware side.
set_option synthInstance.maxSize 2048

lemma map_right {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    [View α] [View β] [View γ] {c d : ℕ} {k : α × β → ℚ} {u : β → γ}
    (h : Easy c k) (r : Runs d u) :
    Easy (c+d) (fun z : α × γ => ∑ b, if u b = z.2 then k (z.1,b) else 0) := by
  classical
  have rr : Runs d (fun z : α × β => (z.1,u z.2)) :=
    ((Reads.wired id Wired.id.fst).pair
      ((Reads.wired id Wired.id.snd).trans (r.reads _))).mono (by simp)
  refine easy_congr (h.map_runs rr) ?_
  rintro ⟨a,x⟩
  simp [Fintype.sum_prod_type,ite_and]

variable {p : Port s}
namespace Hard
variable (h : Hard p i)

abbrev Stack := s.Row i → h.Calls
abbrev Strip := s.Row i → h.Socket

def packed (z : h.Stack) : (s.cfg i).Parent :=
  Pack.tapes (Function.uncurry z)

lemma packed_wt (z : h.Stack)
    (hz : ∑ a, FlagTape.enabled (z a) ≤ s.cap i) :
    ∏ j, (h.packed z j).wt = ∏ a, ∏ c, (z a c).wt := by
  refine (Pack.wt _ ?_).trans (Fintype.prod_prod_type _)
  rw [FlagTape.enabled,Fintype.sum_prod_type]
  exact hz

lemma packed_runs (g : s.Going i) :
    Runs (s.n^500 * (s.cfg i).w) h.packed := by
  have w : Wired (fun z : h.Stack => Function.uncurry z) :=
    .pi fun a => (Wired.id.app a.1).app a.2
  refine ((Reads.wired id w).trans ((Pack.runs g ?_).reads _)).mono (by simp)
  rw [Fintype.card_prod,s.card_Row,s.cfg_w]
  trop [h.physical]

def side (a : h.Strip × h.Stack) : ℚ :=
  ∏ r, h.ker (a.1 r,a.2 r)

/-- Cell kernel on row sockets and parent calls. -/
def cell (x : h.Strip × (s.cfg i).Parent) : ℚ :=
  ∑ z, if h.packed z = x.2 then h.side (x.1,z) else 0

lemma easy_side : Easy (s.n^2000 * (s.cfg i).w) h.side := by
  have e := easy_pi fun _ : s.Row i => h.easy
  rw [s.card_Row,mul_left_comm,← s.cfg_w] at e
  exact e.pull
    (u := fun z : h.Strip × h.Stack => fun r => (z.1 r,z.2 r))
    (v := fun z => (fun r => (z r).1, fun r => (z r).2))
    (.pi fun r => .pair (Wired.id.fst.app r) (Wired.id.snd.app r))
    (.pair (.pi fun r => (Wired.id.app r).fst) (.pi fun r => (Wired.id.app r).snd))
    (fun _ => rfl)

lemma easy_cell (g : s.Going i) : Easy (4 * s.n^2000 * (s.cfg i).w) h.cell :=
  (map_right h.easy_side (h.packed_runs g)).mono (by trop [s.nbig])

lemma side_mag (x) : PowBd ((s.B^300 * (s.cfg i).w : ℕ) : ℤ) (h.side x) := by
  refine (PowBd.prod fun r => h.mag (x.1 r,x.2 r)).mono ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s.card_Row,s.cfg_w]
  trop

lemma cell_mag (x) : PowBd ((4 * s.B^300 * (s.cfg i).w : ℕ) : ℤ) (h.cell x) := by
  refine (PowBd.sum (k := ((s.B^300 * (s.cfg i).w : ℕ) : ℤ))
    (h.calls_box.fun_type (s.Row i)).thin.card ?_).mono ?_
  · intro z
    split
    · exact h.side_mag _
    · exact .zero
  · rw [s.card_Row,s.cfg_w]
    trop [h.physical,s.basic]

lemma cell_int (g : s.Going i) (x) : IntVal (h.cell x) :=
  int_easy (h.easy_cell g) _

/-- Integrating over packed tapes is integrating over old calls when
allocation succeeds on support of the block kernels. -/
lemma closes_cell (z : h.Strip)
    (fits : ∀ t, h.side (z,t) ≠ 0 → ∑ a, FlagTape.enabled (t a) ≤ s.cap i) :
    ∑ y, h.cell (z,y) * ∏ j, (y j).wt = ∏ a, h.closed (z a) := by
  simp only [cell,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,_root_.ite_true]
  unfold closed
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]
  change h.side (z,t) * _ = h.side (z,t) * _
  by_cases k : h.side (z,t) = 0
  · rw [k,zero_mul,zero_mul]
  · rw [h.packed_wt t (fits t k)]

end Hard

lemma Plan.closes_cell {h : Hard p i} (q : Plan h) (y : q.Path)
    (b : s.Row i → s.Blk i) (z : h.Strip)
    (opt : ∀ a, (z a).1 = q.opt y (b a)) (fit : ∑ a, q.mass y (b a) ≤ s.cap i) :
    ∑ t, h.cell (z,t) * ∏ j, (t j).wt = ∏ a, h.closed (z a) := by
  apply h.closes_cell
  intro t nz
  apply le_trans _ fit
  apply Finset.sum_le_sum
  intro a ha
  apply q.supports y (b a) (z a).2
  rw [← opt]
  exact Finset.prod_ne_zero_iff.mp nz a ha

/-! ### Reframe a cell for splicing -/

namespace Hard
variable (h : Hard p i)

abbrev Local := s.Row i × h.J
abbrev Slot := h.Local × p.Slot
abbrev Setting := s.Row i → h.O

lemma card_slot : Fintype.card h.Slot = s.d i * s.j i * s.P := by
  simp [Slot,Local,Size.Row,h.card,p.card]

lemma slot_volume : s.x i * Fintype.card h.Slot = (s.cfg i).w := by
  rw [h.card_slot,s.cfg_w,Size.w]
  ac_rfl

def fill (o : h.Setting) (v : h.Local → p.A) (x : Rail s.k h.Slot) : h.Strip :=
  fun a => (o a,fun j => (pullRail (Prod.mk (a,j)) x, v (a,j)))

def mux (o : h.Setting) (v : h.Local → p.A) (x : Rail s.k h.Slot)
    (y : (s.cfg i).Parent) : ℚ :=
  h.cell (h.fill o v x,y)

lemma mux_int (g : s.Going i) (o v x y) : IntVal (h.mux o v x y) := h.cell_int g _

lemma mux_mag (o v x y) :
    PowBd ((4 * s.B^300 * (s.cfg i).w : ℕ) : ℤ) (h.mux o v x y) := h.cell_mag _

abbrev Face := h.Setting × (h.Local → p.A) × Rail s.k h.Slot × (s.cfg i).Parent
def muxKer (z : h.Face) : ℚ := h.mux z.1 z.2.1 z.2.2.1 z.2.2.2

lemma easy_mux (g : s.Going i) : Easy (4 * s.n^2000 * (s.cfg i).w) h.muxKer := by
  let e : h.Strip × (s.cfg i).Parent ≃ h.Face := {
    toFun z := (fun a => (z.1 a).1,
      fun l => ((z.1 l.1).2 l.2).2,
      fun k b t => ((z.1 t.1.1).2 t.1.2).1 k b t.2,
      z.2)
    invFun z := (h.fill z.1 z.2.1 z.2.2.1, z.2.2.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  refine (h.easy_cell g).reindex e ?_
  exact .pair (.pi fun a => (Wired.id.fst.app a).fst)
    (.pair (.pi fun l => ((Wired.id.fst.app l.1).snd.app l.2).snd)
      (.pair (.pi fun k => .pi fun b => .pi fun t =>
        ((((Wired.id.fst.app t.1.1).snd.app t.1.2).fst.app k).app b).app t.2) Wired.id.snd))

end Hard
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble
