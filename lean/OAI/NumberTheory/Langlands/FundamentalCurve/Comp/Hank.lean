module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Turn

/-! Untwisted long match cost. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Toric Arith
open scoped Ac

variable {ι : Type} [Fintype ι] (e : ι ↪ ℕ)

open Classical in
def square (a : ℚ) (p : 0 < a) : Shape where
  len i := if i ∈ Set.range e then a else 1
  pos i := by split <;> positivity
  eventually_one := by
    obtain ⟨n,k⟩ := (Set.finite_range e).bddAbove
    filter_upwards [Filter.eventually_gt_atTop n] with i l
    exact ite_eq_right (fun h => l.not_ge (k h))

variable {a : ℚ} {p : 0 < a}

lemma square_eq (i) : square e a p (e i) = a := ite_eq_left ⟨_,rfl⟩

lemma square_mult : (square e a p).mult = (a : ℝ)^Fintype.card ι := by
  rw [Shape.mult,finprod_eq_prod_of_mulSupport_subset _ (s := Finset.univ.map e),
    Finset.prod_map]
  · simp [square_eq]
  · intro i h
    by_contra n
    have m : square e a p i = 1 := ite_eq_right (by simpa using n)
    exact h (by dsimp; rw [m,Rat.cast_one])

lemma square_short : Short e (square e a p) := fun _ h => ite_eq_right h

namespace Turn
variable {d : ℕ} {A y : ℝ} (u : Turn d A y)

lemma ap : 0 < u.a := u.qp.trans_le u.qa

def slice : Slice (square e u.a u.ap) (square e u.q u.qp) :=
  Slice.start fun i => by
    unfold square; dsimp; split
    · exact u.qa
    · exact le_rfl

def shift (f : ι → Fin (u.n+1)) : Slice 1 (square e u.q u.qp) where
  lo := Function.extend e (fun i => (f i).val * u.step) 0
  nonneg j := by
    unfold Function.extend
    split
    · exact mul_nonneg (Nat.cast_nonneg _) u.sp
    · exact le_rfl
  le j := by
    unfold Function.extend
    split
    · rename_i h
      obtain ⟨i,rfl⟩ := id h
      rw [square_eq]
      refine (add_le_add (mul_le_mul_of_nonneg_right ?_ u.sp) le_rfl).trans u.endpt.le
      exact_mod_cast Nat.lt_succ_iff.mp (Fin.isLt _)
    · rename_i h
      rw [square_short e j h,Pi.zero_apply,zero_add]; exact le_rfl

lemma shift_eq (f i) : (u.shift e f).lo (e i) = (f i).val * u.step :=
  e.injective.extend_apply (fun i => (f i).val * u.step) 0 i

end Turn

variable {B : Base} {L : ℝ}

/-- Both rent terms are bounded using the same log radius. -/
def spoolFee (ℓ ym x ρ : ℝ) :=
  500 * (ym*(logFee ℓ + ρ) + x * ρ)

lemma spool_fee (I : Box L) {s : ℝ} {n x ρ} (p : lg n ≤ ρ) (h : 0 ≤ s)
    (k : I.band.lower * s ≤ x) :
    rent I.band I.age s n ≤ spoolFee I.band.len (I.band.lower * I.age) x ρ := by
  have y := I.band.lower_pos.le
  have m := I.pos.le
  have v : I.band.lower * s * lg n ≤ x * ρ :=
    mul_le_mul_of_nonneg_left p (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right k
        ((show 0 ≤ lg n by linarith [lg_half n]).trans p))
  unfold rent spoolFee
  linarith only [v,mul_le_mul_of_nonneg_left p (mul_nonneg y m)]

def hankFee (ℓ ym x ρ F : ℝ) :=
  let fee := spoolFee ℓ ym x ρ
  fee + Real.exp 3 * (14 * (F + 4*fee))

namespace Yard
variable [Coherent B.R] {C : B.R.Bundle} [ETape.StructureAPI] [NeutralTensor B.R]
  [PNT.DiscBound] (Y : Yard B L)
  {I : Box L} (r : Tax I)

lemma hank [Nonempty ι] (m : Motif C ι) {w A x u F : ℝ}
    (rl : r.freq.lo = I.band.lower) (rh : r.freq.hi ≤ 3 * I.band.lower)
    (wide : I.mass < w) (hw : w ≤ 2*I.age)
    (k : C.Neutral) (pos : 0 < C.rank) (rot : m.Rolls)
    (good : ∀ a, m.Woven (Y.loom e a w r))
    (l : (Fintype.card ι : ℝ)*A ≤ I.band.lower)
    (width : ∀ i, m.width i ≤ A) (p : 0 < x) (z : x ≤ A)
    (price : 0 < F)
    (low : ∀ t ≤ u+x, Bill C (m.span (Motif.root 1) t) (C.rank * F)) :
    ∃ t ∈ Set.Ioc u (u+x),
      Bill ((Y.slot 1 I w).tensor C) (m.cut (Y.loom e 1 w r) t)
        (I.mass * C.rank *
          hankFee I.band.len (I.band.lower*I.age) x (radius (Fintype.card ι) A x) F) := by
  have d : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨v⟩ := turn d (p.trans_le z) l
  obtain ⟨n,log,c⟩ := radii v d p z
  let a := square e v.a v.ap
  have tn := tooth_nn e a n
  have cost : r.freq.hi * tooth e a n < x/64 := by
    refine (mul_le_mul_of_nonneg_right rh tn).trans_lt ?_
    simpa [tooth,a,square_eq] using c
  have wle i : m.width i / r.freq.lo ≤ A/I.band.lower := by
    rw [rl]
    exact div_le_div_of_nonneg_right (width i) I.band.lower_pos.le
  obtain ⟨t,h,b⟩ := Y.select_fare e r m wide hw (square_short e) (square_short e)
    (v.slice e) (fun i => by
      rw [square_eq,square_eq]
      exact (add_le_add le_rfl (wle i)).trans_lt v.margin)
    k pos rot (good _) p price low n cost
  refine ⟨t,h,?_⟩
  let s (_ : ι) (j : Fin (v.n+1)) := (j.val : ℝ) * v.step
  have each f i : ((v.shift e f).lo (e i) : ℝ) = s i (f i) := by simp [v.shift_eq,s]
  have right i : (((1 : Shape) (e i)):ℝ) ≤ s i (Fin.last _) + square e v.q v.qp (e i) := by
    rw [square_eq]
    simp only [s, Fin.val_last, Shape.one_apply, Rat.cast_one]
    exact_mod_cast v.endpt.ge
  have gap i (j : Fin v.n) : s i j.succ + m.width i/r.freq.lo <
      s i j.castSucc + square e v.q v.qp (e i) := by
    simp only [s,Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc,square_eq]
    linarith only [v.lap (Nat.ne_of_gt (Fin.pos j)),wle i]
  apply (Y.wide_bill w r m (fun _ _ => rfl) (square_short e) (good _) (good _)
    (v.shift e) s each (by simp [s]) right gap k wide hw b).weaken
  have mass := I.mass_pos
  have rank b : ((Y.slot b I w).tensor C).rank = b.mult * I.mass * C.rank :=
    (B.R.rank_tensor ..).trans (congrArg (· * C.rank) (Y.rank b I w))
  have l0 : lg 0 ≤ lg n := by
    unfold lg
    apply Real.log_le_log (by positivity)
    gcongr
    · norm_num
    · exact Nat.zero_le _
  have y : I.band.lower ≤ r.freq.hi := rl ▸ r.freq.ok
  rw [rank,rank,square_mult,Shape.mult_one,one_mul]
  unfold hankFee
  dsimp only
  rw [mul_add (I.mass * C.rank)]
  refine add_le_add (mul_le_mul_of_nonneg_left (spool_fee I (l0.trans log) le_rfl
    (by rw [mul_zero]; exact p.le)) (by positivity)) ?_
  have fee := spool_fee I log tn (show I.band.lower * tooth e a n ≤ x from
    ((mul_le_mul_of_nonneg_right y tn).trans cost.le).trans (by linarith only [p]))
  have nn := rent_nn I.band (Y.valid 1).short I.pos.le tn n
  calc
    _ = I.mass * C.rank * (((v.n+1 : ℝ) * v.a)^Fintype.card ι *
        (14 * (F + 4 * rent I.band I.age (tooth e a n) n))) := by unfold a; rw [mul_pow]; ring
    _ ≤ _ := by
      have := v.group
      gcongr

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
