module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Locality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Doubling
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Reading doubling locally on a pond

Using sector locality off finitely many walls (the decided lemma) with
the clip axiom in the Slice. The doubling equation can be checked
after restricting to smaller stars on which a single digit is constant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
open P4 Slice P3.Stars Depth P3.Vol CategoryTheory

variable {ι : Type} {B : Base ι Unit} {l : ℝ} {i : ι}
variable {a : Test (B.Short l)}

lemma start_interval (hl : l ≤ 1) (hi : a.Leaf i) {v : Window}
    (hv : v ≤ a.wind i) {x : ℝ} (hx : x ∈ tsupport v) :
    x ∈ (ClockFace.unit (start a i)).frame := by
  obtain ⟨b,c,d,k⟩ := a.property.2 i hi
  suffices x ∈ Set.Icc (start a i) c ∧ b ≤ start a i from
    ⟨this.1.1, lt_of_le_of_lt this.1.2 (by
      rw [ClockFace.hi, ClockFace.unit_width]
      change c < start a i + 1
      linarith [this.2])⟩
  let s := {x | 0 < a.wind i x}
  have sub : Function.support v ⊆ s :=
    fun y hy => lt_of_lt_of_le (lt_of_le_of_ne (v.nonneg y) (Ne.symm hy)) (hv y)
  have hs : s.Nonempty := (closure_nonempty_iff.mp ⟨x,hx⟩).mono sub
  have hb : b ∈ lowerBounds s := fun y hy => (k () y hy).1
  exact ⟨closure_minimal (sub.trans (show s ⊆ Set.Icc (start a i) c from fun y hy =>
    ⟨csInf_le ⟨_,hb⟩ hy, (k () y hy).2⟩)) isClosed_Icc hx, le_csInf hs hb⟩

/-- Socket for a short spoke; frame starts at positivity infimum. -/
def peg (hl : l ≤ 1) (hi : a.Leaf i) : a.Socket :=
  ⟨i, hi.1, .unit (start a i),
   fun _ ht => start_interval hl hi le_rfl (subset_tsupport _ (ht _ hi).ne'),
   fun he => (hi.2 he).elim⟩

open Time

private lemma crop (hi : a.Leaf i) (x : ι → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ z : Test (B.Short l), a.Clip z (ball a.face x (d/4)) ∧
      ∀ t ∈ tsupport (z.wind i), |t - (x i - x a.center)| ≤ d/2 := by
  let u : ContDiffBump (x i - x a.center) := ⟨d/4,d/2,by positivity,by linarith⟩
  let w := a.wind i
  let v : Window := {
    toFun := fun t => u t * w t
    nonneg' := fun t => mul_nonneg u.nonneg (w.nonneg t)
    smooth' := u.contDiff.mul w.smooth
    compact' := u.hasCompactSupport.mul_right
  }
  have vle : v ≤ w := fun t => mul_le_of_le_one_left (w.nonneg t) u.le_one
  let z : Test (B.Short l) := ⟨_, a.property.setWind i (B.palette.const v)
    ((a.property.2 i hi).of_le fun | () => vle)⟩
  have this : z.wind i = v := by change (a.val.setWind i _).wind i () = v; simp
  have that (j) (h : j ≠ i) : z.wind j = a.wind j :=
    congrFun (a.val.setWind_wind_of_ne h _) ()
  refine ⟨z, {
    sub := Finset.Subset.rfl
    center := rfl
    wind := ?_
    face := rfl
    sector := .ball
    plateau := ?_
  }, ?_⟩
  · intro j _
    obtain rfl|h := eq_or_ne j i
    · rw [this]; exact vle
    exact (that j h).le
  · intro y hy j hj
    obtain rfl|h := eq_or_ne j i
    · rw [this]
      have e : u (y j - y a.center) = 1 := u.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (hy _ hj.1 _ a.mem).le)
      change u _ * _ = _
      rw [e, one_mul]
    rw [that j h]
  · rw [this]
    intro t ht
    have htu : t ∈ tsupport u :=
      closure_mono (show Function.support v ⊆ Function.support u from
        fun _ hy => (mul_ne_zero_iff.mp hy).1) ht
    rw [u.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at htu
    exact htu

private lemma one_change (hi : a.Leaf i) (x : ι → ℝ) {d t : ℝ}
    (ht : |t - (x i - x a.center)| < d) :
    ∃ y ∈ ball a.face x d, y i - y a.center = t := by
  classical
  rw [abs_lt] at ht
  refine ⟨fun j => if j = i then t + x a.center else x j, ?_, by simp [Ne.symm hi.2]⟩
  intro j _ k _
  dsimp only
  rw [abs_lt]
  split_ifs <;> subst_vars <;> constructor <;> linarith

private lemma crop_decided (hl : l ≤ 1) (hi : a.Leaf i) (j : ℕ) {x}
    (hx : Decided a.face ((peg hl hi).stripe j) x) :
    ∃ e > 0, ∃ z : Test (B.Short l), a.Clip z (ball a.face x e) ∧
      ∃ β, ∀ t ∈ tsupport (z.wind i), (peg hl hi).frame.digit j t = β := by
  classical
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨z,hc,hz⟩ := crop hi x hd
  refine ⟨d/4,by positivity,z,hc,decide (x ∈ (peg hl hi).stripe j),?_⟩
  intro t ht
  obtain ⟨y,hy,rfl⟩ := one_change hi x (lt_of_le_of_lt (hz t ht) (half_lt_self hd))
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← hx y hy]
  exact ⟨fun h => ⟨start_interval hl hi (hc.wind hi) ht,h⟩, fun h => h.2⟩

variable {C : Type*} [Category* C] [Preadditive C]

private lemma tight {X : Slice (B.Short l) C} (h : X.Laws) :
    (h.proj a).Tight := by
  apply SectorProj.tight_bounded (h.supported a) a.center
  intro i hi
  obtain rfl | ne := eq_or_ne i a.center
  · exact ⟨0, by simp⟩
  obtain ⟨b,c,_,k⟩ := a.property.2 i ⟨hi,ne⟩
  refine ⟨max (-b) c, fun t ht => ?_⟩
  have q := k () _ (ht i ⟨hi,ne⟩)
  rw [abs_le, neg_le]
  exact ⟨(neg_le_neg q.1).trans (le_max_left ..), q.2.trans (le_max_right ..)⟩

lemma stripe_detect (hl : l ≤ 1) (hi : a.Leaf i) (j : ℕ)
    {X : Slice (B.Short l) C} (h : X.Laws) {Y : C} (free : (h.proj a).FreeFrom Y)
    {F G : Y ⟶ X.obj a}
    (k : ∀ (z) (r : a.Shrink z) (β),
      (∀ t ∈ tsupport (z.wind i), (peg hl hi).frame.digit j t = β) →
      F ≫ X.arr r.le = G ≫ X.arr r.le) :
    F = G := by
  rw [← sub_eq_zero]
  apply (tight h).decided free Finset.Subset.rfl ((peg hl hi).stripe_sector j)
  intro x hx
  obtain ⟨e,he,z,hc,β,hβ⟩ := crop_decided hl hi j hx
  refine ⟨e,he,?_⟩
  change (F-G) ≫ X.cut a _ = 0
  rw [← h.arr_inv hc, ← Category.assoc, Preadditive.sub_comp,
    k z hc.toShrink β hβ, sub_self, Limits.zero_comp]

variable [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable [DecidableEq ι] {M : Type} {W : M → Window}
variable {X : Pond (B.Short l) W (PropCat C)}

lemma exp_stripe (hl : l ≤ 1) (hi : a.Leaf i) (h : X.KeepsTime)
    {z} (r : a.Shrink z) (j : ℕ) (β : Bool)
    (k : ∀ t ∈ tsupport (z.wind i), (peg hl hi).frame.digit j t = β) :
    Formal.Exp ((h.clock (peg hl hi)).bits.bit j) ≫ Formal.const (X.arr r.le) =
      Formal.time _ β.toNat ≫ Formal.const (X.arr r.le) := by
  have s := (peg hl hi).stripe_sector j
  have s' := s.mono r.sub
  have times (t) (ht : t ∈ z.times) : t ∈ (peg hl hi).stripe j ↔ β := by
    have m : t i - t a.center ∈ tsupport (z.wind i) := by
      rw [r.center]
      exact subset_tsupport _ (ht _ (r.leaf hi)).ne'
    change (_ ∧ (peg hl hi).frame.digit j (t i - t a.center) = true) ↔ _
    rw [k _ m]
    exact and_iff_right (start_interval hl hi (r.wind hi) m)
  rw [Formal.time_natural, ← Formal.Exp_smul_one]
  apply Formal.Exp_square
  change X.cut a _ ≫ X.arr r.le = X.arr r.le ≫ ((β.toNat:ℝ) • 𝟙 _)
  rw [h.cut_arr _ s]
  refine congrArg (X.arr r.le ≫ ·) ?_
  cases β
  · rw [h.support s' (Set.disjoint_left.mpr fun t ht hy => Bool.false_ne_true ((times t hy).mp ht))]
    rw [Bool.toNat_false, Nat.cast_zero]
    exact (zero_smul ℝ _).symm
  · rw [h.cut_eq_id s' (fun t ht => (times t ht).mpr rfl)]
    rw [Bool.toNat_true, Nat.cast_one]
    exact (one_smul ℝ _).symm

/-- The locally detectable doubling criterion. -/
theorem stripe_exp (hl : l ≤ 1) (hi : a.Leaf i) (h : X.KeepsTime)
    (free : (h.proj a).FreeFrom (X.obj a)) {Q : ℕ → Series (X.obj a) (X.obj a)}
    (calm : ∀ n, Calm (fun j => Q j n))
    (hd : ∀ j, Q j 0 = 𝟙 _)
    (step : ∀ j z (r : a.Shrink z) (β : Bool),
      (∀ t ∈ tsupport (z.wind i), (ClockFace.unit (start a i)).digit j t = β) →
      Q j ≫ Q j ≫ Formal.const (X.arr r.le) =
        Q (j+1) ≫ Formal.time _ β.toNat ≫ Formal.const (X.arr r.le)) :
    Q 0 ≫ Formal.time _ (start a i) = PMCat.series (h.clock (peg hl hi)).exp := by
  rw [Clock.series_exp]
  refine Doubles.exp (x := h.clock (peg hl hi)) (Q := Q) ⟨ClockFace.unit_width _,hd,calm,?_⟩
  intro j
  refine Formal.ext (fun n => stripe_detect hl hi j h.laws.toLaws free ?_)
  intro z r β k
  rw [← Formal.comp_const_apply, ← Formal.comp_const_apply _ (X.arr r.le) n,
    Category.assoc, Category.assoc, exp_stripe hl hi h r j β k, step j z r β k]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
