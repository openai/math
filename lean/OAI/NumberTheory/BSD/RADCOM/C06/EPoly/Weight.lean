module
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Sunny
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Homog
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Bracket
public import OAI.NumberTheory.BSD.RADCOM.HMat.Scale
public import OAI.NumberTheory.BSD.RADCOM.HMat.MaskAnalysis
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask

/-!
# Scaling weight of width polynomials

* `HMat.scaleL`: scaling both rows and columns on a block.
* `Poly.Weight`, `DiffOp.Weight`: homogeneity under scaling a block.
* `Sunny.weight`: automatic weight from growth bound tested on simple
  diagonal increments.
* Derivatives decrease weight; vanish at points fixed by scaling unless
  the operator's weight exactly matches.
* Weight 2k on full support ↔ homogeneous of degree k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Filter Topology

namespace HMat
open scoped RealInnerProductSpace
variable {ι : Type}

def scaleL (u : Set ι) (r : ℚ) : HMat ι →L[ℝ] HMat ι :=
  onSetL uᶜ + (r:ℝ) • (ContinuousLinearMap.id _ _ - onSetL uᶜ - onSetL u) +
  (r:ℝ)^2 • onSetL u

@[simp] lemma scaleL_apply (u : Set ι) (r : ℚ) (W : HMat ι) :
    scaleL u r W = W.scale u r := by
  simp [scaleL, scale, ← Rat.cast_smul_eq_qsmul ℝ]

lemma inner_scale (W V : HMat ι) (u : Set ι) (r : ℚ) :
    ⟪W.scale u r, V⟫ = ⟪W, V.scale u r⟫ := by
  simp only [scale, inner_add_left, inner_add_right, ← Rat.cast_smul_eq_qsmul ℝ,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_onSet]

lemma Tint.tint_scale {W : HMat ℕ} (h : W.Tint) (u : Set ℕ) (r : ℚ) :
    (W.scale u r).Tint :=
  ((h.onSet _).add (((h.sub (h.onSet _)).sub (h.onSet _)).rat_smul _)).add
    ((h.onSet _).rat_smul _)

lemma scale_union (W : HMat ι) {u v : Set ι} (h : Disjoint u v) (r : ℚ) :
    W.scale (u ∪ v) r = (W.scale u r).scale v r := by
  classical
  have e (i : ι) : (if i ∈ u ∪ v then r else 1) =
      (if i ∈ v then r else 1) * (if i ∈ u then r else 1) := by
    by_cases hi : i ∈ u
    · simp [hi, Set.disjoint_left.mp h hi]
    · simp [hi]
  refine ext_apply fun i j => ?_
  rw [scale_apply, scale_apply, scale_apply, smul_smul, e, e, mul_mul_mul_comm]

end HMat

namespace QMat

lemma TintRay.tint_colsScale {x : QRow ℕ} {c} (h : x.TintRay c) (u : Set ℕ) (r : ℚ) :
    (x.colsScale u r).TintRay c :=
  (h.colsOn _).add ((h.colsOn _).rat_smul _)

variable {ι κ : Type} {x : QMat ι κ} {s t : Finset κ}

lemma Cols.colsScale_self (h : x.Cols t) (r : ℚ) : x.colsScale t r = r • x := by
  classical
  refine ext fun i j => ?_
  rw [colsScale_apply, rat_smul_apply]
  by_cases hz : x i j = 0
  · simp [hz]
  · simp [h hz]

lemma Cols.colsScale_disjoint (h : x.Cols s) (hd : Disjoint s t) (r : ℚ) : x.colsScale t r = x := by
  classical
  refine ext fun i j => ?_
  rw [colsScale_apply]
  by_cases hz : x i j = 0
  · simp [hz]
  · simp [Finset.disjoint_left.mp hd (h hz)]

lemma colsScale_sub (x y : QMat ι κ) (u : Set κ) (r : ℚ) :
    (x-y).colsScale u r = x.colsScale u r - y.colsScale u r := by
  classical
  exact ext fun i j => by simp [colsScale_apply, smul_sub]

end QMat

namespace Eul

variable {s t : Finset ℕ} {k l : ℕ}

namespace DiffOp

lemma push_scaleL_ux (u : Set ℕ) (r : ℚ) (x : QRow ℕ) :
    push (HMat.scaleL u r) (ux x) = ux (x.colsScale u r) := by
  rw [ux, push_d, HMat.scaleL_apply, HMat.scale_sq, ux]

lemma push_scaleL_bra (u : Set ℕ) (r : ℚ) (x y : QRow ℕ) :
    push (HMat.scaleL u r) (bra x y) = bra (x.colsScale u r) (y.colsScale u r) := by
  simp only [bra, map_sub, push_scaleL_ux, QMat.colsScale_sub]

/-- Weight k under scaling rows/columns indexed by t. -/
def Weight (A : DiffOp (HMat ℕ)) (t : Finset ℕ) (k : ℕ) : Prop :=
  ∀ r : ℚ, push (HMat.scaleL t r) A = (r:ℝ)^k • A

variable {A B : DiffOp (HMat ℕ)}

namespace Weight

lemma zero : (0 : DiffOp (HMat ℕ)).Weight t k := fun _ => by simp
lemma one : (1 : DiffOp (HMat ℕ)).Weight t 0 := fun _ => by simp

lemma add (ha : A.Weight t k) (hb : B.Weight t k) : (A+B).Weight t k :=
  fun _ => by rw [map_add, ha, hb, smul_add]

lemma neg (ha : A.Weight t k) : (-A).Weight t k := fun _ => by rw [map_neg, ha, smul_neg]

lemma sub (ha : A.Weight t k) (hb : B.Weight t k) : (A-B).Weight t k :=
  fun _ => by rw [map_sub, ha, hb, smul_sub]

lemma smul (ha : A.Weight t k) (a : ℝ) : (a • A).Weight t k :=
  fun _ => by rw [map_smul, ha, smul_comm]

lemma mul (ha : A.Weight t k) (hb : B.Weight t l) : (A*B).Weight t (k+l) :=
  fun _ => by rw [map_mul, ha, hb, smul_mul_smul_comm, pow_add]

lemma pow (ha : A.Weight t k) (n : ℕ) : (A^n).Weight t (k*n) :=
  fun _ => by rw [map_pow, ha, smul_pow, pow_mul]

variable {ι : Type*} {I : Finset ι} {f : ι → DiffOp (HMat ℕ)}

lemma sum (h : ∀ i ∈ I, (f i).Weight t k) : (∑ i ∈ I, f i).Weight t k := by
  intro r
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi r

lemma prod (k : ι → ℕ) (h : ∀ i ∈ I, (f i).Weight t (k i)) :
    (∏ i ∈ I, f i).Weight t (∑ i ∈ I, k i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma d_in {X : HMat ℕ} (hx : X.On t) : (d X).Weight t 2 := by
  intro r
  rw [push_d, HMat.scaleL_apply, hx.scale_self, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_pow, map_smul]

variable {x y : QRow ℕ}

lemma ux_in (hx : x.Cols t) : (ux x).Weight t 2 := d_in hx.sq

lemma bra_in (hx : x.Cols t) (hy : y.Cols t) : (bra x y).Weight t 2 :=
  ((ux_in (hx.sub hy)).sub (ux_in hx)).sub (ux_in hy)

lemma bra_left (hx : x.Cols t) (hy : y.Cols s) (hd : Disjoint s t) : (bra x y).Weight t 1 :=
  fun _ => by rw [push_scaleL_bra, hx.colsScale_self, hy.colsScale_disjoint hd, bra_rat_smul_left, pow_one]

lemma bra_right (hx : x.Cols s) (hy : y.Cols t) (hd : Disjoint s t) : (bra x y).Weight t 1 := by
  rw [bra_comm]
  exact bra_left hy hx hd

end Weight

lemma On.weight (ha : A.On s) (hd : Disjoint s t) : A.Weight t 0 := by
  intro r
  rw [pow_zero, one_smul]
  exact ha fun X hx => by rw [HMat.scaleL_apply, hx.scale_disjoint hd]

lemma weight_br (t : Finset ℕ) (i j : ℕ) :
    (br i j).Weight t ((if i ∈ t then 1 else 0) + (if j ∈ t then 1 else 0)) := by
  by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;> simp only [hi, hj, ↓reduceIte]
  · exact .bra_in (QMat.cols_unitRow hi) (QMat.cols_unitRow hj)
  · exact .bra_left (QMat.cols_unitRow hi) (QMat.cols_unitRow (Finset.mem_singleton_self _))
      (Finset.disjoint_singleton_left.mpr hj)
  · exact .bra_right (QMat.cols_unitRow (Finset.mem_singleton_self _)) (QMat.cols_unitRow hj)
      (Finset.disjoint_singleton_left.mpr hi)
  · exact (br_on (s := {i,j}) (by simp) (by simp)).weight (by simp [hi,hj])

end DiffOp

namespace Poly

variable {p q : Poly (HMat ℕ)} {W : HMat ℕ} {A : DiffOp (HMat ℕ)}

/-- Polynomial substitution by block scaling. -/
def scaleBlk (t : Finset ℕ) (r : ℚ) : Poly (HMat ℕ) →ₐ[ℝ] Poly (HMat ℕ) :=
  comp (HMat.scaleL t r)

@[simp] lemma scaleBlk_apply (t : Finset ℕ) (r : ℚ) (p : Poly (HMat ℕ)) (W : HMat ℕ) :
    scaleBlk t r p W = p (W.scale t r) := by rw [scaleBlk, comp_apply, HMat.scaleL_apply]

lemma Pins.scaleBlk (hp : p.Pins s) (t : Finset ℕ) (r : ℚ) : (scaleBlk t r p).Pins s := by
  rw [Poly.scaleBlk]
  exact hp.comp _ fun X hx hs => ⟨_, hx.tint_scale t r, hs.scale t r,
    fun _ => by rw [HMat.scaleL_apply, HMat.inner_scale]⟩

lemma Shell.scaleBlk (hp : p.Shell s) (t : Finset ℕ) (r : ℚ) : (scaleBlk t r p).Shell s := by
  refine ⟨hp.pins.scaleBlk t r, fun hx => ?_⟩
  rw [Poly.scaleBlk]
  apply Along.comp
  rw [HMat.scaleL_apply, HMat.scale_sq]
  exact hp.along (hx.tint_colsScale _ _)

lemma smul_scaleBlk (ha : A.Weight t k) (p : Poly (HMat ℕ)) (r : ℚ) :
    A • scaleBlk t r p = (r:ℝ)^k • scaleBlk t r (A • p) := by
  rw [scaleBlk, smul_comp, ha r, smul_assoc, map_smul]

/-- Polynomial weight k under scaling rows/columns indexed by t. -/
def Weight (p : Poly (HMat ℕ)) (t : Finset ℕ) (k : ℕ) : Prop :=
  ∀ (r : ℚ) W, p (W.scale t r) = (r:ℝ)^k * p W

lemma weight_iff : p.Weight t k ↔ ∀ r : ℚ, scaleBlk t r p = (r:ℝ)^k • p := by
  simp only [Weight, DFunLike.ext_iff, scaleBlk_apply, smul_apply]

/-- Growth at zero and infinity tested along positive rational scalings
gives exact weight, at a point. -/
lemma scale_eq_of_bound (k : ℕ) {C : ℝ}
    (h : ∀ r : ℚ, 0 < r → |p (W.scale t r)| ≤ C * (r:ℝ)^k) (r : ℚ) :
    p (W.scale t r) = (r:ℝ)^k * p W := by
  let x (u : ℝ) := W.onSet (t : Set ℕ)ᶜ +
    u • (W - W.onSet (t : Set ℕ)ᶜ - W.onSet t) + u^2 • W.onSet t
  have ex (u : ℚ) : x u = W.scale t u := by
    simp [x, HMat.scale, ← Rat.cast_smul_eq_qsmul ℝ]
  have hx : IsPoly (fun u => p (x u)) := by
    apply p.isPoly.comp
    intro L
    simp only [x, map_add, map_smul, smul_eq_mul]
    exact .add (.add (.const _) (.mul .id (.const _))) (.mul (.pow .id _) (.const _))
  have e := hx.eq_pow_of_bound (c := C) (k := k)
    (fun v hv => by rw [ex]; exact h v hv) r
  have ex1 : x 1 = W := by simpa using ex 1
  rwa [ex, ex1] at e

lemma weight_of_pos
    (h : ∀ r : ℚ, 0 < r → ∀ W, p (W.scale t r) = (r:ℝ)^k * p W) :
    p.Weight t k := by
  intro r W
  apply scale_eq_of_bound k (C := |p W|)
  intro v hv
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  rw [h v hv, abs_mul, abs_pow, abs_of_pos hv', mul_comm]

namespace Weight

lemma zero : (0 : Poly (HMat ℕ)).Weight t k := fun _ _ => by simp
lemma one : (1 : Poly (HMat ℕ)).Weight t 0 := fun _ _ => by simp

lemma add (hp : p.Weight t k) (hq : q.Weight t k) : (p+q).Weight t k :=
  fun _ _ => by rw [add_apply, add_apply, hp, hq, mul_add]

lemma neg (hp : p.Weight t k) : (-p).Weight t k :=
  fun _ _ => by rw [neg_apply, neg_apply, hp, mul_neg]

lemma sub (hp : p.Weight t k) (hq : q.Weight t k) : (p-q).Weight t k :=
  fun _ _ => by rw [sub_apply, sub_apply, hp, hq, mul_sub]

lemma smul (hp : p.Weight t k) (a : ℝ) : (a • p).Weight t k :=
  fun _ _ => by rw [smul_apply, smul_apply, hp, mul_left_comm]

lemma mul (hp : p.Weight t k) (hq : q.Weight t l) : (p*q).Weight t (k+l) :=
  fun _ _ => by rw [mul_apply, mul_apply, hp, hq, pow_add, mul_mul_mul_comm]

lemma sum {ι : Type*} {I : Finset ι} {f : ι → Poly (HMat ℕ)}
    (h : ∀ i ∈ I, (f i).Weight t k) : (∑ i ∈ I, f i).Weight t k := by
  intro r W
  rw [sum_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi r W

lemma union (hs : p.Weight s k) (ht : p.Weight t l) (hd : Disjoint s t) :
    p.Weight (s ∪ t) (k+l) := by
  intro r W
  rw [Finset.coe_union, HMat.scale_union _ (Finset.disjoint_coe.mpr hd), ht, hs, pow_add,
    mul_comm _ ((r:ℝ)^l), mul_assoc]

lemma shift (hp : p.Weight t k) (hw : W.On s) (hd : Disjoint s t) :
    (shift W p).Weight t k := by
  intro r U
  rw [shift_apply, shift_apply, ← hp, HMat.scale_add, hw.scale_disjoint hd]

lemma sign (hp : p.Weight t k) (he : Even k) (W : HMat ℕ) :
    p (W.scale t (-1)) = p W := by
  rw [hp, Rat.cast_neg, Rat.cast_one, he.neg_one_pow, one_mul]

lemma apply_zero (hp : p.Weight t k) (hk : k ≠ 0)
    (hw : W.On s) (hd : Disjoint s t) : p W = 0 := by
  have h := hp 0 W
  rwa [hw.scale_disjoint hd, Rat.cast_zero, zero_pow hk, zero_mul] at h

lemma scaleBlk_eq (hp : p.Weight t k) (r : ℚ) : scaleBlk t r p = (r:ℝ)^k • p :=
  weight_iff.mp hp r

lemma op_scale (hp : p.Weight t k) (ha : A.Weight t l) (r : ℚ) (W : HMat ℕ) :
    (r:ℝ)^l * (A • p) (W.scale t r) = (r:ℝ)^k * (A • p) W := by
  rw [← scaleBlk_apply, ← smul_apply, ← smul_scaleBlk ha, hp.scaleBlk_eq, smul_comm, smul_apply]

lemma op_zero (hp : p.Weight t k) (ha : A.Weight t l) (hk : k < l) : A • p = 0 := by
  ext W
  have he (r : ℚ) (hr : 0 < r) :
      (r:ℝ)^(l-k) * (A • p) (W.scale t r) = (A • p) W := by
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    apply mul_left_cancel₀ (pow_ne_zero k hr'.ne')
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le, hp.op_scale ha]
  let f (r : ℚ) := (r:ℝ)^(l-k) * (A • p) (W.scale t r)
  have hc : IsClosed {r | f r = (A • p) W} := isClosed_eq
    ((by fun_prop : Continuous (fun r : ℚ => (r:ℝ)^(l-k))).mul
      ((A • p).continuous.comp (HMat.continuous_scale_param ..))) continuous_const
  have h : f 0 = (A • p) W := closure_minimal (s := Set.Ioi 0) (fun r hr => he r hr) hc
    (show 0 ∈ closure (Set.Ioi (0:ℚ)) by simp)
  rw [← h]
  simp [f, Nat.sub_ne_zero_of_lt hk]

lemma op (hp : p.Weight t k) (ha : A.Weight t l) :
    (A • p).Weight t (k-l) := by
  rcases lt_or_ge k l with h | h
  · rw [hp.op_zero ha h]
    exact .zero
  apply weight_of_pos
  intro r hr W
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  apply mul_left_cancel₀ (pow_ne_zero l hr'.ne')
  rw [hp.op_scale ha, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

/-- At a matrix supported off the weight block, only operators of matching
weight can give nonvanishing evaluations. -/
lemma op_apply_zero (hp : p.Weight t k) (ha : A.Weight t l) (hk : k ≠ l)
    (hw : W.On s) (hd : Disjoint s t) : (A • p) W = 0 := by
  rcases hk.lt_or_gt with h | h
  · rw [hp.op_zero ha h, zero_apply]
  · exact (hp.op ha).apply_zero (Nat.sub_ne_zero_of_lt h) hw hd

lemma op_at_zero (hp : p.Weight t k) (ha : A.Weight t l) (hk : k ≠ l) :
    (A • p) 0 = 0 :=
  hp.op_apply_zero ha hk (HMat.on_zero ∅) (by simp)

lemma op_of_disjoint (hp : p.Weight t k) (ha : A.On s) (hd : Disjoint s t) :
    (A • p).Weight t k :=
  hp.op (ha.weight hd)

end Weight

/-- Parity test assuming only invariance under block sign. -/
lemma op_apply_zero_of_odd
    (hp : ∀ W, p (W.scale t (-1)) = p W)
    (ha : A.Weight t l) (hl : Odd l) (hw : W.On s) (hd : Disjoint s t) :
    (A • p) W = 0 := by
  have he : scaleBlk t (-1) p = p := by ext; rw [scaleBlk_apply, hp]
  have h := smul_scaleBlk ha p (-1)
  rw [he] at h
  have h' := DFunLike.congr_fun h W
  rw [smul_apply, scaleBlk_apply, hw.scale_disjoint hd, Rat.cast_neg, Rat.cast_one,
    hl.neg_one_pow, neg_one_mul] at h'
  linarith

lemma weight_iff_on (hp : p.Pins s) :
    p.Weight t k ↔ ∀ (r : ℚ) W, W.On s → p (W.scale t r) = (r:ℝ)^k * p W := by
  refine ⟨fun h r W _ => h r W, fun h => weight_iff.mpr fun r =>
    (hp.scaleBlk t r).ext_on (hp.smul _) (fun W hw => ?_)⟩
  rw [scaleBlk_apply, smul_apply, h r W hw]

lemma Pins.weight_disjoint (hp : p.Pins s) (hd : Disjoint s t) :
    p.Weight t 0 :=
  (weight_iff_on hp).mpr fun _ _ hw => by rw [hw.scale_disjoint hd, pow_zero, one_mul]

lemma Weight.clip (hw : p.Weight t 0) (W : HMat ℕ) :
    p (W.onSet (t : Set ℕ)ᶜ) = p W := by
  simpa using hw 0 W

lemma Weight.op_clip (hp : p.Weight t k) (ha : A.Weight t k) (W : HMat ℕ) :
    (A • p) (W.onSet (t : Set ℕ)ᶜ) = (A • p) W := by
  have h := hp.op ha
  rw [Nat.sub_self] at h
  exact h.clip W

lemma Weight.homog (hw : p.Weight t (2*k)) (hp : p.Pins t) : p.Homog k := by
  let f (n : ℕ) : ℝ := (n:ℝ)^2
  have hf : StrictMono f := by intro i j h; dsimp [f]; gcongr
  apply homog_of_infinite (Set.infinite_range_of_injective hf.injective)
  rintro _ ⟨n,rfl⟩ W
  have h := hw (n:ℚ) (W.pull (.diagId t))
  rw [(W.on_pull_diagId t).scale_self, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_pow,
    Rat.cast_natCast, ← HMat.smul_pull, hp.apply_clip, hp.apply_clip, pow_mul] at h
  exact h

lemma Homog.weight (hh : p.Homog k) (hp : p.Pins t) : p.Weight t (2*k) := by
  refine (weight_iff_on hp).mpr fun r W hw => ?_
  rw [hw.scale_self, ← Rat.cast_smul_eq_qsmul ℝ, hh, Rat.cast_pow, pow_mul]

lemma Sunny.weight_cofinal (h : p.Sunny W) (hp : p.Shell s)
    (hw : W.On s) (he : ∀ r : ℚ, W.scale t r = W)
    (hb : ∀ U : HMat ℕ, U.On s → W ≤ U →
      ∃ (V : HMat ℕ) (C : ℝ), U ≤ V ∧ ∀ r : ℚ, 0 < r →
        p (V.scale t r) ≤ C * (r:ℝ)^k) :
    p.Weight t k := by
  refine weight_iff.mpr fun r => (IsCone.above hw).ext (hp.pins.scaleBlk t r) (hp.pins.smul _) ?_
  intro U hu
  obtain ⟨_, C, hle, hc⟩ := hb U hu.1.on hu.2
  rw [scaleBlk_apply, smul_apply]
  refine scale_eq_of_bound k (C := C) (fun q hq => ?_) _
  have hm := HMat.scale_mono (t : Set ℕ) q
  have h0 := (he q).ge.trans (hm hu.2)
  rw [abs_of_nonneg (h h0)]
  exact ((h.mono h0).le hp (hm hle)).trans (hc q hq)

/-- Automatic weight. Suppose p on s∪t, sunny at W supported on s.
If p scales suitably along rays of the form W+uI, for arbitrarily
large u, then p has that weight.

Here "suitably" need not be an identity: after scaling t by r>0,
just an upper bound by a multiple of r^k suffices.
-/
lemma Sunny.weight (h : p.Sunny W) (hp : p.Shell (s ∪ t))
    (hw : W.On s) (hd : Disjoint s t)
    (hb : ∃ᶠ u : ℚ in atTop, ∃ C : ℝ, ∀ r : ℚ, 0 < r →
      p (W + u • HMat.diagId s + (r^2*u) • HMat.diagId t) ≤ C * (r:ℝ)^k) :
    p.Weight t k := by
  have hw' := hw.mono (show s ⊆ s ∪ t from Finset.subset_union_left)
  refine h.weight_cofinal hp hw' (hw.scale_disjoint hd) ?_
  intro U hu _
  obtain ⟨u, ⟨C, hc⟩, hu'⟩ :=
    (hb.and_eventually (eventually_le_diagId (hu.sub hw'))).exists
  have hle : U ≤ W + u • HMat.diagId s + u • HMat.diagId t := by
    rwa [HMat.diagId_union hd, smul_add, sub_le_iff_le_add', ← add_assoc] at hu'
  refine ⟨_, C, hle, ?_⟩
  intro q hq
  rw [HMat.scale_add, (hw.add ((HMat.on_diagId s).rat_smul u)).scale_disjoint hd,
    ((HMat.on_diagId t).rat_smul u).scale_self, smul_smul]
  exact hc q hq

/-- Automatic weight 2k if on positive rational diagonal increments
uI_s+vI_t one has an upper bound by a multiple of v^k (multiple may
depend on u). -/
lemma Sunny.weight_diag (h : p.Sunny W) (hp : p.Shell (s ∪ t))
    (hw : W.On s) (hd : Disjoint s t)
    (hb : ∀ u : ℚ, 0 < u → ∃ C : ℝ, ∀ v : ℚ, 0 < v →
      p (W + u • HMat.diagId s + v • HMat.diagId t) ≤ C * (v:ℝ)^k) :
    p.Weight t (2*k) := by
  apply h.weight hp hw hd
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with u hu
  obtain ⟨C, hc⟩ := hb u hu
  refine ⟨C * (u:ℝ)^k, fun r hr => ?_⟩
  rw [mul_assoc, mul_comm ((u:ℝ)^k), pow_mul, ← mul_pow, ← Rat.cast_pow,
    ← Rat.cast_mul]
  exact hc _ (by positivity)

lemma Sunny.homog_of_diag (h : p.Sunny 0) (hp : p.Shell t)
    (hb : ∃ C : ℝ, ∀ v : ℚ, 0 < v → p (v • HMat.diagId t) ≤ C * (v:ℝ)^k) :
    p.Homog k := by
  have hs : p.Shell (∅ ∪ t) := by simpa
  exact (h.weight_diag hs (HMat.on_zero ∅) (by simp) (fun _ _ => by simpa)).homog hp.pins

lemma Sunny.zero_of_diag (h : p.Sunny W) (hp : p.Shell t) (hw : W.On t)
    (hb : ∃ᶠ u : ℚ in atTop, p (u • HMat.diagId t) ≤ 0) : p = 0 := by
  refine (IsCone.above hw).ext hp.pins .zero ?_
  intro U hu
  obtain ⟨u, hn, hu'⟩ := (hb.and_eventually (eventually_le_diagId hu.1.on)).exists
  rw [zero_apply]
  exact le_antisymm (((h.mono hu.2).le hp hu').trans hn) (h hu.2)

end Poly
end Eul
end OAI.NumberTheory.BSD.RADCOM
