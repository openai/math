module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.WaveWBaseActionBlock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Wall recursion

Differential algebra for the expansion through the cubic. We will use
this in rings of germs, extended by dual numbers for metric variations.

* Main criterion: `WallMap.step`. If the compact equation vanishes to
  order `n` along the wall, the leading term vanishes at a point iff
  the `n`th FG boundary condition holds there (`0≤n≤3`).
* We use the block Ricci formulas. In `step_N`, we reason about the
  expansion with exact radial gauge; the first coefficient is direct
  and detects the first normal derivative of the tangential metric.
  When at `n=2` or 3, this derivative `γ'` can be written `y•h` by
  algebraic manipulation of the equation. The equation then has an
  explicit quadratic factor. To read off its second and third
  coefficients, we need only the value and first derivative of the
  remaining factor at the wall; we use dual numbers here.
* In particular, the cubic term of the mixed component of the
  equation is the momentum constraint on the quadratic tangential
  metric coefficient, which follows from the second-order equation
  (Bianchi identity for the boundary metric).
* We work modulo fourth order to remove the assumption of exact gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped TensorLinear

open Collar Ext Ext.EE
open scoped Matrix DualNumber

variable {R S L : Type} [CommRing R] [CommRing S] [CommRing L]
  [Algebra ℚ R] [Algebra ℚ S] [Algebra ℚ L]

/-! ## Momentum constraint at the wall -/

section
open scoped PlainSimp TensorRing.Gen
variable (D : CoordD (Fin 3) R) {g : M3 R} (hg : IsMetric g)
include hg

lemma mix_up (h : M3 R) (i) :
    divMix D (D.christ g) (g⁻¹ * h) i = D.divCov g h i := by
  have ed (a b c) : D a (g⁻¹ b c) = linInv g⁻¹ (D.dm g a) b c :=
    congrArg (fun m => m b c) (D.dm_inv hg.isUnit_det a)
  have es (a b c) : D a (g b c) = D a (g c b) := congrArg _ (hg.isSymm.apply _ _)
  unfold CoordD.divCov divCov nabla divMix CoordD.christ christ
  plain simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ed, linInv, raise, Matrix.neg_apply, CoordD.dm_apply, half]
  tensor_ring! over ℚ [es, hg.inv_isSymm.apply]

/-- Decrease by scalar identity. -/
lemma mix_sub (A : M3 R) (t : R) (i) :
    divMix D (D.christ g) (A - t • 1) i =
      divMix D (D.christ g) A i - D i t := by
  have hc : ∀ a b c, D.christ g a b c = D.christ g a c b :=
    christ_symm _ (metricJet D g hg).d_symm
  have ed (a b) : D a ((1 : M3 R) a b) = 0 := by
    rw [Matrix.one_apply]; split <;> simp
  plain simp only [divMix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
    Derivation.leibniz, ed]
  plain simp only [Matrix.one_apply]
  tensor_ring! over ℚ [hc]

/-- Quadratic tangential obstruction; `h` is γ'' here. -/
def obstruction (g r h : M3 R) :=
  r + (half : R) • h + (g⁻¹ * h).trace • ((half : R) • g)

/-- Negative Schouten. -/
def prescribed (g r : M3 R) := -r + (half * half * pair g⁻¹ r) • g

lemma obstruction_iff (r h : M3 R) :
    obstruction g r h = 0 ↔ (half : R) • h = prescribed g r := by
  have e₁ : (g⁻¹ * g).trace = 3 := by simp [hg.inv_mul]
  rw [obstruction, prescribed, hg.pair_inv]
  constructor <;> intro e <;> have et := congrArg (fun m => (g⁻¹ * m).trace) e <;>
    simp only [mul_add, Matrix.mul_smul, mul_neg, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_neg, e₁, smul_eq_mul, mul_zero, Matrix.trace_zero] at et <;>
    tensor_linear over ℚ unfolding [half] [et, e]

lemma momentum [EE.Theory] (h : M3 R)
    (e : obstruction g (D.ricci g) h = 0) (i) :
    divMix D (D.christ g) (g⁻¹ * h) i - D i (g⁻¹ * h).trace = 0 := by
  have eh : h - (g⁻¹ * h).trace • g = (-2 : R) • rev g g⁻¹ (D.ricci g) := by
    have e₁ := (obstruction_iff hg _ _).mp e
    tensor_linear over ℚ unfolding [obstruction, prescribed, rev, half] [e, e₁]
  rw [← mix_sub D hg, ← hg.inv_mul, ← Matrix.mul_smul, ← mul_sub, eh,
    Matrix.mul_smul, divMix_smul, mix_up D hg]
  · change _ * (D.bGauge g (D.ricci g)) i = _
    rw [(D.facts hg).bGauge_ricci]
    exact mul_zero _
  · intro; rw [show (2:R) = 1 + 1 from by ring]; simp

end

/-! ## Restriction to the wall -/

structure Restricts (D : CoordD (Fin 3) R) (E : CoordD (Fin 3) S) (f : R →+* S) : Prop where
  map_d (i a) : f (D i a) = E i (f a)

namespace Restricts

variable {D : CoordD (Fin 3) R} {E : CoordD (Fin 3) S} {f : R →+* S}
  (hf : Restricts D E f)
include hf

lemma dm (g : M3 R) (i) :
    (D.dm g i).map f = E.dm (g.map f) i :=
  Matrix.ext fun _ _ => hf.map_d _ _

lemma ddm (g : M3 R) (i j) :
    (D.ddm g i j).map f = E.ddm (g.map f) i j := by
  rw [CoordD.ddm, CoordD.ddm, hf.dm, hf.dm]

variable {g : M3 R}

lemma christ (hg : IsMetric g) (i j k) :
    f (D.christ g i j k) = E.christ (g.map f) i j k := by
  simp only [CoordD.christ, map_christ, inv_map f hg.isUnit_det, hf.dm]

lemma ric (hg : IsMetric g) :
    (D.ricci g).map f = E.ricci (g.map f) := by
  simp only [CoordD.ricci, map_ricci, inv_map f hg.isUnit_det, hf.dm, hf.ddm]

lemma mix (hg : IsMetric g) (A : M3 R) (i) :
    f (divMix D (D.christ g) A i) =
      divMix E (E.christ (g.map f)) (A.map f) i := by
  simp [divMix, hf.map_d, hf.christ hg]

end Restricts

section

omit [Algebra ℚ R] [Algebra ℚ S]
variable (f : R →+* S) {ι : Type} (a : R) (A B : Matrix ι ι R)

lemma mZero : (0 : Matrix ι ι R).map f = 0 := Matrix.map_zero _ (map_zero _)

lemma mAdd : (A+B).map f = A.map f + B.map f := Matrix.map_add _ (map_add _) _ _

lemma mSub : (A-B).map f = A.map f - B.map f := Matrix.map_sub _ (map_sub _) _ _

lemma mScale : (a • A).map f = f a • A.map f := Matrix.map_smul' _ _ _ (map_mul _)

lemma mTrace [Fintype ι] : f A.trace = (A.map f).trace := map_sum ..

lemma mPair [Fintype ι] : f (pair A B) = pair (A.map f) (B.map f) := by
  simp [pair]

def dualize : R[ε] →+* S[ε] where
  toFun z := duo (f z.fst) (f z.snd)
  map_zero' := by simp; rfl
  map_one' := by simp; rfl
  map_add' _ _ := by rw [duo_add]; simp
  map_mul' _ _ := by rw [duo_mul]; simp

lemma dualize_duo (a b) : dualize f (duo a b) = duo (f a) (f b) := rfl

lemma dualize_map : (duoM A B).map (dualize f) = duoM (A.map f) (B.map f) := rfl

end

structure WallMap (D : CoordD (Fin 4) R) (y : R) (E : CoordD (Fin 3) S) (f : R →+* S)
    : Prop extends Restricts (subD D) E f where
  radial : RadialCoord D y
  regular : IsLeftRegular y
  zero : f y = 0

def wallPair (D : CoordD (Fin 4) R) (f : R →+* S) : R →+* S[ε] :=
  (dualize f).comp (tangent (D 0))

namespace WallMap

variable {D : CoordD (Fin 4) R} {y : R} {E : CoordD (Fin 3) S} {f : R →+* S}
  (w : WallMap D y E f)

omit [Algebra ℚ S] in
lemma wallPair_eq (a : R) : wallPair D f a = duo (f a) (f (D 0 a)) := rfl

omit [Algebra ℚ S] in
lemma wallPair_map (A : M3 R) :
    A.map (wallPair D f) = duoM (A.map f) ((prime D A).map f) := rfl

include w

lemma pair_y : wallPair D f y = duo 0 1 := by
  rw [wallPair_eq, w.zero, w.radial.zero, map_one]

lemma pair_der : Restricts (subD D) E.dual (wallPair D f) where
  map_d i a := by
    rw [wallPair_eq, wallPair_eq, E.dual_duo, w.map_d, ← w.map_d i (D 0 a)]
    rw [show D.der 0 ((subD D) i a) = _ from D.commute 0 i.succ a]
    rfl

lemma cancel {a b} (n : ℕ) : y^n * a = y^n * b → a = b := fun e => w.regular.pow n e

lemma cancelM {ι : Type} {A B : Matrix ι ι R} (n : ℕ)
    (e : y^n • A = y^n • B) : A = B :=
  Matrix.ext fun i j => w.cancel n (congrArg (fun m => m i j) e)

lemma dual : WallMap D.dual (duo y 0) E.dual (dualize f) where
  radial := w.radial.dual
  regular := by
    intro a b h
    obtain ⟨a, a', rfl⟩ : ∃ u v, a = duo u v := ⟨_, _, rfl⟩
    obtain ⟨b, b', rfl⟩ : ∃ u v, b = duo u v := ⟨_, _, rfl⟩
    simp only [duo_mul, zero_mul, add_zero] at h
    exact TrivSqZeroExt.ext (w.regular (congrArg TrivSqZeroExt.fst h))
      (w.regular (congrArg TrivSqZeroExt.snd h))
  zero := by rw [dualize_duo, w.zero, map_zero]; rfl
  map_d i a := by
    obtain ⟨a, a', rfl⟩ : ∃ u v, a = duo u v := ⟨_, _, rfl⟩
    change dualize f ((subD D).dual _ _) = _
    rw [(subD D).dual_duo, dualize_duo, dualize_duo, E.dual_duo, w.map_d, w.map_d]

variable {γ : M3 R} (hg : IsMetric γ) {H : M4 R} [EE.Theory]
include hg

/-! ## First coefficient -/

lemma symm {n : ℕ} (e : N D y (border γ) = y^n • H) : H.IsSymm := by
  have gb := border_metric hg
  have er : (D.ricci (border γ)).IsSymm :=
    (metricJet D _ gb).ricci_isSymm gb.inv_isSymm
  have ek : (block 0 0 0 (K D γ)).IsSymm := by
    rw [Matrix.IsSymm, block_transpose, K_symm D hg]
  apply w.cancelM n
  rw [← Matrix.transpose_smul, ← e, N_eq D hg w.radial]
  exact ((er.smul _).add (ek.smul _)).add (gb.isSymm.smul _)

lemma first (e : N D y (border γ) = y • H) :
    H = y • D.ricci (border γ) + block 0 0 0 (prime D γ) +
      (shape D γ).trace • border γ := by
  have eK : (2:R) • block 0 0 0 (K D γ) = block 0 0 0 (prime D γ) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [put_succ, block_succ, K, ← mul_assoc, two_mul_half]
  apply w.cancelM 1
  rw [pow_one, ← e, N_eq D hg w.radial, ← eK, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, sq, mul_comm y 2]

lemma slow (e : N D y (border γ) = y^2 • H) :
    ∃ h, prime D γ = y • h := by
  let M := H - D.ricci (border γ)
  have eq : y • M = block 0 0 0 (prime D γ) + (shape D γ).trace • border γ := by
    rw [smul_sub, w.first hg (H := y • H) (by rwa [smul_smul, ← sq])]
    abel
  have et := congrArg (fun b => b 0 0) eq
  simp [border] at et
  refine ⟨M.submatrix Fin.succ Fin.succ - M 0 0 • γ, ?_⟩
  rw [smul_sub, smul_smul, et]
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, ← Matrix.smul_apply, eq]
  simp [border, put_succ, block_succ]

omit [Algebra ℚ L] in
lemma first_test (v : R →+* L) (vy : v y = 0) (e : N D y (border γ) = y • H) :
    H.map v = 0 ↔ (prime D γ).map v = 0 := by
  rw [w.first hg e, mAdd, mAdd, mScale, vy, zero_smul, zero_add, mScale]
  constructor
  · intro eq
    have et := congrArg (fun b => b 0 0) eq
    simp [border] at et
    rw [et, zero_smul, add_zero] at eq
    ext i j
    simpa [put_succ, block_succ] using congrArg (fun b => b i.succ j.succ) eq
  · intro eq
    rw [shape, mTrace, Matrix.map_mul, K, mScale, eq]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [put_succ, block_succ]
    rename_i i j; exact congrArg (fun b => b i j) eq

/-! ## Higher coefficients -/

section

variable {h : M3 R} (hp : prime D γ = y • h)
include hp

omit hg [EE.Theory] in
lemma pair_γ :
    γ.map (wallPair D f) = duoM (γ.map f) 0 := by
  rw [wallPair_map, hp, mScale, w.zero, zero_smul]

omit [EE.Theory] in
lemma pair_shape :
    (wallPair D f) ((γ⁻¹ * h).trace) =
      duo (pair (γ.map f)⁻¹ (h.map f)) (pair (γ.map f)⁻¹ ((prime D h).map f)) := by
  rw [mTrace, Matrix.map_mul, ← inv_map _ hg.isUnit_det, w.pair_γ hp, wallPair_map,
    inv_duoM (hg.map f).isUnit_det, duoM_mul, trace_duoM,
    (hg.map f).pair_inv, (hg.map f).pair_inv]
  simp [linInv, raise]

variable (e : N D y (border γ) = y^2 • H)
include e

/-- The tangential equation, coefficients 2 and 3 together. -/
lemma tangential :
    (H.submatrix Fin.succ Fin.succ).map (wallPair D f) =
      duoM (obstruction (γ.map f) (E.ricci (γ.map f)) (h.map f))
        (pair (γ.map f)⁻¹ ((prime D h).map f) • ((half : S) • γ.map f)) := by
  have eq := quad_ij D hg w.radial hp rfl
  rw [e, Matrix.submatrix_smul] at eq
  have sq : (wallPair D f) ((half * y)^2) = 0 := by
    rw [map_pow, map_mul, mul_pow, w.pair_y, sq, sq, duo_mul]
    simp
    exact mul_zero _
  have zero (M : Matrix (Fin 3) (Fin 3) S[ε]) : (0 : S[ε]) • M = 0 := by
    funext i j
    exact zero_mul (M i j)
  rw [w.cancelM 2 eq, mAdd, mAdd, mAdd, w.pair_der.ric hg, mScale, mScale, map_mul,
    sq, mul_zero, zero, add_zero, mScale, mSub, mSub, mScale, mScale, mScale,
    sq, zero, sub_zero, w.pair_y, w.pair_shape hg hp, w.pair_γ hp,
    wallPair_map, wallPair_map, E.ricci_duo (hg.map f).isUnit_det, map_half]
  simp only [half_duo, duoM_smul, duoM_add, duoM_sub, zero_smul, smul_zero, zero_add,
    add_zero, sub_zero, one_smul, sub_self, (E.linRicci_linear _).zero,
    obstruction, (hg.map f).pair_inv]

omit hg hp e [EE.Theory] in
lemma dot_pair (r : R) :
    wallPair D f (y * r) = duo 0 (f r) := by
  rw [map_mul, w.pair_y, wallPair_eq, duo_mul]
  simp

lemma normal :
    wallPair D f (H 0 0) = duo 0
      (-half * pair (γ.map f)⁻¹ ((prime D h).map f)) := by
  let d := γ⁻¹ * h
  have eq := quad_yy D hg w.radial hp (rfl : γ⁻¹ * h = d)
  rw [e, Matrix.smul_apply, smul_eq_mul] at eq
  have eh : H 0 0 = y * (-half * D 0 d.trace - half^2 * y * (d * d).trace) := by
    rw [w.cancel 2 eq]; ring
  have et : f (D 0 d.trace) = _ :=
    congrArg TrivSqZeroExt.snd (w.pair_shape hg hp)
  rw [eh, w.dot_pair, map_sub, map_mul, map_mul, map_mul, w.zero, mul_zero, zero_mul,
    sub_zero, map_neg, map_half, et]
  rfl

lemma mixed (i : Fin 3) :
    wallPair D f (H 0 i.succ) = duo 0
      (let d := (γ.map f)⁻¹ * h.map f
       half * (divMix E (E.christ (γ.map f)) d i - E i d.trace)) := by
  have eq := quad_yi D hg w.radial hp rfl i
  rw [e, Matrix.smul_apply, smul_eq_mul, mul_comm half y, mul_assoc y] at eq
  rw [w.cancel 2 eq, w.dot_pair, map_mul, map_half, map_sub, w.mix hg,
    show D i.succ = (subD D) i from rfl, w.map_d, mTrace, Matrix.map_mul,
    ← inv_map _ hg.isUnit_det]

lemma second :
    H.map f =
      block 0 0 0 (obstruction (γ.map f) (E.ricci (γ.map f)) (h.map f)) := by
  ext i j
  rw [Matrix.map_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact congrArg TrivSqZeroExt.fst (w.normal hg hp e)
  · exact congrArg TrivSqZeroExt.fst (w.mixed hg hp e _)
  · rw [(w.symm hg e).apply]
    exact congrArg TrivSqZeroExt.fst (w.mixed hg hp e _)
  · rename_i i j
    exact congrArg (fun m => TrivSqZeroExt.fst (m i j)) (w.tangential hg hp e)

omit e

lemma third (e3 : N D y (border γ) = y^3 • H) :
    H.map f =
      let tr := pair (γ.map f)⁻¹ ((prime D h).map f)
      block (-half * tr) 0 0 (tr • ((half : S) • γ.map f)) := by
  have e : N D y (border γ) = y^2 • (y • H) := by rw [e3, smul_smul, ← pow_succ]
  have s := (w.second hg hp e).symm
  rw [mScale, w.zero, zero_smul] at s
  have ho : obstruction (γ.map f) (E.ricci (γ.map f)) (h.map f) = 0 :=
    Matrix.ext fun i j => congrArg (fun m => m i.succ j.succ) s
  have m (i : Fin 3) : f (H 0 i.succ) = 0 := by
    have b := w.mixed hg hp e i
    dsimp only at b
    rw [Matrix.smul_apply, smul_eq_mul, w.dot_pair, momentum E (hg.map f) _ ho, mul_zero] at b
    exact congrArg TrivSqZeroExt.snd b
  ext i j
  rw [Matrix.map_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · have b := w.normal hg hp e
    rw [Matrix.smul_apply, smul_eq_mul, w.dot_pair] at b
    exact congrArg TrivSqZeroExt.snd b
  · exact m _
  · rw [(w.symm hg e3).apply]
    exact m _
  · rename_i i j
    have b := congrArg (fun m => m i j) (w.tangential hg hp e)
    rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, w.dot_pair] at b
    exact congrArg TrivSqZeroExt.snd b

omit hg [EE.Theory]

lemma prime_second : (prime D (prime D γ)).map f = h.map f := by
  rw [hp]
  ext
  simp [prime, Derivation.leibniz, w.zero, w.radial.zero]

lemma prime_third :
    (prime D (prime D (prime D γ))).map f = (2 : S) • (prime D h).map f := by
  rw [hp]
  ext
  simp [prime, Derivation.leibniz, w.zero, w.radial.zero, two_mul]

end

omit hg w [EE.Theory] [Algebra ℚ S] [Algebra ℚ L] in
lemma map_block_zero (v : S →+* L) (a : S) (B : M3 S) :
    (block a 0 0 B).map v = 0 ↔ v a = 0 ∧ B.map v = 0 := by
  refine ⟨fun e => ⟨congrArg (fun m => m 0 0) e,
    Matrix.ext fun i j => congrArg (fun m => m i.succ j.succ) e⟩, ?_⟩
  rintro ⟨ea, eb⟩
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact ea
  · exact map_zero v
  · exact map_zero v
  · rename_i i j; exact congrArg (fun m => m i j) eb

end WallMap

/-- Wall condition at each step, in terms of boundary metric, boundary
Ricci tensor and tangential coefficients 1, 2, 3. -/
def Step (n : ℕ) (g r a b c : M3 L) : Prop :=
  match n with
  | 0 => True
  | 1 => a = 0
  | 2 => b = prescribed g r
  | _ => pair g⁻¹ c = 0

namespace WallMap

variable {D : CoordD (Fin 4) R} {y : R} {E : CoordD (Fin 3) S} {f : R →+* S}
  (w : WallMap D y E f)
variable [EE.Theory] {γ : M3 R} (hg : IsMetric γ)
include w hg

theorem step_N (v : S →+* L) {a b c : M3 L}
    (ha : ((prime D γ).map f).map v = a)
    (hb : ((prime D (prime D γ)).map f).map v = (2:L) • b)
    (hc : ((prime D (prime D (prime D γ))).map f).map v = (6:L) • c)
    {n : ℕ} (hn : n < 4) {H : M4 R}
    (e : N D y (border γ) = y^n • H) :
    (H.map f).map v = 0 ↔ Step n ((γ.map f).map v) ((E.ricci (γ.map f)).map v) a b c := by
  rcases (by omega : n=0 ∨ n=1 ∨ n=2 ∨ n=3) with rfl|rfl|rfl|rfl
  · rw [pow_zero, one_smul, N_eq D hg w.radial] at e
    simp [Step, ← e, mAdd, mScale, w.zero]
  · rw [pow_one] at e
    rw [Step, ← ha]
    exact w.first_test hg (v.comp f) (by simp [w.zero]) e
  · obtain ⟨h, hp⟩ := w.slow hg e
    rw [w.prime_second hp] at hb
    rw [w.second hg hp e, map_block_zero, obstruction, mAdd, mAdd, mScale, mScale,
      mScale, map_zero, and_iff_right rfl, map_half, mTrace, Matrix.map_mul,
      ← inv_map _ (hg.map f).isUnit_det, ← obstruction,
      obstruction_iff ((hg.map f).map v), hb, smul_smul, half_mul_two, one_smul]
    rfl
  · obtain ⟨h, hp⟩ := w.slow hg (H := y • H) (by rw [e, smul_smul, ← pow_succ])
    have et : ((prime D h).map f).map v = (3:L) • c := by
      rw [w.prime_third hp, mScale, map_ofNat] at hc
      tensor_linear over ℚ [hc]
    rw [w.third hg hp e, map_block_zero, map_mul, map_neg, map_half, mScale, mPair,
      ← inv_map _ (hg.map f).isUnit_det, et, pair_smul]
    change _ ↔ pair _ _ = 0
    constructor
    · rintro ⟨z, _⟩
      tensor_linear over ℚ unfolding [half] [z]
    · intro z; rw [z]; simp

end WallMap

/-! ## Changing the output tensor -/

section

variable {s : Raw.State (Fin 4) R} (hs : Raw.Sound s)
  {o : Kind} (hu : o = .den → IsUnit s.2.2)
include hs hu

lemma onto : Function.Surjective (Raw.convertOut o s) := by
  cases o with
  | ric => exact fun H => ⟨H, rfl⟩
  | ein => exact fun H => ⟨_, hs.rev_invol (Fintype.card_fin _) H⟩
  | den =>
    intro H
    obtain ⟨x, ex⟩ := (isUnit_two.mul (hu rfl)).exists_right_inv
    refine ⟨rev s.1.1 s.2.1 ((x:R) • raise s.1.1 H), ?_⟩
    simp only [Raw.convertOut, hs.rev_invol (Fintype.card_fin _), raise, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, ex, one_smul]
    rw [hs.inv, ← mul_assoc, ← mul_assoc, hs.metric.inv_mul, one_mul, mul_assoc,
      hs.metric.mul_inv, mul_one]

lemma convert_zero (v : R →+* L) (H : M4 R) :
    (Raw.convertOut o s H).map v = 0 ↔ H.map v = 0 := by
  have ev : Raw.Sound (Raw.mapState v s) := by
    refine ⟨hs.metric.map v, ?_⟩
    change s.2.1.map v = (s.1.1.map v)⁻¹
    rw [hs.inv, inv_map v hs.metric.isUnit_det]
  have hv (he : o = .den) : IsUnit (Raw.mapState v s).2.2 := (hu he).map v
  have eq : (Raw.convertOut o s H).map v =
      Raw.convertOut o (Raw.mapState v s) (H.map v) := by
    cases o <;>
      simp only [Raw.convertOut, raise, rev, mSub, mScale, Matrix.map_mul, map_mul,
        mPair, map_half, map_ofNat] <;> rfl
  rw [eq, ← Raw.convertOut_zero o (Raw.mapState v s),
    (ev.injective_convertOut (Fintype.card_fin _) hv).eq_iff, Raw.convertOut_zero]

omit hs hu in
lemma convert_smul (a : R) (H : M4 R) :
    Raw.convertOut o s (a • H) = a • Raw.convertOut o s H := by
  have e : rev s.1.1 s.2.1 (a • H) = a • rev s.1.1 s.2.1 H := by
    rw [rev, rev, pair_smul, smul_sub, smul_smul, mul_left_comm half a]
  cases o
  · rfl
  · exact e
  · simp only [Raw.convertOut, e, raise, Matrix.mul_smul, Matrix.smul_mul]
    exact smul_comm _ _ _

end

/-! ## Changing the metric from fourth order on -/

section

def modRel (d : R) : EE.Rel R R where
  r _ a b := d ∣ a - b
  mono h _ := h
  add h k := by rw [add_sub_add_comm]; exact dvd_add h k
  mul {_ _ a b A B} h k := by
    rw [show a * b - A * B = (a-A) * b + A * (b-B) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)
  neg h := by rw [← neg_sub', dvd_neg]; exact h
  zero := by simp
  one := by simp
  half := by simp

variable {g h : M4 R}

lemma mod_iff (d : R) :
    (modRel d).mat 0 g h ↔ ∃ Q, g - h = d • Q := by
  change (∀ i j, ∃_, _ = _) ↔ _
  constructor
  · intro he; choose q hq using he
    exact ⟨Matrix.of q, Matrix.ext hq⟩
  · rintro ⟨Q, e⟩ i j
    exact ⟨Q i j, congrArg (fun m => m i j) e⟩

lemma mod_inv (hg : IsUnit g.det) (hh : IsUnit h.det) {d : R}
    (e : (modRel d).mat 0 g h) : (modRel d).mat 0 g⁻¹ h⁻¹ := by
  obtain ⟨Q, eq⟩ := (mod_iff _).mp e
  refine (mod_iff _).mpr ⟨-(g⁻¹ * Q * h⁻¹), ?_⟩
  rw [smul_neg, ← Matrix.smul_mul, ← Matrix.mul_smul, ← eq, mul_sub, sub_mul,
    Matrix.nonsing_inv_mul _ hg, one_mul, mul_assoc, Matrix.mul_nonsing_inv _ hh, mul_one,
    neg_sub]

lemma mod_jet (D : CoordD (Fin 4) R) {y : R}
    (e : (modRel (y^4)).mat 0 g h) :
    (modRel (y^4)).jet 0 0 (wjet D y g) (wjet D y h) := by
  obtain ⟨Q, eq⟩ := (mod_iff _).mp e
  have q (i) : D i 4 = 0 := by rw [← map_ofNat (algebraMap ℚ R)]; simp only [Derivation.map_algebraMap]
  refine ⟨e, fun i => (mod_iff _).mpr ⟨y • D.dm Q i + (2*D i y) • Q, ?_⟩,
    fun i j => (mod_iff _).mpr ⟨y^2 • D.ddm Q i j +
      (2*y) • (D.dds y i j • Q + D j y • D.dm Q i + D i y • D.dm Q j) +
      (2*D i y*D j y) • Q, ?_⟩⟩ <;>
    rw [sub_eq_iff_eq_add.mp eq] <;>
    ext <;>
    simp [wjet, jet, Raw.weight, CoordD.ds, CoordD.dds, CoordD.dv, CoordD.dm, CoordD.ddm,
      Derivation.leibniz, Derivation.leibniz_pow, q] <;> ring

lemma mod_T (D : CoordD (Fin 4) R) (o : Kind) (μ : R) (hg : IsUnit g.det)
    (hh : IsUnit h.det) {y : R} (e : ∃ Q, g - h = y^4 • Q) :
    ∃ Q, T D o y μ g - T D o y μ h = y^4 • Q := by
  have he := (mod_iff _).mpr e
  exact (mod_iff _).mp ((modRel _).T (d := 0) (p := 0) o
    ⟨mod_jet D he, mod_inv hg hh he, show _ ∣ μ-μ by simp⟩)

end

/-! ## Recursion -/

namespace WallMap

variable {D : CoordD (Fin 4) R} {y : R} {E : CoordD (Fin 3) S} {f : R →+* S}
  (w : WallMap D y E f)
variable [EE.Theory] {γ : M3 R} (hg : IsMetric γ) {o : Kind} {μ : R} (hu : o = .den → IsUnit μ)
include w hg hu

theorem step_T (v : S →+* L) {a b c : M3 L}
    (ha : ((prime D γ).map f).map v = a)
    (hb : ((prime D (prime D γ)).map f).map v = (2:L) • b)
    (hc : ((prime D (prime D (prime D γ))).map f).map v = (6:L) • c)
    {n : ℕ} (hn : n < 4) {H : M4 R}
    (e : T D o y μ (border γ) = y^n • H) :
    (H.map f).map v = 0 ↔ Step n ((γ.map f).map v) ((E.ricci (γ.map f)).map v) a b c := by
  have s := data_sound D y μ _ (border_metric hg)
  obtain ⟨J, rfl⟩ := onto s hu H
  rw [T, s.convert_T (Fintype.card_fin _), ← convert_smul] at e
  exact (convert_zero s hu (v.comp f) J).trans (w.step_N hg v ha hb hc hn
    (s.injective_convertOut (Fintype.card_fin _) hu e))

omit hu [EE.Theory] in
lemma lift_border {n : ℕ} (hn : n < 4) {H : M4 R}
    {k : M4 R} (hk : IsUnit k.det) (hr : ∃ Q, k - border γ = y^4 • Q)
    (e : ∃ Q, T D o y μ k - y^n • H = y^4 • Q) :
    ∃ J, T D o y μ (border γ) = y^n • J ∧ J.map f = H.map f := by
  obtain ⟨A, ha'⟩ := mod_T D o μ hk (border_metric hg).isUnit_det hr
  obtain ⟨B, hb'⟩ := e
  have eh : T D o y μ (border γ) = y^n • (H + y^(4-n) • (B-A)) := by
    rw [smul_add, smul_smul, ← pow_add, Nat.add_sub_cancel' hn.le, smul_sub, ← ha', ← hb']
    abel
  refine ⟨_, eh, ?_⟩
  rw [mAdd f, mScale, map_pow, w.zero, zero_pow (by omega), zero_smul, add_zero]

/-- The criterion at a given step `n=0, 1, 2, 3`. The metric `k` is in FG gauge
modulo fourth order, i.e. is `border γ` up to terms divisible by `y^4`. The
equation (compact Einstein tensor, or equivalent) vanishes to order at
least `n`, with leading factor `H`. This term vanishes at a chosen wall
point iff the `n`th boundary condition holds there. The condition uses
the induced boundary metric and its Ricci, and coefficients 1, 2, 3 of γ
(called `a`, `b`, `c` respectively). The map `f` restricts to the wall,
and `v` evaluates there. -/
theorem step (v : S →+* L) {a b c : M3 L}
    (ha : ((prime D γ).map f).map v = a)
    (hb : ((prime D (prime D γ)).map f).map v = (2:L) • b)
    (hc : ((prime D (prime D (prime D γ))).map f).map v = (6:L) • c)
    {n : ℕ} (hn : n < 4) {H : M4 R}
    {k : M4 R} (hk : IsUnit k.det) (hr : ∃ Q, k - border γ = y^4 • Q)
    (e : ∃ Q, T D o y μ k - y^n • H = y^4 • Q) :
    (H.map f).map v = 0 ↔ Step n ((γ.map f).map v) ((E.ricci (γ.map f)).map v) a b c := by
  obtain ⟨J, eq, he⟩ := w.lift_border hg hn hk hr e
  rw [← he]
  exact w.step_T hg hu v ha hb hc hn eq

end WallMap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.Block
