module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut.CartanInitialFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth

/-!
# A radial hyperbolic completion of the spatial H-symbol

In the spatial constraints in Split form (`SmoothBranching.CEFE.Split`),
let `a` denote the Lorentz-algebra-valued potential one-form.
Then the principal part in the H equation (a pair of internal four-vectors)
is `(da) ⋅ e`, wedging with the coframe and acting both directly and via
duality. We exhibit a square system on `a` such that

* its radial symbol is the identity;
* it is symmetric-hyperbolic for a positive energy;
* projecting by the radial H-symbol gives precisely the H principal part.

All data are smooth in the coframe (inducing positive definite metric on the
slice) and outward normal covector, with no angular patching. See `Data` and
`exists_data`. The algebraic trick is to first find a *section* of the radial
H-symbol such that on the image of the section we already have symmetry
for **all** covectors. Completing the complementary blocks is then elementary
linear algebra. This works directly on a slice, without needing the details
of a spacetime hyperbolic reduction or introducing higher derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip.Principal

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily SmoothBranching.VRing
open Matrix SmoothBranching.CEFE SmoothBranching.PDE
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

@[expose] public section

abbrev X := Sp3 LorAlg
abbrev Par := V 3 × RawSp

def Good (p : Par) : Prop := p.1 ⬝ᵥ p.1 = 1 ∧ p.2.Spacelike

/-- Principal H-symbol. -/
def ps (e : Sp3 (V 4)) (k : V 3) : X →L[ℝ] HP :=
  LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' (fun a => hWedgeSp e (w11Sp (· • ·) k a)) (by poly_fam))

/-- Symmetric completion in outward radial direction. Parameters are a
Euclidean unit covector and raw spatial fields (only their coframe matters).
`A i` principal matrices, `B` energy, `T` lifting of the projected H equation.
-/
structure Data where
  A : Fin 3 → Par → X →L[ℝ] X
  B : Par → X →L[ℝ] X →L[ℝ] ℝ
  T : Par → HP →L[ℝ] X
  cd_A {p} (h : Good p) (i) : ContDiffAt ℝ ∞ (A i) p
  cd_B {p} (h : Good p) : ContDiffAt ℝ ∞ B p
  cd_T {p} (h : Good p) : ContDiffAt ℝ ∞ T p
  energy {p} (h : Good p) : IsEnergy (B p)
  sym {p} (h : Good p) (i) : IsSym (B p) (A i p)
  radial {p} (h : Good p) : ∑ i, p.1 i • A i p = 1
  ps_A {p} (h : Good p) (i a) :
    ps p.2.leg p.1 (A i p a) = ps p.2.leg (Pi.single i 1) a
  ps_T {p} (h : Good p) (b) : ps p.2.leg p.1 (T p b) = b

end

open SmoothBranching.PDE.Ein (cd_of_eval)
open SmoothBranching.CEFE.Cov

section
variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Promote a linear formula to an operator. -/
def op (f : E → F) (h : IsLinearMap ℝ f) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (h.mk' f)

lemma invertible [FiniteDimensional ℝ F] {L : E →L[ℝ] F}
    (he : Module.finrank ℝ E = Module.finrank ℝ F) (hi : Function.Injective L) :
    L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩).toContinuousLinearEquiv,
    rfl⟩

lemma invertible_energy {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsEnergy B) :
    B.IsInvertible := by
  have rank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  apply invertible rank
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra hne
  exact (h.2 x hne).ne (by rw [hx]; rfl)

lemma cd_form {u v : Par → E →L[ℝ] F} {B : Par → F →L[ℝ] F →L[ℝ] ℝ} {p : Par}
    (hB : ContDiffAt ℝ ∞ B p) (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun q => (B q).bilinearComp (u q) (v q)) p :=
  cd_of_eval fun x => cd_of_eval fun y =>
    (hB.clm_apply (hu.clm_apply (contDiffAt_const (c := x)))).clm_apply
      (hv.clm_apply (contDiffAt_const (c := y)))

end

/-! ## A symmetric section in the standard frame

In the standard spacelike coframe, the boost and rotation halves of the
symbol are two separate copies of the following operator (up to permuting
outputs and signs).

* Input matrix `a`; write `U=(tr a)I−aᵀ`.
* Outputs: vector `v=Uᵀk` and scalar `d=∑ εᵢⱼₗ kᵢ Uⱼₗ`.

For radial covector `m=(1,0,0)`, write `v=(x,b₁,b₂)`. Our lifting from `(v,d)`
to `a` corresponds to

    U = [    x      b₁    b₂  ]
        [ 1.5 b₁  1.5 x  d/2  ]
        [ 1.5 b₂  −d/2  1.5 x ]

Here 1.5 ensures symmetry between the scalar and vector outputs
for arbitrary `k`. The formula in `arm` is its covariant version (arbitrary
nonzero `m`, lifting homogeneous of degree −1). We only need the resulting
identities, checked directly.
-/

def std (i : Fin 3) : V 4 := join 0 (Pi.single i 1)

def arm (m : V 3) (d : ℝ) (v : V 3) (i : Fin 3) : V 3 :=
  let r := (dot m m)⁻¹
  let x := dot m v
  let e := Pi.single i (1 : ℝ)
  r • ((x / 2) • e - v i • m - (3/2 * m i) • v +
    (3 * x * r * m i) • m + (d / 2) • cross m e)

def flatJ (m : V 3) : HP →L[ℝ] X :=
  op (fun b i => (arm m (b.1 0) (tail b.2) i, arm m (-b.2 0) (tail b.1) i))
    (by poly_fam)

lemma flatJ_section {m : V 3} (hm : dot m m ≠ 0) (b : HP) :
    ps std m (flatJ m b) = b := by
  vring_mod [inv_mul_cancel₀ hm]

lemma flatJ_sym {m : V 3} (hm : dot m m ≠ 0) (k : V 3) (b c : HP) :
    dotHP (ps std k (flatJ m b)) c = dotHP b (ps std k (flatJ m c)) := by
  vring_mod [inv_mul_cancel₀ hm]

lemma cd_flatJ {m : V 3} (hm : dot m m ≠ 0) : ContDiffAt ℝ ∞ flatJ m := by
  refine cd_of_eval fun b => ?_
  change ContDiffAt ℝ ∞ (fun n i => (arm n _ _ i, arm n _ _ i)) m
  poly_fam
  exact hm

def eucl : HP →L[ℝ] HP →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (show IsBilinearMap ℝ dotHP from by poly_fam).toLinearMap)

lemma energy_eucl : IsEnergy eucl := by
  have hnon (v : V 4) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨fun b c => ?_, fun b hb => ?_⟩
  · change dotHP .. = dotHP ..
    vring
  · have h : eucl b b = b.1 ⬝ᵥ b.1 + b.2 ⬝ᵥ b.2 := by
      simp only [dotProduct, Fin.sum_univ_four]
      vring
    rw [h]
    apply lt_of_le_of_ne (add_nonneg (hnon _) (hnon _))
    rw [Ne, eq_comm, add_eq_zero_iff_of_nonneg (hnon _) (hnon _),
      dotProduct_self_eq_zero, dotProduct_self_eq_zero]
    exact fun e => hb (Prod.ext e.1 e.2)

/-! ## Changes of frames -/

def spinX (Q : Mat 4 4) : X →L[ℝ] X :=
  op (fun a i => lorAd Q (a i)) (by poly_fam)

def spinH (Q : Mat 4 4) : HP →L[ℝ] HP :=
  op (fun b => (Q *ᵥ b.1, Q.det • (Q *ᵥ b.2))) (by poly_fam)

section
variable {Q : Mat 4 4} (iso : pull (eta 4) Q = eta 4)
include iso

lemma inj_vec : Function.Injective Q.mulVec :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr (lor_det iso)))

lemma inj_spinH : Function.Injective (spinH Q) :=
  fun _ _ h => Prod.ext (inj_vec iso (congrArg Prod.fst h))
    (inj_vec iso (smul_right_injective _ (lor_det iso) (congrArg Prod.snd h)))

lemma inv_spinX : (spinX Q).IsInvertible := by
  apply invertible rfl
  intro a b h
  funext i
  have e : lorAd Q (a i) = lorAd Q (b i) := congrFun h i
  refine LorAlg.mat_injective (ext_of_mulVec_single fun j => inj_vec iso ?_)
  rw [LorAlg.mat_mulVec, LorAlg.mat_mulVec, ← act_lorAd iso, ← act_lorAd iso, e]

lemma ps_spin (e : Sp3 (V 4)) (k : V 3) (a : X) :
    spinH Q (ps e k a) = ps (fun i => Q *ᵥ e i) k (spinX Q a) := by
  let w := w11Sp (· • ·) k a
  change spinH Q (hWedgeSp e w) = hWedgeSp (fun i => Q *ᵥ e i) (w11Sp (· • ·) k (spinX Q a))
  have eq : w11Sp (· • ·) k (spinX Q a) = fun i => lorAd Q (w i) := by
    have hl := plin% (lorAd Q)
    have hw (i j : Fin 3) : k i • spinX Q a j - k j • spinX Q a i =
        lorAd Q (k i • a j - k j • a i) := by
      rw [hl.map_sub, hl.map_smul, hl.map_smul]; rfl
    funext i; fin_cases i
    · exact hw 1 2
    · exact hw 2 0
    · exact hw 0 1
  rw [eq]
  unfold hWedgeSp
  simp only [dual_lorAd iso, smul_act, act_lorAd iso, map_add]
  rfl

lemma cd_inv_spinX :
    ContDiffAt ℝ ∞ (fun R => (spinX R).inverse) Q := by
  have h : ContDiffAt ℝ ∞ spinX Q :=
    cd_of_eval fun a => contDiffAt_pi.mpr fun i =>
      cd_lorAd contDiffAt_id (lor_det iso) (contDiffAt_const (c := a i))
  exact (inv_spinX iso).contDiffAt_map_inverse.comp Q h

end

lemma cd_spinH (Q : Mat 4 4) : ContDiffAt ℝ ∞ spinH Q := by
  refine cd_of_eval fun b => ?_
  change ContDiffAt ℝ ∞ (fun R => (R *ᵥ b.1, R.det • (R *ᵥ b.2))) Q
  poly_fam

def pullX (L : Mat 3 3) : X →L[ℝ] X :=
  op (fun a i => sum3 fun j => L j i • a j) (by poly_fam)

lemma pullX_apply (L : Mat 3 3) (a : X) :
    pullX L a = fun i => sum3 fun j => L j i • a j := rfl

lemma cd_pullX (L : Mat 3 3) : ContDiffAt ℝ ∞ pullX L := by
  refine cd_of_eval fun a => ?_
  simp only [pullX_apply]
  poly_fam

lemma ps_pull (L : Mat 3 3) (k : V 3) (a : X) :
    ps (fun i => tx 0 (L.col i)) (Lᵀ *ᵥ k) (pullX L a) =
      L.det • ps std k a := by
  rw [det_fin_three]
  vring

/-! ## The section in general frames

Change to orthonormal legs by spatial frame transformation `L`
(Cholesky factor) and internal Lorentz transformation `Q`; work also
for improper `Q` by including the determinant sign on the dualized
half. Pull the section back (`T`). The H output is a spatial top form,
so this includes dividing by `det L`. Symmetry now holds for the
pulled-back Euclidean energy (`C`; we may drop the density factor there).
-/

def Q (p : Par) := legLor 1 p.2.N p.2.leg p.2.gram

def L (p : Par) := cholesky p.2.gram

def covector (p : Par) (k : V 3) := (L p)ᵀ⁻¹ *ᵥ k

def R (p : Par) := spinH (Q p)

def C (p : Par) := eucl.bilinearComp (R p) (R p)

def T (p : Par) : HP →L[ℝ] X :=
  (L p).det⁻¹ • ((spinX (Q p)).inverse ∘L pullX (L p) ∘L
    flatJ (covector p p.1) ∘L R p)

def principal (p : Par) := ps p.2.leg

variable {p : Par}

namespace Good
open SmoothBranching.Extensions
variable (h : Good p)
include h

lemma iso : pull (eta 4) (Q p) = eta 4 :=
  (Cut.legs_raw h.2).lor_iso one_ne_zero

lemma legs : (fun i => Q p *ᵥ p.2.leg i) = fun i => tx 0 ((L p).col i) := by
  funext i
  unfold Q
  rw [(Cut.legs_raw h.2).lor_leg, inv_one, one_pow, one_smul, one_smul]
  rfl

lemma det_L : (L p).det ≠ 0 := (isUnit_det_cholesky h.2).ne_zero
lemma det_L' : (L p)ᵀ.det ≠ 0 := by rw [det_transpose]; exact h.det_L

lemma undo (k : V 3) : (L p)ᵀ *ᵥ covector p k = k := mulVec_inv_mulVec₀ h.det_L' k

lemma covector_ne : dot (covector p p.1) (covector p p.1) ≠ 0 := by
  have d (v : V 3) : dot v v = v ⬝ᵥ v := by rw [dotProduct, Fin.sum_univ_three]; rfl
  rw [d, Ne, dotProduct_self_eq_zero]
  intro e
  apply zero_ne_one' ℝ
  rw [← h.1, ← h.undo p.1, e, mulVec_zero, dotProduct_zero]

lemma inj : Function.Injective (R p) := inj_spinH h.iso

lemma transfer (k : V 3) (b : HP) :
    R p (principal p k (T p b)) =
      ps std (covector p k) (flatJ (covector p p.1) (R p b)) := by
  have patch (a : X) :
      R p (principal p k ((spinX (Q p)).inverse (pullX (L p) a))) =
        (L p).det • ps std (covector p k) a := by
    rw [R, principal, ps_spin h.iso, (inv_spinX h.iso).self_apply_inverse, h.legs,
      ← ps_pull, h.undo]
  simp only [T, _root_.smul_apply, ContinuousLinearMap.comp_apply]
  rw [map_smul, map_smul, patch, inv_smul_smul₀ h.det_L]

lemma right (b : HP) : principal p p.1 (T p b) = b :=
  h.inj ((h.transfer ..).trans (flatJ_section h.covector_ne _))

lemma sym (k : V 3) (b c : HP) :
    C p (principal p k (T p b)) c = C p b (principal p k (T p c)) := by
  simp only [C, ContinuousLinearMap.bilinearComp_apply, h.transfer]
  exact flatJ_sym h.covector_ne ..

lemma energy_C : IsEnergy (C p) := energy_eucl.comp h.inj

lemma cd_Q : ContDiffAt ℝ ∞ Q p :=
  Cut.cd_lor contDiffAt_const one_ne_zero ((Cut.cd_N h.2).comp p contDiffAt_snd)
    (Cut.cd_leg.contDiffAt.comp p contDiffAt_snd)
    (Cut.cd_gram.contDiffAt.comp p contDiffAt_snd)
    (Cut.legs_raw h.2)

lemma cd_R : ContDiffAt ℝ ∞ R p :=
  (cd_spinH _).comp p h.cd_Q

lemma cd_C : ContDiffAt ℝ ∞ C p := cd_form contDiffAt_const h.cd_R h.cd_R

lemma cd_T : ContDiffAt ℝ ∞ T p := by
  have hL : ContDiffAt ℝ ∞ L p :=
    (contDiffAt_cholesky h.2).comp p (Cut.cd_gram.contDiffAt.comp p contDiffAt_snd)
  have hm : ContDiffAt ℝ ∞ (fun q => covector q q.1) p :=
    (hL.matrix_transpose.matrix_inv h.det_L').matrix_mulVec contDiffAt_fst
  have jf := ((cd_flatJ h.covector_ne).comp p hm).clm_comp h.cd_R
  exact (hL.matrix_det.inv h.det_L).smul (((cd_inv_spinX h.iso).comp p h.cd_Q).clm_comp
    (((cd_pullX _).comp p hL).clm_comp jf))

end Good

/-! ## Symmetric completion from the section

In coordinates `(b,z)=(P a, a − T P a)`, use direct sum energy
`C ⊕ D`. The `b` row of `A i` must be `ps i` on all inputs. Its `b,b`
block is already symmetric. Set the `z,b` block by symmetry, and
the `z,z` block equal to the radial symbol.
-/

def P (p : Par) := principal p p.1
def coordinate (i : Fin 3) (p : Par) := principal p (Pi.single i 1)

def Z (p : Par) := 1 - T p ∘L P p

def D := (exists_isEnergy X).choose

lemma energy_D : IsEnergy D := (exists_isEnergy X).choose_spec

def complement (p : Par) := D.bilinearComp (Z p) (Z p)

def B (p : Par) := (C p).bilinearComp (P p) (P p) + complement p

def flux (i : Fin 3) (p : Par) :=
  (C p).bilinearComp (coordinate i p) (P p) +
    (C p).bilinearComp (P p) (coordinate i p ∘L Z p) +
      p.1 i • complement p

def A (i : Fin 3) (p : Par) := (B p).inverse ∘L flux i p

lemma B_apply (p : Par) (x y : X) :
    B p x y = C p (P p x) (P p y) + D (Z p x) (Z p y) := rfl

lemma Z_apply (p : Par) (x : X) : Z p x = x - T p (P p x) := rfl

lemma decompose (x : X) :
    ∑ i, p.1 i • coordinate i p x = P p x := by
  rw [Fin.sum_univ_three]
  vring

lemma principal_apply (p : Par) (k : V 3) (x : X) :
    principal p k x = hWedgeSp p.2.leg (w11Sp (· • ·) k x) := rfl

lemma cd_principal {k : Par → V 3} (hk : ContDiffAt ℝ ∞ k p) :
    ContDiffAt ℝ ∞ (fun q => principal q (k q)) p := by
  refine cd_of_eval fun x => ?_
  simp only [principal_apply]
  poly_fam
  exact hk

lemma cd_P : ContDiffAt ℝ ∞ P p := cd_principal contDiffAt_fst
lemma cd_Pi (i : Fin 3) : ContDiffAt ℝ ∞ (coordinate i) p := cd_principal contDiffAt_const

namespace Good
variable (h : Good p)
include h

lemma PT (b : HP) : P p (T p b) = b := h.right _

lemma ZT (b : HP) : Z p (T p b) = 0 := by rw [Z_apply, h.PT, sub_self]

lemma PZ (x : X) : P p (Z p x) = 0 := by rw [Z_apply, map_sub, h.PT, sub_self]

lemma energy : IsEnergy (B p) := by
  simp only [IsEnergy, B_apply]
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · rw [h.energy_C.1, energy_D.1]
  · by_cases hb : P p x = 0
    · have hz : Z p x = x := by rw [Z_apply, hb, map_zero, sub_zero]
      exact add_pos_of_nonneg_of_pos (h.energy_C.nonneg _)
        (energy_D.2 _ (hz.symm ▸ hx))
    · exact add_pos_of_pos_of_nonneg (h.energy_C.2 _ hb) (energy_D.nonneg _)

lemma pairing (i : Fin 3) (x y : X) :
    B p (A i p x) y =
      C p (coordinate i p x) (P p y) + C p (P p x) (coordinate i p (Z p y)) +
        p.1 i * D (Z p x) (Z p y) := by
  rw [A, ContinuousLinearMap.comp_apply, (invertible_energy h.energy).self_apply_inverse]
  rfl

lemma row (i : Fin 3) (x : X) :
    P p (A i p x) = coordinate i p x := by
  apply (invertible_energy h.energy_C).injective
  refine ContinuousLinearMap.ext fun b => ?_
  simpa only [B_apply, h.PT, h.ZT, map_zero, mul_zero, add_zero] using h.pairing i x (T p b)

lemma symmetric (i : Fin 3) : IsSym (B p) (A i p) := by
  intro x y
  have cross :
      C p (P p x) (coordinate i p (T p (P p y))) =
        C p (P p y) (coordinate i p (T p (P p x))) :=
    (h.sym _ _ _).symm.trans (h.energy_C.1 ..)
  rw [h.energy.1 x, h.pairing, h.pairing, energy_D.1, add_left_inj]
  simp only [Z_apply, map_sub]
  rw [cross, h.energy_C.1 (coordinate i p x), h.energy_C.1 (coordinate i p y),
    ← add_sub_assoc, ← add_sub_assoc, add_comm (C p (P p y) (coordinate i p x))]

lemma radial : ∑ i, p.1 i • A i p = 1 := by
  refine ContinuousLinearMap.ext fun x => (invertible_energy h.energy).injective
    (ContinuousLinearMap.ext fun y => ?_)
  change B p _ y = B p x y
  have e (i) : B p (A i p x) y =
      C p (P p y) (coordinate i p x) + C p (P p x) (coordinate i p (Z p y)) +
        p.1 i • D (Z p x) (Z p y) := by
    rw [h.pairing, h.energy_C.1]; rfl
  have f (a : HP) (z : X) :
      ∑ i, p.1 i • C p a (coordinate i p z) = C p a (P p z) := by
    rw [← decompose z, map_sum]
    simp only [map_smul]
  have hn : ∑ i, p.1 i * p.1 i = 1 := h.1
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, e,
    smul_add, Finset.sum_add_distrib, f, smul_smul, ← Finset.sum_smul, hn,
    one_smul, h.PZ, map_zero, add_zero]
  rw [h.energy_C.1, B_apply]

lemma cd_Z : ContDiffAt ℝ ∞ Z p := contDiffAt_const.sub (h.cd_T.clm_comp cd_P)

lemma cd_comp : ContDiffAt ℝ ∞ complement p := cd_form contDiffAt_const h.cd_Z h.cd_Z

lemma cd_B : ContDiffAt ℝ ∞ B p := (cd_form h.cd_C cd_P cd_P).add h.cd_comp

lemma cd_A (i : Fin 3) : ContDiffAt ℝ ∞ (A i) p := by
  have hF : ContDiffAt ℝ ∞ (flux i) p :=
    ((cd_form h.cd_C (cd_Pi i) cd_P).add
      (cd_form h.cd_C cd_P ((cd_Pi i).clm_comp h.cd_Z))).add
      ((contDiffAt_pi.mp contDiffAt_fst i).smul h.cd_comp)
  exact ((invertible_energy h.energy).contDiffAt_map_inverse.comp p h.cd_B).clm_comp hF

end Good

public theorem exists_data : Nonempty Data :=
  ⟨⟨A, B, T, Good.cd_A, Good.cd_B, Good.cd_T, Good.energy,
    Good.symmetric, Good.radial, Good.row, Good.PT⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip.Principal
