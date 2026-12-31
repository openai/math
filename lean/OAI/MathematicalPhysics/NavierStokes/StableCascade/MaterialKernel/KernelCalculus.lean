module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.HomogeneousDifferentialOperators
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Estimates
public import OAI.Analysis.AsymptoticField.CIWidth
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Kernel calculus: integrating over time

* Weighted time-integrals: regularity, identities including solenoidality
  where applicable, derivatives.
* Bounds for these kernels. Crucially we obtain **early bounds even on
  the normal base derivative** of the principal kernel. This uses stretch
  gain before integration (`jet_base`).
* Regrouping a reading at one pair of sites using these integrated
  kernels. For example `front` is the receiver contribution of one
  order for a possibly time-dependent operator (`reading_eq`).
  This will allow us to take conormal terms by purely spatial calculus.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastNormed FastCol FastMatrix Fast

variable [Scale]

-- Maintain abstraction of these kernel definitions in proofs here.
attribute [local irreducible] K₀ dK₀ Motion.K Motion.dK Motion.B Motion.dB Motion.cum

/-! ## Integrating over time on an open patch -/

variable {m : Motion} {A : Aperture}

section
variable {E Y : Type} {E₀ Y₀ : ℕ → Type}
variable [Model E E₀] [Model Y Y₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Packages joint regularity of an integrand together with a formula
for the integral. Useful for commuting derivatives with integration
at fixed base point, angle, etc. -/
structure Bundles (m : Motion) (S : Set E) (f : 𝓡 → E → Y) (g : E → Y) : Prop where
  time : m.t₀ < m.t₁
  len : ‖m.t₁ - m.t₀‖ ≤ 1
  domain : IsOpen S
  joint : RegularOn (fun p => f p.2 p.1) (S ×ˢ m.I)
  eq : ∀ x ∈ S, intervalIntegral m.t₀ m.t₁ (fun t => f t x) = g x

theorem Controls.itv (h : Controls A m) {t} (ht : t ∈ uIcc m.t₀ m.t₁) : t ∈ m.I :=
  (uIcc_of_le h.time.le ▸ ht : t ∈ Icc m.t₀ m.t₁)

namespace Bundles
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

section
variable {S : Set E} {f : 𝓡 → E → Y} {g : E → Y} (b : Bundles m S f g)
include b

theorem joint' : RegularOn (fun p => f p.2 p.1) (S ×ˢ uIcc m.t₀ m.t₁) := by
  rw [uIcc_of_le b.time.le]
  exact b.joint

theorem instant {t} (ht : t ∈ m.I) : RegularOn (f t) S :=
  b.joint.comp (.prod .id (.const t)) fun _ hp => ⟨hp, ht⟩

theorem at_instant {t x} (ht : t ∈ m.I) (hx : x ∈ S) : RegularAt (f t) x :=
  (b.instant ht).regAt (b.domain.mem_nhds hx)

theorem ci {x} (hx : x ∈ S) : HasCI m.t₀ m.t₁ (fun t => f t x) (g x) where
  ni := (b.joint'.comp (.prod (.const x) .id) (fun _ ht => ⟨hx, ht⟩)).ni
  eq := b.eq x hx

theorem comp {T : Set F} {p : F → E} (h : IsOpen T) (hp : RegularOn p T) (hm : MapsTo p T S) :
    Bundles m T (fun t x => f t (p x)) (fun x => g (p x)) := { b with
  domain := h
  joint := b.joint.comp (.prod (hp.comp RegularOn.id.fst fun _ hx => hx.1) RegularOn.id.snd)
    fun _ hx => ⟨hm hx.1, hx.2⟩
  eq := fun _ hx => b.eq _ (hm hx) }

variable [ModelVectorSpace Y Y₀]

theorem map [FiniteDimensional 𝓡 Y] [ModelVectorSpace F F₀] (L : Y →L[𝓡] F) :
    Bundles m S (fun t x => L (f t x)) (fun x => L (g x)) := { b with
  joint := b.joint.clm L
  eq _ hx := ((b.ci hx).map L).eq }

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem reg : RegularOn g S :=
  (RegularOn.intervalIntegral_const_open (f := fun x t => f t x) b.joint' b.domain).congr
    fun _ hx => (b.eq _ hx).symm

theorem atPoint {x} (hx : x ∈ S) : RegularAt g x :=
  b.reg.regAt (b.domain.mem_nhds hx)

/-- Differentiate a bundle at any order. Regularity joint with time
is needed, but no time derivative bounds. -/
theorem derivs (vs : List E) :
    Bundles m S (fun t => cds univ vs (f t)) (cds univ vs g) := { b with
  joint := b.joint.sliceCds_left_prod b.domain _
  eq _ hx :=
    (RegularOn.cds_intervalIntegral_const_open
      (f := fun z t => f t z) b.joint' b.domain hx vs).symm.trans
      (cds_congr_nhds (mem_of_superset (b.domain.mem_nhds hx) (fun z => b.eq z)) vs) }

theorem deriv (v : E) :
    Bundles m S (fun t => dirDerivWithin univ v (f t)) (dirDerivWithin univ v g) :=
  b.derivs [v]

theorem jet {P x B} (hx : x ∈ S) (hb : ∀ t ∈ m.I, JetBound P (f t) x B) :
    JetBound P g x B := by
  have hm := JetBound.ci (f := fun z t => f t z) b.joint' b.domain hx
    (A := B) (P := P) (by rw [uIcc_of_le b.time.le]; exact hb)
  have nn := (hb _ (show m.t₀ ∈ m.I from ⟨le_rfl, b.time.le⟩)).nonneg
  exact (hm.mono (mul_le_of_le_one_left nn b.len)).congr
    (mem_of_superset (b.domain.mem_nhds hx) fun z hz => (b.eq z hz).symm)

end

theorem left {S : Set (E × F)} {f : 𝓡 → E × F → Y} {g}
    (b : Bundles m S f g) (y : F) :
    Bundles m {x | (x, y) ∈ S} (fun t x => f t (x, y)) (fun x => g (x, y)) :=
  b.comp (b.domain.preimage (continuous_id.prodMk continuous_const))
    (.prod .id (.const y)) fun _ hx => hx

theorem right {S : Set (E × F)} {f : 𝓡 → E × F → Y} {g}
    (b : Bundles m S f g) (x : E) :
    Bundles m {y | (x, y) ∈ S} (fun t y => f t (x, y)) (fun y => g (x, y)) :=
  b.comp (b.domain.preimage (continuous_const.prodMk continuous_id))
    (.prod (.const x) .id) fun _ hy => hy

variable [ModelVectorSpace Y Y₀]

theorem partials {S} {f : 𝓡 → AsymptoticVector3 → Y} {g} (b : Bundles m S f g)
    {j} (s : Multi j) :
    Bundles m S (fun t => md s (f t)) (md s g) :=
  b.derivs _

end Bundles
end

-- Integrating matrices

private def clTrans : AsymptoticMatrix3 →L[𝓡] AsymptoticMatrix3 :=
  LinearMap.toContinuousLinearMap
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) 𝓡 𝓡).toLinearMap

private def clLeft (B : AsymptoticMatrix3) : AsymptoticMatrix3 →L[𝓡] AsymptoticMatrix3 :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft 𝓡 B)

section
variable {a b : 𝓡} {f : 𝓡 → AsymptoticMatrix3} {x}

lemma integrate_trans (h : HasCI a b f x) :
    HasCI a b (fun t => (f t)ᵀ) xᵀ := h.map clTrans

lemma integrate_left (h : HasCI a b f x) (B : AsymptoticMatrix3) :
    HasCI a b (fun t => B * f t) (B * x) := h.map (clLeft B)

lemma integrate_right (h : HasCI a b f x) (B : AsymptoticMatrix3) :
    HasCI a b (fun t => f t * B) (x * B) := by
  simpa using integrate_trans (integrate_left (integrate_trans h) Bᵀ)
end

lemma Bundles.div_zero {S} {f : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3} {g}
    (b : Bundles m S f g) {x} (hx : x ∈ S) {k}
    (h : ∀ t ∈ m.I, cdiv univ (fun z => (f t z).col k) x = 0) :
    cdiv univ (fun z => (g z).col k) x = 0 := by
  let L : AsymptoticMatrix3 →L[𝓡] AsymptoticVector3 := (ContinuousLinearMap.proj k).comp clTrans
  have hh : HasCI m.t₀ m.t₁ (fun t => cdiv univ (fun z => (f t z).col k) x)
      (cdiv univ (fun z => (g z).col k) x) :=
    HasCI.total fun i => (((b.map L).deriv (asymptoticUnitVec i)).ci hx).get i
  apply hh.equal (.zero ..)
  rw [uIcc_of_le b.time.le]
  exact fun _ ht => h _ ht

/-! ## Weighted time-integrals -/

namespace Motion
variable (m : Motion)

/-- Weighted time integral of the off-diagonal kernel.
Matrix weights on the left are convenient for receiver operators. -/
def merge (W : 𝓡 → AsymptoticMatrix3) (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t => W t * m.K t x y

/-- Desingularization of `merge`. -/
def spread (W : 𝓡 → AsymptoticMatrix3) (x : AsymptoticVector3)
    (r : 𝓡) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t => W t * m.B t x r X

/-- Variation kernel integrated over time. -/
def changeK (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t => m.dK t x y + m.clock t • m.K t x y

/-- Desingularization of `changeK`. -/
def changeB (x : AsymptoticVector3) (r : 𝓡) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t => m.dB t x r X + m.clock t • m.B t x r X

/-- Frozen variation. -/
def echo (x X : AsymptoticVector3) : AsymptoticMatrix3 :=
  m.changeB x 0 X

end Motion

namespace Controls

open Aperture

variable (H : Controls A m) {x y X : AsymptoticVector3} {r : 𝓡}
  {W : 𝓡 → AsymptoticMatrix3}
include H

theorem merge (hw : RegularOn W m.I) :
    Bundles m A.pairs (fun t p => W t * m.K t p.1 p.2) (fun p => m.merge W p.1 p.2) :=
  ⟨H.time, H.length, A.isOpen_pairs,
    (hw.comp RegularOn.id.snd (fun _ h => h.2)).matMul H.reg_K, fun _ _ => rfl⟩

theorem merged :
    Bundles m A.pairs (fun t p => m.K t p.1 p.2) (fun p => m.merge 1 p.1 p.2) := by
  simpa only [Pi.one_apply, one_mul] using H.merge (W := 1) (.const 1)

theorem spread (hw : RegularOn W m.I) :
    Bundles m A.rays (fun t p => W t * m.B t p.1 p.2.1 p.2.2)
      (fun p => m.spread W p.1 p.2.1 p.2.2) :=
  ⟨H.time, H.length, A.isOpen_rays,
    (hw.comp RegularOn.id.snd (fun _ h => h.2)).matMul H.reg_B, fun _ _ => rfl⟩

theorem changeK :
    Bundles m A.pairs (fun t p => m.dK t p.1 p.2 + m.clock t • m.K t p.1 p.2)
      (fun p => m.changeK p.1 p.2) :=
  ⟨H.time, H.length, A.isOpen_pairs, H.reg_dK.add
    ((H.regular_clock.after RegularOn.id.snd).smul H.reg_K), fun _ _ => rfl⟩

theorem changeB :
    Bundles m A.rays
      (fun t p => m.dB t p.1 p.2.1 p.2.2 + m.clock t • m.B t p.1 p.2.1 p.2.2)
      (fun p => m.changeB p.1 p.2.1 p.2.2) :=
  ⟨H.time, H.length, A.isOpen_rays, H.reg_dB.add
    ((H.regular_clock.after RegularOn.id.snd).smul H.reg_B), fun _ _ => rfl⟩

theorem dK₀_base {t} (hx : x ∈ A.domain) (ht : t ∈ m.I) (hX : X ∈ A.angles) (w) :
    dK₀ (m.A t x) (dirDerivWithin univ w (m.A t) x) X =
      dirDerivWithin univ w (fun y => K₀ (m.A t y) X) x := by
  have ha : RegularAt (m.A t) x :=
    (H.A_regular.regAt univ_mem).comp ((RegularAt.const t).prod .id)
  have hk := Frozen.reg_left_K₀ (H.det_ne ht hx) (angle_ne_zero hX)
  rw [dK₀]
  exact (hk.cdr.dirDerivWithin_comp ha.cdr (mapsTo_univ ..) _).symm

theorem principal :
    Bundles m (A.domain ×ˢ A.angles) (fun t p => K₀ (m.A t p.1) p.2)
      (fun p => m.principal p.1 p.2) :=
  ⟨H.time, H.length, A.isOpen_domain.prod A.isOpen_angles,
    Frozen.reg_K₀.comp (.prod
      (H.A_regular.after (.prod RegularOn.id.snd RegularOn.id.fst.fst)) RegularOn.id.fst.snd)
      (fun _ hp => ⟨H.det_ne hp.2 hp.1.1, angle_ne_zero hp.1.2⟩),
    fun _ _ => rfl⟩

theorem heated (i k : Fin 3) :
    Bundles m (A.domain ×ˢ A.angles)
      (fun t p => m.cum t p.1 i k • K₀ (m.A t p.1) p.2)
      (fun p => m.heated p.1 i k p.2) :=
  ⟨H.time, H.length, H.principal.domain,
    ((H.reg_cum.comp (.prod RegularOn.id.fst.fst RegularOn.id.snd)
      (fun _ hp => ⟨hp.1.1, hp.2⟩)).entry i k).smul H.principal.joint, fun _ _ => rfl⟩

theorem spread_zero (hw : RegularOn W m.I) :
    Bundles m (A.domain ×ˢ A.angles)
      (fun t p => W t * K₀ (m.A t p.1) p.2)
      (fun p => m.spread W p.1 0 p.2) :=
  ⟨H.time, H.length, H.principal.domain,
    (hw.comp RegularOn.id.snd (fun _ h => h.2)).matMul H.principal.joint,
    fun p hp => intervalIntegral_congr fun t ht =>
      congrArg (W t * ·) (H.B_zero (H.itv ht) hp.1 p.2).symm⟩

theorem spread_principal (hx : x ∈ A.domain) (X) :
    m.spread 1 x 0 X = m.principal x X := by
  unfold Motion.spread Motion.principal
  simp only [Pi.one_apply, one_mul]
  exact intervalIntegral_congr fun _ ht => H.B_zero (H.itv ht) hx X

theorem echo :
    Bundles m (A.domain ×ˢ A.angles)
      (fun t p => dK₀ (m.A t p.1) (m.dA t p.1) p.2 + m.clock t • K₀ (m.A t p.1) p.2)
      (fun p => m.echo p.1 p.2) where
  time := H.time
  len := H.length
  domain := H.principal.domain
  joint :=
    (Frozen.reg_dK₀.comp
      (.prod (H.A_regular.after (.prod RegularOn.id.snd RegularOn.id.fst.fst))
       (.prod (H.dA_regular.after
         (.prod RegularOn.id.snd RegularOn.id.fst.fst)) RegularOn.id.fst.snd))
      (fun _ hp => ⟨H.det_ne hp.2 hp.1.1, angle_ne_zero hp.1.2⟩)).add
    ((H.regular_clock.after RegularOn.id.snd).smul H.principal.joint)
  eq p hp := by
    unfold Motion.echo Motion.changeB
    apply intervalIntegral_congr
    intro t ht
    simp only [H.dB_zero (H.itv ht) hp.1 (angle_ne_zero hp.2), H.B_zero (H.itv ht) hp.1]

theorem principal_div (hx : x ∈ A.domain) (hX : X ∈ A.angles) (i) :
    cdiv univ (fun z => (m.principal x z).col i) X = 0 :=
  (H.principal.right x).div_zero (x := X) ⟨hx, hX⟩
    fun _ ht => Frozen.div_K₀ (H.det_ne ht hx) (angle_ne_zero hX) i

theorem principal_symm (hx : x ∈ A.domain) (hX : X ∈ A.angles) :
    (m.principal x X)ᵀ = m.principal x X := by
  have hc := H.principal.ci (x := (x, X)) ⟨hx, hX⟩
  exact (integrate_trans hc).equal hc fun _ _ => Frozen.symm_K₀ ..

theorem principal_hom (hx : x ∈ A.domain) (hX : X ∈ A.angles)
    {c : 𝓡} (hc : 0 < c) :
    m.principal x (c • X) = (c ^ 3)⁻¹ • m.principal x X :=
  ((H.principal.ci (x := (x, X)) ⟨hx, hX⟩ |>.smul ((c ^ 3)⁻¹)).congr
    (fun _ _ => (Frozen.hom_K₀ _ hc X).symm)).eq

theorem spread_pos (hw : RegularOn W m.I) (hr : 0 < r) (h : (x, r, X) ∈ A.rays) :
    m.spread W x r X = r ^ 3 • m.merge W x (x - r • X) := by
  apply ((H.spread hw).ci h).equal (((H.merge hw).ci (ray_pairs h hr.ne')).smul (r ^ 3))
  intro t _
  simp only [H.B_pos t x hr, mul_smul_comm]

theorem changeB_pos (hr : 0 < r) (h : (x, r, X) ∈ A.rays) :
    m.changeB x r X = r ^ 3 • m.changeK x (x - r • X) := by
  apply (H.changeB.ci h).equal ((H.changeK.ci (ray_pairs h hr.ne')).smul (r ^ 3))
  intro t ht
  simp only [H.B_pos t x hr, H.dB_pos hr (H.itv ht) h,
    smul_add, smul_comm (m.clock t) (r ^ 3)]

end Controls

/-! ## Differentiating at a scale -/

section Bounds
variable {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable {L : ℝ}

-- A `j`-fold derivative costs inverse radius^j if all (lifted)
-- axes at that scale fit in the allowed directions.
private lemma jet_axes {P} {f : E → AsymptoticMatrix3} {x} (hf : JetBound P f x L)
    {j} (s : Multi j) (axis : AsymptoticVector3 → E) (r)
      (h : ∀ i, cpowN r • axis (asymptoticUnitVec i) ∈ P) :
    JetBound P (cds univ ((s.val.toList.map asymptoticUnitVec).map axis) f) x (exp (-r) ^ j * L) := by
  let vs := (s.val.toList.map asymptoticUnitVec).map axis
  have hj := hf.cds_of_smul_mem (cpowN_pos r).ne' vs (by
    intro _ hv
    rw [show vs = _ from List.map_map ..] at hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact h i)
  rwa [show vs.length = j by simp [vs], norm_cpowN, div_eq_inv_mul, ← inv_pow, ← Real.exp_neg] at hj

private lemma jet_md_right {P Q x u j} {f : E × AsymptoticVector3 → AsymptoticMatrix3}
    (hf : JetBound (P ×ˢ Q) f (x, u) L)
    (s : Multi j) (r) (h : ∀ i, cpowN r • asymptoticUnitVec i ∈ Q) (h0 : 0 ∈ P) :
    JetBound (P ×ˢ Q) (fun p => md s (fun z => f (p.1, z)) p.2) (x, u)
      (exp (-r) ^ j * L) :=
  (jet_axes hf s (fun v => (0, v)) r fun i => ⟨by simpa, h i⟩).congr
    (hf.reg.eventually.mono fun _ hy => hy.cds_right _)

lemma reg_md_right {j} {S} {f : E × AsymptoticVector3 → AsymptoticMatrix3}
    (hf : RegularOn f S) (hs : IsOpen S)
    (s : Multi j) :
    RegularOn (fun p => md s (fun z => f (p.1, z)) p.2) S :=
  hf.sliceCds_right_open hs _

lemma box_axis {l s} (h : l ≤ s) (i) : cpowN l • asymptoticUnitVec i ∈ box l s := by
  have hx : ‖cpowN l • (asymptoticUnitVec i : AsymptoticVector3)‖ ≤
    exp l := by simp [norm_smul, norm_asymptoticUnitVec, norm_cpowN]
  exact ⟨hx.trans (Real.exp_le_exp.mpr h), (norm_le_pi_norm _ _).trans hx⟩

/-! ## Integrated kernel bounds -/

namespace Aperture
variable (A : Aperture)

/-- Directions in the base and angular variables. -/
def baseDirs := box (-A.q - 100 * A.α) (-100 * A.α)

def angleDirs := box (-100 * A.α) (-100 * A.α)

def spreadDirs : Set (AsymptoticVector3 × 𝓡 × AsymptoticVector3) :=
  A.baseDirs ×ˢ disk (-A.q - 100 * A.α) ×ˢ A.angleDirs

private theorem base_subset {k} (hk : k ≤ A.q) :
    A.baseDirs ⊆ box (-k - 100 * A.α) (-100 * A.α) :=
  box_subset (sub_le_sub (neg_le_neg hk) le_rfl) le_rfl

private lemma angle_subset {k} (hk : 0 ≤ k) :
    A.angleDirs ⊆ box (-100 * A.α) (k - 100 * A.α) :=
  box_subset le_rfl (by linarith)

lemma spreadDirs_subset {k} (lo : 0 ≤ k) (hi : k ≤ A.q) :
    A.spreadDirs ⊆ A.rayDirs k :=
  prod_mono (A.base_subset hi) (prod_mono
    (disk_subset (sub_le_sub (neg_le_neg hi) le_rfl)) (A.angle_subset lo))

@[simp] lemma base_zero : 0 ∈ A.baseDirs := zero_mem_box
@[simp] lemma angle_zero : 0 ∈ A.angleDirs := zero_mem_box

end Aperture

/-- A regular time-dependent weight. -/
structure Timed (m : Motion) (W : 𝓡 → E) (L : ℝ) : Prop where
  reg : RegularOn W m.I
  bound : ∀ t ∈ m.I, ‖W t‖ ≤ L

theorem Timed.one : Timed m (1 : 𝓡 → AsymptoticMatrix3) 1 :=
  ⟨.const 1, fun _ _ => le_of_eq (show ‖(1 : AsymptoticMatrix3)‖ = 1 from norm_one)⟩

theorem Timed.nonneg (H : Controls A m) {W : 𝓡 → E} (h : Timed m W L) : 0 ≤ L :=
  (norm_nonneg _).trans (h.bound _ H.star)

namespace Controls
open Aperture
variable (H : Controls A m)
variable {x y X : AsymptoticVector3} {l s : ℝ} {r : 𝓡} {W : 𝓡 → AsymptoticMatrix3}
include H

theorem jet_merge (hw : Timed m W L) (h : A.Gap x y l s) :
    JetBound (A.pairDirs l s) (fun p => m.merge W p.1 p.2) (x, y)
      (L * exp (100 * A.α - 2 * l - s)) :=
  (H.merge hw.reg).jet h.pairs fun _ ht =>
    JetBound.matMul ((JetBound.const _).mono (hw.bound _ ht)) (H.jet_pair h ht).1

theorem jet_changeK (h : A.Gap x y l s) :
    JetBound (A.pairDirs l s) (fun p => m.changeK p.1 p.2) (x, y)
      (exp (100 * A.q)) :=
  H.changeK.jet h.pairs fun t ht =>
    ((H.jet_pair h ht).2.add (JetBound.smul (.const _) (H.jet_pair h ht).1)).mono
      (by trop [H.clock t ht, lin% h.lower, lin% h.le, A.budget])

theorem jet_spread (hw : Timed m W L) (h : (x, r, X) ∈ A.rays) :
    JetBound A.spreadDirs (fun p => m.spread W p.1 p.2.1 p.2.2) (x, r, X)
      (L * exp (100 * A.α)) := by
  refine (H.spread hw.reg).jet h fun t ht => ?_
  obtain ⟨k, hs⟩ := H.stretch t ht
  apply JetBound.matMul ((JetBound.const _).mono (hw.bound t ht))
  exact ((H.jet_ray hs h).1.mono_set (A.spreadDirs_subset hs.nonneg hs.le)).mono
    (by trop [lin% hs.nonneg])

theorem jet_changeB (h : (x, r, X) ∈ A.rays) :
    JetBound A.spreadDirs (fun p => m.changeB p.1 p.2.1 p.2.2) (x, r, X)
      (exp (A.d / 1000)) := by
  refine H.changeB.jet h fun t ht => ?_
  obtain ⟨k, hs⟩ := H.stretch t ht
  refine JetBound.mono_set ?_ (A.spreadDirs_subset hs.nonneg hs.le)
  exact ((H.jet_ray hs h).2.add (JetBound.smul (.const _) (H.jet_ray hs h).1)).mono
    (by trop [A.budget, lin% hs.nonneg, H.clock t ht])

omit H in
private theorem at_zero {P Q : Set AsymptoticVector3} {d : ℝ} (hp : 0 ∈ P) (hq : 0 ∈ Q)
    {f : AsymptoticVector3 × 𝓡 × AsymptoticVector3 → AsymptoticMatrix3}
    (hf : JetBound (P ×ˢ disk d ×ˢ Q) f (x, 0, X) L) :
    JetBound (P ×ˢ Q) (fun p => f (p.1, 0, p.2)) (x, X) L :=
  have hid := PositiveOrderJetBound.id (x := (x, X)) (P' := P ×ˢ Q) ⟨hp, hq⟩ (Subset.refl (P ×ˢ Q))
  hf.comp (f := fun p : AsymptoticVector3 × AsymptoticVector3 => (p.1, (0 : 𝓡), p.2))
    (.prod hid.fst (.prod (.const _ zero_mem_disk) hid.snd))

theorem jet_echo (hx : x ∈ A.domain) (hX : X ∈ A.angles) :
    JetBound (A.baseDirs ×ˢ A.angleDirs) (fun p => m.echo p.1 p.2) (x, X)
      (exp (A.d / 1000)) :=
  at_zero A.base_zero A.angle_zero (H.jet_changeB ⟨hx, zero_mem_disk, hX⟩)

-- Freeze at radius zero BEFORE integrating, so that we have the full
-- parameter-dependent direction box and amplitude gain.
private theorem jet_frozen {t k} (ht : t ∈ m.I) (hs : Stretch A m t k)
    (hx : x ∈ A.domain) (hX : X ∈ A.angles) :
    JetBound (box (-k - 100 * A.α) (-100 * A.α) ×ˢ box (-100 * A.α) (k - 100 * A.α))
      (fun p => K₀ (m.A t p.1) p.2) (x, X) (exp (100 * A.α - k)) := by
  have hr : (x, (0 : 𝓡), X) ∈ A.rays := ⟨hx, zero_mem_disk, hX⟩
  have hj := at_zero zero_mem_box zero_mem_box (H.jet_ray hs hr).1
  apply hj.congr
  filter_upwards [continuous_fst.continuousAt (A.isOpen_domain.mem_nhds hx)] with p hp
  exact (H.B_zero ht hp _).symm

theorem jet_principal (hx : x ∈ A.domain) (hX : X ∈ A.angles) :
    JetBound (A.baseDirs ×ˢ A.angleDirs) (fun p => m.principal p.1 p.2)
      (x, X) (exp (100 * A.α)) := by
  refine H.principal.jet ⟨hx, hX⟩ fun t ht => ?_
  obtain ⟨k, hs⟩ := H.stretch t ht
  exact ((H.jet_frozen ht hs hx hX).mono_set
    (prod_mono (A.base_subset hs.le) (A.angle_subset hs.nonneg))).mono (by trop [lin% hs.nonneg])

/-- Early bound on the full jet of even a *normal* base derivative.
At time `t`, paying for one such derivative on the available directions
costs a normal stretch; the gain cancels that stretch. -/
theorem jet_base (hx : x ∈ A.domain) (hX : X ∈ A.angles) (i) :
    JetBound (A.baseDirs ×ˢ A.angleDirs)
      (fun p => dirDerivWithin univ (asymptoticUnitVec i) (fun z => m.principal z p.2) p.1)
      (x, X) (exp (200 * A.α)) := by
  have hj := H.principal.atPoint (x := (x, X)) ⟨hx, hX⟩
  refine ((H.principal.deriv (asymptoticUnitVec i, 0)).jet (x := (x, X)) ⟨hx, hX⟩ ?_).congr
    (hj.eventually.mono fun _ hy => hy.dirDerivWithin_left _)
  intro t ht
  obtain ⟨k, hs⟩ := H.stretch t ht
  have ha : -k - 100 * A.α ≤ -100 * A.α := by linarith [hs.nonneg]
  have hj' := (H.jet_frozen ht hs hx hX).dirDerivWithin_of_smul_mem
    (v := (asymptoticUnitVec i, 0)) (cpowN_pos _).ne'
    ⟨box_axis ha i, by simp⟩
  exact (hj'.mono_set (prod_mono (A.base_subset hs.le) (A.angle_subset hs.nonneg))).mono (by trop)

theorem reg_base (i) :
    RegularOn (fun p => dirDerivWithin univ (asymptoticUnitVec i)
      (fun z => m.principal z p.2) p.1) (A.domain ×ˢ A.angles) :=
  H.principal.reg.sliceCds_left_open H.principal.domain [asymptoticUnitVec i]

variable {j : ℕ}

private theorem md_spread (h : (x, r, X) ∈ A.rays) (s : Multi j) :
    md s (m.spread 1 x r) X =
      cds univ ((s.val.toList.map asymptoticUnitVec).map (Prod.mk 0 ∘ Prod.mk 0))
        (fun p => m.spread 1 p.1 p.2.1 p.2.2) (x, r, X) := by
  have b := H.spread (W := 1) (.const 1)
  rw [← List.map_map]
  exact (((b.right x).atPoint (x := (r, X)) h).cds_right _).trans ((b.atPoint h).cds_right _)

theorem reg_md_spread (s : Multi j) :
    RegularOn (fun p => md s (m.spread 1 p.1 p.2.1) p.2.2) A.rays :=
  ((H.spread (W := 1) (.const 1)).reg.cds_univ A.isOpen_rays _).congr
    fun _ hp => H.md_spread hp s

omit H [Scale] in
private theorem ang_cost (A : Aperture) (hj : j ≤ 3) :
    exp (-(-100 * A.α)) ^ j ≤ exp (300 * A.α) :=
  (pow_le_pow_right₀ (by trop [A.budget]) hj).trans (by trop)

theorem jet_md_spread (hj : j ≤ 3) (h : (x, r, X) ∈ A.rays) (s : Multi j) :
    JetBound A.spreadDirs (fun p => md s (m.spread 1 p.1 p.2.1) p.2.2)
      (x, r, X) (exp (400 * A.α)) := by
  have hh := jet_axes (H.jet_spread .one h) s (fun v => (0, 0, v)) (-100 * A.α)
    fun i => ⟨by simp, by simp, box_axis le_rfl i⟩
  refine (hh.mono (by trop [ang_cost A hj])).congr ?_
  filter_upwards [A.isOpen_rays.mem_nhds h] with p hp using H.md_spread hp s

theorem jet_md_principal (hj : j ≤ 3) (hx : x ∈ A.domain) (hX : X ∈ A.angles)
    (s : Multi j) :
    JetBound (A.baseDirs ×ˢ A.angleDirs) (fun p => md s (m.principal p.1) p.2)
      (x, X) (exp (400 * A.α)) :=
  (jet_md_right (H.jet_principal hx hX) s (-100 * A.α) (box_axis le_rfl) A.base_zero).mono
    (by trop [ang_cost A hj])

end Controls
end Bounds

/-! ## Readings with time-integrated entries -/

variable {j : ℕ}

namespace Op

variable (a b : COp j) (f : AsymptoticVector3 → AsymptoticMatrix3) (x : AsymptoticVector3)

theorem zero_actMat : (0 : COp j).actMat f x = 0 := by
  simp [actMat]

theorem add_actMat : (a + b).actMat f x = a.actMat f x + b.actMat f x := by
  simp [actMat, add_mul, Finset.sum_add_distrib]

theorem sub_actMat : (a - b).actMat f x = a.actMat f x - b.actMat f x := by
  simp [actMat, sub_mul, Finset.sum_sub_distrib]

theorem smul_actMat (c : 𝓡) : (c • a).actMat f x = c • a.actMat f x := by
  simp [actMat, Finset.smul_sum]

theorem sum_actMat {ι : Type} [Fintype ι] (a : ι → COp j) :
    (∑ i, a i).actMat f x = ∑ i, (a i).actMat f x := by
  simp only [actMat, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem actMat_smul (hf : RegularAt f x) (c : 𝓡) :
    a.actMat (fun z => c • f z) x = c • a.actMat f x := by
  simp [actMat, md_smul hf, Finset.smul_sum]

end Op

namespace Motion
variable (m : Motion)

/-- Receiver contribution at a single order. -/
def front (x y : AsymptoticVector3) (q : 𝓡 → COp j) : AsymptoticMatrix3 :=
  ∑ s, md s (fun z => m.merge (fun t => q t s) z y) x

/-- Frozen receiver contribution, to compare against `conormal`. -/
def glyph (x X : AsymptoticVector3) (q : 𝓡 → COp j) : AsymptoticMatrix3 :=
  ∑ s, md s (m.spread (fun t => q t s) x 0) X

/-- Source contribution at a single order. -/
def back (x y : AsymptoticVector3) : COp j →ₗ[𝓡] AsymptoticMatrix3 where
  toFun b := ∑ s, md s (m.merge 1 x) y * (b s)ᵀ
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

theorem back_apply (x y) (b : COp j) :
    m.back x y b = ∑ s, md s (m.merge 1 x) y * (b s)ᵀ := rfl

/-- Total contribution as a function of receiver and source operators. -/
def total (x y : AsymptoticVector3) (q : 𝓡 → Ops) (b : Ops) : AsymptoticMatrix3 :=
  m.changeK x y + ∑ j : Fin 4, (m.front x y (fun t => q t j) + m.back x y (b j))

/-- Operator for a heat response using just the top order term. -/
def topOp (x : AsymptoticVector3) (a : COp j) (T : Heat j) (t : 𝓡) : COp j :=
  a + T.top (m.cum t x)

end Motion

variable {x y X : AsymptoticVector3}

section
variable {S} {f : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3} {g} (B : Bundles m S f g)

include B

theorem Bundles.integrate_act (hx : x ∈ S) (a : COp j) :
    HasCI m.t₀ m.t₁ (fun t => a.actMat (f t) x) (a.actMat g x) :=
  HasCI.total fun s => integrate_left ((B.partials s).ci hx) (a s)

theorem Bundles.integrate_weight (hx : x ∈ S) {q : 𝓡 → COp j}
    {G : Multi j → AsymptoticVector3 → AsymptoticMatrix3}
    (h : ∀ s, Bundles m S (fun t z => q t s * f t z) (G s)) :
    HasCI m.t₀ m.t₁ (fun t => (q t).actMat (f t) x) (∑ s, md s (G s) x) := by
  unfold Op.actMat
  refine HasCI.total fun s => (((h s).partials s).ci hx).congr ?_
  rw [uIcc_of_le B.time.le]
  intro t ht
  exact md_clm (B.at_instant ht hx) (clLeft (q t s)) s

end

theorem transpose_act (a : COp j) {f : AsymptoticVector3 → AsymptoticMatrix3} (hf : RegularAt f x) :
    (a.actMat (fun z => (f z)ᵀ) x)ᵀ = ∑ s, md s f x * (a s)ᵀ := by
  simp [Op.actMat, Matrix.transpose_sum, md_transpose hf]

namespace Controls

open Aperture

variable (H : Controls A m)
variable {q q' : 𝓡 → COp j}
include H

theorem front_ci (h : (x, y) ∈ A.pairs) (hq : RegularOn q m.I) :
    HasCI m.t₀ m.t₁ (fun t => (q t).actMat (fun z => m.K t z y) x) (m.front x y q) :=
  (H.merged.left y).integrate_weight h fun s => (H.merge (hq.apply s)).left y

theorem glyph_ci (hx : x ∈ A.domain) (hX : X ∈ A.angles) (hq : RegularOn q m.I) :
    HasCI m.t₀ m.t₁ (fun t => (q t).actMat (K₀ (m.A t x)) X) (m.glyph x X q) :=
  (H.principal.right x).integrate_weight (x := X) ⟨hx, hX⟩
    fun s => (H.spread_zero (hq.apply s)).right x

theorem front_const (h : (x, y) ∈ A.pairs) (a : COp j) :
    m.front x y (fun _ => a) = a.actMat (fun z => m.merge 1 z y) x :=
  (H.front_ci h (.const a)).unique ((H.merged.left y).integrate_act h a)

theorem front_sub (h : (x, y) ∈ A.pairs) (hq : RegularOn q m.I) (hq' : RegularOn q' m.I) :
    m.front x y q - m.front x y q' = m.front x y (fun t => q t - q' t) :=
  ((H.front_ci h hq).sub (H.front_ci h hq')).equal (H.front_ci h (hq.sub hq'))
    fun _ _ => (Op.sub_actMat ..).symm

theorem back_trans (h : (x, y) ∈ A.pairs) (b : COp j) :
    m.back x y b = (b.actMat (fun z => (m.merge 1 x z)ᵀ) y)ᵀ :=
  (transpose_act b ((H.merged.right x).atPoint h)).symm

theorem back_ci (h : (x, y) ∈ A.pairs) (b : COp j) :
    HasCI m.t₀ m.t₁ (fun t => (b.actMat (fun z => (m.K t x z)ᵀ) y)ᵀ) (m.back x y b) := by
  rw [H.back_trans h]
  exact integrate_trans (((H.merged.right x).map clTrans).integrate_act h b)

theorem reading_ci (h : (x, y) ∈ A.pairs) (a b : Ops) {r} (hr : RegularOn r m.I) :
    HasCI m.t₀ m.t₁ (fun t =>
      m.dK t x y + m.clock t • m.K t x y +
      (a + r t).actMat (fun z => m.K t z y) x +
      (b.actMat (fun z => (m.K t x z)ᵀ) y)ᵀ)
      (m.total x y (fun t => a + r t) b) := by
  have hc := (H.changeK.ci h).add (HasCI.total (fun j : Fin 4 =>
    (H.front_ci h ((RegularOn.add (.const a) hr).apply j)).add (H.back_ci h (b j))))
  simpa only [Ops.actMat, Matrix.transpose_sum, add_assoc,
    ← Finset.sum_add_distrib] using! hc

theorem reading_eq (h : (x, y) ∈ A.pairs) (a b : Ops) {r} (hr : RegularOn r m.I) :
    m.reading x y a b r = m.total x y (fun t => a + r t) b :=
  (H.reading_ci h a b hr).eq

theorem top_reg (hx : x ∈ A.domain) (a : COp j) (T : Heat j) :
    RegularOn (m.topOp x a T) m.I := by
  have hc : RegularOn (fun t => m.cum t x) m.I :=
    H.reg_cum.comp (.prod (.const x) .id) fun _ ht => ⟨hx, ht⟩
  exact RegularOn.add (.const a) (.sum fun i _ => .sum fun k _ =>
    (hc.entry i k).smul (.const (T i k)))

theorem glyph_top (hx : x ∈ A.domain) (hX : X ∈ A.angles) (a : COp j) (T : Heat j) :
    m.glyph x X (m.topOp x a T) = a.actMat (m.principal x) X +
      ∑ i, ∑ k, (T i k).actMat (m.heated x i k) X := by
  have hp := (H.principal.right x).integrate_act (x := X) ⟨hx, hX⟩ a
  have hi := hp.add (HasCI.total fun i => HasCI.total fun k =>
    ((H.heated i k).right x).integrate_act (x := X) ⟨hx, hX⟩ (T i k))
  apply (H.glyph_ci hx hX (H.top_reg hx a T)).equal hi
  intro t ht
  have hk : RegularAt (K₀ (m.A t x)) X :=
    (H.principal.right x).at_instant (H.itv ht) ⟨hx, hX⟩
  simp only [Motion.topOp, Heat.top, Op.add_actMat, Op.sum_actMat,
    Op.smul_actMat, Op.actMat_smul _ _ _ hk]

theorem front_scalar (h : (x, y) ∈ A.pairs) (p : CScalar j) :
    m.front x y (fun _ => p.proj) = p.act (fun z => m.merge 1 z y) x := by
  rw [H.front_const h]
  have b := H.merged.left y
  exact p.actMat_proj (b.atPoint h) fun i =>
    (b.domain.eventually_mem h).mono fun _ hz =>
      b.div_zero hz fun _ ht => H.div_K ht hz i

theorem back_scalar (h : (x, y) ∈ A.pairs) (p : CScalar j) :
    m.back x y p.proj = p.act (m.merge 1 x) y := by
  have b := H.merged.right x
  rw [H.back_trans h, p.actMat_proj (b.atPoint h).transpose]
  · simp [Scalar.act, Matrix.transpose_sum, md_transpose (b.atPoint h)]
  · exact fun i => (b.domain.eventually_mem h).mono fun _ hz =>
      (b.map clTrans).div_zero hz fun t ht => by
        change cdiv _ (fun z => ((m.K t x z)ᵀ).col i) _ = 0
        simp only [Motion.symm_K]
        exact H.div_K ht (pairs_symm hz) i

theorem reg_front (hq : RegularOn q m.I) :
    RegularOn (fun p => m.front p.1 p.2 q) A.pairs :=
  RegularOn.sum fun s _ => (H.merge (hq.apply s)).reg.sliceCds_left_open A.isOpen_pairs _

theorem reg_md_merge (s : Multi j) :
    RegularOn (fun p => md s (m.merge 1 p.1) p.2) A.pairs :=
  reg_md_right H.merged.reg A.isOpen_pairs s

end Controls

/-! ### Operator entry bounds -/

/-- Kernel-with-derivatives cost at exponent `l` of depth gap and
possible extra decay from third-coordinate separation at `g`. -/
def Aperture.cost (A : Aperture) (l g : ℝ) (j : ℕ) : ℝ :=
  exp (-(l - 100 * A.α)) ^ j * exp (100 * A.α - 2 * l - g)

variable {l g L : ℝ}

omit [Scale] in
lemma cost_nonneg : 0 ≤ A.cost l g j := by unfold Aperture.cost; positivity

lemma cost_le (h : A.Gap x y l g) (hj : j ≤ 3) :
    A.cost l g j ≤ exp (20 * A.q) := by
  have hu : 1 ≤ exp (-(l - 100 * A.α)) := by trop [A.budget, lin% h.normal_scale_le]
  unfold Aperture.cost
  trop [pow_le_pow_right₀ hu hj, A.budget, lin% h.lower, lin% h.le]

theorem Timed.entryOp {q : 𝓡 → COp j} (hq : Timed m q L) (s : Multi j) :
    Timed m (fun t => q t s) L :=
  ⟨hq.reg.apply s, fun t ht => (norm_le_pi_norm _ _).trans (hq.bound t ht)⟩

theorem Timed.order {q : 𝓡 → Ops} (hq : Timed m q L) (j : Fin 4) :
    Timed m (fun t => q t j) L :=
  ⟨hq.reg.apply j, fun t ht => (norm_le_pi_norm _ _).trans (hq.bound t ht)⟩

namespace Controls
variable (H : Controls A m)
include H

theorem jet_front {q : 𝓡 → COp j} (hq : Timed m q L) (h : A.Gap x y l g) :
    JetBound (A.pairDirs l g) (fun p => m.front p.1 p.2 q) (x, y) (A.cost l g j * L) := by
  refine JetBound.sum (mul_nonneg cost_nonneg (hq.nonneg H)) fun s _ => ?_
  unfold Aperture.cost
  rw [mul_assoc, mul_comm (exp _) L]
  have hf := H.jet_merge (hq.entryOp s) h
  exact (jet_axes hf s (fun v => (v, 0)) _ fun i =>
    ⟨box_axis (sub_le_sub h.le le_rfl) i, by simp⟩).congr
      (hf.reg.eventually.mono fun _ hy => hy.cds_left _)

theorem jet_md_merge (h : A.Gap x y l g) (s : Multi j) :
    JetBound (A.pairDirs l g) (fun p => md s (m.merge 1 p.1) p.2) (x, y) (A.cost l g j) := by
  have hh := H.jet_merge .one h
  rw [one_mul] at hh
  exact jet_md_right hh s _ (box_axis (sub_le_sub h.le le_rfl)) zero_mem_box

end Controls
end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
