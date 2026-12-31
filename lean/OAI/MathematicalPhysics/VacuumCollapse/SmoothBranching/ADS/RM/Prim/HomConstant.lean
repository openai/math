module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.HomIcon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIEnacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraEuler
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionAlgebraStabilizer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

/-!
# Exterior derivatives as constant-coefficient operators

The background derivatives in ADS `xlocal` are constant-coefficient
in the cylinder frame. We use this to prove the formulas for
their principal part and for their Fourier transforms. For
piecewise smooth fields we use tangential trace matching to cancel
the boundary term in the distributional exterior derivative.

Provides `ExtOpAPI` and `DriveAdjointAPI`. Also:

* coupling and curvature identities for the projected system;
* parallel trivialization (dressing) on forms;
* commutation with the stabilizer projection, which is constant in
  parallel coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim

set_option autoImplicit false

noncomputable section

open scoped PolyFamily

open CEFE Action MeasureTheory
open ESU (leg)
open scoped Topology ContDiff Matrix FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

public theorem cd_lin [FiniteDimensional ℝ E] {L : E → F} (h : IsLinearMap ℝ L) {k} :
    ContDiff ℝ k L := (Pack.asCLM h.mk').contDiff

public theorem post_lin [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) {n} {M : Mfd n} {k f p}
    (hf : CmAt M k f p) : CmAt M k (L ∘ f) p := hf.postcomp (cd_lin L.isLinear).contDiffAt

theorem through_legs (L : V 4 → E) (h : IsLinearMap ℝ L) (ξ) :
    ∑ i, ξ i • L (leg i) = L ξ := by
  let l := h.mk'
  change ∑ i, ξ i • l (leg i) = l ξ
  simp only [← map_smul, ← map_sum]
  apply congrArg l
  funext i
  simp [leg, Pi.single_apply]

/-! ## Constant coefficients -/

public structure Frozen (w : V 4 → E → F) (U : (ESU → E) → ESU → F) : Prop where
  cold_lin : IsLinearMap ℝ (cold U)
  bil : IsBilinearMap ℝ w
  expand (f p) : U f p = cold U (f p) + ∑ i, w (leg i) (Ederiv i f p)

namespace Frozen
variable {w : V 4 → E → F} {U : (ESU → E) → ESU → F}
variable {f g : ESU → E} {p : ESU}
variable (h : Frozen w U)
include h

public theorem lin (ξ) : IsLinearMap ℝ (w ξ) := FormCalc.rgt h.bil ξ

public theorem const (x p) : U (fun _ => x) p = cold U x := by
  rw [h.expand]
  simp only [Ederiv, frD_const, (h.lin _).map_zero, Finset.sum_const_zero, add_zero]

public theorem congr (he : f =ᶠ[𝓝 p] g) : U f p = U g p := by
  simp only [h.expand, he.eq_of_nhds, Ederiv, frD_congr _ _ he]

public theorem add (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    U (f + g) p = U f p + U g p := by
  change U (fun x => f x + g x) p = _
  simp only [h.expand, Ederiv, frD_add _ hf hg, (h.lin _).map_add, h.cold_lin.map_add,
    Finset.sum_add_distrib]
  exact add_add_add_comm ..

public theorem sub (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    U (f - g) p = U f p - U g p :=
  eq_sub_of_add_eq ((h.add (hf.sub hg) hg).symm.trans
    (congrArg (fun x => U x p) (sub_add_cancel f g)))

public theorem sum_leg (x ξ) : ∑ i, ξ i • w (leg i) x = w ξ x :=
  through_legs (fun v => w v x) (FormCalc.lft h.bil x) ξ

public theorem smul {φ : ESU → ℝ} (hφ : CmAt ESU 1 φ p) (hf : CmAt ESU 1 f p) :
    U (fun q => φ q • f q) p = φ p • U f p + w (Ed φ p) (f p) := by
  simp only [h.expand, Ederiv, frD_smul _ hφ hf, (h.lin _).map_add, (h.lin _).map_smul,
    h.cold_lin.map_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  rw [← h.sum_leg, add_assoc, add_comm (∑ i, φ p • _)]; rfl

public theorem per [Period] (hp : Per f) : Per (U f) := by
  intro q
  simp only [h.expand, hp q, ← Ederiv_shift, funext hp]

section
variable [FiniteDimensional ℝ E]

public theorem cmAt {k} (hf : CmAt ESU (k+1) f p) :
    CmAt ESU k (U f) p := by
  rw [funext (h.expand f)]
  refine .add ((hf.of_le le_self_add).postcomp (cd_lin h.cold_lin).contDiffAt)
    (.sum fun i _ => (hf.frD ESU.isDFrame i le_rfl).postcomp (cd_lin (h.lin _)).contDiffAt)

public theorem smooth (hf : Cm ESU ∞ f) : Cm ESU ∞ (U f) := fun q => h.cmAt (hf q)

public theorem pw (hf : PW Set.univ f) : PW Set.univ (U f) := by
  obtain ⟨a, b, t⟩ := hf
  refine ⟨U a, U b, ⟨fun q hq => h.congr ?_, fun q hq => h.congr ?_,
    fun q hq => (t.plus_smooth q hq).mono fun _ => h.cmAt (k := ∞),
    fun q hq => (t.minus_smooth q hq).mono fun _ => h.cmAt (k := ∞)⟩⟩
  · exact ((ESU.cm_z (k := ∞)).continuous.continuousAt.eventually (lt_mem_nhds hq.2)).mono
      (fun _ hr => t.plus ⟨trivial, hr⟩)
  · exact ((ESU.cm_z (k := ∞)).continuous.continuousAt.eventually (gt_mem_nhds hq.2)).mono
      (fun _ hr => t.minus ⟨trivial, hr⟩)

end

/-- Add a constant zero-order coefficient. -/
theorem plus {L : E → F} (hl : IsLinearMap ℝ L) : Frozen w (fun f p => U f p + L (f p)) where
  cold_lin := (h.cold_lin.mk' + hl.mk').isLinear
  bil := h.bil
  expand f p := by
    rw [h.expand]
    exact add_right_comm _ _ _

theorem minus {L : E → F} (hl : IsLinearMap ℝ L) : Frozen w (fun f p => U f p - L (f p)) := by
  simp only [sub_eq_add_neg]
  exact h.plus (L := fun x => -L x) (-hl.mk').isLinear

theorem post {v : V 4 → E → G} (hv : IsBilinearMap ℝ v) {L : F → G} (hl : IsLinearMap ℝ L)
    (he : ∀ ξ x, L (w ξ x) = v ξ x) : Frozen v (fun f p => L (U f p)) where
  cold_lin := (hl.mk'.comp h.cold_lin.mk').isLinear
  bil := hv
  expand f p := by
    let l := hl.mk'
    change l (U f p) = l (cold U (f p)) + _
    rw [h.expand, map_add, map_sum]
    simp only [show ∀ ξ x, l (w ξ x) = v ξ x from he]

end Frozen

section
variable [IconAPI]

theorem frozen_Ed : Frozen Icon.w₀ (Ed (E := E)) where
  cold_lin := by
    unfold cold Ed Ederiv
    simp only [frD_const]
    exact (0 : E →ₗ[ℝ] Frm E).isLinear
  bil := (Icon.real E).w₀_bil
  expand f p := by
    funext i
    simp [Ed, cold, Icon.w₀, Ederiv, frD_const, Finset.sum_apply, leg, Pi.single_apply]

theorem frozen_ED₁ : Frozen Icon.w₀ (ED₁ (E := E)) :=
  frozen_Ed.minus (L := ESU.gammaTerm) (by poly_fam)

theorem frozen_ED₂ : Frozen Icon.w₀ (ED₂ (E := E)) :=
  frozen_Ed.minus (L := fun x i => two fun j k => sum4 fun l =>
    ESU.gamma i j l • x.get l k + ESU.gamma i k l • x.get j l) (by poly_fam)

theorem frozen_Ed₁ : Frozen Icon.w₁ (Ed₁ (E := E)) :=
  frozen_ED₁.post (Icon.real E).w₁_bil FormCalc.alt₁.isLinear (fun _ _ => rfl)

theorem frozen_Ed₂ : Frozen Icon.w₂ (Ed₂ (E := E)) := by
  refine frozen_ED₂.post (Icon.real E).w₂_bil FormCalc.alt₂.isLinear ?_
  intro ξ x
  change d₂ (fun i => map₂ ((ξ i) • ·) x) = w12 (· • ·) ξ x
  have hl (r : ℝ) : IsLinearMap ℝ (fun y : E => r • y) := by poly_fam
  simp only [d₂, w12, FormCalc.get_map (hl _)]

public theorem frozen_connDiff₀ : Frozen Icon.w₀ connDiff₀ :=
  frozen_Ed.plus (L := fun x i => TAlg.br (ESU.A₀ i) x) (by poly_fam)

public theorem frozen_connDiff : Frozen Icon.w₁ connDiff :=
  frozen_Ed₁.plus (L := w11 TAlg.br ESU.A₀) (by poly_fam)

public theorem frozen_connDiff₂ : Frozen Icon.w₂ connDiff₂ :=
  frozen_Ed₂.plus (L := w12 TAlg.br ESU.A₀) (by poly_fam)

public theorem frozen_highDiff₀ : Frozen Icon.w₀ highDiff₀ :=
  frozen_Ed.plus (L := fun x i => TAlg.op (ESU.A₀ i) x) (by poly_fam)

public theorem frozen_highDiff : Frozen Icon.w₁ highDiff :=
  frozen_Ed₁.plus (L := w11 TAlg.op ESU.A₀) (by poly_fam)

public theorem frozen_highDiff₂ : Frozen Icon.w₂ highDiff₂ :=
  frozen_Ed₂.plus (L := w12 TAlg.op ESU.A₀) (by poly_fam)

public theorem frozen_connGrad : Frozen Icon.w₀ connGrad :=
  frozen_ED₁.plus (L := fun x i j => (ESU.A₀ i).br (x j)) (by poly_fam)

end

/-! ## Tangential traces -/

open Set

/-- Piecewise-smooth fields matching modulo the kernel of the normal symbol. -/
@[expose] public def Melds (w : V 4 → E → F) (f : ESU → E) : Prop :=
  ∃ a b, Twin univ f a b ∧ ∀ p : ESU, ESU.z p = 0 →
    w (Ed ESU.z p) (a p) = w (Ed ESU.z p) (b p)

public theorem melds₀ {f : ESU → E} (h : Mends₀ univ f) : Melds Icon.w₀ f := by
  obtain ⟨a, b, t, hm⟩ := h
  exact ⟨a, b, t, fun p hp => congrArg _ (hm p trivial hp)⟩

section
variable [GeoExterior]

theorem rank_one {p : ESU} (hp : ESU.z p = 0) :
    tangent p + Matrix.vecMulVec (Ed ESU.z p) (Ed ESU.z p) = 1 :=
  (eq_sub_iff_add_eq.mp (tanProj_eq hp))

variable [IconAPI]

public theorem melds₁ {f : ESU → Frm E} (h : Mends₁ univ f) : Melds Icon.w₁ f := by
  obtain ⟨a, b, t, hm⟩ := h
  refine ⟨a, b, t, fun p hp => ?_⟩
  have r := Icon.real E
  have tr (x : Frm E) : Icon.w₁ (Ed ESU.z p) (pull₁ (tangent p) x) = Icon.w₁ (Ed ESU.z p) x := by
    conv_rhs => rw [← pull₁_one x, ← rank_one hp, r.rank₁, r.w₁_bil.add_right, r.ww₀, add_zero]
  rw [← tr, ← tr (b p)]
  exact congrArg _ (hm p trivial hp)

public theorem melds₂ {f : ESU → Two E} (h : Mends₂ univ f) : Melds Icon.w₂ f := by
  obtain ⟨a, b, t, hm⟩ := h
  refine ⟨a, b, t, fun p hp => ?_⟩
  have r := Icon.real E
  have tr (x : Two E) : Icon.w₂ (Ed ESU.z p) (pull₂ (tangent p) x) = Icon.w₂ (Ed ESU.z p) x := by
    conv_rhs => rw [← pull₂_one x, ← rank_one hp, r.rank₂, r.w₂_bil.add_right, r.ww₁, add_zero]
  rw [← tr, ← tr (b p)]
  exact congrArg _ (hm p trivial hp)

end

/-! ## Cylinder operator on fields with matching traces -/

open Micro Ultra

public theorem ae_offwall [Period] : ∀ᵐ p ∂cylVol, ESU.z p ≠ 0 := by
  have h : ∀ᵐ q ∂area3, S3.z q ≠ 0 := by
    simpa [ae_iff] using SlabLaw.area_wall
  exact (Measure.quasiMeasurePreserving_snd (μ := timeVol)).ae h

namespace Frozen

variable {I J : Type} [Fintype I] [Fintype J]
  {w : V 4 → E → F} {U : (ESU → E) → ESU → F}
  (h : Frozen w U)

section
variable [Period] [BaseAPI] [LocalPWAPI]
  (e : F ≃ₗ[ℝ] (J → ℝ))

include h in
/-- Fourier transform of the homogeneous part. -/
theorem divergence [FiniteDimensional ℝ E] {f} (hp : Per f) (hm : Melds w f) :
    Pack.cf e (U f) = Pack.cf e (fun p => cold U (f p)) +
      ∑ i, frameOp i (Pack.cf e (fun p => w (leg i) (f p))) := by
  obtain ⟨a, b, t, match_eq⟩ := hm
  let L (i) : E →L[ℝ] (J → ℂ) := Pack.asCLM ((Pack.enc e).comp (h.lin (leg i)).mk')
  have tw i : Twin univ (fun p => L i (f p)) (fun p => L i (a p)) (fun p => L i (b p)) :=
    t.comp (L i).contDiff
  have wall p (hzp : ESU.z p = 0) :
      ∑ i, Ederiv i ESU.z p • L i (a p) = ∑ i, Ederiv i ESU.z p • L i (b p) := by
    have transform (x) :
        ∑ i, Ederiv i ESU.z p • L i x = Pack.enc e (w (Ed ESU.z p) x) := by
      simp only [← h.sum_leg x (Ed ESU.z p), map_sum, map_smul]
      rfl
    rw [transform, transform, match_eq p hzp]
  simp only [Pack.cf_def e]
  change _ = _ + ∑ i, frameOp i (coeff (fun p => L i (f p)))
  rw [← coeff_div_pw tw (fun i => hp.map (L i)) wall, ← map_add]
  apply coeff_congr
  filter_upwards [ae_offwall] with p hzp
  have cf : CmAt ESU 1 f p :=
    (t.pw.cmAt ⟨by rw [interior_univ]; trivial, hzp⟩).of_le (by decide)
  simp only [h.expand, map_add, map_sum, Pi.add_apply, Ederiv, frD_clm _ cf]
  rfl

include h in
public theorem coldOp_cf (d : E ≃ₗ[ℝ] (I → ℝ)) {z : (Fin 4 → ℂ) → Matrix J I ℂ}
    (hmat : ∀ ξ, Pack.matrix d e (w ξ) = z (Icon.cx ξ))
    {f} (hp : Per f) (hm : Melds w f) :
    coldOp d e U z (Pack.cf d f) = Pack.cf e (U f) := by
  have hf : MemLp f 2 cylVol := by
    obtain ⟨_, _, t, _⟩ := hm
    exact t.pw.memLp_cyl
  have := d.symm.finiteDimensional
  rw [coldOp, MatOp.add_ap, MatOp.sum_ap, h.divergence e hp hm,
    Pack.constOp_cf d e h.cold_lin hf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hmat, (rowFin_frameOp i).mul_ap, Pack.constOp_cf d e (h.lin _) hf]

end

end Frozen

variable {I J : Type} [Fintype I] [Fintype J]
variable (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
  (U : (ESU → E) → ESU → F)
  (z : (Fin 4 → ℂ) → Matrix J I ℂ)

public theorem station_const [StationAPI] (M : Matrix J I ℂ) :
    Station 0 (matrixOp fun _ => M) :=
  station_matrixOp (f := fun _ => M) (fun _ _ => cm_const)

public theorem station_coldOp [StationAPI] : Station 1 (coldOp d e U z) := by
  unfold coldOp
  refine ((station_const _).mono zero_le_one).add (.sum fun i _ => ?_)
  exact ((station_frameOp i).mul (station_const _)).mono (add_zero (1 : ℝ)).le

/-! ## Principal symbol -/

section
open scoped Extensions.Matrix

variable [SymbolAPI] [RoughAPI] [HPeriod]
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

theorem principal_const (M : Matrix J I ℂ) :
    Principal .base 1 0 (matrixOp fun _ => M) (fun _ _ => M) :=
  (Coeff.const_std M).principal_matrixOp

theorem principal_coldTerm (i : Fin 4) (M : Matrix J I ℂ) :
    Principal .base 1 1 (frameOp i ⊚ matrixOp fun _ => M)
      (fun _ p => (Complex.I * p i) • M) := by
  classical
  have h := (principal_frameOp .base i).mul (principal_const M)
  simp only [mul_one, add_zero, Matrix.smul_mul, Matrix.one_mul] at h
  exact h

public theorem principal_coldOp (hz : IsLinearMap ℂ z) :
    Principal .base 1 1 (coldOp d e U z) (fun _ p => Complex.I • z (Icon.cx p)) := by
  let M := Pack.matrix d e (cold U)
  have h₀ : Principal .base 1 1 (matrixOp fun _ => M) 0 := by
    apply Smooth.principal_zero
    rw [sub_self]
    exact (principal_const M).smooth
  let T : Hy (Fin 4 → COp I J) :=
    fun i => frameOp i ⊚ matrixOp (fun _ => z (Icon.cx (leg i)))
  let a : Fin 4 → FSym I J := fun i _ p => (Complex.I * p i) • z (Icon.cx (leg i))
  have h := h₀.add (Principal.sum (T := T) (a := a) (s := Finset.univ)
    (fun _ _ => principal_coldTerm _ _))
  have ha : 0 + ∑ i, a i = (fun _ p => Complex.I • z (Icon.cx p)) := by
    funext _ p
    let L := hz.mk'
    simp only [a, zero_add, Finset.sum_apply]
    change ∑ i, (Complex.I * p i) • L _ = Complex.I • L _
    simp only [mul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum]
    congr 2
    funext i
    simp [Icon.cx, leg, Pi.single_apply, apply_ite Complex.ofReal]
  unfold coldOp
  rw [ha] at h
  exact h

end

/-! ## Coupling of the two systems

Insert Lorentz coefficients into the Lorentz component of the
tractor-algebra coefficients; project back. The projected exterior
derivative is obtained by conjugating the tractor one this way.
More precisely, at the insertion we have an off-diagonal coupling
`spill`; at the projection another off-diagonal coupling `back`.
This implies that the square of the projected exterior derivative is
a zeroth-order operator given by `back ∘ spill`.
-/

@[expose] public section

export Icon (lift1 lift2)

def in₀ : LorAlg →ₗ[ℝ] TAlg := IsLinearMap.mk' (fun x => (0, 0, 0, x)) (by poly_fam)
def out₀ : TAlg →ₗ[ℝ] LorAlg := IsLinearMap.mk' TAlg.γ (by poly_fam)

def in₁ := lift1 in₀
def in₂ := lift2 in₀
def out₁ := lift1 out₀
def out₂ := lift2 out₀

theorem out_in₀ (x) : out₀ (in₀ x) = x := rfl
theorem out_in₁ (x) : out₁ (in₁ x) = x := rfl
theorem out_in₂ (x) : out₂ (in₂ x) = x := rfl

def edgeA₀ : TAlg →ₗ[ℝ] Frm TAlg :=
  IsLinearMap.mk' (fun x i => TAlg.br (ESU.A₀ i) x) (by poly_fam)

def edgeA₁ : Frm TAlg →ₗ[ℝ] Two TAlg :=
  IsLinearMap.mk' (w11 TAlg.br ESU.A₀) (by poly_fam)

def edgeA₂ : Two TAlg →ₗ[ℝ] Tri TAlg :=
  IsLinearMap.mk' (w12 TAlg.br ESU.A₀) (by poly_fam)

def edgeC₀ : LorAlg →ₗ[ℝ] Frm LorAlg :=
  IsLinearMap.mk' (fun x i => TAlg.op (ESU.A₀ i) x) (by poly_fam)

def edgeC₁ : Frm LorAlg →ₗ[ℝ] Two LorAlg :=
  IsLinearMap.mk' (w11 TAlg.op ESU.A₀) (by poly_fam)

def edgeC₂ : Two LorAlg →ₗ[ℝ] Tri LorAlg :=
  IsLinearMap.mk' (w12 TAlg.op ESU.A₀) (by poly_fam)

def leak {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : E →ₗ[ℝ] H) (j : F →ₗ[ℝ] G) (a : H →ₗ[ℝ] G) (b : E →ₗ[ℝ] F) : E →ₗ[ℝ] G :=
  a ∘ₗ i - j ∘ₗ b

private theorem spill_algebra {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : E →ₗ[ℝ] H) (j : F →ₗ[ℝ] G) (a : H →ₗ[ℝ] G) (b : E →ₗ[ℝ] F)
    (x : E) (y) (z) (h : z = j y) :
    z + a (i x) = j (y + b x) + leak i j a b x := by
  change _ = _ + (a (i x) - j (b x))
  rw [map_add, add_assoc, add_sub_cancel, h]

private theorem leak_out {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : E →ₗ[ℝ] H) (j : F →ₗ[ℝ] G) (a : H →ₗ[ℝ] G) (b : E →ₗ[ℝ] F)
    (p : G →ₗ[ℝ] F) (hp : ∀ x, p (a (i x)) = b x) (hj : ∀ y, p (j y) = y) (x) :
    p (leak i j a b x) = 0 := by
  change p (a (i x) - j (b x)) = _
  rw [map_sub, hj, hp, sub_self]

private theorem leak_in {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : E →ₗ[ℝ] H) (j : G →ₗ[ℝ] F) (a : H →ₗ[ℝ] G) (b : E →ₗ[ℝ] F)
    (p : H →ₗ[ℝ] E) (hj : ∀ x, j (a (i x)) = b x) (hp : ∀ y, p (i y) = y) (x) :
    leak p j b a (i x) = 0 := by
  change b (p (i x)) - j (a (i x)) = _
  rw [hj, hp, sub_self]

def spill₀ := leak in₀ in₁ edgeA₀ edgeC₀
def spill₁ := leak in₁ in₂ edgeA₁ edgeC₁
def spill₂ := leak in₂ in₁ edgeA₂ edgeC₂

def back₀ := leak out₀ out₁ edgeC₀ edgeA₀
def back₁ := leak out₁ out₂ edgeC₁ edgeA₁
def back₂ := leak out₂ out₁ edgeC₂ edgeA₂

end

theorem project_br (i x) : out₀ ((ESU.A₀ i).br (in₀ x)) = (ESU.A₀ i).op x := by
  have hz (v : V 4) : skew v 0 = 0 := (plin% (skew v)).map_zero
  let a := ESU.A₀ i
  change a.γ.br x - skew a.p 0 - skew a.e 0 = a.γ.br x - (0 : ℝ) • x
  rw [hz, hz, zero_smul, sub_zero]

theorem project_edge₀ (x) : out₁ (edgeA₀ (in₀ x)) = edgeC₀ x := funext fun i => project_br i x

theorem project_edge₁ (x) : out₂ (edgeA₁ (in₁ x)) = edgeC₁ x := by
  change lift2 out₀ (two (fun i j => (ESU.A₀ i).br (in₀ (x j)) - (ESU.A₀ j).br (in₀ (x i)))) = _
  simp only [Icon.lift2_two, map_sub, project_br]
  rfl

theorem project_edge₂ (x) : out₁ (edgeA₂ (in₂ x)) = edgeC₂ x := by
  change (fun i => out₀ (w12 TAlg.br ESU.A₀ (map₂ in₀ x) i)) = _
  simp only [w12, cyc, FormCalc.get_map in₀.isLinear]
  rw [FormCalc.tri_map]
  simp only [map_add, project_br]
  rfl

public theorem out_spill₀ (x) : out₁ (spill₀ x) = 0 :=
  leak_out in₀ in₁ edgeA₀ edgeC₀ out₁ project_edge₀ out_in₁ x

public theorem back₀_in (x) : back₀ (in₀ x) = 0 :=
  leak_in in₀ out₁ edgeA₀ edgeC₀ out₀ project_edge₀ out_in₀ x

public theorem out_spill₁ (x) : out₂ (spill₁ x) = 0 :=
  leak_out in₁ in₂ edgeA₁ edgeC₁ out₂ project_edge₁ out_in₂ x

public theorem back₁_in (x) : back₁ (in₁ x) = 0 :=
  leak_in in₁ out₂ edgeA₁ edgeC₁ out₁ project_edge₁ out_in₁ x

public theorem out_spill₂ (x) : out₁ (spill₂ x) = 0 :=
  leak_out in₂ in₁ edgeA₂ edgeC₂ out₁ project_edge₂ out_in₁ x

public theorem back₂_in (x) : back₂ (in₂ x) = 0 :=
  leak_in in₂ out₁ edgeA₂ edgeC₂ out₂ project_edge₂ out_in₂ x

section
variable [GeoExterior]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem Ed₁_lift (L : E →ₗ[ℝ] F) {f p} (hf : CmAt ESU 1 f p) :
    Ed₁ (lift1 L ∘ f) p = lift2 L (Ed₁ f p) :=
  Ed₁_linear L.isLinear hf
end

theorem connDiff₀_eq (f p) : connDiff₀ f p = Ed f p + edgeA₀ (f p) := rfl

theorem highDiff₀_eq (f p) : highDiff₀ f p = Ed f p + edgeC₀ (f p) := rfl

theorem connDiff_eq (f p) : connDiff f p = Ed₁ f p + edgeA₁ (f p) := rfl

theorem highDiff_eq (f p) : highDiff f p = Ed₁ f p + edgeC₁ (f p) := rfl

theorem connDiff₂_eq (f p) : connDiff₂ f p = Ed₂ f p + edgeA₂ (f p) := rfl

theorem highDiff₂_eq (f p) : highDiff₂ f p = Ed₂ f p + edgeC₂ (f p) := rfl

section
variable [GeoExterior]

public theorem connDiff₀_in₀ {f : ESU → LorAlg} {p} (hf : CmAt ESU 1 f p) :
    connDiff₀ (in₀ ∘ f) p = in₁ (highDiff₀ f p) + spill₀ (f p) := by
  rw [highDiff₀_eq, connDiff₀_eq, Function.comp_apply]
  exact spill_algebra in₀ in₁ edgeA₀ edgeC₀ (f p)
    (Ed f p) (Ed (in₀ ∘ f) p) (Ed_linear in₀.isLinear hf)

public theorem connDiff_in₁ {f : ESU → Frm LorAlg} {p} (hf : CmAt ESU 1 f p) :
    connDiff (in₁ ∘ f) p = in₂ (highDiff f p) + spill₁ (f p) := by
  rw [highDiff_eq, connDiff_eq, Function.comp_apply]
  exact spill_algebra in₁ in₂ edgeA₁ edgeC₁ (f p)
    (Ed₁ f p) (Ed₁ (in₁ ∘ f) p) (Ed₁_lift in₀ hf)

public theorem connDiff₂_in₂ {f : ESU → Two LorAlg} {p} (hf : CmAt ESU 1 f p) :
    connDiff₂ (in₂ ∘ f) p = in₁ (highDiff₂ f p) + spill₂ (f p) := by
  rw [highDiff₂_eq, connDiff₂_eq, Function.comp_apply]
  exact spill_algebra in₂ in₁ edgeA₂ edgeC₂ (f p)
    (Ed₂ f p) (Ed₂ (in₂ ∘ f) p) (Ed₂_linear in₀.isLinear hf)

public theorem highDiff₀_out₀ {f : ESU → TAlg} {p} (hf : CmAt ESU 1 f p) :
    highDiff₀ (out₀ ∘ f) p = out₁ (connDiff₀ f p) + back₀ (f p) := by
  rw [highDiff₀_eq, connDiff₀_eq, Function.comp_apply]
  exact spill_algebra out₀ out₁ edgeC₀ edgeA₀ (f p)
    (Ed f p) (Ed (out₀ ∘ f) p) (Ed_linear out₀.isLinear hf)

public theorem highDiff_out₁ {f : ESU → Frm TAlg} {p} (hf : CmAt ESU 1 f p) :
    highDiff (out₁ ∘ f) p = out₂ (connDiff f p) + back₁ (f p) := by
  rw [highDiff_eq, connDiff_eq, Function.comp_apply]
  exact spill_algebra out₁ out₂ edgeC₁ edgeA₁ (f p)
    (Ed₁ f p) (Ed₁ (out₁ ∘ f) p) (Ed₁_lift out₀ hf)

public theorem highDiff₂_out₂ {f : ESU → Two TAlg} {p} (hf : CmAt ESU 1 f p) :
    highDiff₂ (out₂ ∘ f) p = out₁ (connDiff₂ f p) + back₂ (f p) := by
  rw [highDiff₂_eq, connDiff₂_eq, Function.comp_apply]
  exact spill_algebra out₂ out₁ edgeC₂ edgeA₂ (f p)
    (Ed₂ f p) (Ed₂ (out₂ ∘ f) p) (Ed₂_linear out₀.isLinear hf)

variable [IconAPI]

public theorem curvature₀ {f p} (hf : CmAt ESU 2 f p) :
    highDiff (highDiff₀ f) p = back₁ (spill₀ (f p)) := by
  have hi := post_lin in₀ hf
  have he : highDiff₀ f =ᶠ[𝓝 p] out₁ ∘ connDiff₀ (in₀ ∘ f) := by
    filter_upwards [hf.eventually ESU.reg (by decide)] with q hq
    rw [Function.comp_apply, connDiff₀_in₀ (hq.of_le (by decide)), map_add, out_in₁,
      out_spill₀, add_zero]
  rw [frozen_highDiff.congr he, highDiff_out₁ (frozen_connDiff₀.cmAt hi),
    connDiff_connDiff₀ hi, map_zero, zero_add, connDiff₀_in₀ (hf.of_le (by decide)),
    map_add, back₁_in, zero_add]

public theorem curvature₁ {f p} (hf : CmAt ESU 2 f p) :
    highDiff₂ (highDiff f) p = back₂ (spill₁ (f p)) := by
  have hi := post_lin in₁ hf
  have he : highDiff f =ᶠ[𝓝 p] out₂ ∘ connDiff (in₁ ∘ f) := by
    filter_upwards [hf.eventually ESU.reg (by decide)] with q hq
    rw [Function.comp_apply, connDiff_in₁ (hq.of_le (by decide)), map_add, out_in₂,
      out_spill₁, add_zero]
  rw [frozen_highDiff₂.congr he, highDiff₂_out₂ (frozen_connDiff.cmAt hi),
    connDiff₂_connDiff hi, map_zero, zero_add, connDiff_in₁ (hf.of_le (by decide)),
    map_add, back₂_in, zero_add]

public theorem highCurv₀_eq (x) : highCurv₀ x = back₁ (spill₀ x) :=
  curvature₀ cmAt_const

public theorem highCurv₁_eq (x) : highCurv₁ x = back₂ (spill₁ x) :=
  curvature₁ cmAt_const

end

/-! ## Parallel trivialization -/

open ESU

public theorem post_family [FiniteDimensional ℝ E] {m} {M : Mfd m} {k} {L : M → E → F}
    (lin : ∀ p, IsLinearMap ℝ (L p))
    {p} (h : ∀ x, CmAt M k (fun q => L q x) p) {f} (hf : CmAt M k f p) :
    CmAt M k (fun q => L q (f q)) p := by
  let d := (Module.finBasis ℝ E).equivFun
  have he : (fun q => L q (f q)) = fun q => ∑ i, d (f q) i • L q (Pack.vector d i) := by
    funext q
    let u := IsLinearMap.mk' _ (lin q)
    change u (f q) = _
    conv_lhs => rw [← Pack.sum_vector d (f q), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul u _ _
  rw [he]
  have hco : CmAt M k (d ∘ f) p := post_lin d.toLinearMap hf
  exact .sum fun i _ => (hco.apply i).smul (h _)

@[expose] public section

/-- Smooth fiber operators. -/
def Silk (L : ESU → E →ₗ[ℝ] F) : Prop := ∀ x, Cm ESU ∞ (fun p => L p x)

/-- Apply a family of linear operators. -/
def onField (L : ESU → E →ₗ[ℝ] F) (f : ESU → E) (p : ESU) : F := L p (f p)

namespace Silk
variable {L : ESU → E →ₗ[ℝ] F}

theorem cmAt [FiniteDimensional ℝ E] (h : Silk L) {k} (hk : k ≤ ∞)
    {f p} (hf : CmAt ESU k f p) : CmAt ESU k (onField L f) p :=
  post_family (fun q => (L q).isLinear) (fun x => (h x p).of_le hk) hf

theorem cm [FiniteDimensional ℝ E] (h : Silk L) {f} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (onField L f) :=
  fun p => h.cmAt le_rfl (hf p)

theorem lift1 (h : Silk L) : Silk (fun p => Prim.lift1 (L p)) :=
  fun _ => cm_pi.mpr fun _ => h _

theorem lift2 (h : Silk L) : Silk (fun p => Prim.lift2 (L p)) :=
  fun _ => (cm_pi.mpr fun _ => h _).prodMk (cm_pi.mpr fun _ => h _)

theorem const (L : E →ₗ[ℝ] F) : Silk (fun _ => L) := fun _ => cm_const

theorem enacts [Period] [BaseAPI] (h : Silk L) (hp : Per L) :
    Enacts d e (onField L) (matrixOp fun p => Pack.matrix d e (L p)) :=
  .matrixOp d e (fun p => (L p).isLinear) (hp.map _) h

end Silk

theorem on_eq {L M : ESU → E →ₗ[ℝ] F} {f g}
    (h : ∀ p, L p (f p) = M p (g p)) : onField L f = onField M g :=
  funext h

/-- Map a commutative square to one-forms. -/
theorem square1 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : E →ₗ[ℝ] F} {M : F →ₗ[ℝ] G} {R : E →ₗ[ℝ] H} {S : H →ₗ[ℝ] G}
    (h : ∀ x, M (L x) = S (R x)) (y) :
    lift1 M (lift1 L y) = lift1 S (lift1 R y) := funext fun _ => h _

theorem square2 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : E →ₗ[ℝ] F} {M : F →ₗ[ℝ] G} {R : E →ₗ[ℝ] H} {S : H →ₗ[ℝ] G}
    (h : ∀ x, M (L x) = S (R x)) (y) :
    lift2 M (lift2 L y) = lift2 S (lift2 R y) :=
  Prod.ext (funext fun _ => h _) (funext fun _ => h _)

/-! ### Stabilizer projection on forms -/

section
variable [StabilizerAPI] [GeoExterior]

def pr₀ (p) := IsLinearMap.mk' _ (StabilizerAPI.projectAlg_lin p)
def pr₁ (p) := lift1 (pr₀ p)
def pr₂ (p) := lift2 (pr₀ p)

theorem silk_pr₀ : Silk pr₀ :=
  fun _ => (cm_I₀.prodMk cm_const).postcomp StabilizerAPI.projectAlg_smooth

theorem silk_pr₁ : Silk pr₁ := silk_pr₀.lift1
theorem silk_pr₂ : Silk pr₂ := silk_pr₀.lift2

variable [BaseAPI] [Period]

theorem enacts_pr₀ : Enacts Pack.alg Pack.alg (onField pr₀) project₀Op :=
  silk_pr₀.enacts Pack.alg Pack.alg (fun _ => rfl)

theorem enacts_pr₁ :
    Enacts (Pack.one Pack.alg) (Pack.one Pack.alg) (onField pr₁) project₁Op :=
  silk_pr₁.enacts (Pack.one Pack.alg) (Pack.one Pack.alg) (fun _ => rfl)

theorem enacts_pr₂ :
    Enacts (Pack.two Pack.alg) (Pack.two Pack.alg) (onField pr₂) project₂Op :=
  silk_pr₂.enacts (Pack.two Pack.alg) (Pack.two Pack.alg) (fun _ => rfl)

end

/-! ### Dressing and undressing -/

variable [GeoCart]

def bare₀ (p) := (ESU.par p).toLinearMap
def dress₀ (p) := (ESU.par p).symm.toLinearMap
def bare₁ (p) := lift1 (bare₀ p)
def dress₁ (p) := lift1 (dress₀ p)
def bare₂ (p) := lift2 (bare₀ p)
def dress₂ (p) := lift2 (dress₀ p)

theorem silk_bare₀ : Silk bare₀ := cm_par
theorem silk_bare₁ : Silk bare₁ := silk_bare₀.lift1
theorem silk_bare₂ : Silk bare₂ := silk_bare₀.lift2

theorem silk_dress₀ : Silk dress₀ := cm_par_symm
theorem silk_dress₁ : Silk dress₁ := silk_dress₀.lift1
theorem silk_dress₂ : Silk dress₂ := silk_dress₀.lift2

theorem bare_dress₀ (p u) : bare₀ p (dress₀ p u) = u :=
  (ESU.par p).apply_symm_apply u

theorem bare_dress₁ (p u) : bare₁ p (dress₁ p u) = u :=
  funext fun _ => bare_dress₀ p _

theorem bare_dress₂ (p u) : bare₂ p (dress₂ p u) = u :=
  Prod.ext (funext fun _ => bare_dress₀ p _) (funext fun _ => bare_dress₀ p _)

theorem dress_bare₀ (p u) : dress₀ p (bare₀ p u) = u :=
  (ESU.par p).symm_apply_apply u

theorem dress_bare₁ (p u) : dress₁ p (bare₁ p u) = u :=
  funext fun _ => dress_bare₀ p _

theorem dress_bare₂ (p u) : dress₂ p (bare₂ p u) = u :=
  Prod.ext (funext fun _ => dress_bare₀ p _) (funext fun _ => dress_bare₀ p _)

theorem inj_bare₀ (p) : Function.Injective (bare₀ p) :=
  Function.LeftInverse.injective (dress_bare₀ p)

theorem inj_bare₁ (p) : Function.Injective (bare₁ p) :=
  Function.LeftInverse.injective (dress_bare₁ p)

theorem inj_bare₂ (p) : Function.Injective (bare₂ p) :=
  Function.LeftInverse.injective (dress_bare₂ p)

theorem bare_connDiff₀ {f p} (hf : CmAt ESU 1 f p) :
    bare₁ p (connDiff₀ f p) = Ed (onField bare₀ f) p :=
  (funext (Ed_par hf)).symm

theorem bare_connDiff {f p} (hf : CmAt ESU 1 f p) :
    bare₂ p (connDiff f p) = Ed₁ (onField bare₁ f) p :=
  (Ed₁_par hf).symm

theorem bare_connDiff₂ {f p} (hf : CmAt ESU 1 f p) :
    bare₁ p (connDiff₂ f p) = Ed₂ (onField bare₂ f) p :=
  (funext (Ed₂_par hf)).symm

/-! ### The stabilizer projection is constant in parallel coordinates -/

private theorem par_skew (p J K) :
    ESU.par p (skewTractor J K) = skewTractor (parT p J) (parT p K) := by
  apply GeoCart.act_injective
  funext I
  obtain ⟨L, rfl⟩ := (parT p).surjective I
  rw [par_act, skewTractor_act, skewTractor_act, parT_dot, parT_dot,
    map_sub, map_smul, map_smul]

variable [StabilizerAPI]

theorem bare_pr₀ (p x) : bare₀ p (pr₀ p x) = pr₀ basePt (bare₀ p x) := by
  change ESU.par p (projectAlg p x) = projectAlg basePt (ESU.par p x)
  simp only [projectAlg, AtI.projectAlg, map_sub, par_skew, parT_I₀, par_act_I₀]

theorem bare_pr₁ (p x) : bare₁ p (pr₁ p x) = pr₁ basePt (bare₁ p x) :=
  square1 (bare_pr₀ p) x

theorem bare_pr₂ (p x) : bare₂ p (pr₂ p x) = pr₂ basePt (bare₂ p x) :=
  square2 (bare_pr₀ p) x

variable [GeoExterior]

theorem connDiff₀_pr {f p} (hf : CmAt ESU 1 f p) :
    connDiff₀ (onField pr₀ f) p = pr₁ p (connDiff₀ f p) := by
  have he : onField bare₀ (onField pr₀ f) = pr₀ basePt ∘ onField bare₀ f :=
    funext fun _ => bare_pr₀ ..
  apply inj_bare₁ p
  rw [bare_pr₁, bare_connDiff₀ hf, bare_connDiff₀ (silk_pr₀.cmAt (by decide) hf), he]
  exact Ed_linear (pr₀ _).isLinear (silk_bare₀.cmAt (by decide) hf)

theorem connDiff_pr {f p} (hf : CmAt ESU 1 f p) :
    connDiff (onField pr₁ f) p = pr₂ p (connDiff f p) := by
  have he : onField bare₁ (onField pr₁ f) = pr₁ basePt ∘ onField bare₁ f :=
    funext fun _ => bare_pr₁ ..
  apply inj_bare₂ p
  rw [bare_pr₂, bare_connDiff hf, bare_connDiff (silk_pr₁.cmAt (by decide) hf), he]
  exact Ed₁_lift (pr₀ basePt) (silk_bare₁.cmAt (by decide) hf)

end

/-! ## The driving adjoint -/

section

theorem drive_lin : IsLinearMap ℝ driveTri := by
  unfold driveTri
  poly_fam

theorem dot_drive (a b) :
    Pack.one Pack.alg a ⬝ᵥ Pack.one Pack.alg (driveTri b) = bias * w13 algPair a b := by
  rw [Pack.dot_one, w13, sum4_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [driveTri, map_smul, dotProduct_smul, dot_algWeight, smul_eq_mul]

variable [BaseAPI] [Period]

theorem integral_Ederiv_component {f : ESU → I → ℝ}
    (hp : Per f) (hf : Cm ESU ∞ f) (i j) :
    (∫ p, Ederiv i f p j ∂cylVol) = 0 := by
  classical
  let d := LinearEquiv.refl ℝ (I → ℝ)
  let g := Pack.enc d ∘ f
  have hg : Cm ESU ∞ g := hf.postcomp (Pack.contDiff_enc d)
  have hpg : Per g := hp.map _
  have hd : Cm ESU ∞ (Ederiv i g) := hg.frD ESU.isDFrame i le_rfl
  have hb := (frameOp_coeff_iff (memLp_cylVol hg.continuous)
    (memLp_cylVol hd.continuous) i).mp (coeff_Ederiv hpg (hg.of_le (by decide)) i).symm
    (fun _ => Pi.single j 1) (.const _) cm_const
  have he (p) : Ederiv i g p j = (Ederiv i f p j : ℂ) := by
    change frD ESU frame i (fun x => Pack.asCLM (Pack.enc d) (f x)) p j = _
    rw [frD_clm _ ((hf p).of_le (by decide))]
    exact Pack.enc_apply d _ _
  simpa [he, Ederiv, frD_const, integral_complex_ofReal] using hb

theorem integral_Ed₃ {f : ESU → Tri ℝ} (hp : Per f) (hf : Cm ESU ∞ f) :
    (∫ p, Ed₃ f p ∂cylVol) = 0 := by
  have hd (i) : Cm ESU ∞ (Ederiv i f) := hf.frD ESU.isDFrame i le_rfl
  simp only [Ed₃, d₃, Ed, sum4_eq]
  rw [integral_finsetSum]
  · simp only [integral_Ederiv_component hp hf, Finset.sum_const_zero]
  · intro i _
    exact (memLp_cylVol (p := 1) ((hd i).apply i).continuous).integrable le_rfl

omit [BaseAPI] [Period] in
theorem cont_dot [FiniteDimensional ℝ E] {a b : ESU → E}
    (ha : Cm ESU ∞ a) (hb : Cm ESU ∞ b) :
    Continuous (fun p => d (a p) ⬝ᵥ d (b p)) :=
  (d.toLinearMap.continuous_of_finiteDimensional.comp ha.continuous).dotProduct
    (d.toLinearMap.continuous_of_finiteDimensional.comp hb.continuous)

theorem pair_cf_values {a b : ESU → E} {c d' : ESU → F}
    (ha : Cm ESU ∞ a) (hb : Cm ESU ∞ b)
    (hc : Cm ESU ∞ c) (hd : Cm ESU ∞ d')
    {v : ESU → ℝ}
    (he : ∀ p, d (a p) ⬝ᵥ d (b p) - e (c p) ⬝ᵥ e (d' p) = v p)
    (hi : (∫ p, v p ∂cylVol) = 0) :
    pair (Pack.cf d a) (Pack.cf d b) = pair (Pack.cf e c) (Pack.cf e d') := by
  have := d.symm.finiteDimensional
  have := e.symm.finiteDimensional
  rw [Pack.pair_cf d (memLp_cylVol ha.continuous) (memLp_cylVol hb.continuous),
    Pack.pair_cf e (memLp_cylVol hc.continuous) (memLp_cylVol hd.continuous)]
  congr 1
  rw [← sub_eq_zero, ← integral_sub, funext he, hi]
  · exact (memLp_cylVol (p := 1) (cont_dot d ha hb)).integrable le_rfl
  · exact (memLp_cylVol (p := 1) (cont_dot e hc hd)).integrable le_rfl

omit [BaseAPI] [Period] in
theorem push_lin : IsLinearMap ℝ pushB := by poly_fam

variable [ExtOpAPI] [EulerLagrangeAPI]

theorem drive_pair {a b}
    (pa : Per a) (ha : Cm ESU ∞ a)
    (pb : Per b) (hb : Cm ESU ∞ b) :
    pair (Pack.cf (Pack.two Pack.alg) (connDiff a))
        (Pack.cf (Pack.two Pack.alg) (pushB ∘ b)) =
      pair (Pack.cf (Pack.one Pack.alg) a)
        (Pack.cf (Pack.one Pack.alg) (driveTri ∘ connDiff₂ b)) := by
  let m (p : ESU) := moment (a p) (b p)
  have hm : Cm ESU ∞ m :=
    (ha.prodMk hb).postcomp (p := fun x : Frm TAlg × Two TAlg => moment x.1 x.2) (by poly_fam)
  have pm : Per m := fun p => by simp only [m, pa p, pb p]
  refine pair_cf_values _ _ (first_connDiff.smooth ha) (hb.postcomp (cd_lin push_lin)) ha
    ((first_connDiff₂.smooth hb).postcomp (cd_lin drive_lin))
    (v := fun p => bias * Ed₃ m p) ?_ ?_
  · intro p
    rw [Function.comp_apply, Function.comp_apply, dot_pushB, dot_drive, ← mul_sub]
    exact congrArg (bias * ·) (EulerLagrangeAPI.Ed₃_moment
      ((ha p).of_le (by decide)) ((hb p).of_le (by decide))).symm
  · rw [integral_const_mul, integral_Ed₃ pm hm, mul_zero]

end

theorem transfer_dag [BaseAPI] [Period] {K : Type}
    {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {r : G ≃ₗ[ℝ] (K → ℝ)}
    {A T S a t s} (ha : Enacts d r a A) (ht : Enacts e r t T) (hs : Enacts e d s S)
    (he : ∀ {f g}, Per f → Cm ESU ∞ f → Per g → Cm ESU ∞ g →
      pair (Pack.cf r (a f)) (Pack.cf r (t g)) = pair (Pack.cf d f) (Pack.cf d (s g))) :
    A† ⊚ T = S := by
  refine Pack.cop_ext_pair e d fun g pg hg f pf hf => ?_
  have h₁ := Pack.swift_cf d pf hf
  have h₂ := Pack.swift_cf e pg hg
  rw [ha.rigid.dag.mul_ap ht.rigid h₂, ← ha.rigid.law h₁ (ht.rigid.ap h₂),
    ha.cf pf hf, ht.cf pg hg, hs.cf pg hg]
  exact he pf hf pg hg

public theorem driveAdjoint [BaseAPI] [StationAPI] [ExtOpAPI] [EulerLagrangeAPI] :
    DriveAdjointAPI where
  driveTri_linear := drive_lin
  dot_driveTri := dot_drive
  connDiffOp_dag_drive := by
    intro _
    have ha := first_connDiff.enacts
    have hb := first_connDiff₂.enacts
    rw [← matrixOp_const, ← matrixOp_const]
    exact transfer_dag ha
      (.const (Pack.two Pack.alg) (Pack.two Pack.alg) push_lin)
      ((Enacts.const (Pack.one Pack.alg) (Pack.one Pack.alg) drive_lin).comp hb)
      (fun pf hf pg hg => drive_pair pf hf pg hg)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Prim.driveAdjoint

/-! ## Exterior operator contract -/

section
variable [ReflectionAPI]
open Reflection Action.ReflectionAPI

public theorem turns_A₀ : Turns turnAlg 2 := turnAlg_unit.toTurns

public theorem turns_A₁ : Turns (turnOne turnAlg) 4 :=
  turnOne_turns turns_A₀

public theorem turns_A₂ : Turns (turnTwo turnAlg) 6 :=
  turnTwo_turns turns_A₀

public theorem turns_A₃ : Turns (turnTri turnAlg) 4 :=
  turnTri_turns turns_A₀

public theorem turns_C₀ : Turns turnLor 2 := turnLor_unit.toTurns

public theorem turns_C₁ : Turns (turnOne turnLor) 4 :=
  turnOne_turns turns_C₀

public theorem turns_C₂ : Turns (turnTwo turnLor) 6 :=
  turnTwo_turns turns_C₀

public theorem turns_C₃ : Turns (turnTri turnLor) 4 :=
  turnTri_turns turns_C₀

end

variable [BaseAPI] [StationAPI] [LocalPWAPI]

section
variable {d e U z} {w : V 4 → E → F}
  (h : Frozen w U)
  (hm : ∀ ξ, Pack.matrix d e (w ξ) = z (Icon.cx ξ))

include h hm

theorem Frozen.enacts [Period] : Enacts d e U (coldOp d e U z) := by
  have := d.symm.finiteDimensional
  exact
    { rigid := (station_coldOp ..).rigid
      per := fun hp _ => h.per hp
      smooth := fun _ hf => h.smooth hf
      cf := fun {f} hp hf => h.coldOp_cf e d hm hp
        ⟨f, f, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .of_forall hf,
          fun _ _ => .of_forall hf⟩, fun _ _ => rfl⟩ }

theorem Frozen.firstOp [SymbolAPI] [RoughAPI]
    (hlin : IsLinearMap ℂ z)
    {m n A B matchTrace} (ha : Turns A m) (hb : Turns B n)
    (ht : ∀ {f}, matchTrace f → Melds w f)
    (hs : ∀ (r : Reflection) {f p}, CmAt ESU 1 f (r.map p) →
      U (r.pull A f) p = r.pull B (U f) p) :
    FirstOp d e A B matchTrace w z U (coldOp d e U z) := by
  have := d.symm.finiteDimensional
  refine
    { cold_lin := h.cold_lin
      wedge_bil := h.bil
      expand := h.expand
      congr := h.congr
      add := h.add
      sub := h.sub
      smul := h.smul
      cmAt := h.cmAt (k := ∞)
      smooth := h.smooth
      pw := h.pw
      per := h.per
      station := station_coldOp d e U z
      principal := principal_coldOp d e U z hlin
      bar := (h.enacts hm).bar
      reflect := ?_
      cf := fun hp hf => h.coldOp_cf e d hm hp (ht hf)
      cf_smooth := (h.enacts hm).cf }
  intro _ r
  have he := h.enacts hm
  exact (he.comp (.turnOp d ha r)).transfer ((Enacts.turnOp e hb r).comp he)
    (fun _ _ hf => funext fun _ => hs r ((hf _).of_le (by decide)))

end

variable [SymbolAPI] [RoughAPI] [GeoExterior] [ReflectionAPI] [IconAPI]

open Reflection

theorem first_connDiff₀_aux :
    FirstOp Pack.alg (Pack.one Pack.alg)
      turnAlg (turnOne turnAlg)
      (Mends₀ univ) Icon.w₀ wedge₀ connDiff₀ connDiff₀Op :=
  frozen_connDiff₀.firstOp (Icon.pack Pack.alg).w₀_mat (Icon.mat _).wedge₀_lin
    turns_A₀ turns_A₁ melds₀ connDiff₀_reflect

theorem first_connDiff_aux :
    FirstOp (Pack.one Pack.alg) (Pack.two Pack.alg)
      (turnOne turnAlg) (turnTwo turnAlg)
      (Mends₁ univ) Icon.w₁ wedge₁ connDiff connDiffOp :=
  frozen_connDiff.firstOp (Icon.pack Pack.alg).w₁_mat (Icon.mat _).wedge₁_lin
    turns_A₁ turns_A₂ melds₁ connDiff_reflect

theorem first_connDiff₂_aux :
    FirstOp (Pack.two Pack.alg) (Pack.one Pack.alg)
      (turnTwo turnAlg) (turnTri turnAlg)
      (Mends₂ univ) Icon.w₂ wedge₂ connDiff₂ connDiff₂Op :=
  frozen_connDiff₂.firstOp (Icon.pack Pack.alg).w₂_mat (Icon.mat _).wedge₂_lin
    turns_A₂ turns_A₃ melds₂ connDiff₂_reflect

theorem first_highDiff₀_aux :
    FirstOp Pack.lor (Pack.one Pack.lor)
      turnLor (turnOne turnLor)
      (Mends₀ univ) Icon.w₀ wedge₀ highDiff₀ highDiff₀Op :=
  frozen_highDiff₀.firstOp (Icon.pack Pack.lor).w₀_mat (Icon.mat _).wedge₀_lin
    turns_C₀ turns_C₁ melds₀ highDiff₀_reflect

theorem first_highDiff_aux :
    FirstOp (Pack.one Pack.lor) (Pack.two Pack.lor)
      (turnOne turnLor) (turnTwo turnLor)
      (Mends₁ univ) Icon.w₁ wedge₁ highDiff highDiffOp :=
  frozen_highDiff.firstOp (Icon.pack Pack.lor).w₁_mat (Icon.mat _).wedge₁_lin
    turns_C₁ turns_C₂ melds₁ highDiff_reflect

theorem first_highDiff₂_aux :
    FirstOp (Pack.two Pack.lor) (Pack.one Pack.lor)
      (turnTwo turnLor) (turnTri turnLor)
      (Mends₂ univ) Icon.w₂ wedge₂ highDiff₂ highDiff₂Op :=
  frozen_highDiff₂.firstOp (Icon.pack Pack.lor).w₂_mat (Icon.mat _).wedge₂_lin
    turns_C₂ turns_C₃ melds₂ highDiff₂_reflect

theorem first_connGrad_aux :
    FirstOp (Pack.one Pack.alg) (Pack.one (Pack.one Pack.alg))
      (turnOne turnAlg) (turnOne (turnOne turnAlg))
      (Mends₀ univ) Icon.w₀ wedge₀ connGrad connGradOp :=
  frozen_connGrad.firstOp (Icon.pack (Pack.one Pack.alg)).w₀_mat (Icon.mat _).wedge₀_lin
    turns_A₁ (ReflectionAPI.turnOne_turns turns_A₁) melds₀ connGrad_reflect

variable [GeoCart] [StabilizerAPI]

public theorem exterior : ExtOpAPI := by
  have ha := first_connDiff₀_aux
  have hb := first_connDiff_aux
  have hc := first_connDiff₂_aux
  have hd := first_highDiff₀_aux
  have he := first_highDiff_aux
  have hf := first_highDiff₂_aux
  have hl : IsLinearMap ℝ highCurv₀ := by
    rw [funext highCurv₀_eq]
    exact (back₁ ∘ₗ spill₀).isLinear
  have hk : IsLinearMap ℝ highCurv₁ := by
    rw [funext highCurv₁_eq]
    exact (back₂ ∘ₗ spill₁).isLinear
  exact
    { first_connDiff₀ := ha
      first_connDiff := hb
      first_connDiff₂ := hc
      first_highDiff₀ := hd
      first_highDiff := he
      first_highDiff₂ := hf
      first_connGrad := first_connGrad_aux
      connDiff_sq₀ := (hb.enacts.comp ha.enacts).transfer (.zero _ _)
        (fun _ _ h => funext fun p => connDiff_connDiff₀ ((h p).of_le (by decide)))
      connDiff_sq₁ := (hc.enacts.comp hb.enacts).transfer (.zero _ _)
        (fun _ _ h => funext fun p => connDiff₂_connDiff ((h p).of_le (by decide)))
      highCurv₀_lin := hl
      highCurv₁_lin := hk
      highDiff_highDiff₀ h := (curvature₀ h).trans (highCurv₀_eq _).symm
      highDiff₂_highDiff h := (curvature₁ h).trans (highCurv₁_eq _).symm
      highDiff_sq₀ := (he.enacts.comp hd.enacts).transfer (.const _ _ hl)
        (fun _ _ h => funext fun p =>
          (curvature₀ ((h p).of_le (by decide))).trans (highCurv₀_eq _).symm)
      highDiff_sq₁ := (hf.enacts.comp he.enacts).transfer (.const _ _ hk)
        (fun _ _ h => funext fun p =>
          (curvature₁ ((h p).of_le (by decide))).trans (highCurv₁_eq _).symm)
      connDiff₀_project₀ := connDiff₀_pr
      connDiff_project₁ := connDiff_pr
      connDiff₀_project₀_op := (ha.enacts.comp enacts_pr₀).transfer (enacts_pr₁.comp ha.enacts)
          (fun _ _ h => funext fun p => connDiff₀_pr ((h p).of_le (by decide)))
      connDiff_project₁_op := (hb.enacts.comp enacts_pr₁).transfer (enacts_pr₂.comp hb.enacts)
          (fun _ _ h => funext fun p => connDiff_pr ((h p).of_le (by decide))) }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Prim.exterior

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim
