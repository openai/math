module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PotentialsOfIncidentPortFields
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.LinearAlgebra.CrossProduct.Adjugate


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Incident

open Analysis.AsymptoticField Slot Set
open Real (exp)
open Function (uncurry)
open scoped Matrix Matrix.Norms.Elementwise FastCol

/-!
## Unit-scale cut-off port potentials
-/

/-- Direction cap of width r. -/
abbrev dirs {X : Type} [Norm X] (r : ℝ) := {x : X | ‖x‖ ≤ r}

section
variable [Scale]

private theorem bump_one {x : AsymptoticVector3} (hx : ‖x‖ < 1) : bump x = 1 :=
  rCut_one_of_lt (norm_one) hx

private theorem bump_zero {x : AsymptoticVector3} (hx : 1 < ‖x‖) : bump x = 0 :=
  rCut_zero_norm (by trop []) zero_lt_one norm_one hx

private theorem regular_bump : Regular bump := regular_rCut _ _

variable {d : ℕ}

private def inside (p : Col (VJet d) × AsymptoticVector3) := bump p.2 * VJet.cpotential p.1 p.2

private def outside (p : Col (VJet d) × AsymptoticVector3) :=
  (1 - bump p.2) * VJet.couterPotential p.1 p.2

variable {p : Col (VJet d) × AsymptoticVector3}

private theorem inside_zero (hp : 1 < ‖p.2‖) : inside p = 0 := by
  rw [inside, bump_zero hp, zero_mul]

private theorem outside_zero (hp : ‖p.2‖ < 1) : outside p = 0 := by
  rw [outside, bump_one hp, sub_self, zero_mul]

variable [VJet.ColPotential]

private theorem regular_inside : Regular (inside (d := d)) :=
  (regular_bump.after (by fun_prop)).mul (VJet.regular_cpotential d)

private theorem regular_outside : Regular (outside (d := d)) := by
  let s : Set (Col (VJet d) × AsymptoticVector3) := Prod.snd ⁻¹' Metric.ball 0 1
  let t : Set (Col (VJet d) × AsymptoticVector3) := Prod.snd ⁻¹' {0}ᶜ
  have hs : RegularOn outside s :=
    (RegularOn.const _).congr fun _ hp => outside_zero (mem_ball_zero_iff.mp hp)
  have ht : RegularOn outside t :=
    ((RegularOn.const _).sub (regular_bump.after (by fun_prop))).mul
      (VJet.regularOn_couterPotential d)
  apply (hs.union ht ((OpenRep.ball _ _).preimage NearlyInternalOn.id.snd)
    ((OpenRep.compl_singleton _).preimage NearlyInternalOn.id.snd)).mono
  intro p _
  by_cases h : p.2 = 0
  · left
    simp [s, h]
  · exact Or.inr h

-- Cost A also buys jets at unit position width.
-- For the exterior it buys position width up to the distance to center.
variable {j : Col (VJet d)} {A : ℝ}

omit [VJet.ColPotential] in
private theorem jet_bump (x : AsymptoticVector3) :
    JetBound (dirs A ×ˢ dirs (max 1 ‖x‖)) (fun p => bump p.2) (j, x) 1 := by
  suffices h : JetBound (dirs (max 1 ‖x‖)) bump x 1 from
    h.comp_snd (p := (j, x)) fun _ h => h.2
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [max_eq_left hx]
    exact cjet_rCut (by trop []) zero_lt_one norm_one _
  · apply (JetBound.zero zero_le_one).congr
    exact (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun _ hy => bump_zero hy

private theorem jet_inside (hj : ‖j‖ ≤ A) (x : AsymptoticVector3) :
    JetBound (dirs A ×ˢ dirs 1) inside (j, x) A := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have b := jet_bump (A := A) (j := j) x
    rw [max_eq_left hx] at b
    refine (b.mul_one_left (VJet.cjet_cpotential_joint hj (max_le le_rfl hx))).mono ?_
    rw [one_pow, mul_one]
  · refine (JetBound.zero ((norm_nonneg _).trans hj)).congr ?_
    exact (continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun _ hy => inside_zero hy

private theorem jet_outside (hj : ‖j‖ ≤ A) (x : AsymptoticVector3) :
    JetBound (dirs A ×ˢ dirs (max 1 ‖x‖)) outside (j, x) A := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hj
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · refine (JetBound.zero hA).congr ?_
    exact (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hx)).mono
      fun _ hy => outside_zero hy
  have b := jet_bump (A := A) (j := j) x
  rw [max_eq_right hx] at b ⊢
  have hz := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  refine (((JetBound.const_of norm_one.le).sub_same b).mul_one_left
    (VJet.cjet_couterPotential_joint hj hz)).mono ?_
  have hi := inv_le_one_of_one_le₀ hx
  rw [max_eq_left hi, one_pow, mul_one]
  exact mul_le_of_le_one_right hA (pow_le_one₀ (by positivity) hi)

omit [VJet.ColPotential]
variable [Params]

private theorem lum_shape (j : Col (VJet d)) (x) :
    lum j x = Nscl / vStar * inside (j, Nscl⁻¹ • x) := rfl

private theorem shade_shape (k : Col (VJet d)) (x) :
    shade k x = (rStar * vStar)⁻¹ * outside (k, Rc • x) := rfl

end

/-!
## Taking the spatial gradient in joint jets
-/

section
variable [Scale]

/-- Velocity of a potential. -/
def vel (φ : 𝓡 → AsymptoticVector3 → 𝓡) (t : 𝓡) :
    AsymptoticVector3 → AsymptoticVector3 := cgrad univ (φ t)

variable {φ : 𝓡 → AsymptoticVector3 → 𝓡} {τ R A : ℝ}

theorem regularOn_vel {s : Set 𝓡} (h : RegularOn (uncurry φ) (s ×ˢ univ)) :
    RegularOn (uncurry (vel φ)) (s ×ˢ univ) :=
  RegularOn.pi fun i => h.sliceCds_right_prod isOpen_univ [asymptoticUnitVec i]

theorem jet_vel {p : 𝓡 × AsymptoticVector3} (ht : 0 ≤ τ) (hr : 0 < R)
    (h : JetBound (dirs τ ×ˢ dirs R) (uncurry φ) p A) :
    JetBound (dirs τ ×ˢ dirs R) (uncurry (vel φ)) p (A / R) := by
  refine JetBound.pi (div_nonneg h.nonneg hr.le) fun i => ?_
  refine (h.dirDerivWithin_of_width (0, asymptoticUnitVec i) hr ?_).congr
    (h.reg.eventually.mono fun ⟨t, x⟩ hq => hq.dirDerivWithin_right _)
  exact fun c hc => ⟨by simpa [dirs], by simp [dirs, norm_smul, hc, norm_asymptoticUnitVec]⟩

theorem jet_cgrad {f : AsymptoticVector3 → 𝓡} {x : AsymptoticVector3}
    (h : JetBound (dirs R) f x A) (hr : 0 < R) :
    JetBound (dirs R) (cgrad univ f) x (A / R) := by
  refine JetBound.pi (div_nonneg h.nonneg hr.le) fun i => ?_
  exact h.dirDerivWithin_of_width _ hr
    (fun c hc => by simp [dirs, norm_smul, hc, norm_asymptoticUnitVec])

theorem disc_cgrad {f : 𝓡 → AsymptoticVector3 → 𝓡} (h : ∀ x, Disc fun z => f z x)
    (hr : ∀ z, ‖z‖ < 1 → Regular (f z)) (x : AsymptoticVector3) :
    Disc (fun z => cgrad univ (f z) x) :=
  Disc.pi fun _ => Disc.cd (.of_forall h) (fun z hz => (hr z hz).regAt Filter.univ_mem) _

end

/-!
## Estimates on incident profiles

Time and space are in terminal coordinates (lab frame).
-/

section
open scoped Topology

variable [Scale] [Params] {d : ℕ} [VJet.ColPotential]

/-- Regular potential linear in its coefficients. -/
def lumL (x : AsymptoticVector3) : Col (VJet d) →L[𝓡] 𝓡 :=
  LinearMap.toContinuousLinearMap {
    toFun j := lum j x
    map_add' j k := by simp only [lum, VJet.cpotential_add, mul_add]
    map_smul' a j := by
      simp only [lum, VJet.cpotential_smul, smul_eq_mul, RingHom.id_apply]
      rw [mul_left_comm _ a, mul_left_comm _ a]
  }

private def shadeL (x : AsymptoticVector3) : Col (VJet d) →L[𝓡] 𝓡 :=
  LinearMap.toContinuousLinearMap {
    toFun j := shade j x
    map_add' j k := by simp only [shade, VJet.couterPotential_add, mul_add]
    map_smul' a j := by
      simp only [shade, VJet.couterPotential_smul, smul_eq_mul, RingHom.id_apply]
      rw [mul_left_comm _ a, mul_left_comm _ a]
  }

private theorem lum_zero (x : AsymptoticVector3) : lum (d := d) 0 x = 0 :=
  (lumL (d := d) x).map_zero

theorem shade_zero (x : AsymptoticVector3) : shade (d := d) 0 x = 0 :=
  (shadeL (d := d) x).map_zero

theorem veil_add (t : 𝓡) (j j' k k' : Col (VJet d)) (x : AsymptoticVector3) :
    veil t (j + j') (k + k') x = veil t j k x + veil t j' k' x := by
  show lumL x (j + j') + shadeL (rel t x) (k + k') = _
  rw [map_add, map_add, add_add_add_comm]
  rfl

theorem disc_veil (t : 𝓡) {j k : 𝓡 → Col (VJet d)}
    (hj : Disc j) (hk : Disc k) (x : AsymptoticVector3) :
    Disc (fun z => veil t (j z) (k z) x) :=
  (hj.map (lumL x)).add (hk.map (shadeL (rel t x)))

variable {τ R A : ℝ} {t : 𝓡}

/-- Width for the smoothed exterior port. -/
def rad (x : AsymptoticVector3) := max ‖Rc‖⁻¹ ‖x‖

namespace Profile

variable {m : Profile d}

theorem regularOn_φ {s : Set 𝓡} (hj : RegularOn m.j s) (hk : RegularOn m.k s) :
    RegularOn (uncurry m.φ) (s ×ˢ univ) := by
  have time : RegularOn Prod.fst (s ×ˢ (univ : Set AsymptoticVector3)) := by fun_prop
  unfold uncurry φ veil
  simp only [lum_shape, shade_shape]
  refine ((RegularOn.const _).mul (regular_inside.after ?_)).add
    ((RegularOn.const _).mul (regular_outside.after ?_))
  · exact (hj.comp time fun _ h => h.1).prod (by fun_prop)
  · exact (hk.comp time fun _ h => h.1).prod (by unfold rel; fun_prop)

theorem φ_of_regular (hk : m.k t = 0) : m.φ t = lum (m.j t) := by
  funext x
  rw [φ, veil, hk, shade_zero, add_zero]

theorem blank (hj : m.j t = 0) (hk : m.k t = 0) : m.φ t = 0 := by
  rw [φ_of_regular hk, hj]
  exact funext lum_zero

variable [FarApart]

/-- Propagate the time jets to a spatial cap of width R at x.

The moving center can worsen time derivatives at small radii,
so when there's an exterior port we require movement bounded by the
available spatial width at this point. -/
theorem jet (x : AsymptoticVector3) (ht : 0 ≤ τ) (hr : 0 ≤ R) (hN : R ≤ ‖Nscl‖)
    (hj : JetBound (dirs τ) m.j t A)
    (hk : m.k =ᶠ[𝓝 t] (fun _ => 0) ∨
      JetBound (dirs τ) m.k t A ∧ max R (τ * ‖U‖) ≤ rad (rel t x)) :
    JetBound (dirs τ ×ˢ dirs R) (uncurry m.φ) (t, x) A := by
  let D := (dirs τ : Set 𝓡) ×ˢ (dirs R : Set AsymptoticVector3)
  have self : PositiveOrderJetBound D (fun p => p) (t, x) D :=
    .refl _ ⟨by simpa [dirs], by simpa [dirs]⟩
  have left : JetBound D (fun p => lum (m.j p.1) p.2) (t, x) A := by
    simp only [lum_shape]
    refine ((JetBound.const _).mul (JetBound.comp (x := (t, x)) (jet_inside hj.norm _)
      ((hj.comp self.fst).map.prod (self.snd.const_smul _ ?_)))).mono (by trop [hj.nonneg])
    intro y hy
    show ‖Nscl⁻¹ • y‖ ≤ _
    trop [show ‖y‖ ≤ R from hy, hN]
  unfold uncurry φ veil
  rcases hk with hk | ⟨hk, hh⟩
  · refine left.congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually hk] with p hp
    rw [hp, shade_zero, add_zero]
  -- Now the moving-centered contribution.
  have moving : PositiveOrderJetBound D (fun p => Rc • rel p.1 p.2) (t, x)
      (dirs (max 1 ‖Rc • rel t x‖)) := by
    let drift := ((ContinuousLinearMap.fst 𝓡 𝓡 AsymptoticVector3).smulRight U).smulRight
      (asymptoticUnitVec (2 : Fin 3))
    refine self.clm (Rc • (ContinuousLinearMap.snd .. + drift)) ?_
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    show ‖Rc • (y + (s * U) • asymptoticUnitVec 2)‖ ≤ _
    unfold rad at hh
    trop [show ‖s‖ ≤ τ from hs, show ‖y‖ ≤ R from hy, hh, norm_asymptoticUnitVec (2 : Fin 3)]
  apply left.add_same
  simp only [shade_shape]
  exact ((JetBound.const _).mul (JetBound.comp (x := (t, x)) (jet_outside hk.norm _)
    ((hk.comp self.fst).map.prod moving))).mono (by trop [hk.nonneg])

end Profile

theorem regular_slice (t : 𝓡) (j k : Col (VJet d)) : Regular (veil t j k) :=
  let m : Profile d := ⟨fun _ => j, fun _ => k⟩
  (Profile.regularOn_φ (m := m) (s := univ) (RegularOn.const _) (RegularOn.const _)).comp
    (f := fun x => (t, x)) (by fun_prop) (fun _ _ => ⟨trivial, trivial⟩)

/-- Spatial jets alone: specialize the profile estimate to constant ports,
taking zero time width so the drifting origin imposes no width condition. -/
theorem jet_veil [FarApart] (x : AsymptoticVector3) (hr : 0 ≤ R) (hN : R ≤ ‖Nscl‖)
    {j k : Col (VJet d)} (hj : ‖j‖ ≤ A)
    (hk : k = 0 ∨ ‖k‖ ≤ A ∧ R ≤ rad (rel t x)) :
    JetBound (dirs R) (veil t j k) x A := by
  let m : Profile d := ⟨fun _ => j, fun _ => k⟩
  have both : JetBound (dirs 0 ×ˢ dirs R) (uncurry m.φ) (t, x) A := by
    refine Profile.jet x le_rfl hr hN (JetBound.const_of hj) ?_
    rcases hk with hz | ⟨hk, h⟩
    · exact Or.inl (.of_forall fun _ => hz)
    · exact Or.inr ⟨JetBound.const_of hk, by rwa [zero_mul, max_eq_left hr]⟩
  exact both.right fun _ h => ⟨by simp [dirs], h⟩

end

/-!
## Gradient and harmonicity under the incident scalings
-/

section
open Filter
open scoped Topology

variable [Scale]

/-- Pairing data at a point: a harmonic potential and the corresponding velocity. -/
structure PairAt (f : AsymptoticVector3 → 𝓡)
    (x : AsymptoticVector3) (v : AsymptoticVector3) : Prop where
  reg : RegularAt f x
  grad : cgrad univ f x = v
  div : cdiv univ (cgrad univ f) x = 0

theorem PairAt.harmonic {φ : AsymptoticVector3 → 𝓡} {x v} (h : PairAt φ x v) :
    LayerPotential.HarmonicAt id φ (cgrad univ φ) x := by
  change LayerPotential.HarmonicAt (fun y => y) _ _ _
  constructor
  · intro a
    rw [dirDerivWithin_id_univ, cgrad_dotProduct]
  · intro a b
    rw [dirDerivWithin_id_univ, dirDerivWithin_id_univ,
      h.reg.dirDerivWithin_cgrad, h.reg.dirDerivWithin_cgrad, cgrad_dotProduct,
      cgrad_dotProduct, h.reg.dirDerivWithin_comm]
  · intro a b c
    rw [dirDerivWithin_id_univ, dirDerivWithin_id_univ, dirDerivWithin_id_univ]
    have ht := CrossMatrix.triple_trace (jacobianWithin univ (cgrad univ φ) x) a b c
    simpa only [jacobianWithin_mulVec, trace_jacobianWithin, h.div, zero_mul] using ht

variable {f g : AsymptoticVector3 → 𝓡} {x v w : AsymptoticVector3}

private theorem PairAt.congr (hf : PairAt f x v) (h : g =ᶠ[𝓝 x] f) : PairAt g x v :=
  ⟨hf.reg.congr h, (cgrad_congr h).trans hf.grad,
    (cdiv_congr (h.eventuallyEq_nhds.mono fun _ => cgrad_congr)).trans hf.div⟩

private theorem PairAt.add (hf : PairAt f x v) (hg : PairAt g x w) :
    PairAt (fun y => f y + g y) x (v + w) := by
  refine ⟨hf.reg.add hg.reg, ?_, ?_⟩
  · rw [hf.reg.cgrad_add hg.reg, hf.grad, hg.grad]
  · rw [(hf.reg.add hg.reg).cdiv_cgrad, hf.reg.clap_add hg.reg,
      ← hf.reg.cdiv_cgrad, ← hg.reg.cdiv_cgrad, hf.div, hg.div, add_zero]

private theorem PairAt.zero : PairAt (fun _ => 0) x 0 := by
  have e : cgrad univ (fun _ : AsymptoticVector3 => (0 : 𝓡)) = fun _ => 0 := funext (cgrad_const _ _)
  exact ⟨.const _, congrFun e _, by rw [e, cdiv_const]⟩

variable (a b : 𝓡) (z : AsymptoticVector3)

private theorem PairAt.affine (hf : PairAt f (z + b • x) v) :
    PairAt (fun y => a • f (z + b • y)) x ((a * b) • v) := by
  have e : cgrad univ (fun y => a • f (z + b • y)) =
      fun y => (a * b) • cgrad univ f (z + b • y) := by
    funext y i
    simp only [cgrad, dirDerivWithin_smul_post, dirDerivWithin_on_affine, Pi.smul_apply, mul_smul]
  refine ⟨(RegularAt.const _).smul (hf.reg.comp (f := fun y => z + b • y) (by fun_prop)), ?_, ?_⟩
  · simp only [e, hf.grad]
  · rw [e, cdiv_smul_post, cdiv_on_affine, hf.div, smul_zero, smul_zero]

private theorem PairAt.scale (hf : PairAt f (b • x) v) :
    PairAt (fun y => a * f (b • y)) x ((a * b) • v) := by
  rw [← zero_add (b • x)] at hf
  simpa only [zero_add, smul_eq_mul] using hf.affine a b 0

private theorem PairAt.drift (hf : PairAt f (b • (x + z)) v) :
    PairAt (fun y => a * f (b • (y + z))) x ((a * b) • v) := by
  rw [add_comm, smul_add] at hf
  simpa only [smul_add, smul_eq_mul, add_comm (b • z)] using hf.affine a b (b • z)

variable [VJet.ColPotential] [VJet.ColFunctions] {d : ℕ}

private theorem pair_inside (j : Col (VJet d)) (hx : ‖x‖ < 1) :
    PairAt (fun y => inside (j, y)) x (VJet.ceval j x) := by
  have h : PairAt (VJet.cpotential j) x (VJet.ceval j x) := by
    refine ⟨?_, congrFun (VJet.cgrad_cpotential j) x, ?_⟩
    · exact ((VJet.regular_cpotential d).after (f := fun y => (j, y)) (by fun_prop)
        (S := univ)).regAt univ_mem
    · rw [VJet.cgrad_cpotential, VJet.cdiv_ceval]
  exact h.congr ((continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono
    fun y hy => by simp [inside, bump_one hy])

private theorem pair_outside (k : Col (VJet d)) (hx : 1 < ‖x‖) :
    PairAt (fun y => outside (k, y)) x (VJet.couter k x) := by
  have hn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hn' := eventually_ne_nhds hn
  have he : cgrad univ (VJet.couterPotential k) =ᶠ[𝓝 x] VJet.couter k :=
    hn'.mono fun _ => VJet.cgrad_couterPotential k
  have h : PairAt (VJet.couterPotential k) x (VJet.couter k x) :=
    ⟨((VJet.regularOn_couterPotential d).comp (S := {y | y ≠ 0})
      (f := fun y => (k, y)) (by fun_prop) (fun _ => id)).regAt hn',
      he.eq_of_nhds, (cdiv_congr he).trans (VJet.cdiv_couter k hn)⟩
  exact h.congr ((continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono
    fun y hy => by simp [outside, bump_zero hy])

variable [Params]

theorem pair_lum (j : Col (VJet d)) (hx : ‖x‖ < ‖Nscl‖) :
    PairAt (lum j) x (vStar⁻¹ • regField j (rStar • x)) := by
  have hs : ‖Nscl⁻¹ • x‖ < 1 := by
    rwa [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr Nscl_pos.ne'), mul_one]
  have h := (pair_inside j hs).scale (Nscl / vStar) Nscl⁻¹
  have e : Nscl / vStar * Nscl⁻¹ = vStar⁻¹ := by
    rw [div_eq_mul_inv, mul_comm Nscl, mul_assoc, mul_inv_cancel₀ Nscl_pos.ne', mul_one]
  rw [e] at h
  rw [regField, ← mul_smul, rStar, div_eq_mul_inv, inv_mul_cancel_left₀ Rc_pos.ne']
  exact h

variable {t : 𝓡}

/-- Instantaneous harmonicity and agreement of the terminal potential,
evaluated in the workspace of each active port. -/
theorem pair_veil (j k : Col (VJet d)) (hx : j = 0 ∨ ‖x‖ < ‖Nscl‖)
    (hk : k = 0 ∨ ‖Rc‖⁻¹ < ‖rel t x‖) :
    PairAt (veil t j k) x (vStar⁻¹ • (regField j (rStar • x) +
      singField (slot t) k (rStar • x))) := by
  unfold veil
  rw [smul_add]
  apply PairAt.add
  · rcases hx with rfl | hx
    · rw [funext lum_zero, regField, VJet.ceval_zero, smul_zero]
      exact .zero
    · exact pair_lum j hx
  rcases hk with rfl | hk
  · simp only [shade_zero, singField, VJet.couter_zero, smul_zero]
    exact .zero
  have hr : 1 < ‖Rc • (x + (t * U) • asymptoticUnitVec 2)‖ := by
    rw [norm_smul, ← inv_mul_lt_iff₀ (norm_pos_iff.mpr Rc_pos.ne'), mul_one]
    exact hk
  have h := (pair_outside k hr).drift ((rStar * vStar)⁻¹) Rc ((t * U) • asymptoticUnitVec 2)
  have he : (rStar * vStar)⁻¹ * Rc = vStar⁻¹ * Nscl := by
    rw [mul_inv_rev, mul_assoc, rStar, inv_div Rc, div_mul_cancel₀ _ Rc_pos.ne']
  rw [he] at h
  have he' : lab t (rel t x) = rStar • x := by
    rw [lab_eq, rel, add_sub_cancel_right]
  rw [← he', singField_lab, ← mul_smul]
  exact h

end

/-!
## Slot inputs
-/

section
open Match

variable [Scale] [Params] {d : ℕ}

/-- Basic envelope shared by the slow inputs and the combined inputs.
No time width. -/
structure Profile.Admissible (m : Profile d) : Prop where
  reg_j : RegularOn m.j (slot ⁻¹' collar)
  reg_k : RegularOn m.k (slot ⁻¹' collar)
  bound_j {t} : slot t ∈ collar → ‖m.j t‖ ≤ retAmp
  bound_k {t} : slot t ∈ collar → ‖m.k t‖ ≤ emitAmp
  zero_j {t} : slot t ≤ onset → m.j t = 0
  zero_k {t} : slot t ≤ 1 → m.k t = 0

section
omit [Params]

theorem disc_slow {y : 𝓡 → Slow d} (hy : Disc y) (t) :
    Disc (fun z => (slow (y z)).j t) ∧ Disc (fun z => (slow (y z)).k t) :=
  ⟨Asymptotic.Disc.history_eval hy.fst _, Asymptotic.Disc.history_eval hy.snd.snd _⟩

theorem disc_gust {y : 𝓡 → Kick d} (hy : Disc y) (t) :
    Disc (fun z => (gust (y z)).j t) ∧ Disc (fun z => (gust (y z)).k t) :=
  ⟨Asymptotic.Disc.history_eval hy.fst _, Asymptotic.Disc.history_eval hy.snd _⟩

theorem regularOn_slot {I : Set 𝓡} : RegularOn slot I := by unfold slot; fun_prop

end

section
variable {y : Slow d}

theorem regular_slow (h : y.OK) : Regular (slow y).j ∧ Regular (slow y).k :=
  ⟨h.ret.reg.after regularOn_slot,
    h.emit.reg.after (f := fun t => psi (slot t)) (by unfold psi slot; fun_prop)⟩

theorem admissible_slow (h : y.OK) : (slow y).Admissible where
  reg_j := (regular_slow h).1.mono (subset_univ _)
  reg_k := (regular_slow h).2.mono (subset_univ _)
  bound_j _ := h.ret.norm trivial
  bound_k _ := h.emit.norm trivial
  zero_j := h.ret.early
  zero_k hs := h.emit.early (psi_le.mpr (by simpa))

end

variable [FarApart]

theorem admissible_gust {y : Kick d} (h : y.OK) : (gust y).Admissible where
  reg_j := h.ret.reg.comp regularOn_slot (fun _ => id)
  reg_k := h.emit.reg.comp regularOn_slot (fun _ => id)
  bound_j := fun h' => h.ret.norm h'
  bound_k := fun h' => (h.emit.norm h').trans (by tfast)
  zero_j hs := h.ret.early (hs.trans onset_lt_kick.le)
  zero_k hs := h.emit.early (hs.trans one_lt_kick.le)

theorem admissible_whole {y : Trial d} (h : y.OK) : (whole y).Admissible :=
  let a := admissible_slow h.slow
  let b := admissible_gust h.fast
  { reg_j := a.reg_j.add b.reg_j
    reg_k := a.reg_k.add b.reg_k
    bound_j := fun h' =>
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a.bound_j h') (b.bound_j h'))
    bound_k := fun h' =>
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a.bound_k h') (b.bound_k h'))
    zero_j := fun h' => (congrArg₂ (· + ·) (a.zero_j h') (b.zero_j h')).trans (add_zero _)
    zero_k := fun h' => (congrArg₂ (· + ·) (a.zero_k h') (b.zero_k h')).trans (add_zero _) }

private theorem onset_duration {s} (hs : s ∈ collar) (h : onset ≤ s) :
    ‖s - 1‖ ≤ ‖t0‖ :=
  collar_norm hs h norm_onset_sub_one.le (norm_last_sub_one.trans_le (by tfast))
    collarWidth_le

theorem center_small {s} (hs : s ∈ collar) (h : onset ≤ s) : ‖Slot.center s‖ < 1 := by
  rw [norm_center]
  trop [onset_duration hs h]

/-- A bank cap. Use the ports' separate bounds: the child emission window
is shorter, so can tolerate larger velocity, and each bound pays for
the time factor on the corresponding window. -/
theorem bank_velocity [VJet.ColPotential] {y : Trial d}
    (hy : y.OK) {t : 𝓡} (ht : slot t ∈ collar) (x : AsymptoticVector3) :
    JetBound (Metric.closedBall 0 (exp (-0.21))) (vel y.veil t) x
      (exp (-0.22) / max 1 ‖t‖) := by
  have m := admissible_whole hy
  let R := exp (-0.21)
  have hr : 0 < R := Real.exp_pos _
  suffices jet : JetBound (dirs R) ((whole y).φ t) x (exp (-0.43) / max 1 ‖t‖) by
    have v := jet_cgrad jet hr
    rw [div_right_comm, show exp (-0.43) / R = exp (-0.22) by tfast] at v
    exact v.to_closedBall
  apply jet_veil x hr.le (by tfast)
  · rcases le_total (slot t) onset with h | h
    · rw [m.zero_j h, norm_zero]
      positivity
    have hd := onset_duration ht h
    rw [slot, add_sub_cancel_left] at hd
    trop [hd, m.bound_j ht]
  · rcases le_total (slot t) 1 with h | h
    · exact .inl (m.zero_k h)
    refine .inr ⟨?_, le_max_of_le_left (by tfast)⟩
    have hd := norm_psi_le_one ht h
    rw [psi_slot] at hd
    trop [hd, m.bound_k ht]

end

/-!
## Incidents in slot coordinates
-/

section
variable [Scale] [Params] {s : 𝓡} {x : AsymptoticVector3}

private theorem rel_rebase (s) (x) :
    rel (term s) (rStar⁻¹ • x) = rStar⁻¹ • (x - center s) := by
  conv_rhs => arg 2; arg 2; rw [← slot_term s, center_slot]
  rw [smul_sub, inv_smul_smul₀ rStar_pos.ne', neg_smul, sub_neg_eq_add]
  rfl

theorem regularOn_slotVel {φ : 𝓡 → AsymptoticVector3 → 𝓡} {I : Set 𝓡}
    (h : RegularOn (uncurry φ) ((slot ⁻¹' I) ×ˢ univ)) :
    RegularOn (uncurry (slotVel φ)) (I ×ˢ univ) := by
  have v := regularOn_vel h
  refine (RegularOn.const vStar).smul
    (v.comp (f := fun p : 𝓡 × AsymptoticVector3 => (term p.1, rStar⁻¹ • p.2))
    (by simp only [term, div_eq_mul_inv]; fun_prop) (fun p hp => ⟨?_, trivial⟩))
  exact show slot (term p.1) ∈ I by simpa using hp.1

variable [VJet.ColPotential] {d : ℕ}

namespace Profile

theorem pair [VJet.ColFunctions] (m : Profile d) (hx : m.j (term s) = 0 ∨ ‖x‖ < ‖Rc‖)
    (hk : m.k (term s) = 0 ∨ ‖Nscl‖⁻¹ < ‖x - center s‖) :
    slotVel m.φ s x = regField (m.j (term s)) x + singField s (m.k (term s)) x := by
  have u : m.j (term s) = 0 ∨ ‖rStar⁻¹ • x‖ < ‖Nscl‖ :=
    hx.imp_right fun _ => by trop
  have k : m.k (term s) = 0 ∨ ‖Rc‖⁻¹ < ‖rel (term s) (rStar⁻¹ • x)‖ := by
    rw [rel_rebase]
    exact hk.imp_right fun _ => by trop
  rw [slotVel, φ, (pair_veil _ _ u k).grad, smul_inv_smul₀ vStar_pos.ne',
    smul_inv_smul₀ rStar_pos.ne', slot_term]

variable [FarApart] {a R : ℝ}

/-- Spatial cap in slot units. -/
theorem jet_slot (m : Profile d) (hr : 0 < R) (hr₁ : R ≤ 1)
    (hj : ‖m.j (term s)‖ ≤ a)
    (hk : m.k (term s) = 0 ∨
      ‖m.k (term s)‖ ≤ a ∧ R ≤ max ‖Nscl‖⁻¹ ‖x - center s‖) :
    JetBound (dirs R) (slotVel m.φ s) x (‖vStar * rStar‖ * a / R) := by
  have h : JetBound (dirs (‖rStar⁻¹‖ * R)) (m.φ (term s)) (rStar⁻¹ • x) a := by
    refine jet_veil (R := ‖rStar⁻¹‖ * R) _ (by positivity) (by trop [hr₁]) hj (hk.imp_right ?_)
    rintro ⟨hk, h⟩
    rw [rad, rel_rebase]
    exact ⟨hk, by trop [h]⟩
  have j := jet_cgrad h (by trop [hr])
  have e : ‖vStar‖ * (a / (‖rStar⁻¹‖ * R)) = ‖vStar * rStar‖ * a / R := by
    rw [norm_mul, norm_inv, div_mul_eq_div_div, div_inv_eq_mul, mul_comm a,
      ← mul_div_assoc, ← mul_assoc]
  rw [← e]
  refine (JetBound.const _).smul
    (j.comp_linear (x := x) (rStar⁻¹ • ContinuousLinearMap.id _ _) ?_)
  intro y hy
  show ‖rStar⁻¹ • y‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

end Profile

end

/-!
## Slot ventilation estimate and agreement for a matching trial
-/

section
open Match Readout

variable [Scale]

private theorem cost_bound {R a : ℝ} (hr : 0 < R) (hr₁ : R ≤ 1)
    {v : AsymptoticVector3 → AsymptoticVector3}
      {x : AsymptoticVector3} (h : JetBound (dirs R) v x (a / R)) :
    Readout.cost v x ≤ a / R / R :=
  max_le (h.norm.trans (le_div_self h.nonneg hr hr₁))
    (h.cjac hr (by simp [dirs, Metric.closedBall])).norm

variable [Params] [VJet.ColPotential] {d : ℕ}

namespace Profile.Admissible

variable {m : Profile d} (hm : m.Admissible)
include hm

theorem off {t} (ht : slot t ≤ onset) : m.φ t = 0 :=
  Profile.blank (hm.zero_j ht) (hm.zero_k (ht.trans onset_lt_one.le))

variable [FarApart]

private theorem ventilated {s} (hs : s ∈ collar) : Ventilated s (slotVel m.φ s) := by
  have hs' : slot (term s) ∈ collar := by simpa
  have hj := hm.bound_j hs'
  have hj' : ‖m.j (term s)‖ ≤ emitAmp := hj.trans (by tfast)
  have hk := hm.bound_k hs'
  have k (h : s ≤ 1) := hm.zero_k ((slot_term s).trans_le h)
  constructor
  · intro h x _
    exact (cost_bound zero_lt_one le_rfl
      (m.jet_slot zero_lt_one le_rfl hj (.inl (k h)))).trans (by tfast)
  · intro x _
    have hr : 0 < ‖Nscl‖⁻¹ := by tfast
    have hr₁ : ‖Nscl‖⁻¹ ≤ 1 := by tfast
    exact (cost_bound hr hr₁
      (m.jet_slot hr hr₁ hj' (.inr ⟨hk, le_max_left ..⟩))).trans (by tfast)
  -- For energy we must use the pointwise width
  -- (the distance to the center, clamped to [1/n,1]).
  intro x hx
  have hc : 0 ≤ Readout.cost (slotVel m.φ s) x :=
    le_max_of_le_left (norm_nonneg _)
  rcases le_total s onset with ho | ho
  · have hz : ‖m.j (term s)‖ ≤ 0 := by
      rw [hm.zero_j ((slot_term s).trans_le ho), norm_zero]
    have b := cost_bound zero_lt_one le_rfl (x := x)
      (m.jet_slot zero_lt_one le_rfl hz (.inl (k (ho.trans onset_lt_one.le))))
    trop [b, hc]
  · let w := min 1 (max ‖Nscl‖⁻¹ ‖x - Slot.center s‖)
    have hw : 0 < w := by trop []
    have hw₁ : w ≤ 1 := min_le_left ..
    have b := cost_bound hw hw₁ (x := x)
      (m.jet_slot hw hw₁ hj' (.inr ⟨hk, min_le_right ..⟩))
    trop [b, hc, center_small hs ho, hx]

end Profile.Admissible

variable [FarApart] {y : Trial d} (h : y.OK) {s : 𝓡}
include h

/-- Ventilation bounds on the trial incidents in slot velocity units. -/
theorem vent (hs : s ∈ collar) : Ventilated s (slotVel y.veil s) :=
  (admissible_whole h).ventilated hs

theorem earlyVel (hs : s ≤ onset) : slotVel y.veil s = 0 := by
  have e : y.veil (term s) = fun _ => 0 := (admissible_whole h).off (by simpa)
  funext x
  rw [slotVel, e, cgrad_const, smul_zero]
  rfl

/-- Trial incident yields exactly the port fields on the workspace. -/
theorem trial_field [VJet.ColFunctions] {x} (hx : zone s x) :
    slotVel y.veil s x =
      regField (y.slow.ret s + y.fast.ret s) x +
      singField s (y.slow.emit (psi s) + y.fast.emit s) x := by
  have e := (whole y).pair (.inr hx.1) (hx.2.imp_left fun hs =>
    (admissible_whole h).zero_k ((slot_term _).trans_le hs))
  rw [Trial.veil, e]
  simp only [whole, Pi.add_apply, slow, gust, slot_term]

end

/-!
## Sharp rates in terminal units
-/

section
open Match

variable [Scale] {d : ℕ} {t : 𝓡} {τ : ℝ}

/-- Time rescaling `slot` preserves cap widths with the expected conversion. -/
theorem jet_after_slot {A B : ℝ} {f : Port d}
    (h : JetBound (dirs B) f (slot t) A) (hτ : τ * ‖hStar‖ ≤ B) :
    JetBound (dirs τ) (fun u => f (slot u)) t A := by
  have e : slot = fun u => 1 + hStar * u :=
    funext fun _ => by rw [slot, mul_comm]
  rw [e] at h ⊢
  refine h.comp_affine_one _ _ fun x hx => ?_
  show ‖hStar * x‖ ≤ B
  rw [mul_comm, norm_mul]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans hτ

variable [Params] {y : Slow d}

theorem slow_return (h : y.OK) (t) :
    JetBound (dirs (late t)⁻¹) (slow y).j t retAmp := by
  refine jet_after_slot (h.ret.jet trivial) ?_
  rw [rhoS_slot, mul_inv_rev, inv_inv]

theorem slow_pre (h : y.OK) (t) :
    JetBound (dirs (latePre t)⁻¹) (fun u => y.pre (slot u)) t retAmp := by
  refine jet_after_slot (h.pre.jet trivial) ?_
  rw [rhoPre_slot, mul_inv_rev, inv_inv]

theorem slow_emit (h : y.OK) (t) :
    JetBound (dirs ‖Om‖⁻¹) (slow y).k t emitAmp := by
  have e : (slow y).k = fun t => y.emit (emissionTimescale⁻¹ • t) := by
    funext t
    show y.emit (psi (slot t)) = _
    rw [psi_slot, div_eq_mul_inv, mul_comm, smul_eq_mul]
  rw [e]
  refine (h.emit.jet trivial).comp_linear (x := t)
    (emissionTimescale⁻¹ • ContinuousLinearMap.id _ _) ?_
  intro u hu
  show ‖emissionTimescale⁻¹ • u‖ ≤ _
  trop [show ‖u‖ ≤ ‖Om‖⁻¹ from hu]

open Filter
open scoped Topology

theorem slow_early_germ (h : y.OK) (ht : Early t) :
    (slow y).k =ᶠ[𝓝 t] fun _ => 0 :=
  (gt_mem_nhds ht.neg).mono fun _ u =>
    (admissible_slow h).zero_k (slot_le.mpr (by simpa using u.le))

end

end HarmonicTransfer.Incident

end

end OAI.MathematicalPhysics.NavierStokes
