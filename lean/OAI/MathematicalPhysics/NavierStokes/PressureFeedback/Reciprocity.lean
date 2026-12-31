module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
public import OAI.Analysis.AsymptoticField.IncidentVelocity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAPI
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.Material
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates

/-!
# Impulse reciprocity

Suppose the velocity $v$ in a chart is self-issued plus incident.
Let $A$ and $H$ denote the gradients of $v$ and the incident
field; $B=A^T-A$ encodes vorticity.

* `Velocity.projected`: the Leray projection of row $i$ of $B$
  is column $i$ of $A-H$; indeed it's $\partial_i$ of the self-field.
* `Velocity.reciprocity`: by self-adjointness, the recoil
  $A^T m - B Pm$ integrates to $\int H^T m$.
* `Velocity.probe`, `Velocity.sample`: for the lift of a
  translation, this sees exactly the regular incident gradient at
  the probe. Any singular incident pairs to zero by silence.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField Set MovingDomain PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] {Ω K J : Set AsymptoticVector3} {Y v g m : AsymptoticVector3 → AsymptoticVector3}

namespace PressureLaw

lemma Pairing.sub {I} (h : Pairing Ω Y I) {f g} (hf : Source Ω f) (hg : Source Ω g) :
    I (fun x => f x - g x) = I f - I g := by
  rw [eq_sub_iff_add_eq, ← h.add (hf.sub hg) hg]
  simp

lemma tucked {E : Type} [Zero E] {f : AsymptoticVector3 → E} (h : MovingDomain.Inset Ω K)
    (hi : MovingDomain.Inside Ω K f) : Tucked Ω f := by
  obtain ⟨_, hk, hs, hu⟩ := h
  exact ⟨_, hk, hu, hi.weaken hs⟩

lemma labelIntegral_apply (ho : OpenRep Ω) (hm : Source Ω m) (i) :
    labelIntegral Ω m i = labelIntegral Ω (fun x => m x i) := by
  refine (spaceIntegral_clm (hm.space ho) (ContinuousLinearMap.proj i)).symm.trans
    (congrArg _ (funext fun x => ?_))
  by_cases hx : x ∈ Ω <;> simp [hx]

end PressureLaw

namespace Asymptotic

lemma zero_cross (d : AsymptoticVector3) : 0 ⨯₃ d = 0 := map_zero (crossProduct.flip d)

lemma cLeray_cross_const [NearlyInternal.ColKernelTheory] (hr : Regular v) (hc : BoundedSupport v)
    (hd : cdiv univ v = 0) (d : AsymptoticVector3) :
    NearlyInternal.cLeray (fun y => v y ⨯₃ d) = dirDerivWithin univ d (NearlyInternal.cBs v) := by
  have hc' : BoundedSupport (fun y => v y ⨯₃ d) :=
    hc.comp (g := (· ⨯₃ d)) (zero_cross d)
  rw [← NearlyInternal.cBs_ccurl (hr.cross (.const d)) hc', NearlyInternal.cBs_op.cd hr hc]
  apply congrArg
  funext y
  simp only [Material.curl_cross (hr.regAt Filter.univ_mem) (.const d), hd, Pi.zero_apply,
    dirDerivWithin_const, cdiv_const, zero_smul, sub_zero]

end Asymptotic

namespace MovingDomain.Velocity

variable [NearlyInternal.ColKernelTheory]

local notation "A" => MovingDomain.jacAt Y v

lemma projected (V : MovingDomain.Velocity Ω K Y v g) {x} (hx : x ∈ Ω) (i) :
    chartLeray Ω Y (fun x => ((A x)ᵀ - A x) i) x = (A x - MovingDomain.jacAt Y g x).col i := by
  have hb : (fun x => ((A x)ᵀ - A x) i) =
    fun x => MovingDomain.curlAt Y v x ⨯₃ asymptoticUnitVec i := by
    funext y
    rw [MovingDomain.curlAt, cross_axial, asymptoticUnitVec, Matrix.mulVec_single_one]
    rfl
  have he : MovingDomain.put Ω Y (fun x => MovingDomain.curlAt Y v x ⨯₃ asymptoticUnitVec i) =
      fun y => MovingDomain.put Ω Y (MovingDomain.curlAt Y v) y ⨯₃ asymptoticUnitVec i :=
    funext fun _ => MovingDomain.put_map (fun z => z ⨯₃ asymptoticUnitVec i) (Asymptotic.zero_cross _)
  have hg := V.regular_glow.regAt (x := Y x) Filter.univ_mem
  have ha : EqOn (fun z => v z - g z) (MovingDomain.glowAt Ω Y v ∘ Y) Ω :=
    fun _ hz => sub_eq_iff_eq_add'.mpr (V.velo _ hz)
  rw [hb, chartLeray, he, Asymptotic.cLeray_cross_const V.regular_put V.supp_put V.div_put,
    ← MovingDomain.jacAt_sub (V.regAt hx) (V.reg_incident.regAt (V.place.nhds hx)),
    MovingDomain.jacAt_congr Filter.EventuallyEq.rfl (ha.eventuallyEq_of_mem (V.place.nhds hx)),
    V.place.jacAt_comp hx hg, jacobianWithin_col, MovingDomain.glowAt]

lemma reciprocity (V : MovingDomain.Velocity Ω K Y v g) (hm : Source Ω m) (i) :
    labelIntegral Ω (fun x => (A x)ᵀ *ᵥ m x - ((A x)ᵀ - A x) *ᵥ chartLeray Ω Y m x) i =
      labelIntegral Ω (fun x => (MovingDomain.jacAt Y g x).col i ⬝ᵥ m x) := by
  have a := V.place.reg_jacAt V.reg
  have b : Source Ω (fun x => (A x)ᵀ - A x) :=
    ⟨a.transpose.sub a, tucked V.inset (V.inside.of_imp fun _ _ hz =>
      sub_eq_zero.mpr (MovingDomain.curlAt_eq_zero.mp hz))⟩
  have p := Asymptotic.IsChange.reg_chartLeray V.place.toIsChange hm
  have f := hm.map (a.transpose.mulVec hm.reg) fun _ _ h => by rw [h, Matrix.mulVec_zero]
  have d := b.map (b.reg.mulVec p) fun _ _ h => by rw [h, Matrix.zero_mulVec]
  have s : Source Ω (fun x => ((A x)ᵀ - A x) i) := b.map (b.reg.row i) fun _ _ h => congrFun h i
  have q := Place.pairing V.place
  rw [labelIntegral_apply q.op (f.sub d)]
  change labelIntegral Ω (fun x => (A x).col i ⬝ᵥ m x - ((A x)ᵀ - A x) i ⬝ᵥ chartLeray Ω Y m x) = _
  rw [q.sub (hm.dot_left (a.col i)) (s.dot_right p), ← q.adjoint s hm,
    ← q.sub (hm.dot_left (a.col i))
      (hm.dot_left (Asymptotic.IsChange.reg_chartLeray V.place.toIsChange s))]
  refine labelIntegral_congr fun x hx => ?_
  rw [Velocity.projected V hx, sub_eq_iff_eq_add', ← add_dotProduct]
  congr 1
  exact (sub_add_cancel _ _).symm

open Slot Ports Moments

variable [Params] [VJet.ColFunctions]
variable {h j : Jet} {t : 𝓡} {q c : AsymptoticVector3}

lemma probe (V : MovingDomain.Velocity Ω K Y v ((regField h + singFieldR t j) ∘ Y)) (hm : Source Ω m)
    (hs : SamplesRegular q c (MovingDomain.put Ω Y m))
      (hz : j = 0 ∨ Silent t (MovingDomain.put Ω Y m)) (i) :
    labelIntegral Ω
      (fun x => (MovingDomain.jacAt Y ((regField h + singFieldR t j) ∘ Y) x).col i ⬝ᵥ m x) =
      (jacobianWithin univ (regField h) q).col i ⬝ᵥ c := by
  let F := regField h
  let G := singFieldR t j
  have a := V.place
  have r := a.reg.descend V.reg_incident a.op a.bijective
  have o := a.opImage.isOpen
  have maps : MapsTo Y Ω (Y '' Ω) := mapsTo_image _ _
  have f : RegularOn F (Y '' Ω) := reg_spread HarmonicTransfer.Rc (.const h) RegularOn.id
  have g : RegularOn G (Y '' Ω) := (r.sub f).congr fun x _ => (add_sub_cancel_left _ _).symm
  have col x (hx : x ∈ Ω) :
      (MovingDomain.jacAt Y ((F + G) ∘ Y) x).col i = dirDerivWithin univ
        (asymptoticUnitVec i) F (Y x) + dirDerivWithin univ (asymptoticUnitVec i) G (Y x) := by
    have nh := o.mem_nhds (maps hx)
    rw [a.jacAt_comp hx (r.regAt nh), jacobianWithin_col]
    exact (f.regAt nh).cdr.dirDerivWithin_add (g.regAt nh).cdr _
  refine (labelIntegral_congr fun x hx => congrArg (· ⬝ᵥ m x) (col x hx)).trans ?_
  have pull {f : AsymptoticVector3 → AsymptoticVector3} (hf : RegularOn f (Y '' Ω)) :
    RegularOn (dirDerivWithin univ (asymptoticUnitVec i) f ∘ Y) Ω :=
    (hf.cds_univ o [asymptoticUnitVec i]).comp a.reg maps
  rw [(Place.pairing a).dot_two hm (pull f) (pull g), hs.deriv, jacobianWithin_col]
  rcases hz with rfl | hz
  · rw [show G = fun _ => 0 from funext (singFieldR_zero_apply _)]
    simp [dirDerivWithin_const]
  · rw [hz.deriv, add_zero]

/-- The recoil integral on a translation sample. -/
lemma sample (V : MovingDomain.Velocity Ω K Y v ((regField h + singFieldR t j) ∘ Y))
    (hj : MovingDomain.Inset Ω J) (hm : RegularOn m Ω) (hi : MovingDomain.Inside Ω J m)
    (hs : SamplesRegular q c (MovingDomain.put Ω Y m))
      (hz : j = 0 ∨ Silent t (MovingDomain.put Ω Y m)) :
    spaceIntegral (Ω.indicator fun x => (A x)ᵀ *ᵥ m x - ((A x)ᵀ - A x) *ᵥ chartLeray Ω Y m x) =
      (jacobianWithin univ (regField h) q)ᵀ *ᵥ c := by
  have s : Source Ω m := ⟨hm, tucked hj hi⟩
  exact funext fun i => (Velocity.reciprocity V s i).trans (Velocity.probe V s hs hz i)

end MovingDomain.Velocity
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
