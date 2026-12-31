module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry


open OAI.Analysis AsymptoticField.PlanarIsometry
open AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open AsymptoticField.SpatialIntegral AsymptoticField.Stress
open Harmonic.SolidHarmonic PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped AsymptoticField.Hyperfinite NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ReferenceMotion

open Cadence Ports HarmonicTransfer JoinedLayer BufferedCylinder Material AsymptoticField
open LaunchLabels Set Filter
open MovingDomain hiding disk
open HarmonicTransfer.HyperfiniteJoining (zero_mem_scope)
open scoped Matrix Matrix.Norms.Elementwise FastCol Topology

section

variable [Scale]

/-! ## Preliminaries -/

namespace Playhead

variable (P : Playhead)

/-- Total leading velocity. -/
abbrev wind (q : 𝓡 × AsymptoticVector3) := P.layer.current P.ambient q.1 q.2

abbrev base := P.layer.base

end Playhead

lemma credit_eq (P : Playhead) :
    P.credit = Function.uncurry P.layer.b1 ∘ along P.y := by
  funext z
  simp only [Playhead.credit, Function.comp_def, Function.uncurry, along]

lemma wind_split (P : Playhead) :
    P.wind = Function.uncurry P.ambient + Function.uncurry P.leading := by
  funext z
  change _ + (1 : 𝓡) • _ = _
  rw [one_smul]; rfl

section

variable [Params]

open Farm
variable [Farm]

lemma work_inset [YardLaws] : Inset work (yard 6) :=
  (show Inset (yard 8) (yard 6) from YardLaws.margin (by norm_num) (by norm_num)).left
    (yard_band (by norm_num))

variable [Page]

/-! ## Working with both charts -/

/-- Placement, snapshot, irrotational incidence and evolution on a time × label region,
with a smaller support region duly inset. -/
structure Spun (P : Playhead) (U : Set 𝓡) (Ω : Set AsymptoticVector3) : Prop extends P.Steps U Ω where
  time : OpenRep U
  region : OpenRep Ω
  move : Move (U ×ˢ Ω) P.y
  inset : Inset Ω (yard 6)
  potential : ∀ t ∈ U, ∀ x ∈ Ω, ccurl univ (P.ambient t) (P.y (t, x)) = 0

namespace Spun

variable {P : Playhead} {U : Set 𝓡} {Ω : Set AsymptoticVector3} (a : Spun P U Ω) {t : 𝓡}
include a

lemma restrict {S} (o : OpenRep S) (hs : S ⊆ Ω) (h : Inset S (yard 6)) : Spun P U S where
  time := a.time
  region := o
  evolve := a.evolve
  reg := a.reg.mono (prod_mono .rfl hs)
  speed _ ht _ hx := a.speed _ ht _ (hs hx)
  snap := a.snap
  cage _ ht _ hx := a.cage _ ht _ (hs hx)
  move := a.move.mono (a.time.prod o) (prod_mono .rfl hs)
  inset := h
  potential _ ht _ hx := a.potential _ ht _ (hs hx)

lemma one : yard 1 ⊆ Ω :=
  (yard_mono (show (1 : ℝ) ≤ 6 by norm_num)).trans a.inset.sub

lemma place (ht : t ∈ U) : Place Ω (freeze P.y t) := by
  simpa only [fibre_prod_of_mem ht] using a.move.place t

lemma carry (ht : t ∈ U) {S K : Set AsymptoticVector3} (hS : S ⊆ K) (hK : K ⊆ Ω) {x} (hx : x ∈ Ω)
    (h : P.y (t, x) ∈ (freeze P.y t) '' S) : x ∈ K :=
  hS ((a.place ht).inj.mem_of_mem_image (hS.trans hK) hx h)

lemma support {x} (ht : t ∈ U) (hx : x ∈ Ω)
    (h : (P.base t).ω (P.y (t, x)) ≠ 0) : x ∈ yard 1 :=
  a.carry ht band_one a.one hx ((a.snap t ht).vort_support h)

lemma support1 {x} (ht : t ∈ U) (hx : x ∈ Ω)
    (h : P.layer.omega1 t (P.y (t, x)) ≠ 0) : x ∈ yard 6 :=
  a.carry ht band_six a.inset.sub hx ((a.snap t ht).var_support h)

lemma advect [YardLaws] {x} (ht : t ∈ U) (hx : x ∈ Ω) :
    (P.base t).ω (P.y (t, x)) = P.F (t, x) *ᵥ Plate.spin x := by
  by_cases h : x ∈ yard 1
  · have hw := yard_band (by norm_num) h
    rw [Plate.spin, Matrix.mulVec_smul]
    change _ = _ • P.string _
    rw [a.string_eq ht hw]
    exact (a.snap t ht).vort _ hw
  rw [spin_yard h, Matrix.mulVec_zero]
  exact of_not_not fun ne => h (a.support ht hx ne)

lemma joint (ht : t ∈ U) (x : AsymptoticVector3) :
    HyperfiniteJoining.scope U ×ˢ univ ∈ 𝓝 ((t, 0), x) :=
  prod_mem_nhds (a.evolve.isOpen.mem_nhds (HyperfiniteJoining.zero_mem_scope ht)) univ_mem

lemma nhds (ht : t ∈ U) (x : AsymptoticVector3) : U ×ˢ univ ∈ 𝓝 (t, x) :=
  prod_mem_nhds (a.time.isOpen.mem_nhds ht) univ_mem

lemma path : EqOn (MovingDomain.dot P.y) (P.wind ∘ along P.y) (U ×ˢ Ω) :=
  fun _ hx => a.speed _ hx.1 _ hx.2

lemma glow_eq {w : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    (ht : t ∈ U) {f : AsymptoticVector3 → AsymptoticVector3}
    (hs : Function.support f ⊆ freeze P.y t '' Ω)
    (hc : ∀ x ∈ Ω, curlY P.y w (t, x) = f (P.y (t, x))) :
    freeze (glow (U ×ˢ Ω) P.y w) t = NearlyInternal.cBs f := by
  rw [freeze_glow, fibre_prod_of_mem ht, glowAt, ← freeze_curlY]
  exact congrArg NearlyInternal.cBs ((a.place ht).put_unique (fun x hx => (hc x hx).symm)
    (fun _ hn => of_not_not (fun ne => hn (hs ne))))

open Function (uncurry)

section Euler

/-! ## Leading motion -/

variable [NearlyInternal.ColKernelTheory]

lemma reg_wind (ht : t ∈ U) (x : AsymptoticVector3) : RegularAt (freeze P.wind t) x := by
  have m := a.joint ht x
  rw [wind_split]
  exact (a.evolve.ambient.regAt m).freeze.add (a.evolve.reg_b.regAt m).freeze

lemma grad {z} (hz : z ∈ U ×ˢ Ω) :
    strainY P.y z = frame P.wind (along P.y z) :=
  (jacY_congr .rfl (a.path.eventuallyEq_of_mem (a.move.nhds hz))).trans
    (jacY_along (a.place hz.1).toIsChange hz.2 (a.reg_wind hz.1 _))

lemma wind_curl (ht : t ∈ U) {x} (hx : x ∈ Ω) :
    ccurl univ (freeze P.wind t) (P.y (t, x)) = (P.base t).ω (P.y (t, x)) := by
  rw [wind_split]
  have m := a.joint ht (P.y (t, x))
  have f : RegularAt (P.ambient t) _ := (a.evolve.ambient.regAt m).freeze
  have g : RegularAt ((P.base t).b) _ := (a.evolve.reg_b.regAt m).freeze
  refine (f.ccurl_add g).trans ?_
  rw [a.potential _ ht _ hx, zero_add]
  exact congrFun (a.evolve.ccurl_b (HyperfiniteJoining.zero_mem_scope ht)) _

lemma curl {z} (hz : z ∈ U ×ˢ Ω) :
    curlY P.y (MovingDomain.dot P.y) z = (P.base z.1).ω (P.y z) := by
  change AsymptoticField.axial (strainY _ _) = _
  rw [a.grad hz, frame, ← ccurl_eq_axial]
  exact a.wind_curl hz.1 hz.2

lemma leading (ht : t ∈ U) :
    freeze (glow (U ×ˢ Ω) P.y (MovingDomain.dot P.y)) t = P.leading t :=
  a.glow_eq ht ((a.snap t ht).vort_support.trans (image_mono (band_one.trans a.one)))
    (fun _ hx => a.curl ⟨ht, hx⟩)

variable [YardLaws]

/-- Cauchy invariant: vorticity back on labels. -/
lemma invariant {z} (hz : z ∈ U ×ˢ Ω) :
    swirl P.y (MovingDomain.dot P.y) z = Plate.spin z.2 :=
  pull_unique (a.move.vol _ hz) ((a.move.frame_swirl
    (a.move.reg_dot.regAt (a.move.nhds hz)) hz).trans
    ((a.curl hz).trans (a.advect hz.1 hz.2)))

lemma hat {z} (hz : z ∈ U ×ˢ Ω) :
    crossHat (Plate.spin z.2) =
      (P.F z)ᵀ * MovingDomain.dot P.F z - (MovingDomain.dot P.F z)ᵀ * P.F z := by
  have g := a.move.regAt hz
  rw [← a.invariant hz, swirl_matrix g (a.move.reg_dot.regAt (a.move.nhds hz)),
    ← MovingDomain.dot_frame g, crossHat_axial, Matrix.transpose_mul, Matrix.transpose_transpose]
  rfl

lemma skew {z} (hz : z ∈ U ×ˢ Ω) (v) :
    ((P.F z)ᵀ * MovingDomain.dot P.F z - (MovingDomain.dot P.F z)ᵀ * P.F z) *ᵥ v =
      Plate.spin z.2 ⨯₃ v := by
  rw [← a.hat hz, crossHat_mulVec]

lemma tangent {z} (hz : z ∈ U ×ˢ Ω) {j k : Fin 3} (hj : j ≠ 2) (hk : k ≠ 2) :
    ((P.F z)ᵀ * ((strainY P.y z)ᵀ - strainY P.y z) * P.F z) j k = 0 := by
  have d : MovingDomain.dot P.F z = strainY P.y z * P.F z := a.move.dot_frame hz
  have e : (crossHat (Plate.spin z.2))ᵀ =
      (P.F z)ᵀ * ((strainY P.y z)ᵀ - strainY P.y z) * P.F z := by
    rw [a.hat hz, d]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      mul_sub, sub_mul, mul_assoc]
  rw [← e]
  exact crossHat_block (by simp [Plate.spin]) hk hj

theorem euler {h}
    (e : EqOn (uncurry P.ambient ∘ along P.y) h (U ×ˢ Ω)) :
    Euler (U ×ˢ Ω) (U ×ˢ yard 1) P.y h 0 where
  move := a.move
  reg := a.move.reg_dot
  inset := (Inlage.prod a.time a.region (a.inset.right (yard_mono (by norm_num)))).slice
  inside := by
    intro z hz ne
    rw [a.curl hz] at ne
    exact ⟨hz.1, a.support hz.1 hz.2 ne⟩
  div _ hz := a.move.div_dot hz
  velo z hz := by
    rw [a.path hz, wind_split, ← e hz]
    exact congrArg (_ + ·) (congrFun (a.leading hz.1).symm _)
  reg_force := .const _
  eqn z hz := by
    apply (a.move.dot_swirl_iff (.const _) hz).mp
    rw [((a.move.swirl_zero_iff (.const _) hz).mpr (curlY_const _))]
    have s := (a.move.reg_swirl a.move.reg_dot).regAt (a.move.nhds hz)
    refine (s.dirDerivWithin_left _).symm.trans ?_
    refine (dirDerivWithin_congr_near (g := fun _ => Plate.spin z.2) ?_ _).trans
      (dirDerivWithin_const ..)
    filter_upwards [a.time.isOpen.mem_nhds hz.1] with t ht
    exact a.invariant ⟨ht, hz.2⟩

end Euler

/-! ## Variation -/

variable {z : 𝓡 × AsymptoticVector3}

lemma evolves : Vortex.Proof.Evolves (HyperfiniteJoining.scope U) P.ambient Page.gamma P.layer :=
  a.evolve

lemma solenoidal (ht : t ∈ U) : cdiv univ (P.layer.omega1 t) = 0 :=
  funext (Vortex.Proof.divδ a.evolves (HyperfiniteJoining.zero_mem_scope ht))

lemma shown (ht : t ∈ U) :
    Function.support (P.layer.omega1 t) ⊆ freeze P.y t '' yard 6 :=
  (a.snap t ht).var_support.trans (image_mono band_six)

lemma reg_omega : RegularOn (uncurry P.layer.omega1) (U ×ˢ univ) :=
  a.evolve.reg_omega1.mono fun _ h => ⟨HyperfiniteJoining.zero_mem_scope h.1, trivial⟩

variable [NearlyInternal.ColKernelTheory]

lemma reg_b1 : RegularOn (uncurry P.layer.b1) (U ×ˢ univ) :=
  a.evolve.reg_b1.mono fun _ h => ⟨HyperfiniteJoining.zero_mem_scope h.1, trivial⟩

lemma reg_credit : RegularOn P.credit (U ×ˢ Ω) := by
  rw [credit_eq]
  exact a.reg_b1.comp a.move.reg_along fun _ h => ⟨h.1, trivial⟩

/-- Source term in the transport equation, before taking curl. -/
def parcel (P : Playhead) (t : 𝓡) (y : AsymptoticVector3) :=
  (P.layer.b1 t y ⨯₃ (P.base t).ω y) + Page.gamma t • (P.base t).force y

lemma reg_parcel (ht : t ∈ U) (y) : RegularAt (parcel P t) y := by
  have n := a.nhds ht y
  have m := a.joint ht y
  exact ((a.reg_b1.regAt n).freeze.cross (a.evolve.reg.fst.regAt m).freeze).add
    ((RegularAt.const _).smul (a.evolve.reg_force.regAt m).freeze)

lemma variation (ht : t ∈ U) (y) :
    Material.vort t (freeze P.wind t) P.layer.omega1 (parcel P t) y :=
  (Vortex.Proof.variation a.evolves (HyperfiniteJoining.zero_mem_scope ht) y).trans
    (congrArg (fun f => ccurl univ f y) (funext fun _ => add_assoc ..))

lemma change (hz : z ∈ U ×ˢ Ω) :
    Material.Change z.1 (fun _ => 0) (freeze P.wind z.1) (freeze P.y) z.2 where
  base := .const _
  space := a.reg_wind hz.1 _
  chart := a.move.regAt hz
  drives := eventually_of_mem (a.region.isOpen.mem_nhds hz.2) fun _ hx =>
    a.path ⟨hz.1, hx⟩

lemma laws1 (hz : z ∈ U ×ˢ Ω) :
    curlY P.y P.credit z = P.layer.omega1 z.1 (P.y z) ∧ divY P.y P.credit z = 0 := by
  rw [curlY, divY, credit_eq, jacY_along (p := z) (w := uncurry P.layer.b1)
    (a.place hz.1).toIsChange hz.2 (a.reg_b1.regAt (a.nhds hz.1 _)).freeze,
    frame, ← ccurl_eq_axial, trace_jacobianWithin]
  exact (a.evolve.delta_laws (HyperfiniteJoining.zero_mem_scope hz.1) _).symm

lemma self1 (ht : t ∈ U) : freeze (glow (U ×ˢ Ω) P.y P.credit) t = P.layer.b1 t := by
  rw [a.evolve.induced (HyperfiniteJoining.zero_mem_scope ht)]
  exact a.glow_eq ht ((a.shown ht).trans (image_mono a.inset.sub))
    (fun _ hx => (a.laws1 ⟨ht, hx⟩).1)

/-- The variation, still with the curvature-force source in physical
form (we identify this as the stress source below). -/
theorem delta_of_force {f} (r : RegularOn f (U ×ˢ Ω))
    (e : ∀ z ∈ U ×ˢ Ω, f z = Page.gamma z.1 • (P.base z.1).force (P.y z)) :
    Delta (U ×ˢ Ω) (U ×ˢ yard 6) P.y P.credit 0 f where
  move := a.move
  reg := a.reg_credit
  inset := (Inlage.prod a.time a.region a.inset).slice
  inside := by
    intro z hz ne
    rw [(a.laws1 hz).1] at ne
    exact ⟨hz.1, a.support1 hz.1 hz.2 ne⟩
  div _ hz := (a.laws1 hz).2
  velo z hz := by
    rw [Pi.zero_apply, zero_add]
    exact congrFun (a.self1 hz.1).symm _
  reg_force := r
  eqn z hz := by
    apply (a.move.dot_swirl_drive_iff a.reg_credit (r.regAt (a.move.nhds hz)) hz).mp
    -- Physical two-form transport → impulse equation in labels.
    have h : Material.vort z.1 (fun _ => 0) (freeze (swirl P.y P.credit))
        (freeze (oneForm P.y (fun z => swirlDrive P.y P.credit z + f z)) z.1) z.2 := by
      refine ((a.change hz).vort_iff (a.move.det z hz)
        (a.reg_omega.regAt (a.nhds hz.1 _))
        (congrFun (a.solenoidal hz.1) _) (a.reg_parcel hz.1 _) ?_ ?_).mp (a.variation hz.1 _)
      · filter_upwards [a.move.nhds hz] with p hp
        rw [(a.place hp.1).adjugate hp.2]
        exact (a.move.swirl_eq (a.reg_credit.regAt (a.move.nhds hp)) hp).trans
          (congrArg _ (a.laws1 hp).1)
      · filter_upwards [a.region.isOpen.mem_nhds hz.2] with x hx
        have m : (z.1, x) ∈ U ×ˢ Ω := ⟨hz.1, hx⟩
        simp only [freeze, oneForm, swirlDrive, a.curl m, e _ m]
        rfl
    simp only [Material.vort, map_zero, LinearMap.zero_apply, zero_add] at h
    have s := (a.move.reg_swirl a.reg_credit).regAt (a.move.nhds hz)
    exact (s.dirDerivWithin_left _).symm.trans h

end Spun
end

/-! ## Circle stress -/

namespace Spun

variable {P : Playhead} {z : 𝓡 × AsymptoticVector3} {t : 𝓡} {x : AsymptoticVector3}

variable [Farm] [Page]
open Farm

/-- The circle stress has physical sign built into this coefficient. -/
def mass (t : 𝓡) (x : AsymptoticVector3) := -(Page.gamma t * garden.a x ^ 2)

/-- Horizontal, divergence-free vector on labels. -/
def hoop (t : 𝓡) (x : AsymptoticVector3) := mass t x • O2.spin x

/-- Pulling back the row fluxes. One direction stays physical; the
other becomes a multiple of the spin generator. -/
lemma row (h : (P.F z).det ≠ 0) :
    P.circle z * ((P.F z)⁻¹)ᵀ = Matrix.vecMulVec (P.axis z) (hoop z.1 z.2) := by
  rw [Playhead.circle, ← neg_mul, mul_smul, ← Matrix.vecMulVec_smul, Playhead.rescale,
    Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Playhead.string,
    inv_mulVec _ h.isUnit,
    ← Matrix.vecMulVec_smul]
  rfl

lemma column (h : (P.F z).det ≠ 0) :
    (P.circle z * ((P.F z)⁻¹)ᵀ) *ᵥ asymptoticUnitVec 2 = 0 := by
  rw [row h]
  ext i
  simp [asymptoticUnitVec, hoop, Matrix.vecMulVec]

variable [Params] [YardLaws]

lemma regular_mass : Regular (mass t) :=
  ((RegularOn.const _).mul (YardLaws.bands.weight.reg.pow 2)).neg

lemma regular_hoop : Regular (hoop t) := regular_mass.smul (RegularOn.id.clm O2.spin)

lemma div_hoop : cdiv univ (hoop t) x = 0 := by
  refine O2.cdiv_smul_spin (b := mass t) (fun _ _ => ?_) _
  rw [mass, YardLaws.bands.weight.circular]; rfl

lemma inside {U : Set 𝓡} {Ω : Set AsymptoticVector3} :
    Inside (U ×ˢ Ω) (U ×ˢ yard 6) P.circle := by
  intro z hz ne
  refine ⟨hz.1, band_six (YardLaws.bands.weight_support ?_)⟩
  change garden.a z.2 ≠ 0
  exact fun e => ne (by simp [Playhead.circle, e])

variable {U : Set 𝓡} {Ω : Set AsymptoticVector3} (a : Spun P U Ω)
include a

lemma regular (r : RegularOn Page.gamma U) : RegularOn P.circle (U ×ˢ Ω) := by
  let S := U ×ˢ (Ω ∩ work)
  obtain ⟨d, b⟩ := a.band_reg ((a.time.prod (a.region.inter work_region)).isOpen)
    (prod_mono .rfl inter_subset_left) (prod_mono .rfl inter_subset_right)
  have w : RegularOn (fun z => garden.a z.2) S := YardLaws.bands.weight.reg.onSet.liftRight
  have inner : RegularOn P.circle S :=
    ((r.liftLeft.mul (w.pow 2)).mul d).neg.smul (b.vecMulVec b)
  -- Extend by zero.
  have j : Inset (Ω ∩ work) (yard 6) :=
    (work_inset.preimage work_region a.region NearlyInternalOn.id a.inset).right fun _ h => ⟨h, h⟩
  exact ((Inlage.prod a.time (a.region.inter work_region) j).reg inner inside).mono
    (prod_mono .rfl (subset_univ _))

lemma inner (r : RegularOn Page.gamma U) (ht : t ∈ U) (hx : x ∈ Ω) (hw : x ∈ work) :
    (-sdivY P.y P.circle) (t, x) = Page.gamma t • (P.base t).force (P.y (t, x)) := by
  let f := fun y => Raw.dir ((P.base t).W y)
  let Y := freeze P.y t
  let W := (P.base t).W
  have m : (t, x) ∈ U ×ˢ Ω := ⟨ht, hx⟩
  have w : RegularAt W (Y x) :=
    (a.evolve.reg.snd.fst.regAt (a.joint ht _)).freeze
  have ne : W (Y x) ≠ 0 := (a.snap _ ht).live _ hw
  have g : RegularAt f (Y x) := ((w.clen ne).inv (clen_eq_zero.not.mpr ne)).smul w
  have k := (a.place ht).regAt hx
  have spin : dirDerivWithin univ (O2.spin x) Y x = W (Y x) := ((a.snap _ ht).tangent _ hw).symm
  have weight : (P.base t).a (P.y (t, x)) = garden.a x := (a.snap _ ht).weight _ hw
  rw [Raw.force, weight]
  ext i
  have eq : (fun y => (freeze P.circle t y * ((jacobianWithin univ Y y)⁻¹)ᵀ) i) =ᶠ[𝓝 x]
      fun y => f (Y y) i • hoop t y := by
    filter_upwards [a.region.isOpen.mem_nhds hx, work_region.isOpen.mem_nhds hw] with y h h'
    change (P.circle _ * ((P.F (t, y))⁻¹)ᵀ) i = _
    rw [row (a.move.det _ ⟨ht, h⟩)]
    have : P.axis (t, y) = f (Y y) := by
      rw [Playhead.axis, Playhead.D, a.string_eq ht h']; rfl
    rw [this]
    rfl
  -- Label divergence of a radial-amplitude circular flux times
  -- the i-th direction component.
  change -sdivAt Y (freeze P.circle t) x i =
    Page.gamma t * (garden.a x ^ 2 * dirDerivWithin univ (W (Y x)) f (Y x) i)
  have p : Place Ω Y := a.place ht
  rw [← p.sdiv_pull (((a.regular r).regAt (a.move.nhds m)).freeze) hx, cdiv_congr eq,
    ((g.apply i).comp k).cdiv_smul regular_hoop.atPoint, div_hoop, mul_zero, add_zero,
    hoop, dirDerivWithin_smul_dir, (g.apply i).cdr.dirDerivWithin_after k.cdr,
      spin, g.cdr.dirDerivWithin_apply, smul_eq_mul, mass,
    neg_mul, neg_neg, mul_assoc]

lemma force (r : RegularOn Page.gamma U) (z) (hz : z ∈ U ×ˢ Ω) :
    (-sdivY P.y P.circle) z = Page.gamma z.1 • (P.base z.1).force (P.y z) := by
  by_cases h : z.2 ∈ yard 6
  · exact a.inner r hz.1 hz.2 (yard_band (by norm_num) h)
  have w : (P.base z.1).a (P.y z) = 0 :=
    of_not_not fun ne => h (a.carry hz.1 band_six a.inset.sub hz.2
      ((a.snap _ hz.1).weight_support ne))
  have o := a.move.isOpen.sdiff (isClosed_univ.prod (YardLaws.isClopen 6).isClosed)
  rw [Pi.neg_apply, ((inside.weaken (prod_mono (subset_univ _) .rfl)).sdivY o).eq_zero hz
    (fun k => h k.2), Raw.force, w]
  simp

theorem circle [NearlyInternal.ColKernelTheory] (r : RegularOn Page.gamma U) :
    Delta (U ×ˢ Ω) (U ×ˢ yard 6) P.y P.credit 0 (-sdivY P.y P.circle) :=
  a.delta_of_force (a.move.reg_sdivY (a.regular r)).neg (a.force r)

end Spun

/-! ## Applying to screen and disk -/

namespace Played

open Plate Address

variable {i : ℕ}

wvariable OnScreen

lemma front (hi : i ≤ t1.m) : (play i).FrontLaw i n k := OnScreen.front.each hi

lemma curl_disk {f : AsymptoticVector3 → AsymptoticVector3} (g : ∀ x, f x ≠ 0 → x ∈ k) :
    Function.support (ccurl univ f) ⊆ disk :=
  calc
    _ ⊆ tsupport f := (subset_tsupport _).trans (tsupport_ccurl_subset ..)
    _ ⊆ k := closure_minimal (fun x => g x) OnScreen.front.compact.isClosed
    _ ⊆ disk := OnScreen.front.sub

section

variable [YardLaws]

lemma screen (hi : i ≤ t1.m) : Spun (play i) (LaunchDepth.Track.screen t1 i) work := by
  have s := OnScreen.steps hi
  exact {
    s with
    time := LaunchDepth.Track.open_screen t1 _
    region := work_region
    move := Move.build ((LaunchDepth.Track.open_screen t1 _).prod work_region) s.reg
      (fun t _ hx _ hy => (s.snap _ hx.1).inj hx.2 hy.2)
      (fun z hz => (s.snap _ hz.1).det _ hz.2)
    inset := work_inset
    potential t ht x hx :=
      (s.evolve.harmonic _ (HyperfiniteJoining.zero_mem_scope ht) _ (fun e =>
        (s.snap _ ht).live _ hx (congrArg (fun v => v.2.1) e))).2
  }

section
omit [YardLaws]
variable [Days] [AddressOK]

lemma stage_disk [HarmCol] (hi : i ≤ t1.m) : Spun (play i) (stage i) disk := by
  have f := front hi
  exact {
    f.steps with
    time := (Days.card hi).stage_open
    region := AddressOK.region
    move := Move.build ((Days.card hi).stage_open.prod AddressOK.region) f.steps.reg
      (fun t _ hx _ hy => f.inj t hx.1 hx.2 hy.2)
      (fun z hz => f.det _ hz.1 _ hz.2)
    inset := ⟨k, OnScreen.front.compact,
      (yard_band (by norm_num)).trans OnScreen.front.contains, OnScreen.front.sub⟩
    potential t ht x hx := by
      rw [f.program ht]
      exact VJet.ccurl_ceval ..
  }

end

variable [NearlyInternal.ColKernelTheory] [HarmCol]

omit [Day] [Hall] [Address] [OnScreen] [HarmCol] in
lemma turn {U : Set 𝓡} {Ω : Set AsymptoticVector3} (a : Spun (play i) U Ω) :
    Turn i (U ×ˢ Ω) where
  move := a.move
  skew _ hz := ⟨a.advect hz.1 hz.2,
    (congrArg norm (a.curl hz).symm).trans (norm_axial_eq _)⟩

variable [Days] [AddressOK]

lemma spinLaw : SpinLaw where
  impulse := by
    have z := Nat.zero_le t1.m
    have t := (Days.card z).launch_stage
    funext x
    by_cases h : x ∈ disk
    · exact pull_unique ((front z).det _ t _ h)
        (((front z).impulse _ t _ h).trans ((stage_disk z).advect t h))
    have e : ccurl univ n x = 0 :=
      of_not_not fun ne => h (curl_disk OnScreen.front.n_inside ne)
    exact e.trans (spin_yard fun hx => h (work_disk (yard_band (by norm_num) hx))).symm
  skew hi z hz := (screen hi).skew hz

lemma turns : Turns where
  screen hi := turn (screen hi)
  disk hi := turn (stage_disk hi)

end

/-! ## Launches and impulse -/

variable [Days]
variable [NearlyInternal.ColKernelTheory]
  {U : Set 𝓡} {Ω : Set AsymptoticVector3} (hi : i ≤ t1.m)
include hi

omit [Days] in
lemma launch (a : Spun (play i) U Ω) (sub : Ω ⊆ disk) {t} (ht : t ∈ U) (hs : t ∈ stage i) :
    Launch Ω (freeze (play i).y t) (freeze (MovingDomain.dot (play i).y) t) n ∧
    Launch Ω (freeze (play i).y t) (freeze (play i).credit t) (freeze (play i).m t) := by
  constructor
  · refine Launch.of_curl (a.place ht) (a.move.reg_dot.holdLeft ht) OnScreen.front.reg.onSet ?_
    intro x hx
    rw [← freeze_curlY, freeze]
    exact (a.curl ⟨ht, hx⟩).trans ((front hi).impulse _ hs _ (sub hx)).symm
  · refine Launch.of_curl (a.place ht) (a.reg_credit.holdLeft ht)
      ((front hi).m_reg.holdLeft hs).onSet ?_
    intro x hx
    rw [← freeze_curlY, freeze]
    exact (a.laws1 ⟨ht, hx⟩).1.trans ((front hi).m_curl _ hs _ (sub hx)).symm

lemma live [YardLaws] [Repinning.Base] (a : Spun (play i) U Ω)
    (start : stage i ⊆ U) (sub : Ω ⊆ disk) (r : RegularOn Page.gamma U)
    (air : EqOn (Function.uncurry (play i).ambient ∘ along (y i)) ((play i).air i) (U ×ˢ Ω)) :
    (play i).Live n i U Ω where
  pure := a.euler air
  circle := a.circle r
  regular := a.regular r
  inside := Spun.inside
  self0 _ := a.leading
  self1 _ := a.self1
  start0 := (launch hi a sub (start (Days.card hi).launch_stage) (Days.card hi).launch_stage).1
  start1 := (launch hi a sub (start (Days.card hi).launch_stage) (Days.card hi).launch_stage).2
  column _ hz := Spun.column (a.move.det _ hz)
  tangent _ hz _ _ := a.tangent hz

variable [HarmCol] [AddressOK]

section

omit [NearlyInternal.ColKernelTheory]

lemma oneForm_cash {z} (hz : z ∈ stage i ×ˢ disk) :
    oneForm (y i) (play i).cash z = (play i).m z :=
  mulVec_invT _ ((stage_disk hi).move.det _ hz).isUnit _

lemma reg_cash : RegularOn (play i).cash (stage i ×ˢ disk) :=
  (stage_disk hi).move.reg_inv.transpose.mulVec ((front hi).m_reg.mono fun _ h => ⟨h.1, trivial⟩)

omit [Days] [HarmCol] [AddressOK] in
lemma inside : Inside (stage i ×ˢ disk) (stage i ×ˢ k) (play i).cash := by
  intro z hz ne
  refine ⟨hz.1, (front hi).m_inside _ hz.1 _ fun e => ne ?_⟩
  rw [Playhead.cash, e, Matrix.mulVec_zero]

end

/-- The Leray projection of the impulse is exactly the velocity variation:
they have the same curl by the label launch relation, and are both
reconstructed from their curls. -/
lemma representation {t} (ht : t ∈ stage i) :
    NearlyInternal.cLeray (put disk (freeze (y i) t)
      (freeze (play i).cash t)) = (play i).layer.b1 t := by
  have a := stage_disk hi
  have p := a.place ht
  have r : RegularOn (freeze (play i).cash t) disk := (reg_cash hi).holdLeft ht
  have s : Inside disk k (freeze (play i).cash t) :=
    fun _ hx ne => (inside hi ⟨ht, hx⟩ ne).2
  have j := Inset.of_kSet OnScreen.front.compact OnScreen.front.sub
  rw [← NearlyInternal.cBs_ccurl (p.regular_put j r s) (p.supp_put j s), p.ccurl_put j r s,
    ← a.self1 ht, freeze_glow, fibre_prod_of_mem ht, glowAt]
  refine congrArg NearlyInternal.cBs (p.put_congr (fun _ _ => rfl) ?_)
  intro x hx
  rw [(launch hi a .rfl ht ht).2.curl_eq hx,
      ← p.curl_unpull (r.regAt (p.nhds hx)) hx]
  refine congrArg _ (ccurl_congr (eventually_of_mem (p.nhds hx) ?_))
  intro x hx
  have g := oneForm_cash hi (z := (t, x)) ⟨ht, hx⟩
  rw [oneForm, frame] at g
  exact g

variable [YardLaws]

lemma cash (r : RegularOn Page.gamma (stage i)) : (play i).CashLaw i k where
  reg := reg_cash hi
  inside := inside hi
  launch _ hx := oneForm_cash hi ⟨(Days.card hi).launch_stage, hx⟩
  representation _ := representation hi
  evolution z hz := by
    have a := stage_disk hi
    have d := dot_congr (eventually_of_mem (a.move.nhds hz) (fun _ hx => oneForm_cash hi hx))
    rw [a.move.dot_oneForm ((reg_cash hi).regAt (a.move.nhds hz)) hz, oneForm] at d
    have e := pull_unique ((Matrix.det_transpose _).trans (a.move.vol _ hz))
      (d.trans ((front hi).m_dot _ hz.1 _ hz.2))
    have c := a.force r _ hz
    rw [(front hi).one _ hz.1, one_smul, Pi.neg_apply] at c
    dsimp only
    rw [Matrix.sub_mulVec, ← swirlDrive_eq, sub_eq_add_neg, swirlDrive, a.curl hz, c]
    rw [swirlDrive_eq, recoil] at e
    refine Eq.trans ?_ e
    abel

omit [NearlyInternal.ColKernelTheory] [YardLaws] in
lemma support1 {t} (ht : t ∈ stage i) :
    Function.support (ccurl univ (freeze (play i).m t)) ⊆ yard 6 := by
  intro x hx
  have b := curl_disk ((front hi).m_inside _ ht) hx
  exact (stage_disk hi).support1 ht b (fun e =>
    hx (pull_unique ((front hi).det _ ht _ b) (((front hi).m_curl _ ht _ b).trans
      (e.trans (Matrix.mulVec_zero _).symm))))

omit hi
wvariable Incident Clear Safety Work FarApart Calendar

theorem current : CurrentLaws := by
  have reg : Regular Page.gamma := ((RegularOn.const _).add ((RegularOn.const _).mul Work.reg)).congr
    (fun t _ => Work.gamma t)
  exact {
    screen := by
      intro i r hi hr lt
      have sub := yard_band lt
      let a := (screen hi).restrict (YardLaws.region r) sub (YardLaws.margin hr (by norm_num))
      refine live hi a (Days.card hi).stage_subset (sub.trans work_disk) reg.onSet ?_
      exact fun _ h => Incident.shorter hi _ h.1 _ (Clear.label hi _ h.1 _ (sub h.2))
    disk := by
      intro i hi
      let a := stage_disk hi
      refine live hi a .rfl .rfl reg.onSet ?_
      exact fun _ h => Incident.shorter hi _ ((Days.card hi).stage_subset h.1) _
        (Safety.early ((front_lt h.1.2).le.trans (by norm_num)) _ (a.cage _ h.1 _ h.2))
    cash hi := cash hi reg.onSet
    support := by
      rw [spinLaw.impulse]
      exact fun _ hx => of_not_not fun no => hx (spin_yard no)
    support1 hi := support1 hi (Days.card hi).launch_stage
  }

end Played
end

public theorem turns [NearlyInternal.ColKernelTheory] [HarmCol] :
    WStep (Days AddressOK Plate.OnScreen YardLaws)
      (Plate.Turns : Plate.SpinLaw) := by
  filter_upwards
  intros
  exact ⟨Played.turns, Played.spinLaw⟩

public theorem current [NearlyInternal.ColKernelTheory] [HarmCol] :
    WStep (FarApart Calendar Days AddressOK Plate.OnScreen YardLaws Plate.Clear
      Safety Plate.Incident Plate.Work)
      (: Plate.CurrentLaws) := by
  filter_upwards
  intros
  exact Played.current

end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
