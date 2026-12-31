module

public import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.VectorOps


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

local notation "ST" => (𝓡 × AsymptoticVector3)
local notation "Vec" => ST → AsymptoticVector3

/-! ## Label curl -/

section

section

variable {T : Type} (Y v : T × AsymptoticVector3 → AsymptoticVector3)

/-- The label covector of a velocity. -/
def oneForm (x : T × AsymptoticVector3) : AsymptoticVector3 := (frame Y x)ᵀ *ᵥ v x

def labelCurl (x : T × AsymptoticVector3) : AsymptoticVector3 := ccurl univ (freeze v x.1) x.2

/-- The vorticity pulled back to labels. Cauchy invariant. -/
def swirl := labelCurl (oneForm Y v)

lemma swirl_slice (x : T × AsymptoticVector3) :
    swirl Y v x = ccurl univ
      (fun a => (jacobianWithin univ (freeze Y x.1) a)ᵀ *ᵥ freeze v x.1 a) x.2 :=
  rfl

end

section
variable {T : Type} {v w : T × AsymptoticVector3 → AsymptoticVector3} {x : T × AsymptoticVector3}

lemma labelCurl_eq : labelCurl v x = axial (frame v x) :=
  ccurl_eq_axial _ _ _

lemma labelCurl_zero : labelCurl (fun _ => 0) x = 0 := ccurl_const _ _ _

lemma labelCurl_congr [TopologicalSpace T] (h : v =ᶠ[𝓝 x] w) : labelCurl v x = labelCurl w x :=
  ccurl_congr (eventually_freeze h)

end

section

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]
variable {S : Set (T × AsymptoticVector3)}
  {Y Z v w : T × AsymptoticVector3 → AsymptoticVector3} {x : T × AsymptoticVector3}

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.labelCurl (hv : RegularOn v S) (ho : IsOpen S) :
    RegularOn (labelCurl v) S :=
  (hv.frame ho).axial.congr fun _ _ => MovingDomain.labelCurl_eq

lemma labelCurl_add (hv : RegularAt v x) (hw : RegularAt w x) :
    labelCurl (fun z => v z + w z) x = labelCurl v x + labelCurl w x :=
  hv.freeze.ccurl_add hw.freeze

lemma labelCurl_sub (hv : RegularAt v x) (hw : RegularAt w x) :
    labelCurl (fun z => v z - w z) x = labelCurl v x - labelCurl w x :=
  hv.freeze.ccurl_sub hw.freeze

namespace Move

lemma swirl_eq (h : Move S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    swirl Y v x = (frame Y x)⁻¹ *ᵥ curlY Y v x := by
  change swirl Y v x = (frame Y x)⁻¹ *ᵥ freeze (curlY Y v) x.1 x.2
  rw [swirl_slice, freeze_curlY, frame]
  exact (h.place x.1).curl_pull hv.freeze hx

lemma frame_swirl (h : Move S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    frame Y x *ᵥ swirl Y v x = curlY Y v x := by
  rw [h.swirl_eq hv hx, mulVec_inv _ (h.det x hx).isUnit]

lemma swirl_eq_iff (h : Move S Y) (hv : RegularAt v x) (hw : RegularAt w x) (hx : x ∈ S) :
    swirl Y v x = swirl Y w x ↔ curlY Y v x = curlY Y w x := by
  constructor
  · intro he
    rw [← h.frame_swirl hv hx, ← h.frame_swirl hw hx, he]
  · intro he
    rw [h.swirl_eq hv hx, h.swirl_eq hw hx, he]

lemma swirl_zero_iff (h : Move S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    swirl Y v x = 0 ↔ curlY Y v x = 0 := by
  constructor
  · intro he
    rw [← h.frame_swirl hv hx, he, Matrix.mulVec_zero]
  · intro he
    rw [h.swirl_eq hv hx, he, Matrix.mulVec_zero]

lemma swirl_add (h : Move S Y) (hv : RegularAt v x) (hw : RegularAt w x) (hx : x ∈ S) :
    swirl Y (fun z => v z + w z) x = swirl Y v x + swirl Y w x := by
  rw [h.swirl_eq (hv.add hw) hx, h.swirl_eq hv hx, h.swirl_eq hw hx, curlY_add hv hw,
    Matrix.mulVec_add]

end Move

lemma swirl_matrix (hy : RegularAt Y x) (hv : RegularAt v x) :
    swirl Y v x = axial ((frame Y x)ᵀ * frame v x) := by
  rw [swirl_slice]
  exact ccurl_jacobianWithin_transpose hy.freeze hv.freeze

lemma swirl_self (hy : RegularAt Y x) : swirl Y Y x = 0 := by
  rw [swirl_matrix hy hy, axial_eq_zero]
  simp [Matrix.IsSymm]

variable [ModelVectorSpace T T₀]

lemma Travel.reg_oneForm (h : Travel S Y) (hv : RegularOn v S) : RegularOn (oneForm Y v) S :=
  h.reg_frame.transpose.mulVec hv

lemma Travel.reg_swirl (h : Travel S Y) (hv : RegularOn v S) : RegularOn (swirl Y v) S :=
  (h.reg_oneForm hv).labelCurl h.isOpen

lemma dirDerivWithin_labelCurl (hv : RegularAt v x) (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (labelCurl v) x = labelCurl (dirDerivWithin univ d v) x := by
  have he : labelCurl v = fun z => axial (frame v z) := funext fun _ => labelCurl_eq
  rw [he, dirDerivWithin_axial hv.frame, dirDerivWithin_frame hv, ← labelCurl_eq]

lemma dirDerivWithin_swirl (hy : RegularAt Y x) (hv : RegularAt v x) (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (swirl Y v) x = swirl (dirDerivWithin univ d Y) v x +
      swirl Y (dirDerivWithin univ d v) x := by
  have hF := hy.frame
  have hG := hv.frame
  have he : swirl Y v =ᶠ[𝓝 x] (fun z => axial ((frame Y z)ᵀ * frame v z)) :=
    (hy.eventually.and hv.eventually).mono fun _ hz => swirl_matrix hz.1 hz.2
  rw [dirDerivWithin_congr he, dirDerivWithin_axial
    (hF.transpose.matMul hG), hF.cdr.transpose.dirDerivWithin_matMul hG.cdr,
    hF.cdr.dirDerivWithin_transpose, dirDerivWithin_frame hy, dirDerivWithin_frame hv, axial_add,
    swirl_matrix (hy.cd d) hv, swirl_matrix hy (hv.cd d)]

end

/-! ## Time evolution -/

variable {S : Set (𝓡 × AsymptoticVector3)}
  {Y Z v w : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {x : 𝓡 × AsymptoticVector3}
variable {K : Set (𝓡 × AsymptoticVector3)} {h f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}

lemma dot_swirl (hy : RegularAt Y x) :
    dot (swirl Y (dot Y)) x = swirl Y (dot (dot Y)) x := by
  unfold dot
  rw [dirDerivWithin_swirl hy (hy.cd _), swirl_self (hy.cd _), zero_add]

lemma Move.dot_swirl_iff (g : Move S Y) (hf : RegularAt f x) (hx : x ∈ S) :
    dot (swirl Y (dot Y)) x = swirl Y f x ↔
      curlY Y (dot (dot Y)) x = curlY Y f x := by
  rw [dot_swirl (g.regAt hx)]
  exact g.swirl_eq_iff (((g.regAt hx).cd _).cd _) hf hx

lemma Euler.dot_swirl (e : Euler S K Y h f) (hx : x ∈ S) :
    dot (swirl Y (dot Y)) x = swirl Y f x :=
  (e.move.dot_swirl_iff (e.reg_force.regAt (e.move.nhds hx)) hx).mpr (e.eqn x hx)

lemma Starts.swirl_eq {a : 𝓡} {m : AsymptoticVector3 → AsymptoticVector3}
    (l : Starts S Y v a m) {b : AsymptoticVector3} (hb : (a, b) ∈ S) :
    swirl Y v (a, b) = ccurl univ m b := by
  rw [swirl_slice]
  exact l.curl b hb

lemma Move.vorticity (g : Move S Y) (hv : RegularOn v S) (hx : x ∈ S) :
    dot (curlY Y v) x =
      strainY Y x *ᵥ curlY Y v x + frame Y x *ᵥ dot (swirl Y v) x := by
  have he : curlY Y v =ᶠ[𝓝 x] (fun z => frame Y z *ᵥ swirl Y v z) :=
    mem_of_superset (g.nhds hx) fun _ hz => (g.frame_swirl (hv.regAt (g.nhds hz)) hz).symm
  have hcd : dot (fun z => frame Y z *ᵥ swirl Y v z) x =
      dot (frame Y) x *ᵥ swirl Y v x + frame Y x *ᵥ dot (swirl Y v) x :=
    (g.regAt hx).frame.cdr.dirDerivWithin_mulVec ((g.reg_swirl hv).regAt (g.nhds hx)).cdr _
  rw [dot_congr he, hcd, g.dot_frame hx, ← Matrix.mulVec_mulVec,
    g.frame_swirl (hv.regAt (g.nhds hx)) hx]

lemma Euler.vorticity (e : Euler S K Y h f) (hx : x ∈ S) :
    dot (curlY Y (dot Y)) x =
      strainY Y x *ᵥ curlY Y (dot Y) x + curlY Y f x := by
  rw [e.move.vorticity e.reg hx, e.dot_swirl hx,
    e.move.frame_swirl (e.reg_force.regAt (e.move.nhds hx)) hx]

/-- Source term from the background vorticity in the linearized equation. -/
def swirlDrive (Y v : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
    (x : 𝓡 × AsymptoticVector3) : AsymptoticVector3 :=
  v x ⨯₃ curlY Y (dot Y) x

private lemma cross_curlY (a : AsymptoticVector3) :
    a ⨯₃ curlY Y v x = (jacY Y v x)ᵀ *ᵥ a - jacY Y v x *ᵥ a := by
  rw [← cross_anticomm, curlY, cross_axial, Matrix.sub_mulVec, neg_sub]

lemma swirlDrive_eq :
    swirlDrive Y v x = (strainY Y x)ᵀ *ᵥ v x - strainY Y x *ᵥ v x :=
  cross_curlY _

lemma Travel.reg_swirlDrive (g : Travel S Y) (hv : RegularOn v S) :
    RegularOn (swirlDrive Y v) S :=
  hv.cross (g.reg_curlY g.reg_dot)

/-- Covector evolution operator: material plus transpose-strain
on physical components, hence plain dot on label components. -/
def haul (Y n : Vec) (q : ST) :=
  dot n q + (strainY Y q)ᵀ *ᵥ n q

lemma haul_swirl (Y n : Vec) :
    haul Y n = fun q => swirlDrive Y n q + recoil Y n q := by
  ext1 q
  rw [haul, swirlDrive_eq, recoil]
  abel

lemma Travel.dot_oneForm_haul (g : Travel S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    dot (oneForm Y v) x = oneForm Y (haul Y v) x := by
  have hd := g.dot_frame hx
  have hr := (g.regAt hx).frame.cdr
  unfold oneForm haul
  unfold dot at hd ⊢
  rw [hr.transpose.dirDerivWithin_mulVec hv.cdr,
    hr.dirDerivWithin_transpose, hd, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, add_comm ((strainY Y x)ᵀ *ᵥ _)]

lemma haul_form (g : Move S Y) (r : RegularOn v S) (hx : x ∈ S) :
    dot (oneForm Y v) x = oneForm Y (haul Y v) x :=
  g.dot_oneForm_haul (r.regAt (g.nhds hx)) hx

lemma Travel.dot_oneForm (g : Travel S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    dot (oneForm Y v) x = oneForm Y (fun z => swirlDrive Y v z + recoil Y v z) x := by
  rw [g.dot_oneForm_haul hv hx, haul_swirl]

lemma Travel.dot_swirl_drive (g : Travel S Y) (hv : RegularOn v S) (hx : x ∈ S) :
    dot (swirl Y v) x = swirl Y (fun z => swirlDrive Y v z + recoil Y v z) x := by
  unfold swirl dot
  rw [dirDerivWithin_labelCurl ((g.reg_oneForm hv).regAt (g.nhds hx))]
  exact labelCurl_congr (mem_of_superset (g.nhds hx)
    fun _ hz => g.dot_oneForm (hv.regAt (g.nhds hz)) hz)

lemma Move.dot_swirl_drive_iff (g : Move S Y) (hv : RegularOn v S) (hf : RegularAt f x) (hx : x ∈ S) :
    dot (swirl Y v) x = swirl Y (fun z => swirlDrive Y v z + f z) x ↔
      curlY Y (recoil Y v) x = curlY Y f x := by
  have hd := (g.reg_swirlDrive hv).regAt (g.nhds hx)
  have hr := (g.reg_recoil hv).regAt (g.nhds hx)
  rw [g.dot_swirl_drive hv hx, g.swirl_add hd hr hx, g.swirl_add hd hf hx,
    add_right_inj, g.swirl_eq_iff hr hf hx]

lemma Delta.dot_swirl (e : Delta S K Y v h f) (hx : x ∈ S) :
    dot (swirl Y v) x = swirl Y (fun z => swirlDrive Y v z + f z) x :=
  (e.move.dot_swirl_drive_iff e.reg (e.reg_force.regAt (e.move.nhds hx)) hx).mpr (e.eqn x hx)

end

/-!
## Acceleration laws in an irrotational chart

The short solver transports an impulse in a reset chart, driven by
the incident field alone. Two descriptions of acceleration:
"linearized" recoil charged with a vortex source (convenient also
for the deep-leg solver), and actual material acceleration. This
file verifies their curls.
-/

namespace Move

variable {S : Set (𝓡 × AsymptoticVector3)} {Y v g m : 𝓡 × AsymptoticVector3 → AsymptoticVector3}

/-- In an irrotational reference motion, an impulse equation gives
the linearized curl equation with the same right-hand side. -/
lemma recoil_of_impulse (h : Move S Y) (hv : RegularOn v S) (hg : RegularOn g S)
    (h₀ : EqOn (curlY Y (dot Y)) 0 S)
    (hm : RegularOn m S) (hc : EqOn (labelCurl m) (swirl Y v) S)
    (hd : EqOn (dot m) (oneForm Y g) S) :
    EqOn (curlY Y (recoil Y v)) (curlY Y g) S := by
  intro x hx
  apply (h.dot_swirl_drive_iff hv (hg.regAt (h.nhds hx)) hx).mp
  rw [dot_eqOn h.isOpen hc.symm hx, dot,
    dirDerivWithin_labelCurl (hm.regAt (h.nhds hx))]
  apply labelCurl_congr
  filter_upwards [h.nhds hx] with z hz
  change dot m z = _
  rw [hd hz, oneForm, oneForm]
  simp only [swirlDrive, h₀ hz, Pi.zero_apply, map_zero, zero_add]

lemma reg_vortex (h : Move S Y) (hv : RegularOn v S) :
    RegularOn (fun z => v z ⨯₃ curlY Y v z) S :=
  hv.cross (h.reg_curlY hv)

lemma curl_kinetic (h : Move S Y) (hv : RegularOn v S)
    {x} (hx : x ∈ S) :
    curlY Y (fun z => (jacY Y v z)ᵀ *ᵥ v z) x = 0 := by
  rw [← h.swirl_zero_iff (((h.reg_jacY hv).transpose.mulVec hv).regAt (h.nhds hx)) hx]
  refine Eq.trans (labelCurl_congr ?_) (swirl_self (hv.regAt (h.nhds hx)))
  filter_upwards [h.nhds hx] with z hz
  simp only [oneForm, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, jacY]
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ (h.det z hz).isUnit]

lemma curl_vortex (h : Move S Y) (hv : RegularOn v S)
    {x} (hx : x ∈ S) :
    curlY Y (fun z => v z ⨯₃ curlY Y v z) x =
      -curlY Y (fun z => jacY Y v z *ᵥ v z) x := by
  simp_rw [cross_curlY]
  have V := hv.regAt (h.nhds hx)
  have J := (h.reg_jacY hv).regAt (h.nhds hx)
  rw [curlY_sub (J.transpose.mulVec V) (J.mulVec V), h.curl_kinetic hv hx, zero_sub]

lemma curl_accel_zero_local (h : Move S Y) {x} (hx : x ∈ S)
    (h₀ : curlY Y (dot Y) =ᶠ[𝓝 x] 0) :
    curlY Y (dot (dot Y)) x = 0 := by
  have hw : swirl Y (dot Y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.nhds hx, h₀] with z hz he
    exact (h.swirl_zero_iff (h.reg_dot.regAt (h.nhds hz)) hz).mpr he
  apply (h.swirl_zero_iff ((h.reg_dot.timeDot h.isOpen).regAt (h.nhds hx)) hx).mp
  rw [← dot_swirl (h.regAt hx), dot, dirDerivWithin_congr hw, dirDerivWithin_const]

lemma curl_accel_zero (h : Move S Y) (h₀ : EqOn (curlY Y (dot Y)) 0 S) :
    EqOn (curlY Y (dot (dot Y))) 0 S :=
  fun _ hx => h.curl_accel_zero_local hx (h₀.eventuallyEq_of_mem (h.nhds hx))

/-- Full acceleration after adding velocity v to the reference velocity. -/
def drivenAccel (Y v : 𝓡 × AsymptoticVector3 → AsymptoticVector3) :=
  let u := fun z => dot Y z + v z
  fun z => dot u z + jacY Y u z *ᵥ v z

/-- The curl of the full acceleration (for the new velocity, still
in reference coordinates) vanishes. -/
lemma accel_of_impulse (h : Move S Y) (hv : RegularOn v S)
    (h₀ : EqOn (curlY Y (dot Y)) 0 S)
    (hm : RegularOn m S) (hc : EqOn (labelCurl m) (swirl Y v) S)
    (hd : EqOn (dot m) (oneForm Y (fun z => v z ⨯₃ curlY Y v z)) S) :
    EqOn (curlY Y (drivenAccel Y v)) 0 S := by
  intro x hx
  have hr := h.recoil_of_impulse hv (h.reg_vortex hv) h₀ hm hc hd
  have e : drivenAccel Y v =ᶠ[𝓝 x]
      (fun z => dot (dot Y) z + recoil Y v z + jacY Y v z *ᵥ v z) := by
    filter_upwards [h.nhds hx] with z hz
    have V := hv.regAt (h.nhds hz)
    have D := h.reg_dot.regAt (h.nhds hz)
    simp only [drivenAccel, recoil]
    rw [jacY_add D V, Matrix.add_mulVec]
    unfold dot
    rw [D.cdr.dirDerivWithin_add V.cdr]
    unfold strainY dot
    abel
  have hn := h.nhds hx
  have A := (h.reg_dot.timeDot h.isOpen).regAt hn
  have B := (h.reg_recoil hv).regAt hn
  rw [curlY_congr .rfl e,
    curlY_add (A.add B) (((h.reg_jacY hv).mulVec hv).regAt hn),
    curlY_add A B, h.curl_accel_zero h₀ hx, Pi.zero_apply, zero_add, hr hx,
    h.curl_vortex hv hx, neg_add_cancel]

/-- Recover acceleration curl along the new trajectory X by composition,
where Z is the local slipping change of labels. -/
lemma via_slip (h : Move S Y) (hv : RegularOn v S)
    {X Z : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {x} (r : RegularAt Z x) (m : along Z x ∈ S)
    (e : X =ᶠ[𝓝 x] Y ∘ along Z) (d : (frame X x).det ≠ 0)
    (s : ∀ᶠ z in 𝓝 x, dot Z z = (frame Y (along Z z))⁻¹ *ᵥ v (along Z z)) :
    curlY X (dot (dot X)) x = curlY Y (drivenAccel Y v) (along Z x) := by
  let u := fun z => dot Y z + v z
  have n := r.along.diff.continuousAt.eventually (h.nhds m)
  have Eu : dot X =ᶠ[𝓝 x] fun z => u (along Z z) := by
    filter_upwards [n, r.eventually, s, e.eventuallyEq_nhds] with z hz rz sz ez
    rw [dot_congr ez, Function.comp_def, dot_comp (h.regAt hz) rz, sz,
      mulVec_inv _ (h.det _ hz).isUnit]
  have hu : RegularOn u S := h.reg_dot.add hv
  have Ea : dot (dot X) =ᶠ[𝓝 x] drivenAccel Y v ∘ along Z := by
    filter_upwards [n, r.eventually, s, Eu.eventuallyEq_nhds] with z hz rz sz ez
    rw [dot_congr ez, dot_comp (hu.regAt (h.nhds hz)) rz, sz, Matrix.mulVec_mulVec]
    rfl
  have a : RegularOn (drivenAccel Y v) S :=
    (hu.timeDot h.isOpen).add ((h.reg_jacY hu).mulVec hv)
  rw [frame_congr e, Function.comp_def, frame_comp (h.regAt m) r, Matrix.det_mul] at d
  rw [curlY_congr e Ea, curlY_comp r (right_ne_zero_of_mul d) (h.regAt m) (a.regAt (h.nhds m))]

end Move

/-!
## Evolution of the launch datum
-/

section

variable {S K : Set ST} {Y v h f : ST → AsymptoticVector3}
  {a : 𝓡} {p : ST} {m : AsymptoticVector3 → AsymptoticVector3}

lemma Move.starts_iff (g : Move S Y) (hv : RegularOn v S) (hm : RegularOn m (fibre S a)) :
    Starts S Y v a m ↔ ∀ x, (a, x) ∈ S → swirl Y v (a, x) = ccurl univ m x := by
  refine ⟨fun l _ hx => l.swirl_eq hx, fun he => ⟨g.place a, hv.freeze a, hm, ?_⟩⟩
  exact fun x hx => (swirl_slice Y v (a, x)).symm.trans (he x hx)

lemma Euler.cauchy (e : Euler S K Y h f)
    (hp : ∀ t ∈ uIcc a p.1, (t, p.2) ∈ S) :
    swirl Y (dot Y) p = swirl Y (dot Y) (a, p.2) +
      intervalIntegral a p.1 (fun t => swirl Y f (t, p.2)) := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← timeFTC e.move.isOpen (e.move.reg_swirl e.reg) hp]
  exact intervalIntegral_congr fun _ ht => e.dot_swirl (hp _ ht)

lemma Euler.cauchy_free (e : Euler S K Y h f) (hp : ∀ t ∈ uIcc a p.1, (t, p.2) ∈ S)
    (hf : ∀ t ∈ uIcc a p.1, curlY Y f (t, p.2) = 0) :
    swirl Y (dot Y) p = swirl Y (dot Y) (a, p.2) := by
  have hz : EqOn (fun t => swirl Y f (t, p.2)) (fun _ => 0) (uIcc a p.1) := by
    intro t ht
    have hm := hp t ht
    exact (e.move.swirl_zero_iff (e.reg_force.regAt (e.move.nhds hm)) hm).mpr (hf t ht)
  rw [e.cauchy hp, intervalIntegral_eq_zero_of_uIcc (fun _ ht => hz ht), add_zero]

lemma Delta.cauchy (e : Delta S K Y v h f)
    (hp : ∀ t ∈ uIcc a p.1, (t, p.2) ∈ S) :
    swirl Y v p = swirl Y v (a, p.2) +
      intervalIntegral a p.1 (fun t => swirl Y (fun q => swirlDrive Y v q + f q) (t, p.2)) := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← timeFTC e.move.isOpen (e.move.reg_swirl e.reg) hp]
  exact intervalIntegral_congr fun _ ht => e.dot_swirl (hp _ ht)

variable {mvt : ST → AsymptoticVector3}

namespace Move

lemma starts_all_iff (g : Move S Y) (hv : RegularOn v S) (hr : RegularOn mvt S) :
    (∀ t, Starts S Y v t (freeze mvt t)) ↔ EqOn (swirl Y v) (labelCurl mvt) S := by
  simp_rw [g.starts_iff hv (hr.freeze _)]
  exact ⟨fun he p hp => he _ _ hp, fun he t x hx => he hx⟩

end Move

/-- The momentum primitive in label coordinates. -/
def momentumPrim (Y f : ST → AsymptoticVector3) (a : 𝓡)
    (m : AsymptoticVector3 → AsymptoticVector3) (p : ST) :=
  m p.2 + intervalIntegral a p.1 (fun t => oneForm Y f (t, p.2))

lemma momentumPrim_init : freeze (momentumPrim Y f a m) a = m := by
  funext x
  simp [freeze, momentumPrim]

namespace Travel

lemma reg_momentumPrim (g : Travel S Y) (hs : TimeStar S a)
    (hm : RegularOn m (fibre S a)) (hf : RegularOn f S) :
    RegularOn (momentumPrim Y f a m) S :=
  (hm.comp (f := Prod.snd) (by fun_prop) fun _ hp => hs.base hp).add
    ((g.reg_oneForm hf).timePrimitive g.isOpen hs)

lemma dot_momentumPrim (g : Travel S Y) (hs : TimeStar S a)
    (hm : RegularOn m (fibre S a)) (hf : RegularOn f S) (hp : p ∈ S) :
    dot (momentumPrim Y f a m) p = oneForm Y f p := by
  apply ((g.reg_momentumPrim hs hm hf).regAt (g.nhds hp)).hasDerivAt_dot.unique
  exact (hasDerivAt_primitive g.isOpen hs (g.reg_oneForm hf).ni hp).const_add (m p.2)

end Travel

end

section

/-! ## Covector transport -/

/-- Physical components of a label covector. Inverse of `oneForm`. -/
def worldForm (Y i : Vec) (p : ST) := ((frame Y p)⁻¹)ᵀ *ᵥ i p

section
variable {f g : Vec} {q : ST}

lemma haul_add (Y : Vec) (a : RegularAt f q) (b : RegularAt g q) :
    haul Y (f + g) q = haul Y f q + haul Y g q := by
  have hd : dot (f + g) q = dot f q + dot g q := a.cdr.dirDerivWithin_add b.cdr _
  unfold haul
  rw [hd, Pi.add_apply, Matrix.mulVec_add, add_add_add_comm]

lemma haul_sub (Y : Vec) (a : RegularAt f q) (b : RegularAt g q) :
    haul Y (f - g) q = haul Y f q - haul Y g q := by
  rw [eq_sub_iff_add_eq, ← haul_add Y (show RegularAt (f - g) q from a.sub b) b, sub_add_cancel]

end

namespace Travel

variable {S : Set ST} {Y i n m : Vec} {p : ST} (g : Travel S Y)
include g

lemma oneForm_worldForm (hp : p ∈ S) (i : Vec) :
    oneForm Y (worldForm Y i) p = i p :=
  mulVec_invT _ (g.det _ hp).isUnit _

lemma worldForm_oneForm (hp : p ∈ S) (n : Vec) :
    worldForm Y (oneForm Y n) p = n p :=
  invT_mulVec _ (g.det _ hp).isUnit _

lemma eq_of_oneForm (hp : p ∈ S) (e : oneForm Y m p = oneForm Y n p) : m p = n p := by
  rw [← g.worldForm_oneForm hp m, ← g.worldForm_oneForm hp n, worldForm, worldForm, e]

lemma reg_worldForm (hi : RegularOn i S) : RegularOn (worldForm Y i) S :=
  g.reg_inv.transpose.mulVec hi

lemma dot_worldForm (hi : RegularOn i S) (hp : p ∈ S) :
    dot (worldForm Y i) p =
      worldForm Y (dot i) p - (strainY Y p)ᵀ *ᵥ worldForm Y i p := by
  rw [eq_sub_iff_add_eq]
  change haul Y (worldForm Y i) p = _
  apply g.eq_of_oneForm hp
  rw [← g.dot_oneForm_haul ((g.reg_worldForm hi).regAt (g.nhds hp)) hp,
    g.oneForm_worldForm hp]
  exact dot_eqOn g.isOpen (fun _ h => g.oneForm_worldForm h i) hp

lemma haul_worldForm (hi : RegularOn i S) (hd : EqOn (dot i) (oneForm Y n) S) :
    EqOn (haul Y (worldForm Y i)) n S := by
  intro p hp
  rw [haul, g.dot_worldForm hi hp, sub_add_cancel, worldForm, hd hp]
  exact g.worldForm_oneForm hp _

end Travel

variable {S : Set ST} {C : ℝ}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [IsUltrametricDist E]
    {f : ST → E} {x : AsymptoticVector3} {a t : 𝓡}

/-- Integrate a real budget along a label. -/
lemma trace_bound (ho : IsOpen S) (hf : RegularOn f S) (hlen : ‖t - a‖ ≤ 1)
    (hs : ∀ s ∈ uIcc a t, (s, x) ∈ S)
    (ha : ‖f (a, x)‖ ≤ C)
    (hb : ∀ s ∈ uIcc a t, ‖dot f (s, x)‖ ≤ C) :
    ‖f (t, x)‖ ≤ C := by
  rw [← sub_add_cancel (f (t, x)) (f (a, x)), ← timeFTC ho hf hs]
  refine (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (norm_intervalIntegral_le_short ?_ hlen hb) ha)
  exact (hf.timeDot ho).ni.comp (by fun_prop) fun s => hs s

end

end AsymptoticField.MovingDomain

end

end OAI.Analysis
