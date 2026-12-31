module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Match
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.InducedField

/-!
# The local vorticity solution given by a current

See `Match`. Connection with the moving-label API: reading
launches (`Launches`); the Eulerian solution and the parcel
trajectories from a current in flight (`Flight.solution`,
`Flight.trajectory`).
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace PressureFeedback.WaveMatch

open Analysis.AsymptoticField MovingDomain LaunchDepth Set Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

local notation "ST" => 𝓡 × AsymptoticVector3

variable [Scale]
variable {S S' : Set ST} {Y Y' : ST → AsymptoticVector3}
variable {t t' : 𝓡} {p : AsymptoticVector3} {P : AsymptoticVector3 → 𝓡}

namespace Launches

private theorem vort_at (h : Launches S Y t P) (hp : (t, p) ∈ S) :
    vort S Y t (Y (t, p)) = frame Y (t, p) *ᵥ spin P p := by
  change put (fibre S t) (freeze Y t)
    (curlAt (freeze Y t) (freeze (MovingDomain.dot Y) t)) (freeze Y t p) = _
  rw [h.starts.place.put_apply hp]
  exact h.starts.curl_eq hp

private theorem active (h : Launches S Y t P) {x}
    (hx : vort S Y t x ≠ 0) :
    ∃ p, spin P p ≠ 0 ∧ Y (t, p) = x := by
  have hm : x ∈ freeze Y t '' fibre S t := by
    by_contra hz
    exact hx (put_off hz)
  obtain ⟨p, hp, rfl⟩ := hm
  refine ⟨p, fun hz => hx ?_, rfl⟩
  rw [show freeze Y t p = Y (t, p) from rfl, vort_at h hp, hz, Matrix.mulVec_zero]

private theorem coords (h : Launches S Y t P) (hp : spin P p ≠ 0)
    {Z : AsymptoticVector3 → AsymptoticVector3}
    (hz : ∀ᶠ q in 𝓝 p, spin P q ≠ 0 → Y (t, q) = Z q) :
    jacobianWithin univ Z p = frame Y (t, p) := by
  have ho := h.starts.place.isOpen
  have hm : fibre S t ∈ 𝓝 p := ho.mem_nhds (h.present hp)
  have hc : ContinuousAt (spin P) p :=
    (h.starts.reg_m.ccurl_univ ho).continuousOn.continuousAt hm
  refine jacobianWithin_congr (g := freeze Y t) ?_
  filter_upwards [hz, hc.eventually_ne hp] with q hq hne
  exact (hq hne).symm

private theorem same_active (h : Launches S Y t P) (h' : Launches S' Y' t' P)
    (he : ∀ p, spin P p ≠ 0 → Y (t, p) = Y' (t', p))
    {x} (hx : vort S Y t x ≠ 0) : vort S Y t x = vort S' Y' t' x := by
  obtain ⟨p, hp, rfl⟩ := active h hx
  have hc : frame Y' (t', p) = frame Y (t, p) :=
    coords h (Z := freeze Y' t') hp (Eventually.of_forall he)
  rw [vort_at h (h.present hp), he p hp, vort_at h' (h'.present hp), hc]

/-- Two launch vorticities agree if the positioning agrees on the
support of the curl in labels. -/
theorem agree (h : Launches S Y t P) (h' : Launches S' Y' t' P)
    (he : ∀ p, spin P p ≠ 0 → Y (t, p) = Y' (t', p)) :
    vort S Y t = vort S' Y' t' := by
  funext x
  by_cases hx : vort S Y t x = 0
  · by_cases hx' : vort S' Y' t' x = 0
    · exact hx.trans hx'.symm
    exact (same_active h' h (fun p hp => (he p hp).symm) hx').symm
  exact same_active h h' he hx

/-- Get the `Sent` condition for use with matching. -/
theorem sends (h : Launches S Y t P) {a : Address} {K d c G}
    {site : Bool → AsymptoticVector3 → AsymptoticVector3} (ha : a.Works K d c G)
    (hs : Function.support P ⊆ K)
    (he : ∀ b, ∀ p ∈ a.zone b, spin P p ≠ 0 → Y (t, p) = site b (a.q b p)) :
    Sent a site P (vort S Y t) where
  value b p hp hn := by
    have hm := h.present hn
    have hc : jacobianWithin univ (site b ∘ a.q b) p = frame Y (t, p) := by
      refine coords h hn ?_
      filter_upwards [(ha.openRep b).isOpen.mem_nhds hp] with q hq
      exact he b q hq
    have hv : (frame Y (t, p)).det = 1 := h.starts.place.vol _ hm
    dsimp only
    rw [hc, hv, inv_one, one_smul, ← he b p hp hn, vort_at h hm]
  support {x} hx := by
    obtain ⟨p, hp, rfl⟩ := active h hx
    obtain ⟨C, hC, hKC, hu⟩ := ha.cover
    have hc : p ∈ C := by
      by_contra hz
      have heq : (fun q => P q • asymptoticUnitVec 2) =ᶠ[𝓝 p] fun _ => (0 : AsymptoticVector3) := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with q hq
        have : P q = 0 := not_not.mp (fun hn => hq (hKC (hs hn)))
        rw [this, zero_smul]
      exact hp ((ccurl_congr heq).trans (ccurl_const ..))
    rcases hu hc with hq | hq
    · exact ⟨false, p, hq, hp, (he _ p hq hp).symm⟩
    · exact ⟨true, p, hq, hp, (he _ p hq hp).symm⟩

/-- Test physical vorticity bounds at launch on labels. -/
theorem bounded (h : Launches S Y t P) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ p, spin P p ≠ 0 → ‖frame Y (t, p) *ᵥ spin P p‖ ≤ A)
    (x) : ‖vort S Y t x‖ ≤ A := by
  by_cases hx : vort S Y t x = 0
  · simpa only [hx, norm_zero]
  obtain ⟨p, hp, rfl⟩ := active h hx
  rw [vort_at h (h.present hp)]
  exact hb p hp

end Launches

namespace Flight

variable [Params] {c : LaunchDepth.Track} {i : ℕ} {I : Set 𝓡}

private theorem dot_velocity (h : Flight c i I S Y) :
    ∀ p ∈ S, p.1 ∈ I → MovingDomain.dot Y p = wind c i (vort S Y) p.1 (Y p) := by
  obtain ⟨_, _, _, _, _, he, _, hw⟩ := h
  intro p hp ht
  rw [he.velo p hp, (hw p hp ht).1, wind, Raw.field, one_smul]
  rfl

theorem trajectory (h : Flight c i I S Y) (hp : ∀ t ∈ I, (t, p) ∈ S) :
    CTraj (wind c i (vort S Y)) (fun t => Y (t, p)) I := by
  have hd := dot_velocity h
  obtain ⟨_, _, _, _, _, he, _⟩ := h
  refine ⟨he.move.reg.ni.comp (.prod .id (.const p)) hp, ?_⟩
  intro t ht
  have hr := he.move.regAt (hp t ht)
  have hl : RegularAt (fun s => Y (s, p)) t := hr.comp (f := fun s => (s, p)) (.prod .id (.const _))
  have hm : dirDerivWithin univ 1 (fun s => Y (s, p)) t = wind c i (vort S Y) t (Y (t, p)) :=
    (hr.dirDerivWithin_left 1).trans (hd _ (hp _ ht) ht)
  rw [← hm, dirDerivWithin_univ]
  exact hl.diff.hasFDerivAt.hasDerivAt.hasDerivWithinAt

/-!
## From label equations to physical vorticity

`snap` is the time derivative holding physical position fixed;
it passes through curl. In labels, the curl of the snapped velocity
equals the curl of the vortex term, via the standard Lamb identity.
This term also transports through extension by zero using the compact
support of the curl itself. These observations give the physical
equation everywhere, including outside the image.
-/

section

omit [Params]
variable {K : Set ST} {h f : ST → AsymptoticVector3}
  (e : Euler S K Y h f)
include e

private def source (Y : ST → AsymptoticVector3) :=
    fun x => MovingDomain.dot Y x ⨯₃ curlY Y (MovingDomain.dot Y) x

private theorem curl_snap (hz : ∀ p, (t, p) ∈ S → f (t, p) = 0) (hp : (t, p) ∈ S) :
    curlY Y (snap Y (MovingDomain.dot Y)) (t, p) = curlY Y (source Y) (t, p) := by
  have z : freeze f t =ᶠ[𝓝 p] fun _ => 0 :=
    mem_of_superset ((e.move.slice t).nhds hp) hz
  have w : curlY Y f (t, p) = 0 :=
    (curlAt_congr EventuallyEq.rfl z).trans (curlAt_const _)
  have nh := e.move.nhds hp
  have a := (e.reg.timeDot e.move.isOpen).regAt nh
  have b := ((e.move.reg_jacY e.reg).mulVec e.reg).regAt nh
  have c := (e.reg.regAt nh).eventually.mono fun _ hv => snap_eq (Y := Y) hv
  rw [curlY_congr .rfl c, curlY_sub a b, e.eqn _ hp, w, zero_sub]
  exact (e.move.curl_vortex e.reg hp).symm

private theorem vortex (hz : ∀ p, (t, p) ∈ S → f (t, p) = 0)
    {u : AsymptoticVector3 → AsymptoticVector3}
      (hu : ∀ p, (t, p) ∈ S → MovingDomain.dot Y (t, p) = u (Y (t, p))) :
    freeze (bodyCurl S Y (snap Y (MovingDomain.dot Y))) t =
      ccurl univ (fun y => u y ⨯₃ vort S Y t y) := by
  have g := e.move.slice t
  have hi : Inside S K (source Y) := e.inside.of_imp fun p _ hz => by
    dsimp only [source]
    rw [hz, map_zero]
  have hr : RegularOn (source Y) S := e.move.reg_vortex e.reg
  have h : put (fibre S t) (freeze Y t) (freeze (source Y) t) =
      fun y => u y ⨯₃ vort S Y t y := by
    change _ = (fun y => u y ⨯₃ put (fibre S t) (freeze Y t)
      (freeze (curlY Y (MovingDomain.dot Y)) t) y)
    apply g.put_unique
    · intro p hp
      rw [g.put_apply hp]
      change u (Y (t, p)) ⨯₃ _ = _
      rw [← hu p hp]
      rfl
    · exact fun _ hy => by rw [put_off hy, map_zero]
  rw [← h, g.ccurl_put (e.inset t) (hr.freeze t) (hi.slice t), freeze_bodyCurl]
  exact g.put_congr (fun _ _ => rfl) (fun _ => curl_snap e hz)

end

/-- The Eulerian vorticity solution provided by the current. -/
theorem solution (h : Flight c i I S Y) : Air c i I (vort S Y) := by
  have hv := dot_velocity h
  obtain ⟨U, K, _, _, hs, e, hi, hm⟩ := h
  have w := e.lading_body hs
  refine ⟨w.reg.mono (prod_mono hi Subset.rfl), ?_,
    fun t _ => congrFun (e.div_body t), ?_⟩
  · intro t ht x hx
    have hmem : (t, x) ∈ along Y '' S := by
      by_contra ha
      exact hx (put2_off ha)
    obtain ⟨⟨t, p⟩, hp, hx⟩ := hmem
    cases hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hm _ hp ht).2.2
  · intro t ht x
    have n : U ×ˢ univ ∈ 𝓝 (t, x) :=
      (hs.op_base.isOpen.prod isOpen_univ).mem_nhds ⟨hi ht, trivial⟩
    refine ((w.reg.regAt n).dirDerivWithin_left 1).trans ((e.dot_body hs (hi ht)).trans ?_)
    exact congrFun (vortex e (fun _ hp => (hm _ hp ht).2.1) (fun _ hp => hv _ hp ht)) x

end Flight

end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
