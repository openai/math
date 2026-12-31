module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Flow.Regularity
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Decode.SynchronizingAngularAnswer
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Prism.Layout
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Mirroring

/-!
# Installing the pilot

We prove the wedge estimate for the actual measurements by
comparison with the ideal stage. All our envelopes are used only
over the early window, and the measurements agree when tested
over the longer one too. Finally, assemble the scope (`program`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.SensingAperture

open Analysis.AsymptoticField StableCascade TwoRegionControl

namespace Tune

open Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix
open RotatingShear RotatingShear.Decode

variable [Scale] [p : Params] [FarApart]

def deck (s : Stops) : Pilot where
  test i := probe s i.1 i.2

lemma deck_test (s : Stops) (i) : Test (win s false) ((deck s).test i) :=
  test s _ _

variable [Capacity] {c : Scene} (r : Session c)
local notation "W" => (win c.stops false)

lemma stage_eq (hp : c.base.pilot = pilot) : r.stage = u := by
  suffices ∀ x y : Stage, x.g = y.g → x = y from this _ _ (r.pilot.trans hp)
  rintro ⟨x, _⟩ ⟨y, _⟩ e
  cases e; rfl

variable {x : AsymptoticVector3}

omit [Capacity] in
lemma ideal_ni (s : Stops) (v : Generator) :
    NearlyInternalOn (jac v) (win s false).span :=
  let m := (u.M_band s false).ni
  ((NearlyInternalOn.const _).matMul m).add ((band_age v).ni.smul ((u.D_band _ _).ni.matMul m))

variable (hp : c.base.pilot = pilot)
include hp

lemma near (hx : x ∈ a.core) (v : Generator) {t} (ht : t ∈ (W).span) :
    ‖columnJac r.motion v x t - jac v t‖ ≤ (TwoRegionControl.e 194)⁻¹ * ‖v‖ := by
  rw [columnJac, jac, ← stage_eq r hp, add_sub_add_comm, ← mul_sub, ← smul_sub]
  change ‖v.mat * (r.A t x - _) + _‖ ≤ _
  have h := a.core_subset_domain hx
  trop [(r.A_error false h).norm t ht, r.A'_error _ ht h, norm_mat v, (band_age v).norm t ht]

local notation "R" => (Pilot.image r.motion W (deck c.stops))

lemma sample (hx : x ∈ a.core) (v : Generator) (n : Fin 3) (k i j) :
    ‖R x v (((n, k), i), j) -
      (W).pair (probe c.stops n k) (fun t => jac v t i j)‖ ≤ (TwoRegionControl.e 194)⁻¹ * ‖v‖ := by
  have h := (column_band (r.window_ok false) hx v).ni
  have b := test c.stops n k
  simp only [Pilot.image, deck]
  rw [← Window.pair_sub b.ni (h.entry i j) ((ideal_ni _ v).entry i j)]
  have d := Weak.of_bound (h.sub (ideal_ni _ v)) (fun _ ht => near r hp hx v ht)
  exact (d.entry i j).test b

lemma actual (hx : x ∈ a.core) : WedgeRank a (R x) := by
  intro v M hM hw
  have s : Small c.stops v (max M ((TwoRegionControl.e 194)⁻¹ * ‖v‖)) := by
    intro i j l n hn k
    rw [Window.pair_sub (test _ _ _).ni ((ideal_ni _ _).entry _ _) ((ideal_ni _ _).entry _ _)]
    let N : Fin 3 := ⟨n, Nat.lt_succ_of_le hn⟩
    have p := sample r hp hx (v i) N k l j
    have q := sample r hp hx (v j) N k l i
    exact um_trans (um_symm (p.trans (by trop [norm_le_pi_norm v i])))
      (um_trans ((hw i j ((N, k), l)).trans (le_max_left _ _))
        (q.trans (by trop [norm_le_pi_norm v j])))
  trop [wedge s, hM]

lemma works : PilotOK a r.motion (win c.stops) c.r (deck c.stops) := by
  have sub : microDirs a ⊆ disk bar :=
    fun _ h => le_trans h (show exp (-1000 * a.q) ≤ bar by trop [])
  refine
    { test := fun i s => test_more (deck_test _ s) i
      same := fun i s _ hf => same (deck_test _ s) i hf
      wedge := fun _ hx => actual r hp hx
      column_jet := ?_
      input_jet := ?_ }
  · intro x hx t ht j
    let v : Generator := asymptoticUnitVec j
    have n : ‖v‖ = 1 := norm_asymptoticUnitVec _
    have g := span_times _ _ ht
    have b := ((Skin.const v.mat).mulVec (r.ok.skin g)).add
      ((Skin.const (v.age t)).smul (r.velocity_skin g))
    exact ((b.dirs (sub.trans (c.disk_middle (span_middle _ _ ht)))).jet x
      (a.core_subset_domain hx)).mono (by trop [n, norm_mat v, (band_age v).norm t ht])
  · intro x hx t ht v hv
    have h := a.core_subset_domain hx
    have m := span_middle _ _ ht
    have g := middle_times m
    have z := (((r.size_Y m).dirs sub).jet x h).add ((((r.size_A m).dirs sub).jet x h).mulVec hv)
    have d := ((r.velocity_skin g).dirs (sub.trans (c.disk_middle m))).jet x h
    exact (z.sub ((JetBound.const (c.r t)).smul d)).mono (by trop [r.sound.norm t g])

end Tune

/-! ## Illumination step -/

public theorem program
    [HarmCol] :
    WStep (FarApart Kick.API Capacity.PortLaw)
      (NominalLaunch.Dwell NominalLaunch.Pilot NominalLaunch.DwellReady
        NominalLaunch.PilotReady : Service) := by
  filter_upwards with p
  intro _ _ _ _ _
  obtain ⟨d, good, layout⟩ := Prism.layout
  let input : NominalLaunch.Dwell := ⟨d⟩
  let program : NominalLaunch.Pilot := ⟨Tune.pilot⟩
  refine ⟨input, program, ⟨good⟩, ⟨Tune.ready⟩, ⟨⟨fun h _ u => swift h u, ?_⟩⟩⟩
  intro c sound dwell pilot
  refine ⟨_, sound.linked, ?_⟩
  intro ε pos
  have fee : 0 < min (min ε (V (-100))) (ε / Q 100) := by positivity
  obtain ⟨r, h⟩ := sound.reel fee
  obtain ⟨s, rfl⟩ := r.session
  obtain ⟨small, tight⟩ := le_min_iff.mp h
  exact s.lit (layout dwell _) ⟨_, Tune.works s pilot⟩ small (s.mirror tight)

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
