module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Endpoint.CellIdentitiesForTransport
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Cartridge
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Between cell and material coordinates

Paper IV §CA.5. Change of coordinates at one marker:

    μ : cell → material labels

([Voices.lean](../Voices.lean); through Booking coordinates, using the maps from
`Mirrors`.) So μ takes the cell buffer into an acceptable grain
test region. At fixed time we pull material test velocities v
to cell fields.

* `T`: ordinary pullback.
* `read`: including variation. Given the material displacement θ
  (the pull of variation of F, `SensingAperture.pull`), v picks up [v,θ].
  Corresponds to varying the chart by -θ ∘ μ at fixed v.
* Estimates on regular tests; compatibility with Lie brackets;
  NI on families.

Then we track this pullback along time increments. The key is a connection:

    δ(read v) = [read v, D]    to first order (plus small errors),

where D is the same drift as in the packet generator. See `transport`.
Finally we identify diffusion directions under the pull, including
control on the variation discrepancy and what it costs in a bracket
(`bracket_B`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Endpoint

open Analysis.AsymptoticField HarmonicTransfer MaterialKernel Observer ChronologicalExpansion Filter
open Set Metric
open SensingAperture hiding buffer Sol center
open scoped FastNormed FastCol FastMatrix Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

namespace Run

variable [Params] {C : SimultaneousObservation.Params}
  {z u : AsymptoticVector3} {t t' : 𝓡} {v w : Velocity} {N M : ℝ}

/-!
## Linear extension

T is clamped outside the buffer. Thus for admissible tests the
pull operation is linear even on the nose (not just on the buffer).
This gives `readLin`, acting on arbitrary velocity fields.
-/

lemma clamp_in (u) : clamp u ∈ buffer := by
  by_cases hu : u ∈ buffer
  · rwa [clamp, indicator_of_mem hu]
  unfold clamp
  rw [indicator_of_notMem hu]
  exact tight_subset_buffer zero_mem_tight

variable (d : Run C)

abbrev Jμ (z : AsymptoticVector3) (t : 𝓡) := jacobianWithin univ (d.μ z t)

lemma T_def (z t v u) :
    d.T z t v u = (d.Jμ z t (clamp u))⁻¹ *ᵥ v (d.μ z t (clamp u)) := rfl

lemma T_apply (hu : u ∈ buffer) :
    d.T z t v u = (d.Jμ z t u)⁻¹ *ᵥ v (d.μ z t u) := by
  rw [T_def, clamp, indicator_of_mem hu]
  rfl

lemma T_congr (he : ∀ u ∈ buffer, v (d.μ z t u) = w (d.μ z t u)) :
    d.T z t v = d.T z t w :=
  funext fun _ => by rw [T_def, T_def, he _ (clamp_in _)]

lemma extension (z t) : ∃ L : Velocity →ₗ[𝓡] Flame, ∀ v,
    (∀ u ∈ buffer, RegularAt v (d.μ z t u)) → L v = d.read z t v := by
  let S : Submodule 𝓡 Velocity :=
    { carrier := {v | ∀ u ∈ buffer, RegularAt v (d.μ z t u)}
      zero_mem' := fun _ _ => .const 0
      add_mem' := fun hv hw _ hu => (hv _ hu).add (hw _ hu)
      smul_mem' := fun c _ hv _ hu => (RegularAt.const c).smul (hv _ hu) }
  let L : S →ₗ[𝓡] Flame :=
    { toFun := fun v => d.read z t v
      map_add' := fun v w => both (map_add (d.T z t) v.val w.val)
        (Eq.trans (d.T_congr (fun _ hu => br_add_left (v.2 _ hu) (w.2 _ hu) _))
          (map_add (d.T z t) _ _))
      map_smul' := fun c v => both (map_smul (d.T z t) c v.val)
        (Eq.trans (congrArg (d.T z t) (br_smul_left c _ v.val))
          (map_smul (d.T z t) c _)) }
  obtain ⟨L', e⟩ := L.exists_extend
  exact ⟨L', fun v hv => DFunLike.congr_fun e ⟨v, hv⟩⟩

/-- Agrees with `read` for velocities regular on the image of the buffer. -/
def readLin (z t) := (d.extension z t).choose

variable [FarApart]

/-- Hypotheses at a marker location z. -/
structure Station (z : AsymptoticVector3) : Prop extends d.OK where
  domain : z ∈ a.domain

variable {d}

namespace OK
variable (h : d.OK)
include h

lemma rx (i) : d.Station (d.c.rx i) := ⟨h, h.caps.domain_rx _⟩

lemma tx (i) : d.Station (d.c.tx i) := ⟨h, h.caps.domain_tx _⟩

lemma interval : d.m.I = times := h.mirrors.time

lemma inI (ht : t ∈ times) : t ∈ d.m.I := by rwa [h.interval]

lemma inTimes (ht : t ∈ d.m.I) : t ∈ times := by rwa [← h.interval]

lemma star : d.m.star ∈ times := h.inTimes h.controls.star

end OK

/-! ## The chart -/

namespace Station

variable (h : d.Station z) (ht : t ∈ times)
include h ht

lemma reg_μ : RegularOn (d.μ z t) buffer :=
  ((h.mirrors.rate _ h.domain).reg t ht).comp
    ((d.c.label_regular z).mono (subset_univ _)) (fun _ => h.caps.label_patch)

lemma jet_μ (hu : u ∈ buffer) : JetBound pitch (d.μ z t) u (Q 100) :=
  ((h.mirrors.rate _ h.domain).jet t ht _ (h.caps.label_patch hu)).comp (h.caps.label_jet hu)

-- Cell size ≈ H (within a small power).
lemma close_μ (hu : u ∈ buffer) : ‖d.μ z t u - z‖ ≤ ‖d.c.H‖ * Q 3 := by
  unfold μ
  rw [← sub_add_sub_cancel _ (d.c.label z u) z]
  trop [h.mirrors.close _ h.domain _ ht _ (h.caps.label_patch hu),
    h.caps.label_bound (z := z) hu, h.caps.lower, h.caps.upper]

lemma jet_offset (hu : u ∈ buffer) :
    JetBound pitch (fun x => d.μ z t x - z) u (‖d.c.H‖ * Q 3) :=
  ((h.reg_μ ht).sub (.const z)).interp buffer_open Subset.rfl Deletion.pitch_buffer.step
    (fun _ hx => (h.jet_μ ht hx).sub (.const z)) (fun _ => h.close_μ ht) _ hu

lemma grain_μ (hu : u ∈ buffer) : d.μ z t u ∈ closedBall z grain := by
  rw [mem_closedBall, dist_eq_norm]
  exact (h.close_μ ht hu).trans (by trop [h.caps.upper])

lemma map_μ (hu : u ∈ buffer) :
    PositiveOrderJetBound pitch (d.μ z t) u {v | ‖v‖ ≤ grain} := by
  have e := ((h.jet_offset ht hu).mono (show _ ≤ grain by trop [h.caps.upper])).map.const_add z
  simpa only [add_sub_cancel] using e

lemma wide_μ (hu : u ∈ buffer) : d.μ z t u ∈ closedBall z (wide a) :=
  closedBall_subset_closedBall grain_wide (h.grain_μ ht hu)

lemma domain_μ (hu : u ∈ buffer) : d.μ z t u ∈ a.domain :=
  domain_wide h.domain (h.wide_μ ht hu)

lemma Jμ_chain (hu : u ∈ buffer) :
    d.Jμ z t u = jacobianWithin univ (d.ψ z t) (d.c.label z u) * d.c.lin := by
  have j := (h.mirrors.rate _ h.domain).jet t ht _ (h.caps.label_patch hu)
  rw [← d.c.label_jac z u]
  exact jacobianWithin_comp j.reg.diff ((d.c.label_regular z).regAt univ_mem).diff

lemma place (hu : u ∈ buffer) :
    d.m.F t (d.μ z t u) = d.c.point d.l z t u :=
  h.mirrors.place _ h.domain _ ht (h.caps.label_patch hu)

lemma frame (hu : u ∈ buffer) :
    d.m.A t (d.μ z t u) * d.Jμ z t u = d.c.frame d.l z t := by
  rw [h.Jμ_chain ht hu, ← mul_assoc, μ, h.mirrors.jac h.domain ht (h.caps.label_patch hu)]
  rfl

lemma det (hu : u ∈ buffer) : (d.Jμ z t u).det = d.c.H ^ 3 := by
  rw [h.Jμ_chain ht hu, Matrix.det_mul, h.caps.det_lin,
    h.mirrors.det h.controls h.valid h.domain ht (h.caps.label_patch hu), one_mul]

lemma unit (hu : u ∈ buffer) : IsUnit (d.Jμ z t u).det := by
  rw [h.det ht hu]
  exact h.caps.H_ne.isUnit.pow _

lemma jet_Jμ (hu : u ∈ buffer) : JetBound pitch (d.Jμ z t) u (‖d.c.H‖ * Q 3) := by
  rw [show d.Jμ z t = jacobianWithin univ (fun x => d.μ z t x - z) from
    funext fun _ => (jacobianWithin_sub_const ..).symm]
  exact ((h.jet_offset ht hu).cjac zero_lt_one pitch_one).mono (by rw [div_one])

lemma reg_inv : RegularOn (fun u => (d.Jμ z t u)⁻¹) buffer :=
  ((h.reg_μ ht).jacobianWithin_univ buffer_open).matInv fun _ hu => (h.unit ht hu).ne_zero

lemma jet_inv (hu : u ∈ buffer) :
    JetBound pitch (fun u => (d.Jμ z t u)⁻¹) u (SensingAperture.V 0.66668) := by
  have j := (JetBound.const (d.c.H ^ 3)⁻¹).smul (h.jet_Jμ ht hu).adjugate
  refine (j.mono (by trop [h.caps.lower])).congr ?_
  filter_upwards [buffer_open.mem_nhds hu] with x hx
  rw [Matrix.inv_def, h.det ht hx, Ring.inverse_eq_inv]

/-! ## Ordinary pull -/

lemma jet_T (hv : BallJet z grain v N) (hu : u ∈ buffer) :
    JetBound pitch (d.T z t v) u (SensingAperture.V 0.66668 * N) :=
  ((h.jet_inv ht hu).mulVec ((hv.jet _ (h.grain_μ ht hu)).comp (h.map_μ ht hu))).congr
    (eventually_of_mem (buffer_open.mem_nhds hu) fun _ hx => d.T_apply hx)

lemma air_T (hv : BallJet z grain v N) : Air (d.T z t v) := by
  refine ⟨?_, _, fun _ hu => h.jet_T ht hv hu⟩
  exact ((h.reg_inv ht).mulVec (hv.reg.comp (h.reg_μ ht)
    (fun _ => h.grain_μ ht))).congr (fun _ hu => d.T_apply hu)

lemma bound_T (hv : BallJet z grain v N) : WickBound (d.T z t v) (SensingAperture.V 0.66668 * N) :=
  fun _ hu => (h.jet_T ht hv (tight_subset_buffer hu)).norm

lemma forward (hu : u ∈ buffer) : d.Jμ z t u *ᵥ (d.T z t v u) = v (d.μ z t u) := by
  rw [d.T_apply hu, mulVec_inv _ (h.unit ht hu)]

lemma related (hv : BallJet z grain v N) (hu : u ∈ buffer) :
    Related (d.μ z t) v (d.T z t v) u :=
  ⟨(h.jet_μ ht hu).reg, (hv.jet _ (h.grain_μ ht hu)).reg, (h.jet_T ht hv hu).reg,
    eventually_of_mem (buffer_open.mem_nhds hu) fun _ => h.forward ht⟩

lemma br_T (hv : BallJet z grain v N) (hw : BallJet z grain w M) (hu : u ∈ buffer) :
    br (d.T z t v) (d.T z t w) u = d.T z t (br v w) u := by
  rw [d.T_apply hu, ← (h.related ht hv hu).bracket (h.related ht hw hu)]
  exact (inv_mulVec _ (h.unit ht hu) _).symm

lemma free_T (hv : BallJet z grain v N) (sv : Sol a z v) : Free (d.T z t v) :=
  fun _ hu =>
    ((h.related ht hv hu).div (pow_ne_zero _ h.caps.H_ne)
      (eventually_of_mem (buffer_open.mem_nhds hu) fun _ => h.det ht)).trans
      (sv _ (h.wide_μ ht hu))

/-! ## Pull including variation -/

omit h ht in
lemma wide_rays : {u | ‖u‖ ≤ wide a} ⊆ raysWide :=
  fun _ hv => le_trans hv (show wide a ≤ Q (-2) by trop [])

lemma pull_test : BallJet z (wide a) (pull d.m t) (Q 20) :=
  ⟨vpos, (h.mirrors.rate_pull.reg t ht).mono (domain_wide h.domain),
    fun _ hx => (h.mirrors.rate_pull.jet t ht _ (domain_wide h.domain hx)).mono_set wide_rays⟩

lemma sol_pull : Sol a z (pull d.m t) :=
  fun _ hx => (trace_jacobianWithin ..).symm.trans
    (h.mirrors.sol_pull t ht _ (domain_wide h.domain hx))

lemma lip_pull (ht' : t' ∈ times) :
    BallJet z (wide a) (pull d.m t' - pull d.m t) (Q 20 * ‖t' - t‖) :=
  ⟨vpos, ((h.pull_test ht').sub (h.pull_test ht)).reg, fun _ hx =>
    (h.mirrors.rate_pull.lip t ht t' ht' _ (domain_wide h.domain hx)).mono_set wide_rays⟩

lemma tip_test (hv : BallJet z grain v N) :
    BallJet z grain (br v (pull d.m t)) (SensingAperture.V 0.667 * N) :=
  (hv.bracket (h.pull_test ht).toGrain).mono (by trop [hv.nonneg])

lemma read_eq (hv : BallJet z grain v N) : d.readLin z t v = d.read z t v :=
  (d.extension z t).choose_spec v (fun _ hu => (hv.jet _ (h.grain_μ ht hu)).reg)

lemma gas (hv : BallJet z grain v N) : Gas (d.read z t v) :=
  ⟨h.air_T ht hv, h.air_T ht (h.tip_test ht hv)⟩

lemma free (hv : BallJet z (wide a) v N) (sv : Sol a z v) : FreePair (d.read z t v) :=
  ⟨h.free_T ht hv.toGrain sv, h.free_T ht (h.tip_test ht hv.toGrain)
    (sv.bracket (h.sol_pull ht) hv.reg (h.pull_test ht).reg)⟩

lemma price_read (hv : BallJet z grain v N) :
    Price weight (d.read z t v) (SensingAperture.V 0.66668 * N) :=
  (price_pair_iff (Real.exp_pos _)).mpr
    ⟨h.bound_T ht hv, (h.bound_T ht (h.tip_test ht hv)).mono (by trop [hv.nonneg])⟩

/-- `read` respects the bracket by Jacobi. -/
lemma read_br (hv : BallJet z grain v N) (hw : BallJet z grain w M) :
    EqOn (bracket (d.read z t v) (d.read z t w)) (d.read z t (br v w)) buffer := by
  let p := pull d.m t
  intro u hu
  refine Prod.ext (h.br_T ht hv hw hu) ?_
  change br (d.T z t (br v p)) (d.T z t w) u +
    br (d.T z t v) (d.T z t (br w p)) u = d.T z t (br (br v w) p) u
  rw [h.br_T ht hv (h.tip_test ht hw) hu, h.br_T ht (h.tip_test ht hv) hw hu,
    add_comm, ← Pi.add_apply, ← map_add]
  refine congrFun (d.T_congr fun x hx => ?_) u
  rw [Pi.add_apply, br_jacobi (hv.jet _ (h.grain_μ ht hx)).reg
    (hw.jet _ (h.grain_μ ht hx)).reg ((h.pull_test ht).jet _ (h.wide_μ ht hx)).reg,
    br_skew (br v p), Pi.neg_apply, add_neg_cancel_right]

omit ht in
lemma read_star (x : AsymptoticVector3) :
    d.read z d.m.star (fun _ => x) = fun _ => (d.c.lin⁻¹ *ᵥ x, 0) := by
  have anchor : EqOn (d.μ z d.m.star) (d.c.label z) buffer := by
    rw [h.mirrors.star]
    exact fun _ hu => h.mirrors.anchor _ h.domain (h.caps.label_patch hu)
  funext y
  let u := clamp y
  have hu : u ∈ buffer := clamp_in y
  have ej : d.Jμ z d.m.star u = d.c.lin :=
    (jacobianWithin_congr (anchor.eventuallyEq_of_mem (buffer_open.mem_nhds hu))).trans
      (d.c.label_jac ..)
  have g : pull d.m d.m.star =ᶠ[𝓝 (d.μ z d.m.star u)] fun _ => 0 :=
    eventually_of_mem ((test_open vpos).mem_nhds (h.wide_μ h.star hu)) fun _ hy => by
      rw [h.mirrors.star]
      exact h.mirrors.pull_anchor _ (domain_wide h.domain hy)
  simp only [read, light, T_def]
  rw [ej, br_congr .rfl g, br_dirDerivWithin, dirDerivWithin_const,
    dirDerivWithin_const, sub_self, Matrix.mulVec_zero]

end Station
end Run

/-! ## Preservation of NI on families -/

section Families

open Function (uncurry)
variable {α : Type} {α₀ : ℕ → Type} [Model α α₀] {S : Set α}
variable {f : α → Velocity} {x : AsymptoticVector3} {b : ℝ}

lemma Tests.jac (hf : Tests S x b f) (hb : 0 < b) :
    NearlyInternalOn (fun p => jacobianWithin univ (f p.1) p.2) (S ×ˢ closedBall x b) := by
  obtain ⟨N, hj⟩ := hf.jet
  exact hf.ni.jacobianWithin_cjet (fun _ hs => (hj _ hs).reg) (um_box_mem_nhds hb)
    (JetThick.closedBall x b) (fun _ hs => (hj _ hs).jet)

namespace Run
variable [Params] [FarApart] {C : SimultaneousObservation.Params} {d : Run C}

lemma OK.regular_pull (h : d.OK) : Regular (uncurry (pull d.m)) :=
  h.controls.A_regular.adjugate.mulVec h.controls.regular_Y

/-- `readLin` maps test families to cell velocity families. -/
lemma OK.smoke (h : d.OK) {z : α → AsymptoticVector3} {t : α → 𝓡}
    (nz : NearlyInternalOn z S) (nt : NearlyInternalOn t S)
    (hz : MapsTo z S a.domain) (ht : MapsTo t S times)
    (hb : grain ≤ b) (hz' : MapsTo z S (closedBall x b)) (hf : Tests S x b f) :
    Smoke (fun s => d.readLin (z s) (t s) (f s)) S := by
  have st s (hs : s ∈ S) : d.Station (z s) := ⟨h, hz hs⟩
  obtain ⟨N, hj⟩ := hf.jet
  have bj s (hs : s ∈ S) := ((hj s hs).move (hz' hs)).shrink grain_pos hb
  refine Smoke.congr ?_ (fun _ hs => (st _ hs).read_eq (ht hs) (bj _ hs))
  refine ⟨fun _ hs => (st _ hs).gas (ht hs) (bj _ hs), ⟨_, fun _ hs =>
    ((st _ hs).price_read (ht hs) (bj _ hs)).reweight (Real.exp_pos _) 1⟩, ?_⟩
  let T := S ×ˢ buffer
  have nz' := nz.comp (S := T) NearlyInternalOn.id.fst fun _ h => h.1
  have nt' := nt.comp (S := T) NearlyInternalOn.id.fst fun _ h => h.1
  let w (p : α × AsymptoticVector3) := d.μ (z p.1) (t p.1) p.2
  have n : NearlyInternalOn w T :=
    h.mirrors.ni.comp (nz'.prod (nt'.prod (nz'.add (.mulVec (.const _) NearlyInternalOn.id.snd))))
      (fun _ hp => ⟨hz hp.1, ht hp.1, h.caps.label_patch hp.2⟩)
  have n' := (NearlyInternalOn.jacobianWithin_cjet (f := fun s => d.μ (z s) (t s)) n
    (fun _ hs => (st _ hs).reg_μ (ht hs)) pitch_mem Deletion.pitch_buffer
    (fun _ hs _ => (st _ hs).jet_μ (ht hs))).matInv
    (fun p hp => ((st _ hp.1).unit (ht hp.1) hp.2).ne_zero)
  have hw : MapsTo (fun p => (p.1, w p)) T (S ×ˢ closedBall x b) := by
    rintro p ⟨hs, hu⟩
    refine ⟨hs, ?_⟩
    rw [IsUltrametricDist.closedBall_eq_of_mem (hz' hs)]
    exact closedBall_subset_closedBall hb ((st _ hs).grain_μ (ht hs) hu)
  have nf := hf.ni.comp (NearlyInternalOn.id.fst.prod n) hw
  have nf' := (hf.jac (grain_pos.trans_le hb)).comp (NearlyInternalOn.id.fst.prod n) hw
  have np := h.regular_pull.ni.comp (nt'.prod n) (mapsTo_univ ..)
  have np' := (Bundle.univ.jac h.regular_pull).ni.comp (nt'.prod n) (mapsTo_univ ..)
  have ok := (n'.mulVec nf).prod (n'.mulVec ((np'.mulVec nf).sub (nf'.mulVec np)))
  refine ok.congr fun p hp => ?_
  simp only [uncurry, read, light, d.T_apply hp.2]
  rfl

end Run

end Families

/-! ## Tracking -/

/-- Step-scale second-order allowance. -/
abbrev haze [Params] (t t' : 𝓡) := max fee (‖t' - t‖ ^ 2)

namespace Run

section

open Deletion

variable [Params]
variable {C : SimultaneousObservation.Params} (d : Run C) (z : AsymptoticVector3) (t t' : 𝓡)

/-- Drift in passenger increment. -/
abbrev D : Flame := drift d.c d.l z t t'

/-- Columns of the inverse cell frame, for diffusion. -/
def B (i : Fin 3) : Flame :=
  noiseVector (d.l.clock t) ((d.c.frame d.l z t)⁻¹.col i)

lemma gas_B (i) : Gas (d.B z t i) :=
  gas_const (d.B z t i 0)

lemma free_B (i) : FreePair (d.B z t i) :=
  ⟨fun _ _ => cdiv_const .., fun _ _ => cdiv_const ..⟩

end

variable [Params] [FarApart] {C : SimultaneousObservation.Params} {d : Run C}
  {t t' : 𝓡} {z u : AsymptoticVector3} {v w : Velocity} {N M : ℝ}

namespace Station
variable (h : d.Station z) (ht : t ∈ times) (ht' : t' ∈ times)
include h ht ht'

lemma gas_D : Gas (d.D z t t') :=
  h.caps.drift_gas h.valid h.domain ht ht'

lemma free_D : FreePair (d.D z t t') :=
  ⟨fun _ hu => (trace_jacobianWithin ..).symm.trans
    (h.caps.drift_sol h.valid h.domain ht ht' hu).base,
      fun _ hu => (trace_jacobianWithin ..).symm.trans
    (h.caps.drift_sol h.valid h.domain ht ht' hu).variation⟩

lemma price_D : Price weight (d.D z t t') (SensingAperture.V 0.66668 * ‖t' - t‖) :=
  (h.caps.drift_price h.valid h.domain ht ht').mono_weight (by trop [])

lemma lip_μ (hu : u ∈ buffer) :
    JetBound pitch (d.μ z t' - d.μ z t) u (Q 100 * ‖t' - t‖) :=
  ((h.mirrors.rate _ h.domain).lip t ht t' ht' _ (h.caps.label_patch hu)).comp
    (h.caps.label_jet hu)

lemma lip_Jμ (hu : u ∈ buffer) :
    ‖d.Jμ z t' u - d.Jμ z t u‖ ≤ Q 100 * ‖t' - t‖ := by
  have p := ((h.lip_μ ht ht' hu).cjac zero_lt_one pitch_one).norm
  rwa [jacobianWithin_sub (h.jet_μ ht' hu).reg.diff (h.jet_μ ht hu).reg.diff, div_one] at p

omit ht' in
private lemma label_drift (hu : u ∈ buffer) (x : AsymptoticVector3) :
    d.Jμ z t u *ᵥ (d.c.lin⁻¹ *ᵥ x) =
    jacobianWithin univ (d.ψ z t) (d.c.label z u) *ᵥ x := by
  rw [h.Jμ_chain ht hu, ← Matrix.mulVec_mulVec, mulVec_inv _ h.caps.unit_lin]

/-- The chart itself moves by -Jμ D to first order. -/
lemma incr_μ (hu : u ∈ buffer) :
    JetBound pitch (d.μ z t' - d.μ z t +
      fun x => d.Jμ z t x *ᵥ stem (d.D z t t') x) u (SensingAperture.V 1 * haze t t') := by
  have p := (h.mirrors.incr _ h.domain t ht t' ht' _ (h.caps.label_patch hu)).comp
    (h.caps.label_jet hu)
  refine (p.mono (by unfold err; trop [])).congr ?_
  exact eventually_of_mem (buffer_open.mem_nhds hu) fun _ hx =>
    congrArg (_ + ·) (h.label_drift ht hx _)

/-!
## Nominal connection

For the ordinary pull T, we use the following identity to study increments.
-/

private lemma raw (hu : u ∈ buffer) :
    d.Jμ z t u *ᵥ (d.T z t' v u - d.T z t v u) =
    v (d.μ z t' u) - v (d.μ z t u) -
      (d.Jμ z t' u - d.Jμ z t u) *ᵥ d.T z t' v u := by
  rw [Matrix.mulVec_sub, Matrix.sub_mulVec, h.forward ht hu, h.forward ht' hu]
  abel

private lemma tay (hv : BallJet z grain v N) (hu : u ∈ buffer) :
    ‖v (d.μ z t' u) - v (d.μ z t u) -
      jacobianWithin univ v (d.μ z t u) *ᵥ (d.μ z t' u - d.μ z t u)‖ ≤
      SensingAperture.V 2 * ‖t' - t‖ ^ 2 * N := by
  rw [jacobianWithin_mulVec]
  exact (hv.first (h.grain_μ ht hu) (h.grain_μ ht' hu)).trans (by
    have p := (h.lip_μ ht ht' hu).norm
    rw [Pi.sub_apply] at p
    trop [p, hv.nonneg])

lemma lip_T (hv : BallJet z grain v N) (hu : u ∈ buffer) :
    ‖d.T z t' v u - d.T z t v u‖ ≤ SensingAperture.V 3 * ‖t' - t‖ * N := by
  rw [← inv_mulVec _ (h.unit ht hu) (_ - _), h.raw ht ht' hu]
  have p := (h.lip_μ ht ht' hu).norm
  rw [Pi.sub_apply] at p
  have delta := hv.taylor (h.grain_μ ht hu) (h.grain_μ ht' hu) p 1
  simp [cds] at delta
  trop [hv.nonneg, delta, h.lip_Jμ ht ht' hu, (h.jet_T ht' hv hu).norm, (h.jet_inv ht hu).norm]

/-- Connection for the ordinary pull. -/
lemma incr_T (hv : BallJet z grain v N) (hu : u ∈ buffer) :
    ‖d.T z t' v u - d.T z t v u - br (d.T z t v) (stem (d.D z t t')) u‖ ≤
      SensingAperture.V 4 * haze t t' * N := by
  let w := d.T z t v
  let δw := d.T z t' v u - w u
  let d₀ := stem (d.D z t t')
  let adv x := d.Jμ z t x *ᵥ d₀ x
  let r := d.μ z t' - d.μ z t + adv
  let δJ := d.Jμ z t' u - d.Jμ z t u
  let A := jacobianWithin univ v (d.μ z t u)
  have rd := air_at (h.gas_D ht ht').stem hu
  have ra : RegularAt adv u := (h.jet_Jμ ht hu).reg.mulVec rd
  -- Subtracting the candidate bracket from the raw increment
  -- leaves r (chart residual) plus second-order errors.
  have key :
      d.Jμ z t u *ᵥ (δw - br w d₀ u) =
        (v (d.μ z t' u) - v (d.μ z t u) - A *ᵥ (d.μ z t' u - d.μ z t u))
        + A *ᵥ r u - jacobianWithin univ r u *ᵥ w u - δJ *ᵥ δw := by
    rw [Matrix.mulVec_sub, h.raw ht ht' hu, (h.related ht hv hu).comm rd, ← jacobianWithin_mulVec]
    dsimp only [r, δw]
    rw [jacobianWithin_add (h.lip_μ ht ht' hu).reg.diff ra.diff,
      jacobianWithin_sub (h.jet_μ ht' hu).reg.diff (h.jet_μ ht hu).reg.diff,
      Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_sub δJ]
    abel
  have j : JetBound pitch r u _ := h.incr_μ ht ht' hu
  rw [← inv_mulVec _ (h.unit ht hu) (δw - _), key]
  have jac := ((hv.jet _ (h.grain_μ ht hu)).cjac grain_pos
    (fun _ => mem_closedBall_zero_iff.mp)).norm
  trop [j.norm, (j.cjac zero_lt_one pitch_one).norm,
    hv.nonneg, jac, h.tay ht ht' hv hu,
    (h.jet_T ht hv hu).norm, (h.jet_inv ht hu).norm, h.lip_Jμ ht ht' hu, h.lip_T ht ht' hv hu]

/-!
## Variation

Recall tip of read v = T [v,θ]. For its increment:

* Part from T as for any fixed velocity.
* Part from δθ. By Mirrors we have T δθ = Ḋ (tip of D)
  up to errors. Thus the contribution T' [v,δθ] here is
  [T v, Ḋ] up to errors.
-/

local notation "δθ" => pull d.m t' - pull d.m t

lemma incr_pull :
    WickBound (d.T z t (δθ) - tip (d.D z t t')) (SensingAperture.V 1 * haze t t') := by
  intro u hu₀
  have hu := tight_subset_buffer hu₀
  have p :
      ‖(δθ) (d.μ z t u) - d.Jμ z t u *ᵥ tip (d.D z t t') u‖ ≤ err fee t t' := by
    have e : d.Jμ z t u *ᵥ tip (d.D z t t') u = _ := h.label_drift ht hu _
    rw [e]
    exact (h.mirrors.incr_pull _ h.domain _ ht _ ht' _ (h.caps.label_patch hu)).norm
  rw [Pi.sub_apply, d.T_apply hu, ← inv_mulVec _ (h.unit ht hu) (tip _ u), ← Matrix.mulVec_sub]
  unfold err at p
  trop [p, (h.jet_inv ht hu).norm]

private lemma tip_increment :
    tip (d.read z t' v - d.read z t v) u =
    d.T z t' (br v (pull d.m t)) u - d.T z t (br v (pull d.m t)) u +
      d.T z t' (br v (δθ)) u := by
  have e : d.T z t' (br v (δθ)) = d.T z t' (br v (pull d.m t') - br v (pull d.m t)) :=
    d.T_congr fun _ hx =>
      let hz := h.wide_μ ht' hx
      br_sub ((h.pull_test ht').jet _ hz).reg ((h.pull_test ht).jet _ hz).reg v
  rw [e, map_sub, Pi.sub_apply, ← add_sub_right_comm, add_sub_cancel]
  rfl

private lemma tip_drift (hv : BallJet z grain v N) (hu : u ∈ tight) :
    ‖d.T z t' (br v (δθ)) u - br (d.T z t v) (tip (d.D z t t')) u‖ ≤
      SensingAperture.V 4 * haze t t' * N := by
  let j := (h.lip_pull ht ht').toGrain
  have hd := (h.gas_D ht ht').tip
  have p := bound_br (v := d.T z t (δθ) - tip (d.D z t t'))
    (h.air_T ht hv) ((h.air_T ht j).sub hd)
    (h.bound_T ht hv) (h.incr_pull ht ht') u hu
  have hu' := tight_subset_buffer hu
  rw [br_sub (h.jet_T ht j hu').reg (air_at hd hu'), h.br_T ht hv j hu'] at p
  rw [← sub_add_sub_cancel _ (d.T z t (br v (δθ)) u)]
  trop [p, h.lip_T ht ht' (hv.bracket j) hu', hv.nonneg]

/-- Change of labels along the step. -/
lemma transport (hv : BallJet z grain v N) :
    Price weight
      (d.read z t' v - d.read z t v - bracket (d.read z t v) (d.D z t t'))
      (SensingAperture.V 4 * haze t t' * N) := by
  refine (price_pair_iff (Real.exp_pos _)).mpr
    ⟨fun _ hu => h.incr_T ht ht' hv (tight_subset_buffer hu), fun u hu => ?_⟩
  rw [tip_sub, Pi.sub_apply, h.tip_increment ht ht']
  change ‖_ + _ - (br (d.T z t (br v (pull d.m t))) (stem (d.D z t t')) u +
    br (d.T z t v) (tip (d.D z t t')) u)‖ ≤ _
  rw [add_sub_add_comm]
  trop [h.incr_T ht ht' (h.tip_test ht hv) (tight_subset_buffer hu),
    h.tip_drift ht ht' hv hu, hv.nonneg]

/-!
## Matching diffusion directions

Constant diffusion in cell pulls from material diffusion, with a
variation correction that's also pulled from wide scale. This last
point matters for estimating its bracket with read velocities.
-/

omit ht'

lemma test_b (i) : BallJet z (wide a) (b d.m t i) (SensingAperture.V 0.0001) :=
  h.venue.test_b (h.inI ht) h.domain i

lemma test_br (hv : BallJet z (wide a) v N) (i) :
    BallJet z (wide a) (br v (b d.m t i)) (SensingAperture.V 0.0002 * N) :=
  h.venue.test_br (h.inI ht) h.domain hv i

lemma frame_inv (hu : u ∈ buffer) :
    (d.c.frame d.l z t)⁻¹ = (d.Jμ z t u)⁻¹ * (d.m.A t (d.μ z t u)).adjugate := by
  rw [← h.frame ht hu, Matrix.mul_inv_rev, inv_of_det_one
    (h.controls.det t (h.inI ht) _ (h.domain_μ ht hu))]

lemma stem_B (i) : stem (d.B z t i) = d.T z t (b d.m t i) := by
  funext u
  change ((d.c.frame d.l z t)⁻¹).col i = _
  rw [d.T_def, h.frame_inv ht (clamp_in u)]
  rfl

private def correction (d : Run C) (t : 𝓡) (i : Fin 3) : Velocity :=
  (d.l.clock t / 2) • b d.m t i - br (b d.m t i) (pull d.m t)

private lemma tip_B (i) :
    tip (d.B z t i) - tip (d.read z t (b d.m t i)) = d.T z t (correction d t i) := by
  rw [correction, map_sub, map_smul, ← h.stem_B ht]
  rfl

private lemma test_correction (i) :
    BallJet z (wide a) (correction d t i) (SensingAperture.V 0.0003) :=
  (((h.test_b ht i).const_smul _).sub ((h.test_b ht i).bracket (h.pull_test ht))).mono
    (by trop [h.valid.norm_clock t ht])

lemma B_diff (i) :
    Price weight (d.B z t i - d.read z t (b d.m t i)) (SensingAperture.V 0.668 * weight) := by
  rw [price_pair_iff (Real.exp_pos _), stem_sub, tip_sub, h.tip_B ht, h.stem_B ht]
  rw [show stem (d.read z t _) = d.T z t (b d.m t i) from rfl, sub_self]
  exact ⟨.zero (by trop []), (h.bound_T ht (h.test_correction ht i).toGrain).mono
    (by trop [])⟩

lemma price_B (i) : Price weight (d.B z t i) (SensingAperture.V 0.668) := by
  rw [← sub_add_cancel (d.B z t i) (d.read z t (b d.m t i))]
  exact ((h.B_diff ht i).mono (by trop [])).add
    ((h.price_read ht (h.test_b ht i).toGrain).mono (by trop []))

/-- Even though we're bracketing, the discrepancy can be taken
of size ≈ weight times one velocity cost. -/
lemma bracket_B (hv : BallJet z (wide a) v N) (i) :
    Price weight (bracket (d.read z t v) (d.B z t i) - d.read z t (br v (b d.m t i)))
      (SensingAperture.V 0.668 * weight * N) := by
  intro u hu
  have hn := hv.nonneg
  have hu' := tight_subset_buffer hu
  have jb := (h.test_b ht i).toGrain
  rw [Pi.sub_apply, ← h.read_br ht hv.toGrain jb hu']
  simp only [bracket, dm, Prod.fst_sub, Prod.snd_sub, light, Pi.add_apply, h.stem_B ht]
  have e (w) : stem (d.read z t w) = d.T z t w := rfl
  simp only [e, sub_self, add_sub_add_left_eq_sub, norm_zero]
  have jc := h.test_correction ht i
  rw [← br_sub (air_at (d.gas_B z t i).tip hu') (air_at (h.gas ht jb).tip hu'),
    h.tip_B ht, h.br_T ht hv.toGrain jc.toGrain hu']
  trop [h.bound_T ht (hv.bracket jc).toGrain u hu, hn]

end Station
end Run

end StableCascade.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
