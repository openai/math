module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Match
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic

/-!
# A launched Euler motion

One piece or one path (Paper III). We specify:

* an open time domain including launch;
* the label domain Ω (here time independent);
* a set K controlling curl;
* launch: position `g` and momentum `P dz` whose curl is the
  Cauchy datum;
* Y, the motion;
* incident field H in physical coordinates;
* force f in the labels.

For early replay we use `Hop`, the abbreviation with the appropriate
track launch time and use of a gate placement family; zero force
and driving incidence given by that path's programmed pulse.

Then we prepare the comparison hypotheses: launch-pattern tests,
track placement guarantee; in particular patterns from globally
slow launch potentials.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.SupplementaryPaths

open Analysis.AsymptoticField Set MovingDomain LaunchDepth
open scoped FastCol

variable [Scale]

abbrev Placement := ℕ → AsymptoticVector3 → AsymptoticVector3
abbrev Motion := 𝓡 × AsymptoticVector3 → AsymptoticVector3

def recv (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (Y : Motion) : Motion :=
  fun p => H p.1 (Y p)

def dz (P : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  fun p => P p • asymptoticUnitVec 2

/-- Launched Euler motion (fields described above). -/
structure LaunchedMotion (U : Set 𝓡) (Ω K : Set AsymptoticVector3)
    (τ : 𝓡) (g : AsymptoticVector3 → AsymptoticVector3) (P : AsymptoticVector3 → 𝓡) (Y : Motion)
    (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : Motion) : Prop where
  time : OpenRep U
  start : τ ∈ U
  op : OpenRep Ω
  inset : Inset Ω K
  euler : Euler (U ×ˢ Ω) (U ×ˢ K) Y (recv H Y) f
  size : ∀ p ∈ U ×ˢ Ω, ‖Y p‖ ≤ 1
  anchor : EqOn (freeze Y τ) g Ω
  launch : Launch Ω (freeze Y τ) (freeze (MovingDomain.dot Y) τ) (dz P)

/-- A hop on a band. -/
abbrev Hop [Params] (c : LaunchDepth.Track) (i : ℕ) (U : Set 𝓡) (Ω K : Set AsymptoticVector3)
    (G : Placement) (P : AsymptoticVector3 → 𝓡) (Y : Motion) :=
  LaunchedMotion U Ω K (c.start i) (G i) P Y (WaveMatch.ambient c i) 0

/-- The self field. Unaffected by time domain. -/
def aura (Ω : Set AsymptoticVector3) (Y : Motion) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  glowAt Ω (freeze Y t) (freeze (MovingDomain.dot Y) t)

/-- Match hypothesis on launch curl. In particular, if one tracks
on a restricted label domain, one still covers the curl. -/
def Holds (Ω : Set AsymptoticVector3) (P : AsymptoticVector3 → 𝓡) : Prop :=
  Function.support (WaveMatch.spin P) ⊆ Ω

theorem Holds.mono {Ω Ω' P} (h : Holds Ω P) (s : Ω ⊆ Ω') : Holds Ω' P :=
  Subset.trans h s

/-! ## Spin: launch curl -/

open WaveMatch

section
variable {K S : Set AsymptoticVector3} {P P' : AsymptoticVector3 → 𝓡}

/-- `dz` (`PressureFeedback.StressInverse.vertical` in the RI code) preserves even
non-differentiability, by evaluation in the last slot. -/
theorem dirDerivWithin_dz (P : AsymptoticVector3 → 𝓡) (x v) :
    dirDerivWithin univ v (dz P) x = dirDerivWithin univ v P x • asymptoticUnitVec 2 := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ]
  by_cases h : DifferentiableAt 𝓡 P x
  · unfold dz
    rw [fderiv_smul_const h]
    rfl
  · have k : ¬ DifferentiableAt 𝓡 (dz P) x := by
      intro d
      exact h (by simpa [dz, asymptoticUnitVec] using differentiableAt_pi.mp d 2)
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt k,
      zero_apply, zero_apply, zero_smul]

theorem spin_formula (P : AsymptoticVector3 → 𝓡) (x) :
    spin P x = ![dirDerivWithin univ (asymptoticUnitVec 1) P x,
      -dirDerivWithin univ (asymptoticUnitVec 0) P x, 0] := by
  change ccurl univ (dz P) x = _
  simp only [ccurl, dirDerivWithin_dz]
  simp [asymptoticUnitVec]

theorem spin_up (P : AsymptoticVector3 → 𝓡) (x) : spin P x 2 = 0 := by rw [spin_formula]; rfl

theorem spin_add (g : Regular P) (g' : Regular P') (x) :
    spin (P + P') x = spin P x + spin P' x := by
  have e : dz (P + P') = dz P + dz P' := funext fun _ => add_smul ..
  change ccurl univ (dz (P + P')) x = _
  rw [e]
  exact ((g.regAt Filter.univ_mem).smul (.const _)).ccurl_add
    ((g'.regAt Filter.univ_mem).smul (.const _))

theorem spin_bound {x} {M : ℝ}
    (h : ∀ j : Fin 3, j ≠ 2 → ‖dirDerivWithin univ (asymptoticUnitVec j) P x‖ ≤ M) :
    ‖spin P x‖ ≤ M := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have m := (norm_nonneg _).trans a
  rw [spin_formula]
  apply (pi_norm_le_iff_of_nonneg m).mpr
  intro i; fin_cases i <;> simp [a, b, m]

open Filter Topology in
theorem spin_zero {x} (h : P =ᶠ[𝓝 x] fun _ => 0) : spin P x = 0 := by
  have e : dz P =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ hy => by rw [dz, hy, zero_smul]
  exact (ccurl_congr e).trans (ccurl_const ..)

theorem holds_closed (supp : Function.support P ⊆ K) (hk : IsClosed K) : Holds K P := by
  intro x hx
  apply closure_minimal supp hk
  exact by_contra fun e => hx (spin_zero (notMem_tsupport_iff_eventuallyEq.mp e))

theorem holds_inset (supp : Function.support P ⊆ K)
    (ins : Inset S K) : Holds S P := by
  obtain ⟨L, k, a, b⟩ := ins
  exact (holds_closed (supp.trans a) k.isClosed).mono b

theorem Holds.add (h : Holds S P) (h' : Holds S P') (g : Regular P) (g' : Regular P') :
    Holds S (P + P') := by
  have e : spin (P + P') = spin P + spin P' := funext (spin_add g g')
  rw [Holds, e]
  exact (Function.support_add ..).trans (union_subset h h')

end

/-! ## Launch rates and boxes -/

section
variable {d H : ℝ}

/-- Combined rates (horizontal H, vertical d squared). -/
def tariffRate (d H : ℝ) (j : Fin 3) : ℝ := if j = 2 then d ^ 2 else H

omit [Scale] in
theorem tariffRate.pos (hd : 0 < d) (hp : 0 < H) (j) : 0 < tariffRate d H j := by
  unfold tariffRate; split <;> positivity

theorem widths_iff (hp : 0 < H) {x : AsymptoticVector3} :
    x ∈ widths d H ↔ ∀ j, ‖x j‖ ≤ (tariffRate d H j)⁻¹ := by
  unfold widths
  rw [mem_ofPred_eq, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hp.le)]
  simp [hor_apply, Fin.forall_fin_succ, tariffRate, and_assoc]

theorem widths_cap (hd : 0 < d) (hp : 0 < H) {dx : AsymptoticVector3}
    (u : ∀ j, ‖dx j‖ ≤ tariffRate d H j) {x} (hx : x ∈ widths d H) : ‖dx * x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Pi.mul_apply, norm_mul]
  have t := tariffRate.pos hd hp j
  exact (mul_le_mul (u j) ((widths_iff hp).mp hx j) (norm_nonneg _) t.le).trans
    (mul_inv_cancel₀ t.ne').le

theorem cap_widths (hd : 0 < d) (hp : 0 < H) {dx : AsymptoticVector3}
    (u : ∀ j, tariffRate d H j ≤ ‖dx j‖) {x} (hx : ‖dx * x‖ ≤ 1) :
    x ∈ widths d H := by
  refine (widths_iff hp).mpr fun j => ?_
  have t := tariffRate.pos hd hp j
  rw [← one_div, le_div_iff₀' t]
  refine (mul_le_mul_of_nonneg_right (u j) (norm_nonneg _)).trans ?_
  rw [← norm_mul]; exact (norm_le_pi_norm (dx * x) j).trans hx

theorem widths_ball {r : ℝ} (hr : 0 < r) (h : r ≤ H) (s : r ≤ d ^ 2) :
    widths d H ⊆ Metric.closedBall 0 r⁻¹ := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_asymptoticVector3]
  exact max_le (hx.1.trans (inv_anti₀ hr h)) (hx.2.trans (inv_anti₀ hr s))

theorem box_open (hd : 0 < d) (hp : 0 < H) (x) : IsOpen (box d H x) := by
  have b : box d H x = ⋂ j, (fun y : AsymptoticVector3 => (y - x) j) ⁻¹'
      Metric.closedBall 0 (tariffRate d H j)⁻¹ := by
    ext y
    simp [box, widths_iff hp]
  rw [b]
  apply isOpen_iInter_of_finite
  intro j
  exact (IsUltrametricDist.isOpen_closedBall _ (inv_ne_zero (tariffRate.pos hd hp j).ne')).preimage
    ((continuous_apply j).comp (continuous_id.sub continuous_const))

theorem widths_antitone {d' H'} (hd : 0 < d) (hp : 0 < H)
    (dle : d ≤ d') (hle : H ≤ H') : widths d' H' ⊆ widths d H :=
  fun _ x => ⟨x.1.trans (inv_anti₀ hp hle), x.2.trans
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le dle _))⟩

end

/-!
## The launch pattern

Specify a lower depth d of fold through which to test a candidate
signal. This may be the depth of the station. Through any deeper
gate this test will then still work.

S is the active region for these tests (e.g. disk or active lanes),
not necessarily the domain Ω on which a given motion is used.
Signal supported compactly inside S; **curl** of launch must be
covered by Ω.

The matching input is in two parts: a test on the shape of the signal
itself, and warranty that for the track placement geometry there is
the working address system for each comparison. Uniform guard
priced here with slack; for patterns of interest d itself will
be much larger still.
-/

section
open scoped Matrix

variable [p : Params]

abbrev tariff := Real.exp (p.B 294)
abbrev addr := Real.exp (p.B 290)

/-- Full test for comparison across gates. Same-band comparison
needs only `small` and the support conclusion `holds`. -/
structure Pattern (S : Set AsymptoticVector3) (d : ℝ) (P : AsymptoticVector3 → 𝓡) : Prop where
  small (x) : ‖spin P x‖ ≤ d / tariff
  deep : addr ≤ d
  pitch : ∃ H K, addr ≤ H ∧ H ≤ d ^ 2 ∧ Inset S K ∧ Pitched K d H P

/-- Placement warranty. Notice the two uses of the address of the
second gate for neighboring gates: the launch placement via that
gate's address, and via the same address one placement back. -/
structure Aligned (c : LaunchDepth.Track) (R : ℕ → ℝ)
    (G : Placement) (S : Set AsymptoticVector3) : Prop where
  fee : cost c ^ 32 ≤ tariff
  column {i} : i ≤ c.m → ∀ x ∈ S, ∀ v : AsymptoticVector3, v 2 = 0 → ‖v‖ ≤ R i / tariff →
    ‖jacobianWithin univ (G i) x *ᵥ v‖ ≤ (cost c)⁻¹ ^ 8
  pairs {i} : i < c.m → addr ≤ R (i + 1) →
    ∃ a : Address, a.zone false ∪ a.zone true = S ∧
      (∀ K, Inset S K → a.Works K (R (i + 1)) addr ((R (i + 1)) ^ 2)) ∧
      ∀ b, ∀ x ∈ a.zone b,
        a.q b x ∈ Asymptotic.Wind.strip (5 / 8) ∧
        G (i + 1) x = post c (i + 1) b (a.q b x) ∧
        G i x = via c i b (a.q b x)

/-- Track ready: placement aligned and Match guarantee. -/
structure Tested (c : LaunchDepth.Track) (R : ℕ → ℝ)
    (G : Placement) (S : Set AsymptoticVector3) : Prop extends
    Aligned c R G S, Concord c

variable {S : Set AsymptoticVector3} {d d' : ℝ} {P : AsymptoticVector3 → 𝓡}

theorem Pattern.reg (q : Pattern S d P) : Regular P :=
  let ⟨_, _, _, _, _, r⟩ := q.pitch
  r.reg

theorem Pattern.holds (q : Pattern S d P) : Holds S P :=
  let ⟨_, _, _, _, i, r⟩ := q.pitch
  holds_inset r.supp i

omit p in
private theorem tuned_mono {S' : Set AsymptoticVector3} {H M : ℝ}
    (h : 0 < d) (le : d ≤ d') (hp : 0 < H) (s : S' ⊆ S)
    (t : Tuned d H M S P) :
    Tuned d' H M S' P := by
  have sq : d ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ h.le le _
  have w := widths_antitone h hp le le_rfl
  cases t with
  | slow f =>
    obtain ⟨A, f⟩ := f
    exact .slow ⟨A, fun _ x => (f _ (s x)).mono_set w⟩
  | @phase ι _ _ φ Z f pitch tune read =>
    refine .phase (φ := φ) (Z := Z) (f := f) ⟨pitch.reg.mono s, pitch.bounded, ?_⟩
      ⟨tune.reg.mono (prod_mono s Subset.rfl), ?_,
       fun p x => tune.periodic p (s x), fun p x => tune.spectrum p (s x)⟩
      (fun p x => read p (s x))
    · intro k hk hz
      rcases pitch.slope k hk hz with j | ⟨F, u, j, e⟩
      · left
        intro p x
        exact (j p (s x)).imp (·.mono_set w) (fun f => (f.mono_set w).mono sq)
      · right
        refine ⟨F, u, ?_, fun p x => e p (s x)⟩
        intro p x
        have q : F * d ^ 3 ≤ F * d' ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le le _) (hp.le.trans u.1.le)
        exact (j p (s x)).imp (·.mono_set w) (fun f => (f.mono_set w).mono q)
    · obtain ⟨A, f⟩ := tune.amp
      exact ⟨A, fun p x θ => (f p (s x) θ).mono_set w⟩

theorem Pattern.mono (q : Pattern S d P) (le : d ≤ d') :
    Pattern S d' P where
  small x := (q.small x).trans (div_le_div_of_nonneg_right le (Real.exp_pos _).le)
  deep := q.deep.trans le
  pitch := by
    have h : 0 < d := (Real.exp_pos _).trans_le q.deep
    have sq : d ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ h.le le _
    obtain ⟨H, K, a, b, c, r⟩ := q.pitch
    obtain ⟨M, f⟩ := r.tuned
    have Hpos : 0 < H := (Real.exp_pos _).trans_le a
    refine ⟨H, K, a, b.trans sq, c, r.reg, r.supp, M, fun p hp =>
      tuned_mono h le Hpos ?_ (f p hp)⟩
    exact fun y x => widths_antitone h Hpos le le_rfl (show y - p ∈ widths d' H from x)

end

/-!
## Slow launch ground

Global slow potential through horizontal H and vertical d². Raw
potential support can be larger than spin support, but needs to
be compact in the matching-label region S (e.g. open disk).
-/

/-- Globally slow through the box rates. -/
structure Ground (K : Set AsymptoticVector3) (d H A : ℝ) (P : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular P
  supp : Function.support P ⊆ K
  jet (x) : JetBound (widths d H) P x A

variable {K S : Set AsymptoticVector3} {d H A : ℝ} {P : AsymptoticVector3 → 𝓡}

theorem Ground.mono (g : Ground K d H A P) {K' d' H' A'}
    (hd : 0 < d) (hp : 0 < H)
    (kle : K ⊆ K') (dle : d ≤ d') (hle : H ≤ H') (ale : A ≤ A') : Ground K' d' H' A' P :=
  ⟨g.reg, g.supp.trans kle,
    fun x => ((g.jet x).mono_set (widths_antitone hd hp dle hle)).mono ale⟩

namespace Ground

variable (g : Ground K d H A P)
include g

theorem spin_le (hp : 0 < H) (x) : ‖spin P x‖ ≤ A * H := by
  refine spin_bound fun j hj => ?_
  refine ((g.jet x).dirDerivWithin_of_cost (asymptoticUnitVec j) hp ?_).norm
  intro a na
  constructor
  · exact (norm_hor_le _).trans_eq (by rw [norm_smul, na, norm_asymptoticUnitVec, mul_one])
  · simp [asymptoticUnitVec, hj.symm, inv_nonneg.mpr (sq_nonneg d)]

theorem pattern [Params] (ins : Inset S K)
    (ad : addr ≤ d) (ah : addr ≤ H) (hd : H ≤ d ^ 2) (fee : A * H ≤ d / tariff) :
    Pattern S d P where
  small x := (g.spin_le ((Real.exp_pos _).trans_le ah) x).trans fee
  deep := ad
  pitch := ⟨H, K, ah, hd, ins, g.reg, g.supp, 0, fun _ _ => .slow ⟨A, fun x _ => g.jet x⟩⟩

end Ground
end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
