module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFHarpStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit.LightSonata
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLightCondenser

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Diagonalization

F E2, "The periodic oscillator". Using the station calculus in
the chamber of the carrier itself, conjugate the remaining phase
and amplitude, and integrate out the Floquet clock. See
`envelope_osc`, `radial_osc`, `diagonal`. Also prove the rest of
`Plane.SpectralLaws`, including spectral provenance (`Reach`,
`Reach.region`), tensor wave and dual identities and parametric lifts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KRing
open ZoomCalc Hermite
open scoped ComplexConjugate

variable [Zoom]
local notation "tau" => 2 * K.pi

/-! ## Last gauge -/

def attenuate (p : Plane) (l : Label) (σ s : K) : KC :=
  amp p s • KC.phase (-(σ * p.S s + p.tune l σ * p.θ s))

variable {p : Plane} {w : ℝ} {l : Label} {f : K4 → KC}

section
variable (hp : p.Valid w)
include hp

theorem station_phase (l : Label) (σ x s : K) :
    -p.phase l σ (p.station l.pitch (x, s)) =
      -(σ * p.S s + p.tune l σ * p.θ s) + -(l.q * p.chirp (x, s)) := by
  simp only [Plane.phase, Plane.station, Plane.site_site, neg_add_cancel, Plane.site_zero]
  change -(l.q * 0 + σ * p.S s +
    l.q * difZ p.ρ s 1 / (2*p.ρ s) *
      (p.ρ s * x + l.pitch * p.ξ s - l.pitch * p.ξ s)^2 +
    p.tune l σ * p.θ s) = _
  simp only [Plane.chirp]
  kring [(hp.ρ_pos s).ne']

variable [PlaneTheory]

theorem envelope_strip (q : l.q ≠ 0) (hf : Flo l f) (σ x s : K) :
    envelope p l σ f x s = attenuate p l σ s * p.strip l l.pitch f (x, s) := by
  have e := hp.envelope_eval q hf σ (p.station l.pitch (x, s))
  have r : xi p l (p.station l.pitch (x, s) 2) (p.station l.pitch (x, s) 3) = x := by
    change (p.ρ s*x+l.pitch*p.ξ s-l.pitch*p.ξ s)/p.ρ s = x
    kring [(hp.ρ_pos s).ne']
  rw [r, show p.station l.pitch (x, s) 3 = s from rfl, station_phase hp, KC.phase_add] at e
  rw [e]
  unfold Plane.strip attenuate
  kring

def slope (p : Plane) (l : Label) (σ s : K) : KC :=
  (↑((difZ p.A s 1 / p.A s + difZ p.ρ s 1 / p.ρ s)/2) : KC) -
    (σ * (p.B s / p.A s) + p.tune l σ * p.clockRate s) • KC.I

variable [ArcTheory] [ElemTheory]
theorem attenuate_d (l : Label) (σ s : K) :
    HasDifZ (attenuate p l σ) s 1 (attenuate p l σ s * slope p l σ s) := by
  have A := (hp.A_reg.uniform.holAt s).hasDifZ 1
  have R := (hp.ρ_reg.uniform.holAt s).hasDifZ 1
  have d : HasDifZ (amp p) s 1
      (amp p s * ((difZ p.A s 1 / p.A s + difZ p.ρ s 1 / p.ρ s)/2)) := by
    apply ((A.mul R).sqrt (mul_pos (hp.A_pos s) (hp.ρ_pos s))).congr_value
    rw [show K.sqrt (p.A s * p.ρ s) = amp p s from rfl]
    kring +merge [(hp.A_pos s).ne', (hp.ρ_pos s).ne', hp.amp_sq s, (hp.amp_pos s).ne']
  have S := (hp.calculus.S_uniform.holAt s).hasDifZ 1
  have T := (hp.calculus.θ_uniform.holAt s).hasDifZ 1
  rw [hp.calculus.S_dif] at S
  rw [hp.calculus.θ_dif] at T
  apply (d.smul ((((HasDifZ.const σ).mul S).add
    ((HasDifZ.const (p.tune l σ)).mul T)).neg.phase)).congr_value
  unfold attenuate slope Plane.clockRate
  kring +merge

end

def dx (u : K → K → KC) (x s : K) := difZ (fun y => u y s) x 1
def ds (u : K → K → KC) (x s : K) := difZ (u x) s 1

section
variable [ArcTheory]

theorem slice_x {g : K × K → KC} (h : Reg g) (x s : K) :
    HasDifZ (fun y => g (y, s)) x 1 (WF.dX g (x, s)) :=
  ((h.holAt (x, s)).hasDifZ (1, 0)).congr_line (Filter.Eventually.of_forall fun t => by simp)

theorem slice_s {g : K × K → KC} (h : Reg g) (x s : K) :
    HasDifZ (fun t => g (x, t)) s 1 (WF.dS g (x, s)) :=
  ((h.holAt (x, s)).hasDifZ (0, 1)).congr_line (Filter.Eventually.of_forall fun t => by simp)

theorem dx_slice {g : K × K → KC} (h : Reg g) (a : K → KC) :
    dx (fun x s => a s * g (x, s)) = fun x s => a s * WF.dX g (x, s) :=
  funext fun x => funext fun s => by
    simpa only [dx, zero_mul, zero_add] using
      ((HasDifZ.const (a s)).mul (slice_x h x s)).difZ

variable [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
variable (hp : p.Valid w)
include hp

theorem envelope_osc [WF.StripTheory]
    (q : l.q ≠ 0) (hf : Profile l f) (σ x s : K) :
    let u := envelope p l σ f
    envelope p l σ (p.osc l σ f) x s =
    p.Φ • ((l.q^2*x^2) • u x s - dx (dx u) x s)
    + (2*l.q*p.tune l σ) • u x s
    - (2*l.q*p.Φ*p.ρ s^2) • (KC.I * ds u x s) := by
  dsimp only
  rw [envelope_strip hp q (hp.profile_osc σ hf).flo]
  have e := funext fun x => funext fun s => envelope_strip hp q hf.flo σ x s
  have h := WF.StripTheory.laws hp hf l.pitch
  have d := ((attenuate_d hp l σ s).mul (slice_s h.reg x s)).difZ
  have r : Reg (WF.dX (p.strip l l.pitch f)) := h.reg.difZ_dir _
  rw [e, dx_slice h.reg, dx_slice r, ds, d, h.osc]
  rw [show l.b-l.pitch*l.q = 0 by unfold Label.pitch; kring [q]]
  simp only [Plane.rail, Plane.railLower, slope, Plane.clockRate]
  kring +merge [(hp.ρ_pos s).ne', hp.bounds.Φ_pos.ne']

theorem envelope_regular (q : l.q ≠ 0) (hf : Profile l f) (σ : K) :
    Reg (Function.uncurry (envelope p l σ f)) := by
  obtain ⟨_, _, b, h⟩ := fit_profile w q hf σ
  exact (b.envelopeQuilt hp h).reg (lifts_envelope hp (.const _) (fun _ _ => q)
    hf.reg.lifts (.const _) (.fst .id) (.snd .id))

variable {u : K → K → KC}

omit hp [ElemTheory] [PlaneTheory] in
theorem dx_reg (h : Reg (Function.uncurry u)) : Reg (Function.uncurry (dx u)) := by
  have e : Function.uncurry (dx u) = WF.dX (Function.uncurry u) :=
    funext fun _ => (slice_x h _ _).difZ
  rw [e]; exact h.difZ_dir _

variable [IntegrationTheory]

omit [ElemTheory] in
theorem clockAv_dx (h : Reg (Function.uncurry u)) :
    radD (fun x => clockAv p (u x)) = fun x => clockAv p (dx u x) := by
  funext x
  let F (f : K → K → KC) (x t : K) := p.clockRate (tau*t) • f x (tau*t)
  have lf {f} {s} (l : Reg (Function.uncurry f)) : LiftsOn (Function.uncurry (F f)) s := by
    have lt : LiftsOn (fun z => tau * z.2) s := (LiftsOn.const tau).mul (.snd .id)
    exact (lt.post hp.coefClock.unif.lifts).smul
      ((LiftsOn.id.fst.pair lt).post l.lifts)
  refine (hasDifZ_integralZ (f := F u) (g := F (dx u)) .univ
    (lf h) (lf (dx_reg h)) ?_).difZ
  intro y _ t _
  have d := slice_x h y (tau*t)
  dsimp only [Function.uncurry] at d
  unfold F dx
  rw [d.difZ]
  exact ((HasDifZ.const _).smul d).congr_value (by rw [zero_smul, zero_add])

omit hp [ElemTheory] [PlaneTheory] in
theorem ds_zero (h : Reg (Function.uncurry u))
    (x : K) (per : Plane.Wraps (u x)) :
    (∫ᶻ t, ds u x (tau*t) ∂unitZ) = 0 := by
  have e : Function.uncurry (ds u) = WF.dS (Function.uncurry u) :=
    funext fun _ => (slice_s h _ _).difZ
  have L : Reg (Function.uncurry (ds u)) := by rw [e]; exact h.difZ_dir _
  have lt : Lifts (fun t => (x, tau*t)) := .pair (.const _) ((LiftsOn.const tau).mul .id)
  refine unitZ_dif (f := fun t => u x (tau*t)) (v := tau⁻¹) ?_
    (lt.post h.lifts) (lt.post L.lifts) ?_
  · intro t z i
    dsimp only
    rw [mul_add, mul_comm _ z]
    exact per _ _ (i ())
  · intro t
    have d := slice_s h x (tau*t)
    dsimp only [Function.uncurry] at d
    rw [ds, d.difZ]
    refine d.congr_line (Filter.Eventually.of_forall fun j => congrArg _ ?_)
    kring [K.pi_pos.ne']

variable [WF.StripTheory]

theorem radial_osc (q : l.q ≠ 0) (hf : Profile l f) (σ : K) :
    p.radial l σ (p.osc l σ f) =
    fun x => p.Φ • plunge l.q (p.radial l σ f) x
      + (2*l.q*p.tune l σ) • p.radial l σ f x := by
  have h := envelope_regular hp q hf σ
  funext x
  let z := ∫ᶻ t, ds (envelope p l σ f) x (tau*t) ∂unitZ
  have e : (2*l.q) • (KC.I * z) = 0 := by
    rw [show z = 0 from ds_zero h x (hp.envelope_per q hf.flo σ x), mul_zero, smul_zero]
  rw [radial_eq, funext (radial_eq p l σ f), plunge, clockAv_dx hp h,
    clockAv_dx hp (dx_reg h)]
  rw [← add_zero (clockAv p (envelope p l σ (p.osc l σ f) x)), ← e]
  simp only [clockAv, z, ← int_mul, ← integralZ_smul, ← integralZ_add, ← integralZ_sub]
  refine integralZ_congr fun t _ => ?_
  rw [envelope_osc hp q hf]
  unfold Plane.clockRate
  kring +merge [(hp.ρ_pos (tau*t)).ne', hp.bounds.Φ_pos.ne']

/-- Density multiplier. -/
def gap (p : Plane) (n : Note) := 2*n.q*p.Λ n

omit hp [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
  [IntegrationTheory] [WF.StripTheory] in
theorem gap_eq (p : Plane) (n : Note) (q : n.q ≠ 0) :
    gap p n = p.Φ * energy n.q n.level + 2*n.q*p.tune n.lab n.spin := by
  simp only [gap, Plane.Λ, Plane.baseKey, Plane.tune, energy, Note.flat, Note.lab,
    Reed.q, Reed.B, Reed.level, Reed.spin, Label.q, Label.b, Label.ell]
  kring +merge [q]

variable [GenericTheory] [FourierTheory]

omit [WF.StripTheory] [FourierTheory] in
theorem radial_reg (q : l.q ≠ 0) (hf : Profile l f) (σ : K) :
    Reg (p.radial l σ f) := by
  obtain ⟨_, _, b, h⟩ := fit_profile w q hf σ
  have a := b.radial_region hp h
  exact ⟨_, a.lifts, a.hol⟩

theorem diagonal (n : Note) (q : n.q ≠ 0) (i : IntK n.level) (hf : Profile n.lab f) :
    p.coeff n (p.osc n.lab n.spin f) = gap p n • p.coeff n f := by
  rw [coeff_bridge hp n q (hp.profile_osc _ hf).reg.lifts,
    coeff_bridge hp n q hf.reg.lifts, radial_osc hp q hf, test_add,
    test_smul, test_smul, show n.lab.q = n.q from rfl,
    test_plunge q i (radial_reg hp q hf _),
    gap_eq _ _ q]
  kring +merge

theorem diagonal_key (q : l.q ≠ 0) (hf : Profile l f)
    (σ : K) {h k : K} (hi : IntK h) (i : IntK (k-l.ell)) :
    p.coeff (l.1, σ, h, k) (p.osc l σ f) =
      gap p (l.1, σ, h, k) • p.coeff (l.1, σ, h, k) f :=
  diagonal hp (l.1, σ, h, k) q hi (hf.syn (syn_key l k i).symm)

theorem analysis (q : l.q ≠ 0) (hf : Profile l f) (σ : K) :
    p.Analysis l σ f := by
  obtain ⟨P, v, b, g⟩ := fit_profile w q hf σ
  refine
    { radial_reg := radial_reg hp q hf σ
      lifts_radial := lifts_radial hp (.pair (.const _) (.fst .id)) (fun _ _ => q)
        hf.reg.lifts (.const _) (.snd .id)
      lifts_coeff := lifts_coef hp (.pair (.const _) (.pair (.const _) .id))
        (fun _ _ => q) (fun _ i => i) hf.reg.lifts hf.short
      coeff_radial := fun {_} _ => coeff_bridge hp _ q hf.reg.lifts
      expand_angle := b.angle_invert hp g
      expand_radial := radial_invert hp q hf σ
      expand := congrFun (expand hp q hf σ)
      radial_osc := congrFun (radial_osc hp q hf σ)
      coeff_osc := fun {h} i => diagonal hp (l.1, σ, h, l.ell) q i hf
      supports := ?_ }
  refine ⟨min (-P) v, fun h k i j => ?_⟩
  obtain ⟨k, rfl, ik⟩ : ∃ k', k = l.ell+k' ∧ IntK k' :=
    ⟨_, (add_sub_cancel _ _).symm, j⟩
  constructor

  · intro n
    obtain ⟨_, ph, pk⟩ := b.cut hp g i ik n
    exact ⟨ph.mono (min_le_left ..), (b.key.add pk).mono (min_le_left ..)⟩
  · intro x n
    have t := (b.radial_span hp g k).support x n
    rw [neg_neg] at t
    exact ⟨(b.key.add (b.radial_cut hp g ik n)).mono (min_le_left ..),
      t.mono (min_le_right ..)⟩

end

section
variable (p : Plane) (n : Note) (f g : K4 → KC)

theorem coeff_zero : p.coeff n 0 = 0 := by simp [Plane.coeff, pave_zero]

theorem coeff_add : p.coeff n (f + g) = p.coeff n f + p.coeff n g := by
  simp only [Plane.coeff, Pi.add_apply, mul_add, smul_add, pave_add]

theorem coeff_sub : p.coeff n (f - g) = p.coeff n f - p.coeff n g := by
  simp only [Plane.coeff, Pi.sub_apply, mul_sub, smul_sub, pave_sub]

theorem coeff_smul (a : K) : p.coeff n (a • f) = a • p.coeff n f := by
  rw [Plane.coeff, Plane.coeff, ← pave_smul]
  congr 1
  funext X
  rw [Pi.smul_apply]
  kring

theorem coeff_scale (a : KC) : p.coeff n (a • f) = a * p.coeff n f := by
  rw [Plane.coeff, Plane.coeff, ← pave_const_mul]
  congr 1
  funext X
  rw [Pi.smul_apply]
  kring

end

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory]
variable (hp : p.Valid w)
include hp

theorem by_coeff (q : l.q ≠ 0) (σ : K)
    (hf : Profile l f) {g} (hg : Profile l g)
    (e : ∀ h k, IntK h → 0 ≤ h → IntK (k-l.ell) →
      p.coeff (l.1, σ, h, k) f = p.coeff (l.1, σ, h, k) g) :
    f = g := by
  apply separate (σ := σ) hp q hf hg
  intro h k i j
  rcases lt_or_ge h 0 with n|n
  · rw [score_dead _ _ _ _ n, score_dead _ _ _ _ n]
  · exact e _ _ i n (by simpa)

theorem basis_analysis [WF.StripTheory] {n : Note}
    (q : n.q ≠ 0) (i : IntK n.level) (g : 0 ≤ n.level) :
    p.BasisAnalysis n := by
  have h := basis_profile hp q i
  refine ⟨h, fun {_ _} => basis_coeff hp q i g, ?_⟩
  apply by_coeff hp (l := n.lab) q n.spin (hp.profile_osc _ h) (h.const_smul _)
  intro m k j _ a
  rw [diagonal_key hp q h _ j a, coeff_smul]
  have e := basis_coeff hp q i g j a
  rw [show n.lab.1 = n.1 from rfl, e]
  split
  · next b =>
      obtain ⟨rfl, rfl⟩ := b
      rfl
  · simp only [smul_zero]

end

/-! ## Spectral provenance -/

/- Playing with spectral rectangles:
* Angular multiplication preserves them (compare against
  an angularly modulated test mode using Parseval).
* Position acts by nearest-level ladders together with angular
  multipliers.
* Then commute with osc for the radial derivative, and subtract
  spatial terms from osc for the angular derivative.
-/

structure Reach (p : Plane) (l : Label) (H N : K) (L W : ℝ) (f : K4 → KC) : Prop where
  profile : Profile l f
  sector : p.Sector l H N L W f

variable {H N : K} {L W : ℝ}

theorem dead (p : Plane) (l : Label) (σ : K) (f : K4 → KC) {h : K}
    (e : h < 0) (k : K) : p.coeff (l.1, σ, h, k) f = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = l.ell+k' := ⟨_, (add_sub_cancel _ _).symm⟩
  exact score_dead p l σ f e k

namespace Reach
variable {g : K4 → KC}

theorem cong (hf : Reach p l H N L W f) (e : ∀ X, f X = g X) :
    Reach p l H N L W g :=
  funext e ▸ hf

theorem zero : Reach p l H N L W 0 :=
  ⟨Profile.zero, fun {_ _} _ _ _ n => (n (coeff_zero ..)).elim⟩

theorem add (hf : Reach p l H N L W f) (hg : Reach p l H N L W g) :
    Reach p l H N L W (fun X => f X + g X) := by
  change Reach _ _ _ _ _ _ (f+g)
  refine ⟨hf.profile.add hg.profile, fun {h k} i a j n => ?_⟩
  rw [coeff_add] at n
  by_cases c : p.coeff (l.1, 0, h, k) f = 0
  · rw [c, zero_add] at n
    exact hg.sector i a j n
  · exact hf.sector i a j c

theorem scale (hf : Reach p l H N L W f) (a : KC) :
    Reach p l H N L W (fun X => a * f X) := by
  change Reach _ _ _ _ _ _ (a • f)
  refine ⟨hf.profile.const_smul a, fun {h k} i b j n => ?_⟩
  rw [coeff_scale] at n
  exact hf.sector i b j (right_ne_zero_of_mul n)

theorem sub (hf : Reach p l H N L W f) (hg : Reach p l H N L W g) :
    Reach p l H N L W (fun X => f X - g X) :=
  (hf.add (hg.scale (-1))).cong fun X => by kring

theorem has (hf : Reach p l H N L W f) {h k}
    (i : IntK h) (j : IntK (k-l.ell)) (n : p.coeff (l.1, 0, h, k) f ≠ 0) :
    Price (-L) (h-H) ∧ Price (-W) (k-N) :=
  hf.sector i (le_of_not_gt fun e => n (dead _ l _ _ e _)) j n

end Reach

theorem chord_move (p : Plane) (n : Note) (u : K → KC) (f : K4 → KC) :
    p.coeff n (fun X => u (X 3)*f X) =
      chord p (fun X => conj (u (X 3))*p.basis n X) f := by
  unfold Plane.coeff chord weight
  congr 1
  funext X
  kring +merge

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory]
variable (hp : p.Valid w) (q : l.q ≠ 0) (hw : w ≤ W)
include hp hw

theorem close_basis {n : Note} (a : n.q ≠ 0) (i : IntK n.level) (b : 0 ≤ n.level)
    (spin : Price 0 n.spin) {u : K → KC} (hu : Angular W u) {h k : K}
    (j : IntK h) (r : IntK (k-n.key))
    (e : p.coeff (n.1, 0, h, k) (fun X => u (X 3)*p.basis n X) ≠ 0) :
    h = n.level ∧ Price (-W) (k-n.key) := by
  rw [basis_mix hp a i b j _ _ hu.unif.lifts, sub_zero] at e
  split at e
  · next g =>
      have c := rotation_angular hp hw
        (spin.mono (neg_nonpos.mpr (hp.nonneg.trans hw)))
      exact ⟨g, (hu.mul c).freq_cut hp hw r e⟩
  · exact (e rfl).elim

omit hw in
theorem basis_reach {n : Note} (a : n.q ≠ 0) (i : IntK n.level) (b : 0 ≤ n.level)
    (spin : Price 0 n.spin) :
    Reach p n.lab n.level n.key 0 w (p.basis n) := by

  refine ⟨basis_profile hp a i, fun {h k} j _ r e => ?_⟩
  obtain ⟨rfl, c⟩ := close_basis hp le_rfl a i b spin (Angular.const 1) j r
    (by simp only [one_mul]; exact e)
  exact ⟨by rw [sub_self]; exact Price.zero, c⟩

include q

omit hw in
theorem chord_meet {g : K4 → KC} (hf : Profile l f) (hg : Profile l g)
    (e : chord p f g ≠ 0) :
    ∃ h k, IntK h ∧ IntK (k-l.ell) ∧ p.coeff (l.1, 0, h, k) f ≠ 0 ∧
      p.coeff (l.1, 0, h, k) g ≠ 0 := by
  rw [chord_profile hp q 0 hf hg] at e
  by_contra n
  refine e (Eq.trans (integralZ_congr fun z i => ?_) (integralZ_zero _))
  by_contra c
  obtain ⟨a, b⟩ := grid_mem.mp i
  refine n ⟨_, l.ell+z.2, a, by simpa, ?_, right_ne_zero_of_mul c⟩
  exact fun h => (left_ne_zero_of_mul c) (by rw [show score p l 0 f z = 0 from h, map_zero])

theorem Reach.mix (hf : Reach p l H N L W f)
    {u : K → KC} (hu : Angular W u) {σ} (spin : Price 0 σ)
    {h k : K} (i : IntK h) (j : IntK (k-l.ell))
    (e : p.coeff (l.1, σ, h, k) (fun X => u (X 3)*f X) ≠ 0) :
    Price (-L) (h-H) ∧ Price (-W) (k-N) := by
  have a : 0 ≤ h := le_of_not_gt fun c => e (dead p l σ _ c k)
  rw [chord_move] at e
  let n : Note := (l.1, σ, h, k)
  have v := (basis_profile (n := n) hp q i).syn (syn_key l k j)
  obtain ⟨h', k', i', j', b, d⟩ := chord_meet hp q (hu.bar.profile_mul v) hf.profile e
  obtain ⟨g, c⟩ := close_basis (n := n) hp hw q i a spin hu.bar i'
    (show IntK (k'-k) by rw [← sub_sub_sub_cancel_right k' k l.ell]; exact j'.sub j) b
  change h' = h at g
  change Price _ (k'-k) at c
  subst h'
  have r := hf.has i' j' d
  exact ⟨r.1, by rw [show k-N = (k'-N)-(k'-k) by kring]; exact r.2.sub c⟩

theorem Reach.spin (hf : Reach p l H N L W f) {σ} (spin : Price 0 σ)
    {h k : K} (i : IntK h) (j : IntK (k-l.ell))
    (e : p.coeff (l.1, σ, h, k) f ≠ 0) :
    Price (-L) (h-H) ∧ Price (-W) (k-N) :=
  hf.mix hp q hw (Angular.const 1) spin i j (by simpa only [one_mul])

theorem Reach.key (hf : Reach p l H N L W f) {σ} (spin : Price 0 σ)
    {k : K} (j : IntK (k-l.ell)) (e : p.radial (l.1, k) σ f ≠ 0) :
    Price (-W) (k-N) := by
  by_contra b
  refine e (funext fun x => ?_)
  rw [← radial_invert hp (l := (l.1, k)) q (hf.profile.syn (syn_key l k j).symm)]
  refine Eq.trans (integralZ_congr fun h i => ?_) (integralZ_zero _)
  have g : p.coeff (l.1, σ, h, k) f = 0 :=
    of_not_not fun n => b (hf.spin hp q hw spin (i ()) j n).2
  change _ • p.coeff (l.1, σ, h, k) f = 0
  rw [g, smul_zero]

theorem Reach.angular (hf : Reach p l H N L W f) {u} (hu : Angular W u) :
    Reach p l H N L W (fun X => u (X 3)*f X) :=
  ⟨hu.profile_mul hf.profile, fun {_ _} i _ => hf.mix hp q hw hu Price.zero i⟩

theorem Reach.coef (hf : Reach p l H N L W f) {a} (ha : Coef w a) :
    Reach p l H N L W (fun X => a (X 3)*f X) :=
  hf.angular hp q hw (ha.angular.mono hw)

end

def ladder (q h : K) := K.sqrt (2*h) / (2*speed q)

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem scaled_x {q h} (a : q ≠ 0) (i : IntK h) (b : 0 ≤ h) (x : K) :
    x * scaled q h x = ladder q h * scaled q (h-1) x +
      ladder q (h+1) * scaled q (h+1) x := by
  have u := hermite_laws.down i b (speed q*x)
  have v := hermite_laws.up i b (speed q*x)
  have n := (speed_pos a).ne'
  unfold ladder speed scaled at *
  kring +merge [u, v, n]

variable (hp : p.Valid w) (q : l.q ≠ 0)
include hp q

theorem basis_x (σ : K) {h} (i : IntK h) (b : 0 ≤ h) (k : K) (X : K4) :
    X 2 * p.basis (l.1, σ, h, k) X =
    l.pitch * p.ξ (X 3) * p.basis (l.1, σ, h, k) X +
    ladder l.q h * p.ρ (X 3) * p.basis (l.1, σ, h-1, k) X +
    ladder l.q (h+1) * p.ρ (X 3) * p.basis (l.1, σ, h+1, k) X := by
  have e := scaled_x q i b ((X 2-l.pitch*p.ξ (X 3))/p.ρ (X 3))
  simp only [Plane.basis, Note.pitch, Note.b, Note.q, Note.level, Note.spin, Note.lab,
    Note.key, Voice.spin, Voice.level, Voice.key]
  kring +merge [e, (hp.ρ_pos (X 3)).ne']

theorem coeff_x (σ : K) {h} (i : IntK h) (b : 0 ≤ h) (k : K) (f : K4 → KC) :
    p.coeff (l.1, σ, h, k) (fun X => X 2 * f X) =
    l.pitch * p.coeff (l.1, σ, h, k) (fun X => p.ξ (X 3)*f X) +
    ladder l.q h * p.coeff (l.1, σ, h-1, k) (fun X => p.ρ (X 3)*f X) +
    ladder l.q (h+1) * p.coeff (l.1, σ, h+1, k) (fun X => p.ρ (X 3)*f X) := by
  simp only [Plane.coeff, ← pave_const_mul, ← pave_add]
  congr 1
  funext X
  kring +merge [congrArg (starRingEnd KC) (basis_x hp q σ i b k X)]

variable [PlaneTheory] (hw : w ≤ W) (hl : 0 ≤ L)
include hw hl

theorem Reach.x (hf : Reach p l H N L W f) :
    Reach p l H N L W (fun X => X 2 * f X) := by
  refine ⟨hf.profile.still_smul xStill xReg, fun {h k} i b j n => ?_⟩
  rw [coeff_x hp q _ i b] at n
  have a := hf.coef hp q hw hp.coefξ
  have c := hf.coef hp q hw hp.coefρ
  by_contra g
  have ea : p.coeff (l.1, 0, h, k) (fun X => p.ξ (X 3)*f X) = 0 :=
    of_not_not fun e => g (a.has i j e)
  have ec (m : K) (im : IntK m) (t : Price (-L) (h-m)) :
      p.coeff (l.1, 0, m, k) (fun X => p.ρ (X 3)*f X) = 0 := by
    by_contra e

    have r := c.has im j e
    exact g ⟨by rw [show h-H = h-m+(m-H) by kring]; exact t.add r.1, r.2⟩
  have t : Price (-L) (1 : K) := Price.one.mono (neg_nonpos.mpr hl)
  apply n
  rw [ea, ec _ (i.sub .one) (by simpa), ec _ (i.add .one) (by simpa using t.neg)]
  kring

end

section
open Cal

variable [ArcTheory]

theorem x_comm (hf : Reg f) (i : Fin 4) (X : K4) :
    D i (fun X => X 2 * f X) X =
      (if 2 = i then f X else 0) + X 2 * D i f X := by
  have d := ((HasDifZ.id (x := X) (v := Pi.single i 1)).apply 2).smul
    ((hf.holAt X).hasDifZ (Pi.single i 1))
  simp only [show ∀ (c : K) (z : KC), (c:KC)*z = c • z from fun c z => by kring]
  rw [D_zoom, d.difZ, D_zoom]
  simp [Pi.single_apply, ite_smul]

variable [TransferTheory] [FilterTheory]

theorem xx_comm (hf : Reg f) (X : K4) :
    D 2 (D 2 (fun X => X 2 * f X)) X =
      2 * D 2 f X + X 2 * D 2 (D 2 f) X := by
  have hf' := hf.D 2
  let g : K4 → KC := fun X => X 2 * D 2 f X
  have e : D 2 (fun X => X 2 * f X) = fun X => f X + g X :=
    funext fun Y => by rw [x_comm hf, ite_eq_left rfl]
  have hg : Reg g := xReg.mul hf'
  have d : D 2 (fun X => f X + g X) X = D 2 f X + D 2 g X :=
    (((hf.holAt X).hasDifZ (Pi.single 2 1)).add ((hg.holAt X).hasDifZ _)).difZ
  rw [e, d, x_comm hf', ite_eq_left rfl]
  kring +merge

variable [ElemTheory] [PlaneTheory] [IntegrationTheory] [GenericTheory]
         [FourierTheory] [WF.StripTheory]
variable (hp : p.Valid w) (q : l.q ≠ 0)
include hp q

theorem Reach.osc (hf : Reach p l H N L W f) :
    Reach p l H N L W (p.osc l 0 f) := by
  refine ⟨hp.profile_osc 0 hf.profile, fun {h k} i _ j e => hf.has i j ?_⟩
  rw [diagonal_key hp q hf.profile _ i j] at e
  exact fun c => e (by rw [c, smul_zero])

variable (hw : w ≤ W) (hl : 0 ≤ L)
include hw hl

theorem Reach.d2 (hf : Reach p l H N L W f) :
    Reach p l H N L W (D 2 f) := by
  have comm := ((hf.osc hp q).x hp q hw hl).sub ((hf.x hp q hw hl).osc hp q)
  refine ((comm.coef hp q hw hp.coefClock).scale (1/2)).cong fun X => ?_
  simp only [Plane.osc, xx_comm hf.profile.reg, x_comm hf.profile.reg,
    ite_eq_right (by decide : (2 : Fin 4) ≠ 3)]
  kring +merge [(hp.posClock (X 3)).ne']

theorem Reach.d3 (hf : Reach p l H N L W f) :
    Reach p l H N L W (D 3 f) := by
  have y {g} (hg : Reach p l H N L W g) :=
    ((hg.scale l.b).sub (((hg.scale l.q).x hp q hw hl).coef hp q hw hp.coefB)).coef
      hp q hw hp.coefIA
  have a := ((hf.osc hp q).coef hp q hw hp.coefClock).sub (y (y hf))
  have c := (((hf.x hp q hw hl).x hp q hw hl).coef hp q hw hp.coefC).scale
    ((l.q : KC)^2)
  have d := (hf.d2 hp q hw hl).d2 hp q hw hl
  have t := (hf.coef hp q hw (hp.coefDA.mul hp.coefIA)).scale (1/2)
  refine ((((a.add c).add d).scale (KC.I/(2*(l.q : KC)))).sub t).cong fun X => ?_
  simp only [Plane.osc]
  kring +merge [q, (hp.posClock (X 3)).ne']

theorem Reach.deriv (hf : Reach p l H N L W f) (i : Fin 4) :
    Reach p l H N L W (D i f) := by
  fin_cases i
  · exact (hf.scale (KC.I*l.b)).cong fun X => (hf.profile.flo.D_Y X).symm
  · exact (hf.scale (KC.I*l.q)).cong fun X => (hf.profile.flo.D_U X).symm
  · exact hf.d2 hp q hw hl
  · exact hf.d3 hp q hw hl

theorem Reach.region (hf : Reach p l H N L W f) :
    p.Region l H N L W f where
  spin spin := hf.spin hp q hw spin
  key spin := hf.key hp q hw spin
  deriv i := (hf.deriv hp q hw hl i).sector
  x_mul := (Reach.cong (g := fun X => X 2 • f X)
    (hf.x hp q hw hl) (fun X => by kring)).sector
  angle_mul _ hu r := (hf.angular hp q hw ⟨hu, r⟩).sector

def reachGrade (H N : K) : Grade w 0 (fun _ => l) where
  nn := le_rfl
  ok _ f := Reach p l H N L W (f 0)
  mono h _ := h
  zero := Reach.zero
  add := Reach.add
  const {c} _ := fun _ _ h => Reach.scale h c
  angle a := fun _ _ h => Reach.coef hp q hw h a
  x := fun _ _ h => Reach.x hp q hw hl h
  b := fun _ _ h => Reach.scale h l.b
  q := fun _ _ h => Reach.scale h l.q
  iq := fun _ _ h => Reach.scale h _
  d h := Reach.deriv hp q hw hl h

end

/-! ## Parametric lifts for the differential extension -/

variable {n : Note}

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory]
variable (hp : p.Valid w)
include hp

theorem basis_uniform {s R : ℝ} (hw : w ≤ R) (hs : -R ≤ s)
    (q : n.q ≠ 0) (i : IntK n.level)
    (a : Price s (n, n.b^2/n.q)) :
    UniformZ R (p.basis n) := by
  have c := a.mono hs
  have fit : FitsWindow w R R n.lab := ⟨hw, hp.nonneg.trans hw, le_rfl, q, c.2⟩
  obtain ⟨_, b⟩ := rail_of_fit fit c.1.2.2.2 c.1.2.1
  exact (basis_window hp b i c.1.2.2.1).uniform le_rfl le_rfl c.1.1.1 c.1.1.2

end

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [PlaneTheory]
variable (hp : p.Valid w)
include hp

theorem side_uniform {R : ℝ} (hw : w ≤ R) (l : Label) (σ)
    (hf : UniformZ R f) : UniformZ R (side p l σ f) := by
  have x : UniformZ R (fun X : K4 => (X 2 : KC)) := (UniformZ.id.apply 2).ofK
  have a := (hp.coefIA.angular.mono hw).angle
  have b := (hp.coefB.angular.mono hw).angle
  have sub {f g : K4 → KC} (h : UniformZ R f) (k : UniformZ R g) :
      UniformZ R (fun X => f X - g X) :=
    ⟨h.lifts.sub k.lifts, fun X => (h.hol X).sub (k.hol X)⟩
  have c := (UniformZ.const (σ : KC)).smul ((sub (UniformZ.const (l.b : KC))
    ((b.smul x).smul (.const (l.q : KC)))).smul a)
  have d : UniformZ R (Cal.D 2 f) := hf.difZ_dir _
  have e := ((UniformZ.const KC.I).smul (sub d (c.smul hf))).smul (.const (l.q : KC)⁻¹)
  refine Eq.mp (congrArg (UniformZ R) ?_) e
  funext X
  unfold side Plane.circD
  kring +merge

end

section

variable {V : Set Note}
local notation "U" => (SProd.sprod V (Set.univ : Set K4))

theorem lift_pol {a : Note × K4 → K} (ha : LiftsOn a U) :
    ∀ i, LiftsOn (fun z => Plane.pol z.1.spin (a z) i) U := by
  intro i
  fin_cases i
  · exact (LiftsOn.id.fst.snd.fst.mul ha).smul (.const _)
  all_goals exact .const _

theorem lift_circ {a : Note × K4 → K} (ha : LiftsOn a U) (i j) :
    LiftsOn (fun z => Plane.circ z.1.spin (a z) i j) U :=
  ((lift_pol ha i).mul (lift_pol ha j)).div (.const 2) fun _ _ => two_ne_zero

theorem lift_q_ne (q : ∀ n ∈ V, n.q ≠ 0) : ∀ z ∈ U, (z.1.q : KC) ≠ 0 := by
  intro z h e
  apply q _ h.1
  kring [e]

variable [TransferTheory] [FilterTheory] [PlaneTheory]
  (hp : p.Valid w)
include hp

theorem lift_circD {u : Note → K4 → KC} (hu : LiftsOn (Function.uncurry u) U)
    {R : ℝ} (hf : ∀ n ∈ V, UniformZ R (u n)) :
    LiftsOn (fun z => p.circD z.1.lab z.1.spin (u z.1) z.2) U := by
  have i : LiftsOn id U := .id
  have d : LiftsOn (fun z => Cal.D 2 (u z.1) z.2) U :=
    LiftsOn.difZ_family (f := fun z : Note × K4 => u z.1)
      (r := R) («U» := U) (a := Prod.snd) (v := fun _ => Pi.single 2 1)
      (hu.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ g => ⟨g.1.1, trivial⟩))

      (fun _ g => (hf _ g.1).hol _) i.snd (.const _)
  have t := i.snd.apply 3
  have b := ((t.post hp.coefB.unif.lifts).mul (i.snd.apply 2)).mul i.fst.fst.snd
  exact d.sub (((i.fst.snd.fst.mul (i.fst.fst.fst.sub b)).div
    (t.post hp.coefA.unif.lifts) (fun _ _ => (hp.A_pos _).ne')).smul hu)

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem lift_wave_slice (q : ∀ n ∈ V, n.q ≠ 0) (hi : ∀ n ∈ V, IntK n.level)
    {s : ℝ} (a : ∀ n ∈ V, Price s (n, n.b^2/n.q)) :
    LiftsOn (Function.uncurry p.wave) U := by
  have i : LiftsOn id U := .id
  have l : LiftsOn (Function.uncurry p.basis) U :=
    lifts_basis hp i.fst (fun _ z => q _ z.1) (fun _ z => hi _ z.1) i.snd
  have un n (h : n ∈ V) : UniformZ (max w (-s)) (p.basis n) :=
    basis_uniform hp (le_max_left ..)
      (neg_le.mp (le_max_right ..)) (q n h) (hi n h) (a n h)
  have v : LiftsOn (Function.uncurry (fun n =>
      side p n.lab n.spin (p.basis n))) U :=
    ((LiftsOn.const _).mul (lift_circD hp l un)).div i.fst.fst.snd.ofK (lift_q_ne q)
  have d := lift_circD hp v (fun n h =>
    side_uniform hp (le_max_left ..) _ _ (un n h))
  have X := i.snd.apply 3
  have A := X.post hp.coefA.unif.lifts
  have b := (X.post hp.coefDA.unif.lifts).div A fun _ _ => (hp.A_pos _).ne'
  have r := ((LiftsOn.const KC.I).mul (d.add (b.smul l))).div i.fst.fst.snd.ofK
    (lift_q_ne q)
  let e : Fin 4 → KC := ![0, 0, 0, 1]
  refine .matrix fun j k => ?_
  have g := ((lift_pol A j).mul (.const (e k))).add
    ((LiftsOn.const (e j)).mul (lift_pol A k))
  exact ((l.mul (lift_circ A j k)).add
      ((v.div (.const 2) (fun _ _ => two_ne_zero)).mul g)).add
    ((r.div (.const 4) (fun _ _ => by norm_num)).mul (.const (EE.sym e e j k)))

theorem lift_wave (q : ∀ n ∈ V, n.q ≠ 0) (hi : ∀ n ∈ V, IntK n.level) :
    LiftsOn (Function.uncurry p.wave) U := by
  have i : LiftsOn Prod.fst U := .fst .id
  apply LiftsOn.of_price_comp
    (g := fun z => (z.1, z.1.b^2/z.1.q))
    (i.pair ((i.fst.fst.pow 2).div i.fst.snd (fun _ g => q _ g.1)))
  intro s
  let T := {n ∈ V | Price s (n, n.b^2/n.q)}
  exact (lift_wave_slice (V := T) (s := s) hp (fun _ g => q _ g.1)
    (fun _ g => hi _ g.1) (fun _ g => g.2)).mono fun _ g => ⟨⟨g.1.1, g.2⟩, trivial⟩

theorem lift_dual (q : ∀ n ∈ V, n.q ≠ 0) (hi : ∀ n ∈ V, IntK n.level) :
    LiftsOn (Function.uncurry p.dual) U := by
  have i : LiftsOn id U := .id
  have b := lifts_basis hp i.fst (fun _ g => q _ g.1) (fun _ g => hi _ g.1) i.snd
  have X := i.snd.apply 3
  rw [funext (dual_eq p)]
  exact .matrix fun j k =>
    (X.post (hp.coefA.mul hp.coefClock).unif.lifts).smul
      (b.mul (lift_circ (X.post hp.coefIA.unif.lifts) j k))

end

/-! ## Waves and spectral laws -/

theorem site_basis (p : Plane) (q : n.q ≠ 0) (b : K) :
    let l' := p.retune b n.lab
    p.centered b (p.basis n) = p.basis (l'.1, n.spin, n.level, l'.ell) := by
  dsimp only
  funext X
  have e : p.site b X 2 - n.pitch * p.ξ (X 3) =
      X 2 - (p.retune b n.lab).pitch * p.ξ (X 3) := by
    rw [p.pitch_retune b q]
    change X 2 + b * p.ξ (X 3) - n.pitch * p.ξ (X 3) =
      X 2 - (n.pitch-b)*p.ξ (X 3)
    kring
  unfold Plane.centered
  simp only [Plane.basis, p.phase_site b (l := n.lab) q,
    show p.site b X 3 = X 3 from rfl, e]
  rfl

theorem tone_real (p : Plane) (σ) (v) (c : K) :
    p.toneDen σ (c • v) = c • p.toneDen σ v := by
  ext X i j : 2
  simp only [Plane.toneDen, Pi.smul_apply, Matrix.smul_apply]
  kring

theorem spin_unit {σ : K} (h : σ = 1 ∨ σ = -1) : Price 0 σ := by
  rcases h with rfl|rfl
  · exact Price.one
  · exact Price.one.neg

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory] [WF.StripTheory]
variable (hp : p.Valid w)
include hp

theorem wave_sector (q : n.q ≠ 0) (h : n.Valid) :
    p.MatrixSector n.lab n.level n.key 0 w (p.wave n) ∧
    p.MatrixSector n.lab n.level n.key 0 w (p.dual n) := by
  have spin : Price 0 n.spin := spin_unit h.spin
  let g := reachGrade hp (l := n.lab) (L := 0) q le_rfl le_rfl n.level n.key
  have b : g.ok 0 (fun _ => p.basis n) :=
    basis_reach hp q h.int h.nonneg spin
  rw [dual_eq]
  exact ⟨fun i j => Reach.sector (g.extend hp (g.ordinary spin) b i j),
    fun i j => Reach.sector (g.toneDen hp (g.ordinary spin) b i j)⟩

omit [TransferTheory] [FilterTheory] [PlaneTheory] [WF.StripTheory] in
theorem meter (q : n.q ≠ 0) (i : IntK n.level) (h : 0 ≤ n.level) (s : K) :
    (∫ᶻ x, (p.A s * p.clockRate s) •
      (conj (p.basis n (section4 x s)) * p.basis n (section4 x s))) = (p.clockRate s : KC) := by
  have t := test_unit q i h
  have iw : IntegrableZ (fun x => scaled n.q n.level x • solo n.q n.level x) volumeZ :=
    (scaled_int q _).smul_right ((scaled_reg q _).lifts.ofK)
  rw [show (p.clockRate s : KC) = p.clockRate s • (1 : KC) by kring,
    ← t, test, ← xi_vol hp n.lab s iw, ← integralZ_smul]
  refine integralZ_congr fun x _ => ?_
  have c := KC.mul_conj (KC.phase (p.phase n.lab n.spin (section4 x s)))
  rw [KC.normSq_phase] at c
  have a := hp.amp_sq s
  have b := (hp.amp_pos s).ne'
  unfold amp at a b
  simp only [Plane.basis, solo, show section4 x s 2 = x from rfl,
    show section4 x s 3 = s from rfl, xi, show n.lab.pitch = n.pitch from rfl]
  kring +merge [c, a, b, (hp.ρ_pos s).ne']

omit [WF.StripTheory] in
theorem basis_self (q : n.q ≠ 0) (i : IntK n.level) (h : 0 ≤ n.level) :
    p.coeff n (p.basis n) = 1 :=
  (basis_coeff hp q i h i (k := n.key) (by rw [sub_self]; exact .zero)).trans
    (ite_eq_left ⟨rfl, rfl⟩)

variable [Cal.ZoomTheory] [EE.Theory] [ProfileTheory]

theorem wave_analysis (q : n.q ≠ 0) (h : n.Valid) : p.WaveAnalysis n := by
  have b := basis_analysis hp q h.int h.nonneg
  have spin : n.spin = 1 ∨ n.spin = -1 := h.spin
  have r := hp.wiring (l := n.lab) q
  have law := r.laws
  have c : p.component n.spin (p.wave n) = p.basis n :=
    (law.component_ext spin _).1
  exact
    { wave_profile := (law.extension spin b.profile).1
      wave_light := (law.extension spin b.profile).2
      dual_profile := by rw [dual_eq]; exact hp.profile_toneDen _ b.profile
      dual_light := by rw [dual_eq]; exact tone_light ..
      density := by rw [Plane.wave, law.density spin b.profile, b.osc, tone_real, dual_eq]
      obs := by rw [observe, c, basis_self hp q h.int h.nonneg]
      meter := fun s => by simp_rw [tap, c]; exact meter hp q h.int h.nonneg s
      opp_wave := r.wave_opp b.profile
      opp_dual := dual_opp ..
      rev_wave := r.wave_rev hp b.profile
      rev_dual := dual_rev hp _ }

theorem spectral : p.SpectralLaws w where
  analysis q _ hf σ := analysis hp q hf σ
  basis q := basis_analysis hp q
  wave q := wave_analysis hp q
  region q _ hf _ _ _ _ hL hW hs := Reach.region hp q hW hL ⟨hf, hs⟩
  basis_sector q i h s := (basis_reach hp q i h s).sector
  wave_sector q := wave_sector hp q
  window_iff fit _ hf := sector_base hp fit hf
  lifts_basis := lifts_basis hp (.fst .id) (fun _ h => h.1) (fun _ h => h.2) (.snd .id)
  lifts_wave :=
    (lift_wave hp (V := {n | n.q ≠ 0 ∧ n.Valid})
      (fun _ h => h.1) (fun _ h => h.2.int)).mono (fun _ h => ⟨h, trivial⟩)
  lifts_dual :=
    (lift_dual hp (V := {n | n.q ≠ 0 ∧ n.Valid})
      (fun _ h => h.1) (fun _ h => h.2.int)).mono (fun _ h => ⟨h, trivial⟩)
  site_basis q := site_basis p q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit
