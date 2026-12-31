module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Narrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Patching

Fuse the two sheets of the physical test. On their transition band, depth
is small; when using the equation there, depth is negligible. Thus even after
differentiation with depth-loss, we can compare jets to negligible accuracy.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Kit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {ι : Type} [Fintype ι]

structure Run (d : Kit ι) where
  R : Hy ℝ
  ε : Hy ℝ
  τ : Bool
  t : Hy (Test ι)
  χ : Hy (V 5 → ℝ)
  L : Set ℕ
  F : Hy (Set (V 4))
  e : Hy (V 4 → LC ι ℂ)
  good : d.P.Good
  rad : d.Radius R
  accuracy : ε ≺[d.ω.poly] 1
  test : d.GoodTest (d.disc R) τ ε t
  patch : Patch d.P d.W χ L
  model : Modeled d.ω d.P d.W χ L F d.physical e

namespace Run
open SmoothBranching.Extensions
open scoped Ultra.Grow

variable {d : Kit ι} (p : Run d)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : Hy (V 5)} {i : Bool} {u : Pair E}

def mix (u : Pair E) : Hy (V 5 → E) := fun y =>
  u false y + p.χ y • (u true y - u false y)

def w : Hy (Wavelet ι) where
  r z := if d.P.dist z ≤ 2 * p.R then p.mix p.t.r z else 0
  φ := p.mix p.t.φ

local notation "K" => d.ω.K
local notation "β" => d.ω.sub
local notation "γ" => d.ω.poly

theorem cover (hz : d.Disc p.R z) : Below d.W p.χ z ∨ d.W.Band z :=
  p.patch.cover z (p.rad.halo hz)

theorem sheets (hz : d.Disc p.R z) :
    Ev (p.χ =ᶠ[𝓝 z] fun _ => 0) ∨ (d.disc p.R).Here true z := by
  rcases p.cover hz with (h|h)|h
  · exact .inr (.inl (hz.low h))
  · exact .inl h
  · exact .inr (.inr (hz.band h))

theorem init {c : Hy (V 4 → E)} (h : (d.disc p.R).Initial u c)
    (hz : d.Disc p.R z) (hz₀ : Ev (z 0 = 0)) :
    Ev (p.mix u z = c (sp z)) := by
  rcases p.sheets hz with h₀|h₁
  · filter_upwards [h false z hz hz₀, h₀] with _ a b
    simp only [mix, a, b.eq_of_nhds, zero_smul, add_zero]
  · filter_upwards [h false z hz hz₀, h true z h₁ hz₀] with _ a b
    simp only [mix, a, b, sub_self, smul_zero, add_zero]

theorem collar (hz : d.Disc p.R z) (hn : ¬Ev (d.P.dist z ≤ p.R)) :
    Ev (p.mix p.t.r =ᶠ[𝓝 z] fun _ => 0) := by
  have hu := p.test.supp false z hz hn
  rcases p.sheets hz with h|h
  · filter_upwards [hu, h] with _ a b
    filter_upwards [a, b] with y a b
    simp only [mix, a, b, zero_smul, add_zero]
  · filter_upwards [hu, p.test.supp true z h hn] with _ a b
    filter_upwards [a, b] with y a b
    simp only [mix, a, b, sub_self, smul_zero, add_zero]

include p in
theorem dist_cd (hz : d.P.Here z) : Ev (ContinuousAt d.P.dist z) :=
  Ev.mono hz fun h => ((spCLM 4).continuous.continuousAt.sub
    ((p.good.cont _ h).comp (x := z) (continuous_apply _).continuousAt)).norm

theorem mixed (hz : d.Disc p.R z) :
    Ev (p.w.r =ᶠ[𝓝 z] p.mix p.t.r) := by
  by_cases h : Ev (d.P.dist z ≤ p.R)
  · filter_upwards [h, p.rad.pos, p.dist_cd hz.1] with _ h hp hc
    have hs : d.P.dist z < 2 * p.R := by linarith only [h, hp]
    exact (hc.eventually (gt_mem_nhds hs)).mono fun y hy => ite_eq_left (le_of_lt hy)
  · filter_upwards [p.collar hz h] with _ h
    exact h.mono fun y hy => ite_eq_left_iff.mpr fun _ => hy.symm

theorem off (hz : d.P.Here z) (hn : ¬ d.Disc p.R z) : Ev (p.w.r =ᶠ[𝓝 z] fun _ => 0) := by
  have hn' : Ev (¬ d.P.dist z ≤ 3 * p.R) := ev_not.mpr fun h => hn ⟨hz, h⟩
  filter_upwards [hn', p.rad.pos, p.dist_cd hz] with _ h hp hc
  have hs : 2 * p.R < d.P.dist z := by linarith only [h, hp]
  exact (hc.eventually (lt_mem_nhds hs)).mono fun y hy => ite_eq_right (not_le_of_gt hy)

theorem supp_disc (hz : d.P.Here z) (h : Ev (z ∈ tsupport p.w.r)) : d.Disc p.R z :=
  by_contra fun hn => ev_not.mp ((p.off hz hn).mono fun h =>
    notMem_tsupport_iff_eventuallyEq.mpr h) h

theorem launch : Ev (∀ x, p.w.q d.b (tx 0 x) = start d.b d.ξ d.c x) := by
  refine ev_forall.mpr fun x => ?_
  have hh : d.P.Here (tx 0 x) := Ev.of_forall ⟨le_rfl, p.good.pos.le⟩
  by_cases hz : d.Disc p.R (tx 0 x)
  · have hφ : Ev (p.w.φ (tx 0 x) = d.ξ x) := p.init p.test.start_phase hz (.of_forall rfl)
    filter_upwards [hφ, p.init p.test.start_amp hz (.of_forall rfl), p.mixed hz] with _ hp ha hm
    simp only [Wavelet.q, start, hp, hm.eq_of_nhds, ha, sp_tx]
  · have hs : Ev (x ∉ tsupport d.c) := by
      refine ev_not.mpr fun h => hz ⟨hh, ?_⟩
      filter_upwards [h, p.rad.kick, p.rad.pos] with _ h h' hp
      exact (h' x h).trans (by linarith only [hp])
    filter_upwards [hs, p.off hh hz] with _ h h'
    simp only [Wavelet.q, start, image_eq_zero_of_notMem_tsupport h, h'.eq_of_nhds, smul_zero]

variable {r : Hy ℝ} {n : ℕ}
local notation "D" => d.W.d z
local notation "len" => d.lens z

/-- A symbol in the focused lengths. Common loose weight. -/
def Sym (r : Hy ℝ) (u : Pair E) : Prop :=
  (d.disc p.R).Bounds β r d.W.w2 u

theorem to_sym {wt : Hy (V 5 → ℝ)}
    (h : (d.disc p.R).Bounds β r wt u)
    (hw : ∀ y : Hy (V 5), d.W.NormalAt y → wt y ≲ d.W.w2 y) :
    p.Sym r u where
  under := h.under
  low := h.low
  band z hz := (h.band _ hz).mag.mono (by ugrow [hw z (d.normal _ (p.rad.band hz))])

theorem psi : p.Sym 1 d.Ψ := by
  refine p.to_sym (wt := d.W.wHJ) ⟨?_, ?_, ?_⟩ ?_
  · exact fun _ h => (d.eik.bounds.under _ (p.rad.under h)).mono_budget (Budget.base_le _)
  · exact fun _ h => d.eik.bounds.low _ (p.rad.low h)
  · exact fun z h => (mag_shrink (d.eik.bounds.band _ (p.rad.band h)).mag
      (by ugrow [d.zoom_facts z])).mono_budget (Budget.base_le _)
  · intro y h
    unfold Window.wHJ Window.w2
    ugrow [h.d_le, h.d_pos]

def correction : Pair ℝ := fun i y => p.t.φ i y - d.Ψ i y

theorem correction_sym : p.Sym (K⁻¹ * d.ρ) p.correction :=
  p.to_sym p.test.phase fun _ h => by
    unfold Window.wHJ Window.w2
    ugrow [h.d_le, h.d_pos]

theorem amplitude : p.Sym 1 p.t.r :=
  p.to_sym p.test.amp fun _ h => by
    unfold Window.w1 Window.w2
    ugrow [h.d_le, h.d_pos]

theorem Sym.bounds {p : Run d} (h : p.Sym r u) : (d.disc p.R).Bounds β r d.W.w2 u := h

theorem phase : p.Sym 1 p.t.φ := by
  have hr : K⁻¹ * d.ρ ≲[β] 1 := by ugrow [d.kmid.small, d.small.small]
  have a := p.correction_sym.bounds
  have b := p.psi.bounds
  constructor
  · intro z h
    simpa only [correction, sub_add_cancel] using ((a.under _ h).mono hr).add (b.under _ h)
  · intro z h
    filter_upwards [a.low _ h, b.low _ h] with _ e f
    filter_upwards [e, f] with y e f
    simpa only [correction, sub_add_cancel] using congrArg₂ (· + ·) e f
  · intro z h
    have g := ((a.band _ h).mag.mono (hr.mul (.refl _))).add (b.band _ h).mag
    refine g.congr (g := fun y => p.t.φ true y - p.t.φ false y) ?_
    exact (.of_forall (Eventually.of_forall fun _ => by unfold correction; abel_nf!))

theorem model_sym : p.Sym K d.physical := p.rad.bounds d.physical_bounds

theorem residual : p.Sym p.ε p.t.residual := p.test.error

theorem mix_true (h : Ev (p.χ =ᶠ[𝓝 z] fun _ => 1)) :
    Ev (p.mix u =ᶠ[𝓝 z] u true) := by
  filter_upwards [h] with _ e
  filter_upwards [e] with y e
  simp only [mix, e, one_smul, add_sub_cancel]

theorem mix_mag {b : Budget} {L : Hy (V 5)}
    (h : Mag b L r (fun y => u true y - u false y) z)
    (hc : Mag b L 1 p.χ z) :
    Mag b L r (fun y => p.mix u y - u false y) z := by
  simp only [mix, add_sub_cancel_left]
  simpa only [one_mul] using hc.smul h
theorem mask (hz : d.Disc p.R z) (hb : d.W.Band z) : Mag β len 1 p.χ z :=
  (mag_shrink (p.patch.scaled z (p.rad.halo hz) hb).mag
    (by ugrow [d.zoom_facts z])).mono_budget (Budget.base_le _)

theorem length (h : d.W.NormalAt z) : Awake len :=
  ev_forall_fin.mpr fun i => ((d.zoom_facts z).1.and (h.L_pos i)).mono fun ⟨a, b⟩ =>
    (mul_pos a b).ne'

theorem inverse (h : d.W.NormalAt z) (i : Fin 5) : (len i)⁻¹ ≲ K/D := by
  change (d.zoom z * d.W.L z i)⁻¹ ≲ K / D
  ugrow [d.zoom_facts z, h.d_L i, h.d_pos, d.ω.K_pos]

theorem w2_le (h : d.W.NormalAt z) : d.W.w2 z ≲ D := by
  unfold Window.w2; ugrow [h.d_pos, h.w_le]

theorem gain (hz : d.Disc p.R z) (hb : d.W.Band z) (hn : n ∈ p.L) :
    d.W.w2 z * D⁻¹ ^ (n + 2) ≲ D := by
  have hw := p.patch.weight _ (p.rad.halo hz) hb _ hn
  simp only [show n + 5 = n + 2 + 3 from rfl, pow_add _ (n + 2)] at hw
  unfold Window.w2
  simp only [inv_pow]
  have hp := (d.normal _ hb).d_pos
  ugrow [hp, hw, show Ev (0<D ^ (n + 2)) from hp.mono fun h => pow_pos h _]

theorem unscale_poly (hz : d.Disc p.R z) (hb : d.W.Band z) (hn : n ∈ p.L)
    {v : Hy (V 5 → E)} (h : Mag β len (r * d.W.w2 z) v z) :
    JetAt γ (n + 2) (r * D) v z := by
  have g := d.normal _ hb
  refine ((h.mono_budget d.ω.sub_le).unscale (length g) («D» := D⁻¹)
    (fun i => by ugrow [inverse g i, d.kmid.poly])
    (by ugrow [g.d_le, g.d_pos]) (n + 2)).mono ?_
  ugrow [p.gain hz hb hn]

namespace Sym

variable {p} (h : p.Sym r u) (hz : d.Disc p.R z)
include h hz

theorem below (hb : Below d.W p.χ z) : Ev (p.mix u =ᶠ[𝓝 z] u false) := by
  rcases hb with hb|e
  · filter_upwards [h.bounds.low _ (hz.low hb)] with _ e
    filter_upwards [e] with y e
    simp only [mix, e, sub_self, smul_zero, add_zero]
  · filter_upwards [e] with _ e
    filter_upwards [e] with y e
    simp only [mix, e, zero_smul, add_zero]

theorem below_jet (hb : Below d.W p.χ z) : AllJetAt β r (p.mix u) z :=
  (h.bounds.under _ hz).congr (h.below hz hb)

theorem mix_diff (hb : d.W.Band z) (i : Bool) :
    Mag β len (r * d.W.w2 z) (fun y => p.mix u y - u i y) z := by
  have a := (h.bounds.band _ (hz.band hb)).mag
  have b := p.mix_mag a (p.mask hz hb)
  cases i
  · exact b
  · simpa only [sub_sub_sub_cancel_right] using! b.sub a

theorem reg (hn : n ∈ p.L) : JetAt γ (n + 2) r (p.mix u) z := by
  rcases p.cover hz with hb|hb
  · exact ((h.below_jet hz hb) (n + 2)).mono_budget d.ω.sub_le
  · have a := p.unscale_poly hz hb hn (h.mix_diff hz hb false)
    simpa only [sub_add_cancel] using
      (a.mono (B := r) (by ugrow [(d.normal _ hb).d_le])).add
        ((h.bounds.under _ hz (n + 2)).mono_budget d.ω.sub_le)

/-- Gain the depth on the overlap. When depth isn't negligible, we're on
a single sheet (no commutator error). -/
theorem gain_alt (hn : n ∈ p.L) (ha : Allows d.ω d.W p.χ i z) :
    ∃ a : Hy ℝ, a ≺[γ] 1 ∧ JetAt γ (n + 2) (r * a) (fun y => p.mix u y - u i y) z := by
  suffices alt : Ev (p.mix u =ᶠ[𝓝 z] u i) ∨ (d.W.Band z ∧ D ≺[γ] 1) by
    rcases alt with e|⟨hb, hd⟩
    · exact ⟨0, by ugrow [], .congr .zero (e.mono fun g => g.mono fun _ => sub_eq_zero.mpr)⟩
    · exact ⟨D, hd, p.unscale_poly hz hb hn (h.mix_diff hz hb i)⟩
  cases i
  · exact Or.imp_left (h.below hz) ha
  · rcases ha with ⟨hb, h'⟩
    exact h'.imp p.mix_true (fun g => ⟨hb, g⟩)

theorem diff_tiny (hn : n ∈ p.L) (ha : Allows d.ω d.W p.χ i z) (hr : r ≲[γ] 1) :
    TinyJet d.ω (n + 2) (fun y => p.mix u y - u i y) z := by
  obtain ⟨a, g, b⟩ := h.gain_alt hz hn ha
  exact ⟨b.cd, by ugrow [b.bound, hr, g]⟩

theorem reg_sheet (hn : n ∈ p.L) (ha : Allows d.ω d.W p.χ i z) :
    JetAt γ (n + 2) r (u i) z := by
  obtain ⟨a, g, b⟩ := h.gain_alt hz hn ha
  simpa only [sub_sub_cancel] using (h.reg hz hn).sub (b.mono (by ugrow [g]))

end Sym

/-! ## Quiet estimates -/

local notation "quiet" => Ev (¬ d.f.active z)
local notation "L₀" => d.W.L z

theorem Sym.quiet_diff {p : Run d} (h : p.Sym r u) (hz : d.Disc p.R z)
    (hb : d.W.Band z) (hq : quiet) :
    Mag β L₀ (r * d.W.w2 z) (fun y => p.mix u y - u false y) z := by
  refine AllJetAt.congr (h.mix_diff hz hb false).jet ?_
  filter_upwards [d.zoom_off (ev_not.mp hq)] with _ e
  simp only [lens, e, one_smul]; rfl

theorem Sym.quiet_all {p : Run d} (h : p.Sym r u) (hz : d.Disc p.R z)
    (hb : d.W.Band z) (hq : quiet) (hd : 1 ≲ D) :
    AllJetAt β r (p.mix u) z := by
  have g := d.normal _ hb
  have a := (h.quiet_diff hz hb hq).unscale_easy g.awake
    (fun i => by ugrow [hd, g.d_L i])
  simpa only [sub_add_cancel] using (a.mono (B := r) (by ugrow [w2_le g, g.d_le])).add
    (h.bounds.under _ hz)

theorem Sym.quiet_pds {p : Run d} (h : p.Sym r u) (hz : d.Disc p.R z)
    (hb : d.W.Band z) (hq : quiet) (hn : n ∈ p.L) (l) (hl : List.length l ≤ n + 2) :
    Mag β L₀ r (pds l (p.mix u)) z := by
  have g := d.normal _ hb
  have a := h.quiet_diff hz hb hq
  have b := h.bounds.under _ hz
  have a' := (a.pds g.awake («D» := D⁻¹) (fun i => by ugrow [g.d_pos, g.d_L i])
    (by ugrow [g.d_le, g.d_pos]) _ _ hl).mono (S := r) (by ugrow [p.gain hz hb hn, g.d_le])
  refine (a'.add (.of_plain (b.pds l) fun i => by ugrow [g.L_le i])).congr ?_
  filter_upwards [a.cd g.awake l.length, (b l.length).cd] with _ ha hb
  filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with y ha hb
  rw [← pds_add ha hb, show _ + u false = p.mix u by funext; exact sub_add_cancel ..]

theorem clean (hz : d.P.Here z) (hb : Below d.W p.χ z) : Clean d.ω p.w z := by
  by_cases h : d.Disc p.R z
  · exact ⟨(p.amplitude.below_jet h hb).congr (p.mixed h), fun _ => p.phase.below_jet h hb⟩
  · exact clean_of_out (fun g => h (p.supp_disc hz g))

theorem rest (hz : d.P.Here z) (hb : d.W.Band z) (hq : quiet) :
    Rest d.ω d.W p.L p.w z := by
  by_cases h : d.Disc p.R z
  · exact ⟨fun g => ⟨(p.amplitude.quiet_all h hb hq g).congr (p.mixed h),
          fun _ => p.phase.quiet_all h hb hq g⟩,
      fun _ hn l hl => (p.amplitude.quiet_pds h hb hq hn l hl).congr
        ((p.mixed h).mono fun e => e.pds l),
      fun _ hn l hl _ => p.phase.quiet_pds h hb hq hn l hl⟩
  · have hs : ¬ Ev (z ∈ tsupport p.w.r) := fun g => h (p.supp_disc hz g)
    exact ⟨fun _ => clean_of_out hs,
      fun _ _ l _ => Mag.of_plain ((clean_of_out hs).r.pds l) fun i =>
        by ugrow [(d.normal _ hb).L_le i],
      fun _ _ _ _ g => (hs g).elim⟩

/-! ## Phase tracks -/

structure Tracks (d : Kit ι) (z : Hy (V 5)) (f : Hy (V 5 → ℝ)) : Prop where
  diff : Ev (DifferentiableAt ℝ f z)
  est : ‖cov f z - d.P.p (z 0)‖ ≺ 1

theorem Tracks.perturb {f g : Hy (V 5 → ℝ)} {b : Budget} (h : Tracks d z f)
    (hj : JetAt b 1 r (fun y => g y - f y) z) (hr : r ≺[b] 1) : Tracks d z g := by
  let u : Hy (V 5 → ℝ) := fun y => g y - f y
  have j : JetAt b 0 r (cov u) z := .pi fun i => hj.pd i.succ
  have e : Ev (DifferentiableAt ℝ g z ∧ ‖cov g z - d.P.p (z 0)‖ ≤ ‖cov u z‖ +
      ‖cov f z - d.P.p (z 0)‖) := by
    filter_upwards [h.diff, hj.cd] with _ a j
    rw [← show u + f = g from sub_add_cancel g f]
    have c : DifferentiableAt ℝ u z := j.differentiableAt (by simp)
    exact ⟨c.add a, by
      rw [show cov (u + f) z = _ + _ from funext fun _ => pd_add c a, add_sub_assoc]
      exact norm_add_le ..⟩
  exact ⟨(ev_and.mp e).1, by ugrow [(ev_and.mp e).2, j.val, h.est, hr]⟩

theorem Tracks.congr {f g : Hy (V 5 → ℝ)} (h : Tracks d z f)
    (e : Ev (g =ᶠ[𝓝 z] f)) : Tracks d z g :=
  h.perturb (r := 0) (b := .base)
    (.congr .zero (e.mono fun e => e.mono fun _ => sub_eq_zero.mpr)) (by ugrow [])

theorem slow_tracks (hz : d.Disc p.R z) : Tracks d z (p.mix d.Ψ) := by
  have hi (i) (h : d.W.Here i z) : Tracks d z (d.Ψ i) :=
    ⟨(d.eik.bounds.cd d.normal 1 i _ h).mono fun g => g.differentiableAt (by simp),
      d.eik.tracks i _ h⟩
  have hu := hi false (p.rad.under hz)
  by_cases h : Below d.W p.χ z
  · exact hu.congr (p.psi.below hz h)
  · have hb := (p.cover hz).resolve_left h
    rcases p.patch.transition _ (p.rad.halo hz) hb with e|ha|hd
    · exact (hi true (.inr hb)).congr (p.mix_true e)
    · exact (h ha).elim
    · have m := p.mix_mag (d.eik.bounds.band _ hb).mag
        (p.patch.scaled _ (p.rad.halo hz) hb)
      have g := d.normal _ hb
      exact hu.perturb (m.unscale g.awake («D» := D⁻¹)
        (fun i => by ugrow [g.d_pos, g.d_L i]) (by ugrow [hd, g.d_pos]) 1)
        (by unfold Window.wHJ; ugrow [g.w_le, hd])

theorem correction_small (hz : d.Disc p.R z) :
    JetAt β 1 d.ρ (p.mix p.correction) z := by
  have hr : K⁻¹ * d.ρ ≲[β] d.ρ := by ugrow [d.kmid.small]
  rcases p.cover hz with hb|hb
  · exact (p.correction_sym.below_jet hz hb 1).mono hr
  have g := d.normal _ hb
  have m := (p.correction_sym.mix_diff hz hb false).unscale (length g)
    (fun i => (β).of_bound (inverse g i)) (by ugrow [g.d_le, g.d_pos, d.kmid.props]) 1
  simpa only [sub_add_cancel] using
    (m.mono (B := d.ρ) (by ugrow [w2_le g])).add
      ((p.correction_sym.bounds.under _ hz 1).mono hr)

theorem tracks (hz : d.Disc p.R z) : ‖cov p.w.φ z - d.P.p (z 0)‖ ≺ 1 := by
  refine ((p.slow_tracks hz).perturb ((p.correction_small hz).congr ?_) d.small.small).est
  exact .of_forall (Eventually.of_forall fun _ => by
    simp only [w, mix, correction, smul_eq_mul]
    ring)

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Kit
