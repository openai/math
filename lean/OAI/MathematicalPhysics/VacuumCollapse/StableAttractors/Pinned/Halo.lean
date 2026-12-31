module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Hearing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Away -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

-- internal

/-!
# Mixed phase separation for [V] M3

Near a transverse crossing of a beam (or about an incoming
source crossing) we extend the actual beam phase where needed, and
prepare a cutoff `χ` localizing to the beam tube. On its support we
get a lower bound for the mixed eikonal term, for a whole neighborhood
of ray covectors. This is used for a homological equation where
there may be fast harmonics.

Main results (`Halo` namespace):
* `pass` (source crossing)
* `amble` (transverse)
* Also `clean_dark`: no fast harmonics (dark) even on a fixed neighborhood of
  a clean point.

Proof: Away from wide vertices, screen off a narrow aperture tube.
It suffices (`of_point`) to get a mixed-symbol lower bound at points
infinitesimally close to the given crossing. Use that criterion at
the source in `pass` and directly on a line in `amble`. In both cases,
failure would mean the incoming covector is proportional to a limit
of `ρ grad Φ` on the beam (`parallel`). But then in `pass` its time
component vanishes; in `amble` the incoming ray hugs the line, in
conflict with transversality (`conflict`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
noncomputable section

open Focus Aug Set Filter Topology Ray Pinned.Track ER
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
    {p : ℋ (Play c)} {f : ℋ Image}

@[expose] public section

/-- A phase extension with a cutoff. -/
structure Halo where
  χ : ℋ (X 4 → ℝ)
  Φ : ℋ (X 4 → ℝ)

/-- In particular: symbol estimates wherever evaluated; `χ` is one
where harmonics may be present (`one`); mixed-symbol lower bound of order
`1/ρ` on the support (`tube`). In source crossings we also require
vanishing in a low region. -/
structure Halo.At (H : Halo) (j : Job c) (f : ℋ Image)
    (cross : Bool) (x d : ℋ (X 4)) : Prop where
  outer : j.Outer x
  phase : ordinary.Sym ⊤ H.Φ x (j.cost x) 1
  cutoff : ordinary.Sym ⊤ H.χ x (j.cost x) 1
  one : Ev (x ∉ f.dark → H.χ x = 1)
  low : cross = true → Ev (x ∈ j.D.cove j.D.tail →
    j.D.v x ≤ j.D.lo (j.D.θ x) → H.Φ x = 0 ∧ H.χ x = 0)
  tube : Ev (x ∈ tsupport H.χ) →
    j.Optic x ∧ Ev (H.Φ =ᶠ[𝓝 x] f.Φ) ∧
      ordinary.Dom (1 : ℋ ℝ) (j.ρ x * (principal j.base x).bil (grad4 H.Φ x) d)

/-- Halo with these properties on an arena-relative, phase-space neighborhood. -/
def Halo.Near (j : Job c) (f : ℋ Image)
    (cross : Bool) (c₀ : Finger) : Prop :=
  ∃ U ∈ 𝓝 c₀, ∃ H : Halo, ∀ x d : ℋ (X 4),
    Ev ((x, d) ∈ U ∧ x ∈ j.arena) → H.At j f cross x d

end

namespace Halo
open Veil Wedge Focus.Job Gauge -- internal

open scoped Accelerate

variable [c.Ready] (h : World v K p) (hf : Resolves j K p f)
include h
local notation "sound" => (h.guard.toSound) -- internal

section
open scoped Sat.Tactic
omit [c.Ready]

-- begin internal

/-! ## Screening -/

omit h in
lemma miss {x : ℋ Pt} {A : Set Pt} (ha : Away A x) : Ev (x ∉ A) := by
  obtain ⟨r, hr, ha⟩ := ha
  exact ha.mono fun h hx => (hr.trans_le (h _ hx)).ne' (dist_self x)

def Free (j : Job c) : Set Pt := j.arena \ j.vertices j.w

structure Screen (j : Job c) (a b : ℝ) (m : Pt → ℝ) : Prop where
  support : tsupport m ∩ j.arena ⊆ j.tubes b
  one {x : Pt} : x ∈ Free j → x ∈ j.tubes a → ∀ᶠ y in 𝓝 x, m y = 1
  smooth (x : ℋ Pt) : Ev (x ∈ j.arena) → Away (j.vertices j.w) x →
    ordinary.Sym ⊤ m x (j.cost x) 1

lemma wide : j.w ≤ 32 * j.w := by linarith only [h.guard.pos]

section
variable {x : Pt} {i : j.Id} {n : ℤ} {r : ℝ}
local notation "B" => (j.beam i)

lemma punct (hr : r ≤ j.w) (hx : x ∈ Free j) (hp : j.echo n x ∈ (B).tube j.G r) :
    j.echo n x ∈ (B).punct j.G r := by
  rcases ((sound).beam_of (hr.trans (wide h)) i).punct_or hp with h|⟨h, e⟩
  · exact h
  exact (hx.2 (vertices_mono hr ((j.echo_vertices _).mp (e ▸ pos_vertices h)))).elim

lemma widen {s} (hr : r < s) (hs : s ≤ j.w) (hx : x ∈ Free j)
    (hp : j.echo n x ∈ (B).tube j.G r) :
    ∀ᶠ y in 𝓝 x, j.echo n y ∈ (B).punct j.G s := by
  have B' := (sound).beam_of (hs.trans (wide h)) i
  exact (j.echo_reg n x).continuousAt.eventually <|
    mem_interior_iff_mem_nhds.mp <| B'.punct_interior hr
      (punct h (hr.le.trans hs) hx hp)
      (B'.time_lt (Beam.tube_mono hr.le hp) (subset_closure ((j.echo_arena h.deck _).mpr hx.1)))

end

/-- The different echoes with aperture `w` do not overlap. Paste slightly
narrower label cutoffs; their supports imply tube membership even after
closure (in the punctured arena). -/
lemma screen {inner outer : ℝ} (hi : 0 < inner) (hio : inner < outer) (ho : outer ≤ j.w) :
    ∃ m, Screen j inner outer m := by
  obtain ⟨a, hia, ha⟩ := exists_between hio
  obtain ⟨b, hab, hbo⟩ := exists_between ha
  have hb := hbo.trans_le ho
  let B (i : j.Id) : ContDiffBump (j.beam i).o := ⟨a, b, hi.trans hia, hab⟩
  have ws := wide h
  have setup (x : Pt) : ∃ u : ℝ,
      (∀ i n, j.echo (-n) x ∈ (j.beam i).punct j.G j.w → u = B i ((j.beam i).dec (j.echo (-n) x))) ∧
      (u ≠ 0 → x ∈ j.tubes b) := by
    by_cases hp : ∃ i n, j.echo (-n) x ∈ (j.beam i).punct j.G j.w
    · obtain ⟨i, n, hp⟩ := hp
      refine ⟨B i ((j.beam i).dec (j.echo (-n) x)), fun k l hq => ?_, fun hu => ?_⟩
      · obtain ⟨rfl, rfl⟩ := (sound).unique_echo
          (.inl (Beam.tube_mono ws (Beam.punct_tube hp)))
          (.inl (Beam.tube_mono ws (Beam.punct_tube hq)))
        rfl
      · change _ ∈ Function.support (B i) at hu
        rw [ContDiffBump.support_eq, Metric.mem_ball] at hu
        have g := (sound).beam_of ws i
        exact ⟨i, n, (g.tube_iff hp hb.le).mpr ⟨(g.mem hp).1, hu.le⟩⟩
    · exact ⟨0, fun i n hq => (hp ⟨i, n, hq⟩).elim, fun h => (h rfl).elim⟩
  choose m hm hm' using setup
  have supp : tsupport m ∩ j.arena ⊆ j.tubes b := fun _ hx =>
    (sound).tubes_closed h.deck (hb.le.trans ws)
      ⟨closure_mono (show Function.support m ⊆ j.tubes b from hm') hx.1, hx.2.2⟩
  refine ⟨m, supp.trans (tubes_mono hbo.le), ?_, ?_⟩
  · rintro x hx ⟨i, n, hp⟩
    have haw := (hab.trans hb).le
    have g := (sound).beam_of (haw.trans ws) i
    filter_upwards [widen h hia haw hx hp] with y hy
    rw [hm _ _ _ (Beam.punct_mono haw hy)]
    exact (B i).one_of_mem_closedBall (g.mem hy).2
  · intro x hx ha
    by_cases hs : Ev (x ∈ tsupport m)
    · obtain ⟨i, n, hp⟩ := tubes_ev.mp ((hs.and hx).mono fun h => supp h)
      have g := (sound).dec_sym h.deck ws (hp.mono fun h => Beam.tube_mono hb.le h) ha
      refine ((ordinary.sym_of_compactSupport (B i).hasCompactSupport
        (B i).contDiff _).comp g.drift.fits_one).congr ?_
      evt [hx, miss ha, hp] with hx hm0 hp
      filter_upwards [widen h hb le_rfl ⟨hx, hm0⟩ hp] with y hy
      exact hm _ _ _ hy
    · exact Sym.zero.congr <| (Ev.not_iff.mpr hs).mono notMem_tsupport_iff_eventuallyEq.mp

/-! ## Extending the phase -/

lemma low_zero {a b} {m} (hb : b ≤ j.w) (hm : Screen j a b m)
    {y} (hy : y ∈ j.arena) (hc : y ∈ j.D.cove j.D.tail)
    (hv : j.D.v y ≤ j.D.lo (j.D.θ y)) : m y = 0 := by
  by_contra hne
  have hs : y ∈ tsupport m := subset_closure (show y ∈ Function.support m from hne)
  obtain ⟨hp, _, hgap, _⟩ := (sound).packed_tubes h.deck
    (tubes_mono (hb.trans (wide h)) (hm.support ⟨hs, hy⟩)) hc
  linarith only [hgap, hv, h.soundD.ρ_pos.mpr hp.1]

lemma optic {x : ℋ Pt} (hx : Ev (x ∈ j.arena)) (ha : Away (j.vertices j.w) x)
    (hp : Ev (x ∈ j.tubes j.w)) : j.Optic x :=
  ⟨⟨hx, ha.mono (vertices_mono h.guard.pos.le)⟩, ha, hp⟩

def Gap (j : Job c) (f : ℋ Image) (x d : ℋ Pt) :=
  ordinary.Dom (1 : ℋ ℝ)
    (j.ρ x * (principal j.base x).bil (grad4 f.Φ x) d)

include hf in
/-- Reduce existence locally to just the lower bound at infinitesimal distance. -/
lemma of_point {q : Finger} (hav : q.1 ∉ j.vertices j.w)
    (hgap : ∀ x d, Cv x q.1 → Cv d q.2 → j.Optic x → Gap j f x d)
    (cross : Bool) :
    Near j f cross q := by
  obtain ⟨U, hu, ha⟩ := Away.nhds ((sound).vertices_closed h.deck (wide h)) hav
  obtain ⟨V, hv, hV⟩ := Spillover.uniform_sat (l := 𝓝 q) id
    (fun z => Ev (z.1 ∈ j.arena) → Ev (z.1 ∈ j.tubes j.w) → Gap j f z.1 z.2)
    (by unfold Gap; sati) (by
      intro z hz hx hp
      change Cv z q at hz
      have c := hz.post continuous_fst.continuousAt
      exact hgap _ _ c (hz.post continuous_snd.continuousAt)
        (optic h hx (ha _ (c hu)) hp))
  obtain ⟨b, bp, bw⟩ := exists_between h.guard.pos
  obtain ⟨a, ap, ab⟩ := exists_between bp
  -- Inner and outer screens
  obtain ⟨χ, hχ⟩ := screen h ap ab bw.le
  obtain ⟨m, hm⟩ := screen h bp bw le_rfl
  let H : Halo := ⟨χ, fun y => m y * f.Φ y⟩
  refine ⟨_, inter_mem hv (continuous_fst.continuousAt hu), H, fun x d hz => ?_⟩
  have hx := (Ev.and_iff.mp hz).2
  have hav := ha x (hz.mono fun h => h.1.2)
  have hfr : Ev (x ∈ Free j) := hx.and (miss hav)
  have ho : j.Outer x := ⟨hx, hav.mono (vertices_mono h.guard.pos.le)⟩
  refine ⟨ho, ?_, hχ.smooth x hx hav, ?_, fun _ => ?_, ?_⟩
  · by_cases hs : Ev (x ∈ tsupport m)
    · have hp := optic h hx hav <| (hs.and hx).mono fun h => hm.support h
      simpa only [one_mul] using
        (hm.smooth x hx hav).mul (hf.phase_ordinary sound h.deck hp)
    · refine Sym.zero.congr ?_
      evt [Ev.not_iff.mpr hs] with hs
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
      exact mul_eq_zero_of_left hy _
  · refine Ev.imp_iff.mpr fun hnd => ?_
    exact (hfr.and ((hf.support x ho hnd).2 a ap)).mono fun h =>
      (hχ.one h.1 h.2).self_of_nhds
  · evt [hx]
    intro hc hv
    exact ⟨mul_eq_zero_of_left (low_zero h le_rfl hm hx hc hv) _,
      low_zero h bw.le hχ hx hc hv⟩
  · intro hs
    have hp := (hs.and hx).mono fun h => hχ.support h
    have ht := hp.mono fun h => tubes_mono bw.le h
    have he : Ev (H.Φ =ᶠ[𝓝 x] f.Φ) := by
      evt [hp, hfr]
      filter_upwards [hm.one hfr hp] with y hy
      change m y * f.Φ y = _
      rw [hy, one_mul]
    refine ⟨optic h hx hav ht, he, ?_⟩
    refine (hV (x, d) (hz.mono fun h => h.1.1) hx ht).mono ?_
    evt [he]
    have e : grad4 H.Φ x = grad4 f.Φ x := funext fun i => pd_congr i he
    rw [e]

-- end internal

include hf in
/-- Around each clean point there is a fixed neighborhood that's eventually dark. -/
public theorem clean_dark {x : X 4} (hx : x ∈ clean j) :
    ∃ O ∈ 𝓝 x, Ev (O ⊆ f.dark) := /-impl-/ by
  obtain ⟨U, hu, hU⟩ := hf.dark_nhds h.deck sound (interior_subset hx.1).2 hx.2
  exact ⟨_, inter_mem hu (mem_interior_iff_mem_nhds.mp hx.1), hU⟩

end

-- begin internal

/-! ## Parallelism

The normalized covector from the nominal phase, `ρ grad Φ`, stays
bounded above and below; resolving instead of nominal changes it
infinitesimally. Any limit is nonzero null. If the gap fails, this limit
is orthogonal to the incoming null, so the two are proportional. -/

lemma tem {y} (hy : y ∈ j.D.wedge) : Temporal (j.G y) :=
  (h.deck.good.glass_temporal (h.inside hy)).eventually_temporal.self_of_nhds

lemma period (n : ℤ) : Cyl.Periodic j.G (n * j.root.L) :=
  h.deck.good.glass_periodic.int_mul n

lemma principal_eq {y} (hy : y ∈ j.D.wedge) :
    principal j.base y = ((j.G y).inv 0 0)⁻¹ • (j.G y).inv :=
  (tem h hy).ell_wpOf

omit h in
lemma bil_cv {g : ℋ (Mat 4)} {a b : ℋ Pt} {g₀ a₀ b₀}
    (hg : Cv g g₀) (ha : Cv a a₀) (hb : Cv b b₀) :
    Cv (g.bil a b) (g₀.bil a₀ b₀) :=
  Cv.post (f := fun t : Mat 4 × Pt × Pt => t.1.bil t.2.1 t.2.2)
    (hg.prodMk_nhds (ha.prodMk_nhds hb)) Mat.smooth_bil.continuous.continuousAt

omit [c.Ready] in
lemma mild {x : ℋ Pt} (hx : j.Outer x) (k : Fin 4) :
    ordinary.Dom (j.ρ x * j.cost x k) 1 := by
  refine Dom.of_le ?_
  evt [hx.1] with hx
  have pos := (j.ρ_mem h.soundD hx.2).1
  obtain ⟨hlo, hup⟩ := j.cost_mem h.soundD hx.2 k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg pos.le (zero_le_one.trans hlo)), abs_one]
  exact (mul_le_mul_of_nonneg_left hup pos.le).trans_eq (mul_inv_cancel₀ pos.ne')

section
open scoped VDom
variable {x d : ℋ Pt} {i : j.Id} {n : ℋ ℤ}
local notation "P" => (Beam.phase (j.beam i) ∘ j.echo (-n))
variable (ho : j.Optic x) (hp : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w))
include ho hp

omit [c.Ready] in
lemma bound : ordinary.Dom (j.ρ x • grad4 P x) 1 := by
  refine Dom.pi (fun k => ?_)
  have h0 := ((sound).phase_sym h.deck ho hp).pd k (l := ⊤) le_top
  simp only [one_mul] at h0
  exact (h0.val.mul_left _).trans (mild h ho.1 k)

omit [c.Ready] in
include hf in
lemma tiny : Cv (j.ρ x • grad4 f.Φ x - j.ρ x • grad4 P x) 0 := by
  refine tendsto_pi_nhds.mpr (fun k => ?_)
  have sm : Cv (j.ρ x * pd k (f.Φ - P) x) 0 := by
    have he := ((hf.phase x ho i n hp).pd k (l := ⊤) le_top).val
    have aux (x y z r : ℋ ℝ) (hx : K.g.Dom x (y*z)) (hy : ¬ K.Lo 0 y)
        (hr : ordinary.Dom (r*z) 1) : Cv (r*x) 0 :=
      cv_zero_iff.mpr (by vdom [hx, hy, hr])
    exact aux _ _ _ _ he (Companion.fee K j) (mild h ho.1 k)
  refine sm.congr_ev ?_
  have hf' := hf.phase_ordinary sound h.deck ho
  evt [hf'.uc.diff le_top, ((sound).phase_sym h.deck ho hp).uc.diff le_top] with h1 h2
  erw [pd_sub k h1 h2, mul_sub]
  rfl

lemma null :
    Ev ((j.G x).inv.bil (grad4 P x) (grad4 P x) = 0) := by
  evt [hp, ho.1.1, miss ho.2.1] with hp hx ha
  rw [grad4_echo, ← show j.G (j.echo (-n) x) = j.G x from period h _ x]
  exact (((sound).beam_of (wide h) i).eikonal
    (punct h le_rfl ⟨hx, ha⟩ hp)).self_of_nhds.2.1

include hf in
lemma parallel {y d₀} (hy : y ∈ j.D.wedge) (cx : Cv x y) (cd : Cv d d₀)
    (hn : (j.G y).inv.bil d₀ d₀ = 0)
    (fail : ¬ Gap j f x d) :
    ∃ e, Cv (j.ρ x • grad4 P x) e ∧ ∃ a : ℝ, d₀ = a • e := by
  obtain ⟨e, ce⟩ := (bound h ho hp).exists_cv
  have tem' := tem h hy
  have ci : Cv (j.G x).inv (j.G y).inv := Cv.post
    (cx.post (h.deck.good.glass_temporal (h.inside hy)).smooth.continuousAt)
    (Mat.continuousAt_inv tem'.lorentz.det)
  have en : (j.G y).inv.bil e e = 0 := by
    apply tendsto_nhds_unique (bil_cv ci ce ce)
    exact tendsto_const_nhds.congr' <| (null h ho hp).mono (fun h => by simp [h])
  have ne : e ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (sound).phase_spatial h.deck ho hp
    exact cv_zero_iff.mp (tendsto_pi_nhds.mp ce k.succ) hk.abs_right
  refine ⟨e, ce, tem'.lorentz.inv.ortho_causal en.le hn.le ne ?_⟩
  have ce' : Cv (j.ρ x • grad4 f.Φ x) e := by
    simpa using (tiny h hf ho hp).add ce
  have ci0 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ci 0) 0).inv₀ tem'.inv_zero_neg.ne

  apply (mul_eq_zero.mp (tendsto_nhds_unique (ci0.mul (bil_cv ci ce' cd)) ?_)).resolve_left
    (inv_ne_zero tem'.inv_zero_neg.ne)
  refine cv_zero_iff.mpr (fun hne => fail (hne.mono ?_))
  evt [ho.1.1] with hx
  rw [principal_eq h hx.1, Mat.smul_bil, Mat.bil_smul_left, smul_eq_mul, smul_eq_mul,
    mul_left_comm _ (j.ρ x), Real.norm_eq_abs, abs_abs]

end

-- end internal

/-! ## Source and transverse crossings -/

variable {σ t : ℝ} {z : Phase 3}

-- begin internal

lemma finger_null (hy : event t z ∈ j.D.wedge) :
    (j.G (event t z)).inv.bil (finger j.G σ t z).2 (finger j.G σ t z).2 = 0 := by
  have hg := tem h hy
  simp [finger, inv_bil_cov hg (radicand_nonneg hg le_rfl z.2)]

-- end internal

include hf in
/-- Source crossing with nonzero time covector component. Uniform
hypotheses with `amble`; here `_hs` and `_hz` are redundant. -/
public theorem pass (_hs : σ ≠ 0) (_hz : z.2 ≠ 0)
    (hi : z.1 = j.D.o) (ht : (finger j.G σ t z).2 0 ≠ 0) :
    Near j f true (finger j.G σ t z) := /-impl-/ by
  have haxis : event t z = j.D.axis t := by rw [event, hi]; rfl
  have hy : event t z ∈ j.D.wedge := haxis ▸ h.soundD.axis_mem_wedge t
  refine of_point h hf (fun hv => ?_) (fun x d cx cd ho => ?_) true
  · exact (sound).tubes_avoid ((sound).vertices_tubes le_rfl (vertices_mono (wide h) hv))
      (by simpa [finger, event])
  by_contra fail
  obtain ⟨i, n, hp⟩ := tubes_ev.mp ho.2.2
  obtain ⟨e, ce, a, hfinger⟩ :=
    parallel h hf ho hp hy cx cd (finger_null h hy) fail
  change Cv x (event t z) at cx
  rw [haxis] at cx
  have cv := cx.post j.D.rel_reg.continuous.continuousAt
  simp only [Drum.rel_axis] at cv
  have hs : Ev (x ∈ j.D.strip) := (ho.2.2.and (h.source_cove cv)).mono fun he =>
    ((sound).packed_tubes h.deck (tubes_mono (wide h) he.1) he.2).2.1
  have cρ : Cv (j.ρ x) 0 := by
    rw [← j.D.ρ_axis t]
    refine (cx.post h.soundD.ρ_reg.continuous.continuousAt).congr_ev ?_
    exact hs.mono fun hs => by rw [ρ, ite_eq_left hs]
  have pd0 := (((sound).phase_sym h.deck ho hp).pd 0 (l := ⊤) le_top).val
  simp only [cost_zero, mul_one] at pd0
  have hz : e 0 = 0 := tendsto_nhds_unique (tendsto_pi_nhds.mp ce 0)
    ((pd0.mul_left (j.ρ x)).cv_zero (by simpa using cρ))
  exact ht (by rw [hfinger]; simp [hz])

-- begin internal

omit h [c.Ready] in
lemma echo_event (n : ℤ) (s : ℝ) (z : Phase 3) :
    j.echo n (event s z) = event (s + n*j.root.L) z := by
  apply X.ext_tail
  · rw [echo_time]; rfl
  · simp [echo_tail, event]

lemma conflict {i : j.Id} {n : ℤ} (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (ht : Transverse j t z)
    (hp : j.echo n (event t z) ∈ (j.beam i).punct j.G 0) (b : ℝ)
    (he : (finger j.G σ t z).2 = b • grad4 (j.beam i).phase (j.echo n (event t z))) :
    False := by
  -- Echo back to the unshifted beam.
  let B := j.beam i
  let d : ℝ := n * j.root.L
  let y := j.echo n (event t z)
  let Q := grad4 B.phase y
  have g : B.Good j.G j.arena 0 := (sound).beam_of (h.guard.pos.le.trans (wide h)) i
  let l := B.dec y
  have hy : y 0 = t+d := echo_time ..
  let P := B.a.pos (l 0)
  let Z := Sky.ride j.G P (X.tail l)
  have hf (s : ℝ) : B.a.fire j.G l s = event s (Z s) := rfl
  have at_y : B.a.fire j.G l (y 0) = y := g.fire_dec hp
  have q_grad : Q = B.a.q j.G l (y 0) :=
    (Beam.Good.grad_phase ((g.dec_reg hp).diff le_top)).trans (g.jac_dec hp)
  -- In phase space we can absorb the proportionality as a *positive* dilation.
  let r := -(σ⁻¹ * b)
  have ec : cov (j.G (event t z)) 0 z.2 = r • -Q := by
    change σ • _ = b • Q at he
    rw [show r = -(σ⁻¹ * b) from rfl, neg_smul_neg, mul_smul, ← he, inv_smul_smul₀ hs]
  have pos : 0 < r := by
    have hg := tem h (interior_subset ht.1.1).1
    have neg : (j.G y).inv.mv Q 0 < 0 := (g.eikonal hp).self_of_nhds.2.2
    rw [show j.G y = j.G (event t z) from period h _ _] at neg
    have e := vel_pos hg ((radicand_zero_pos hg).mpr hz)
    rw [vel, ec, Mat.mv_smul, Mat.mv_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at e
    exact pos_of_mul_pos_left e (neg_nonneg.mpr neg.le)
  have ez : z = Ray.dil r (Z (y 0)) := by
    refine Prod.ext ?_ ?_
    · simpa only [Ray.dil, hf, event, X.tail_cons, y, echo_tail] using congrArg X.tail at_y.symm
    · have hq : -Q = cov (j.G (event (y 0) (Z (y 0)))) 0 (Z (y 0)).2 := by
        rw [q_grad]
        exact neg_neg _
      simpa only [Ray.dil, hq, cov, X.tail_smul, X.tail_cons] using congrArg X.tail ec
  -- Thus the incoming ray used to test transversality tracks
  -- the same line (including backwards through the vertex).
  obtain ⟨s, hs, hc⟩ := (ht.2.and_eventually self_mem_nhdsWithin).exists
  have hle : s ≤ t := (show s < t from hc).le
  have hle' : s+d ≤ B.hi := (add_le_add_left hle d).trans (hy ▸ hp.1)
  apply hs.2
  refine ⟨i, -n, ?_⟩
  have ht' := (g.clear _ (g.mem hp) _ hp.1).flow
  have hs' := (g.clear _ (g.mem hp) _ hle').flow
  have eflow : flow j.G 0 t s z = Ray.dil r (Z (s+d)) := by
    rw [← flow_periodic (period h n), ← hy, ez]
    exact ((ht'.change hs').flow_dil pos).trans (congrArg _ (ht'.flow_change hs'))
  rw [neg_neg, echo_event, eflow]
  exact Beam.fire_mem (g.mem hp) hle'

-- end internal

include hf in
/-- Transverse crossing off axis. Also applies cleanly off the lines. -/
public theorem amble (hs : σ ≠ 0) (hz : z.2 ≠ 0) (ht : Transverse j t z) :
    Near j f false (finger j.G σ t z) := /-impl-/ by
  let y := event t z
  obtain ⟨U, hu, hU⟩ := Away.nhds
    ((sound).vertices_closed h.deck (h.guard.pos.le.trans (wide h))) ht.1.2
  by_cases hline : y ∈ j.lines
  swap
  · -- Off any line: no screening required.
    obtain ⟨O, ho, hO⟩ := clean_dark h hf ⟨ht.1.1, hline⟩
    refine ⟨_, continuous_fst.continuousAt (inter_mem hu ho), ⟨0, 0⟩,
      fun x d hx => ⟨⟨hx.mono fun h => h.2, hU x (hx.mono fun h => h.1.1)⟩,
        Sym.zero, Sym.zero, ?_, by simp, ?_⟩⟩
    · exact (hx.and hO).mono (fun h hn => (hn (h.2 h.1.1.2)).elim)
    · simp [Ev.const_iff]
  -- On a line. Away not just from nodes but from all wide vertices.
  have hy : y ∈ j.arena := interior_subset ht.1.1
  have oy : j.Outer y := ⟨Ev.all hy, hU _ (Ev.all (mem_of_mem_nhds hu))⟩
  have no_vert := (sound).optic_of_thin h.deck oy
    (fun _ hw => Ev.all (tubes_mono hw.le hline))
  have fy : y ∈ Free j := ⟨hy, Ev.const_iff.mp (miss no_vert.2.1)⟩
  obtain ⟨i, n, hp⟩ := hline
  have yp := punct h h.guard.pos.le fy hp
  refine of_point h hf fy.2 (fun x d cx cd ho => ?_) false
  by_contra fail
  have hx : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w) :=
    ((show Cv x y from cx).ev (widen h h.guard.pos le_rfl fy hp)).mono
      (fun h => Beam.punct_tube h)
  obtain ⟨e, ce, a, hfinger⟩ :=
    parallel h hf ho (n := n) hx hy.1 cx cd (finger_null h hy.1) fail
  obtain ⟨r, _, cr⟩ := j.ρ_cv h.soundD hy.2 cx
  have g := (sound).beam_of (h.guard.pos.le.trans (wide h)) i
  have cg : ContinuousAt (grad4 (j.beam i).phase) (j.echo (-n) y) :=
    continuousAt_pi.mpr fun k => ((g.phase_reg yp).pd k (l := ⊤) le_top).continuousAt
  simp only [grad4_echo] at ce
  have e_eq := tendsto_nhds_unique ce
    (cr.smul ((cx.post (j.echo_reg (-n) y).continuousAt).post cg))
  rw [e_eq, smul_smul] at hfinger
  exact conflict h hs hz ht yp _ hfinger

end Halo

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
