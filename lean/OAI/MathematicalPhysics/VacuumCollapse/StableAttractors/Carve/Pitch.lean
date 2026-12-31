module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Duty
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondCarveLeading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Site
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Song
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Stereo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondMountAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI

/-!
# Choosing a venue and packets for jet steering

First half of jet steering at a defended site. Build a stage
(a guarded, single-vertex venue there), a synthesis port,
and incoming waves (harp), at an intermediate duty scale
for any disk of angular payloads. At the wave level:

* The leading vertex term is a sum/integral of plane profiles.
  This is an exact computation followed by reading scaled jets to
  leading order. Thus the `Port.target` formula.
* For the outer and vertex expansions (`Gig`), obtain estimates
  gaining from duty localization.

The second half (`Lab`, `Theorem`) includes the error analysis
for actual metrics.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open StableAttractors.Extensions HasIntegral.Extensions
open scoped Dominance Sat.Tactic

open Set _root_.Filter Topology
open Focus ER Veil Aug

variable {c : Source.Config} {m : ℕ} {j : Job c} {v : j.Venue} {i : j.Id}

/-! ## Single-site venue -/

/-- Appropriate geometry and emission data. The only vertex
is indexed by `i`; its lab position is `site j i`. -/
public structure Stage (m : ℕ) (v : j.Venue) (i : j.Id) : Prop extends v.Guarded where
  order : j.order = 4 * m
  high : 2 ≤ m
  deck : j.root.Deck j.D
  stable : j.root.Stable
  cover : tsupport j.root.profile ⊆ j.box
  forge : ∃ F, j.root.Engine F ∧
    ∃ hi ∈ Icc F.upper (2*F.upper), ∃ δ ∈ Ioc 0 F.top, j.D = F.drum hi δ
  eq : ∀ i', i' = i

@[expose]
public def site (j : Job c) (i : j.Id) : Pt := j.base.phi (j.vertex i)

public lemma stage [c.Ready] (hm : 2 ≤ m)
    {S : Station c} (hS : S.Good) (hs : S.Stable)
    (q : Kernel.Port) (hd : S.Defensible (fun _ : Fin 1 => q))
    (B : Set (X 3)) (hb : S.record q ∈ interior B) :
    ∃ (j : Job c) (v : j.Venue) (i : j.Id),
      Stage m v i ∧ j.root = S ∧ site j i = S.orbit.phi q.1 ∧
      v.patch i (32 * j.w) ⊆ B := by
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  obtain ⟨box, hc, ho, hsupp, hr⟩ :=
    hd.exists_box hS _ hS.profile.compact hS.profile.offAxis
  obtain ⟨F, hf⟩ := hS.exists_home hc ho
  have hu : F.upper ∈ Ico F.upper (2 * F.upper) :=
    ⟨le_rfl, by linarith [hf.engine.upper]⟩
  obtain ⟨δ, hδ, hk⟩ := (Eventually.and (Ioo_mem_nhdsGT hf.engine.top)
    (hd.mount hS hf hr hu hη)).exists
  obtain ⟨T, a, ha, h⟩ := hk.exists
  obtain ⟨w, hw⟩ := h.exists
  obtain ⟨_, hg, hn⟩ := hw (4*m)
  refine ⟨_, _, (0 : Fin 1),
    ⟨hg hd, rfl, hm, hf.deck hS hu hδ, hs, hsupp.trans interior_subset,
      ⟨F, hf.engine, _, Ico_subset_Icc_self hu, _, Ioo_subset_Ioc_self hδ, rfl⟩, ?_⟩,
    rfl, ?_, (hn _).trans hb⟩
  · exact fun i : Fin 1 => Subsingleton.elim i 0
  · exact congrArg S.orbit.phi (congrArg Prod.fst (ha.nominal 0))

/-! ### Port and polarizations -/

def A (j : Job c) (i : j.Id) := jac j.base.psi (site j i)

/-- Transport the angular frame and vertex polarizations
to lab at the site. -/
public def port (v : j.Venue) (i : j.Id) : Port where
  B := (A j i).inv.mm (j.G (j.vertex i)).skyFrame
  center := X.tail (j.beam i).o
  v ω l := pullSym (A j i) (v.basis i (X.cons (j.tv i) ω) l)

namespace Stage
variable (h : Stage m v i)
include h

public lemma axis : (j.beam i).a.GoodAt j.G (j.tv i) :=
  (h.beam i).axis _ (by simpa [Job.tv] using mul_nonneg (by norm_num : (0:ℝ) ≤ 32) h.pos.le)

public lemma big : 8 ≤ j.order := by rw [h.order]; exact Nat.mul_le_mul_left 4 h.high

variable [c.Ready]

public lemma psi : j.base.psi (site j i) = j.vertex i := h.deck.host.solves.charts.psi_phi _

lemma voice : v.Voice := h.toSound.voice h.deck

lemma det : (A j i).det ≠ 0 := psi_det h.deck _

lemma root : pullSym (A j i) (j.base.pull (j.vertex i)) = j.root.g .inner (site j i) := by
  rw [← h.psi]
  exact lab_cancel h.deck j.base.g _

lemma B_inv : (port v i).B.inv = (j.G (j.vertex i)).skyFrame.inv.mm (A j i) := by
  simp only [port, Mat.inv_mm, Mat.inv_inv h.det]

lemma frame : FrameOK (j.root.g .inner (site j i)) (port v i).B := by
  have hG : Temporal (j.G (j.vertex i)) := h.axis.at_pos.2.self_of_nhds
  have e : (A j i).mm (port v i).B = (j.G (j.vertex i)).skyFrame := by
    simp only [port, ← Mat.mm_assoc, Mat.mm_inv h.det, Mat.one_mm]
  constructor
  · exact right_ne_zero_of_mul
      ((Mat.det_mm ..).symm.trans_ne (by rw [e]; exact hG.skyFrame_det.ne'))
  · rw [← h.root, unpack_pullSym, ← Mat.pull_mm, e]
    exact ⟨_, pow_pos hG.lapse_pos _, hG.skyFrame_pull⟩

public lemma good : (port v i).Good (j.root.g .inner (site j i)) := by
  refine ⟨h.frame, (h.beam i).center, fun ω hω => ?_, ?_⟩
  · apply contDiffAt_pi.mpr
    intro l
    exact (pullSym (A j i)).toContinuousLinearMap.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp
      ((h.voice.smooth i _ (by simpa [Label] using hω)).comp ω
        ((contDiffAt_const (c := j.tv i)).xcons contDiffAt_id)) l)
  · have hcons : Tendsto (X.cons (j.tv i)) (𝓝 (port v i).center) (𝓝 (j.beam i).o) := by
      rw [← X.cons_tail (j.beam i).o]
      exact tendsto_const_nhds.xcons tendsto_id
    filter_upwards [hcons.eventually (Metric.ball_mem_nhds _ (by positivity [h.pos] : 0 < 8*j.w))]
      with ω hd hω
    have hs := h.voice.stereo i _ ⟨by simpa [Label] using hω, hd.le⟩
    simp only [X.cons_zero, X.tail_cons] at hs
    rw [← h.root, freq, h.B_inv, Mat.tp_mm, Mat.mm_mv]
    exact hs.pull h.det

end Stage

/-! ## Choose duty

`K` is the frequency; `N`, inverse duty, is subpower in `K` but
dwarfs every payload seminorm and log(K).
-/

variable {p : Port} {K N : Scale} {d : ℕ}

public lemma duty {u : ℋ (Fin d → Payload m)}
    (hu : ∀ l : Fin d, Payload.OK p K (u l)) :
    ∃ N : Scale, Duty K N ∧ ∀ l : Fin d, Payload.OK p N (u l) := by
  let P (N : Scale) := N.Bd 0 (Real.log K.val) ∧
    ∀ (l : Fin d) (w : List (Fin 3)) (ω : ℋ (X 3)), Ev (ω ∈ shell 3) →
      N.Bd 0 (pds w (u l) ω)
  obtain ⟨N, hs, hlog, hb⟩ := K.exists_smaller P (fun _ => by unfold P; sati) fun _ h _ =>
    ⟨h.bd K.log_mag.bd, fun l w ω hω => h.bd ((hu l).bd w ω hω)⟩
  exact ⟨N, ⟨hs, hlog⟩, fun l => ⟨(hu l).smooth, (hu l).shrinks, hb l⟩⟩

lemma Payload.OK.sym {u : ℋ (Payload m)} (hu : Payload.OK p N u)
    {ω : ℋ (X 3)} (hω : Ev (ω ∈ shell 3)) :
    N.g.Sym ⊤ u ω 1 1 :=
  .of_one_cost (.of_ev ((hu.smooth.and hω).mono fun h => h.1 _ h.2))
    (fun w _ _ => Scale.Bd.zero_iff.mp (hu.bd w ω hω))

public lemma Payload.OK.mix {u : ℋ (Fin d → Payload m)}
    (hu : ∀ l : Fin d, Payload.OK p N (u l))
    {z : ℋ (X d)} (hz : Ev (‖z‖ ≤ 1)) :
    Payload.OK p N (Payload.mix u z) := by
  have e [Cur] : Payload.mix u z = fun ω => ∑ l, z l • u l ω := by
    funext ω
    simp [Payload.mix, Finset.sum_apply]
  simp only [e]
  constructor
  · have h : Ev (∀ l, COn ⊤ (u l) (shell 3)) :=
      eventually_all.mpr fun l => (hu l).smooth
    exact h.mono fun hh ω hω => ContDiffAt.sum fun l _ =>
      (contDiffAt_const (c := z l)).smul (hh l ω hω)
  · intro r hr
    have h : Ev (∀ l, ∀ ω ∈ shell 3, r ≤ dist ω p.center → u l ω = 0) :=
      eventually_all.mpr fun l => (hu l).shrinks r hr
    exact h.mono fun hh ω hω hw => Finset.sum_eq_zero fun l _ => by simp [hh l ω hω hw]
  · intro w ω hω
    have h : N.g.Sym ⊤ (fun y => ∑ l, z l • u l y) ω 1 1 := by
      refine Gauge.Sym.sum _ fun l _ => ?_
      have hb : N.g.Dom (z l) 1 := by
        have hh : Ev (‖z l‖ ≤ ‖z‖) := Ev.all (norm_le_pi_norm _ l)
        dominance only [hz, hh]
      simpa using (Gauge.Sym.const hb).smul ((hu l).sym hω)
    exact Scale.Bd.zero_iff.mpr (h.bound_one w le_top)

/-! ## Harp coefficients -/

open scoped Real ComplexConjugate

lemma harmonic_pos (n : Fin m) : 0 < harmonic n := by unfold harmonic; omega

/-- Extend the positive coefficients to a finite spectrum with reality. -/
def table (m : ℕ) (r : ℤ) : (Fin m → Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ∑ n, ((if harmonic n = r then ContinuousLinearMap.proj n else 0) +
      if harmonic n = -r then
        (starL' ℝ).toContinuousLinearMap.comp (ContinuousLinearMap.proj n)
      else 0)

lemma table_apply (r : ℤ) (c : Fin m → Fin 2 → ℂ) :
    table m r c = ∑ n, ((if harmonic n = r then c n else 0) +
                         if harmonic n = -r then star (c n) else 0) := by
  rw [table, sum_apply]
  exact Finset.sum_congr rfl fun n _ => by split_ifs <;> rfl

lemma table_neg (r : ℤ) (c : Fin m → Fin 2 → ℂ) :
    table m (-r) c = star (table m r c) := by
  simp only [table_apply, neg_neg, star_sum]
  apply Finset.sum_congr rfl
  intro n _; split_ifs <;> simp [add_comm]

lemma table_zero (c : Fin m → Fin 2 → ℂ) :
    table m 0 c = 0 := by
  rw [table_apply]
  exact Finset.sum_eq_zero fun n _ => by simp [(harmonic_pos n).ne']

def cis (t : ℝ) := Complex.exp (t * Complex.I)

/-- Plane synthesis normalization. -/
def leadFactor (r : ℤ) := Complex.I * ((r : ℂ) / (2 * π))

def offset (k t : ℝ) (r : ℤ) : ℂ :=
  (2 * leadFactor r)⁻¹ * cis (-(k * r * t))

lemma cis_neg (t : ℝ) : cis (-t) = conj (cis t) := by simp [cis, ← Complex.exp_conj]

lemma offset_neg (k t : ℝ) (r : ℤ) : offset k t (-r) = conj (offset k t r) := by
  simp [offset, ← cis_neg, leadFactor, map_ofNat, div_neg]

/-- Incoming coefficients: payload with conjugate harmonics,
normalization, phase offset to aim exactly at vertex time,
and duty envelope of width `δ`. -/
public def harp (j : Job c) (k δ : ℝ) (u : Payload m) : Harp j := fun i r x =>
  envelope δ (j.tv i) (x 0) • offset k (j.tv i) r • table m r (u (X.tail x))

public lemma harp_mix (j : Job c) (k δ : ℝ) (u : Fin d → Payload m) (z : X d) :
    Harp.mix (fun l => harp j k δ (u l)) z = harp j k δ (Payload.mix u z) := by
  funext i r x
  simp only [Harp.mix, Finset.sum_apply, Pi.smul_apply, harp, Payload.mix, map_sum,
    map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_comm (z l), smul_comm (z l)]

/-! ### Passing between frequency and duty bounds -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {l : ℕ∞}

lemma Duty.dom (hd : Duty K N) : N.g.Dom N.val K.val :=
  .of_le (by dominance only [hd.slower])

lemma simple_drift (L : E →L[ℝ] F) : N.g.Drift l L x 1 1 :=
  .of_linear L (fun _ => by simp only [Pi.one_apply, mul_one]; dominance only)
end

lemma envelope_blow (N : Scale) (t : ℝ) (x : ℋ Pt) :
    N.g.Sym ⊤ (fun y => envelope N.val⁻¹ t (y 0)) x (fun _ => N.val) 1 :=
  envelope_along (ContinuousLinearMap.proj 0 : Pt →L[ℝ] ℝ) t x
    (fun _ => by simpa using Gauge.Dom.refl)

lemma harp_blow (K : Scale) {u : ℋ (Payload m)} (hu : Payload.OK p N u)
    (i : j.Id) (r : ℤ) {x : ℋ Pt} (hx : Ev (Label x)) :
    N.g.Sym ⊤ (harp j K.val N.val⁻¹ u i r) x (fun _ => N.val) 1 := by
  have hf := ((hu.sym hx).comp (simple_drift (x := x) (X.tailL 3)).fits_one).clm (table m r)
  have ho : N.g.Dom (offset K.val (j.tv i) r) 1 := by
    have e : Ev (‖offset K.val (j.tv i) r‖ = ‖(2 * leadFactor r)⁻¹‖) :=
      Ev.all (by intro; simp only [offset, cis, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    dominance only [e]
  simpa only [one_mul] using! (envelope_blow N (j.tv i) x).smul
    ((Gauge.Sym.const ho).smul (hf.cost_iso N.one_dom))

public lemma Stage.harp_ok (h : Stage m v i) (hd : Duty K N) {u : ℋ (Payload m)}
    (hu : Payload.OK (port v i) N u) :
    Harp.OK j K 0 (harp j K.val N.val⁻¹ u) := by
  constructor
  · intro l r
    exact hu.smooth.mono fun hs x hx =>
      ((envelope_reg N.val⁻¹ (j.tv l) _).comp x (contDiffAt_apply _ _ 0 _)).smul
        ((contDiffAt_const (c := offset K.val (j.tv l) r)).smul
          ((table m r).contDiff.contDiffAt.comp x ((hs _ hx).comp x X.contDiff_tail.contDiffAt)))
  · intro l r; apply Ev.all
    intro _ x _; simp [harp, table_neg, offset_neg, star_smul]
  · intro l; apply Ev.all
    intro _ x _; simp [harp, table_zero]
  · intro l r e he
    rw [h.eq l]
    have hb : Ev (N.val⁻¹ ≤ e) := by dominance only [he]
    evt [hb, hu.shrinks (e/2) (by positivity)] with hb hs
    intro x hx h0
    constructor
    · have hen : envelope N.val⁻¹ (j.tv i) (x 0) ≠ 0 := fun he => h0 (by simp [harp, he])
      exact (envelope_support (inv_pos.mpr N.pos) hen).le.trans hb
    · have ha : dist (X.tail x) (X.tail (j.beam i).o) < e/2 :=
        lt_of_not_ge fun hn => h0 (by simp [harp, hs _ hx hn])
      apply (len_le _).trans
      rw [dist_eq_norm] at ha
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      exact (mul_le_mul (show Real.sqrt 3 ≤ 2 by norm_num [Real.sqrt_le_iff])
        ha.le (norm_nonneg _) (by norm_num)).trans (by linarith only [ha])
  · exact fun l r _ hx => loosen hd.slower (harp_blow K hu l r hx)

/-! ## Exact plane synthesis at a node

After pairing conjugates in the sum, only positive harmonics
`2,4,…,2m` appear with normalization one.
-/

namespace Stage
variable (h : Stage m v i)
include h

lemma pick (f : ℤ → ℂ) (r : ℤ) (hr : ∃ n : Fin m, r = harmonic n ∨ r = -harmonic n)
    (x : ℂ) :
    ∑ t ∈ j.insertTick.tones, f t.k * (if r = t.k then x else 0) = f r * x := by
  have ha : Tone.Admits j.order r := by
    rw [h.order]
    obtain ⟨n, hn⟩ := hr
    unfold harmonic at hn
    unfold Tone.Admits
    omega
  let u := Tone.ofNK j.order r false
  have hu : u.tick = j.insertTick := Tick.ext (Tone.n_ofNK ha _) rfl
  have hk : u.k = r := Tone.k_ofNK ha _
  rw [Finset.sum_eq_single_of_mem u (Tick.mem_tones.mpr hu)]
  · simp [hk]
  · intro t ht hne
    have : r ≠ t.k := fun e => hne <| Tone.ext_tick
      ((Tick.mem_tones.mp ht).trans hu.symm) (hk.trans e).symm
    simp [this]

lemma pair (k a : ℝ) (c : Fin m → Fin 2 → ℂ) (l : Fin 2) :
    ∑ t ∈ j.insertTick.tones, (cis (k * t.k * a) / 2 * table m t.k c l).re =
      ∑ n, (c n l * cis (k * harmonic n * a)).re := by
  rw [← Complex.re_sum]
  simp only [table_apply, Finset.sum_apply, Pi.add_apply, ite_apply,
    Pi.zero_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [mul_add, Finset.sum_add_distrib, ← neg_eq_iff_eq_neg]
  let f (r : ℤ) := cis (k * r * a) / 2
  rw [h.pick f _ ⟨n, Or.inl rfl⟩, h.pick f _ ⟨n, Or.inr rfl⟩]
  have hc : f (-harmonic n) = conj (f (harmonic n)) := by simp [f, cis_neg, map_ofNat]
  rw [hc, Pi.star_apply, Complex.star_def, ← map_mul, Complex.add_re, Complex.conj_re,
    ← Complex.add_re, ← add_mul]
  rw [show f (harmonic n) + f (harmonic n) = _ from add_halves _, mul_comm]

end Stage

open _root_.MeasureTheory

namespace Choir
open scoped Est
variable (v : j.Venue) (i : j.Id) (k δ : ℝ) (u : Payload m)

/-- Plane phase in axis coordinates. -/
def ph (j : Job c) (i : j.Id) (x : Pt) (ω : X 3) :=
  x 0 - ω ⬝ᵥ X.tail x - j.tv i

def base (x : Pt) (ω : X 3) : Fin 2 → Ten ℝ :=
  envelope δ (j.tv i) (x 0) • v.basis i (X.cons (x 0) ω)

def line (n : Fin m) (l : Fin 2) (x : Pt) (ω : X 3) : Ten ℝ :=
  (u ω n l * cis (k * harmonic n * ph j i x ω)).re • base v i δ x ω l

/-- Each tone in the profile. -/
def part (t : Tone) (x : Pt) (ω : X 3) : Ten ℂ :=
  blend (base v i δ x ω)
    (fun l => cis (k * t.k * ph j i x ω) / 2 * table m t.k (u ω) l)

lemma phases (t : Tone) (x : Pt) (ω : X 3) :
    t.cis (k * x 0) * Quartic.cis (-↑t.k * ω ⬝ᵥ (k • X.tail x)) *
      cis (-(k * t.k * j.tv i)) = cis (k * t.k * ph j i x ω) := by
  rw [Tone.cis, Quartic.cis, cis, cis, ← Complex.exp_add, ← Complex.exp_add,
    ph, dotProduct_smul, smul_eq_mul]
  congr 1
  push_cast; ring

lemma coefficient (t : Tone) (x : Pt) (q : IdS) :
    t.cis (k * x 0) * Quartic.plane t.k (fun ω =>
        Complex.I * (↑(t.k : ℝ) / (2 * π)) *
          v.tip (harp j k δ u) i t.k (X.cons (x 0) ω) q) (k • X.tail x) =
      ∫ ω, part v i k δ u t x ω q ∂(area 3) := by
  rw [Quartic.plane, ← integral_const_mul]
  congr 1
  funext ω
  simp only [Job.Venue.tip, blend, harp, part, base, Finset.sum_apply, Pi.smul_apply,
    X.cons_zero, X.tail_cons, Finset.mul_sum, smul_eq_mul, Complex.real_smul, offset,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← phases]
  by_cases ht : t.k = 0
  · simp [ht, table_zero]
  have hl : leadFactor t.k ≠ 0 := by unfold leadFactor; simp [ht, Real.pi_ne_zero]
  rw [← leadFactor]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  rw [mul_left_comm (leadFactor _), mul_inv_cancel_left₀ hl]
  ac_rfl

lemma parts (h : Stage m v i) (x : Pt) (ω : X 3) (q : IdS) :
    ∑ t ∈ j.insertTick.tones, (part v i k δ u t x ω q).re =
      ∑ n, ∑ l, line v i k δ u n l x ω q := by
  simp only [part, blend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
    Complex.re_mul_ofReal]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h.pair, Finset.sum_mul]
  rfl

lemma ph_reg (x : Pt) (ω : X 3) :
    CAt ⊤ (Function.uncurry (ph j i)) (x, ω) := by
  unfold Function.uncurry ph dotProduct
  est

section
variable [c.Ready] {v i} (h : Stage m v i)
include h

lemma basis_reg (x : Pt) (ω : X 3) (hω : ω ∈ shell 3) :
    CAt ⊤ (fun z : Pt × X 3 => v.basis i (X.cons (z.1 0) z.2)) (x, ω) := by
  exact (h.voice.smooth i _ (by simpa [Label])).comp _
    ((contDiffAt_pi.mp contDiffAt_fst 0).xcons contDiffAt_snd)

lemma base_reg (x : Pt) (ω : X 3) (hω : ω ∈ shell 3) :
    CAt ⊤ (Function.uncurry (base v i δ)) (x, ω) :=
  ((envelope_reg _ _ _).comp _ (contDiffAt_pi.mp contDiffAt_fst 0)).smul (basis_reg h x ω hω)

variable {u} (hu : COn ⊤ u (shell 3))
include hu

lemma line_reg (n : Fin m) (l : Fin 2) (x : Pt) (ω : X 3) (hω : ω ∈ shell 3) :
    CAt ⊤ (Function.uncurry (line v i k δ u n l)) (x, ω) := by
  have hp := ph_reg i x ω
  have hb := base_reg δ h x ω hω
  unfold Function.uncurry at hp hb
  unfold line Function.uncurry cis
  est

lemma part_reg (t : Tone) (x : Pt) (q : IdS) (ω : X 3) (hω : ω ∈ shell 3) :
    CAt ⊤ (fun y => part v i k δ u t x y q) ω := by
  have hp : CAt ⊤ (ph j i x) ω := (ph_reg i x ω).right
  refine contDiffAt_pi.mp (blend.reg (base_reg δ h x ω hω).right ?_) q
  unfold cis
  est

/-- The sum over positive harmonics and polarizations of our
elementary integrands integrates to exactly the corner profile. -/
lemma profileInt (x : Pt) :
    HasIntegral (area 3) (fun ω => ∑ n, ∑ l, line v i k δ u n l x ω)
      (Corner.profile k j.insertTick (v.tip (harp j k δ u) i) x) := by
  have hb : Integrable (fun ω => ∑ n, ∑ l, line v i k δ u n l x ω) (area 3) :=
    integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun l _ =>
      integrable_area (COn.continuousOn (fun ω hω => (line_reg k δ h hu n l x ω hω).right))
  refine ⟨hb, Eq.symm ?_⟩
  funext q
  simp only [Corner.profile, coefficient, Complex.re_sum]
  have ha : HasIntegral (area 3)
      (fun ω => ∑ t ∈ j.insertTick.tones, (part v i k δ u t x ω q).re)
      (∑ t ∈ j.insertTick.tones, (∫ ω, part v i k δ u t x ω q ∂(area 3)).re) :=
    .sum fun t _ =>
      (integrable_area (COn.continuousOn (part_reg k δ h hu t x q))).hasIntegral.clm
        Complex.reCLM
  apply ha.unique
  refine (hb.hasIntegral.clm (ContinuousLinearMap.proj q)).congr ?_
  exact Eventually.of_forall fun ω => by simp [parts v i k δ u h]

end

end Choir

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma area_dom {f : ℋ (X 3 → E)} {s : ℋ ℝ} {x : ℋ E}
    (hf : ∀ ω : ℋ (X 3), Ev (ω ∈ shell 3) → N.g.Dom (f ω) s)
    (hx : Ev (HasIntegral (area 3) f x)) : N.g.Dom x s := by
  have ht := Gauge.Dom.setIntegral (μ := area 3) (Ev.all (measure_lt_top _ _)) hf
  rw [Measure.restrict_eq_self_of_ae_mem (ae_area 3)] at ht
  exact (ht.trans (by dominance only)).congr (hx.mono fun h => h.eq)

lemma area_sym {f : ℋ (Pt → X 3 → E)} {x : ℋ Pt} {d : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}
    (h : Ev (IntJet ⊤ (area 3) f x))
    (hf : ∀ ω : ℋ (X 3), Ev (ω ∈ shell 3) → N.g.Sym ⊤ (fun y => f y ω) x d s) :
    N.g.Sym ⊤ (fun y => ∫ ω, f y ω ∂(area 3)) x d s :=
  ⟨.of_ev (h.mono fun hi => hi.reg), fun w _ _ =>
    area_dom (fun ω hω => (hf ω hω).bound w le_top) (h.mono fun hi => hi.has_pds w le_top)⟩

lemma sky_sym {x : ℋ Pt} {x₀ : Pt} (hx : Cv x x₀)
    {ω : ℋ (X 3)} (hω : Ev (ω ∈ shell 3))
    {f : Pt × X 3 → E} (hf : ∀ w ∈ shell 3, CAt ⊤ f (x₀, w)) :
    N.g.Sym ⊤ (fun y => f (y, ω)) x 1 1 := by
  obtain ⟨w, hw, hc⟩ := exists_cv_mem (isCompact_shell 3) hω
  have hp : Cv (x, ω) (x₀, w) := Tendsto.prodMk_nhds hx hc
  exact (fixed_sym (hf w hw) hp).comp (x := x)
    ((simple_drift (ContinuousLinearMap.id ℝ Pt)).prodMk (.const _)).fits_one

end

namespace Choir
variable {x : ℋ Pt} {x₀ : Pt} {ω : ℋ (X 3)}

lemma ph_sym (N : Scale) (i : j.Id) (hx : Cv x x₀) (hω : Ev (ω ∈ shell 3)) :
    N.g.Sym ⊤ (fun y => ph j i y ω) x 1 1 :=
  sky_sym hx hω (fun w _ => ph_reg i x₀ w)

variable [c.Ready] (h : Stage m v i)
include h

lemma base_sym (N : Scale) (l : Fin 2) (hx : Cv x x₀) (hω : Ev (ω ∈ shell 3)) :
    N.g.Sym ⊤ (fun y => base v i N.val⁻¹ y ω l) x (fun _ => N.val) 1 := by
  simpa only [one_mul] using!
    ((envelope_blow N (j.tv i) x).smul
      ((sky_sym hx hω (basis_reg h x₀)).cost_iso N.one_dom)).apply l

variable (hd : Duty K N) {u : ℋ (Payload m)} (hu : Payload.OK (port v i) N u)
include hd hu
local notation "k" => K.val
local notation "r" => N.val⁻¹

lemma line_sym (n : Fin m) (l : Fin 2) (hx : Cv x x₀) (hω : Ev (ω ∈ shell 3)) :
    N.g.Sym ⊤ (fun y => line v i k r u n l y ω) x (fun _ => k) 1 := by
  exact Song.line_sym (harmonic n) ((((hu.sym hω).apply n).apply l).val) (ph_sym N i hx hω)
    ((base_sym h N l hx hω).cost_iso hd.dom)

lemma profile_sym (hx : Cv x x₀) :
    N.g.Sym ⊤ (Corner.profile k j.insertTick (v.tip (harp j k r u) i)) x (fun _ => k) 1 := by
  refine (area_sym ?_ (f := fun y ω => ∑ n, ∑ l, line v i k r u n l y ω) ?_).congr ?_
  · exact hu.smooth.mono fun hs => intJet_area fun ω hω =>
      ContDiffAt.sum fun n _ => ContDiffAt.sum fun l _ => line_reg _ _ h hs n l _ ω hω
  · exact fun ω hω => .sum _ fun n _ => .sum _ fun l _ => line_sym h hd hu n l hx hω
  · exact hu.smooth.mono fun hs => Eventually.of_forall fun y => (profileInt _ _ h hs y).eq.symm

public lemma center_sym (hx : Cv x (j.vertex i)) :
    N.g.Sym ⊤ (v.center k (harp j k r u) i) x (fun _ => k) 1 := by
  have hl : CAt ⊤ (j.beam i).a.localize (j.vertex i) :=
    Axis.GoodAt.localize_reg (x := j.vertex i) h.axis
  exact (profile_sym h hd hu (hx.post hl.continuousAt)).comp
    (((fixed_sym hl hx).drift.raise_unit K.one_dom).fits_inv)

end Choir

/-! ## The vertex reading in the fixed lab chart -/

namespace Choir
open scoped PD

/-- Leading center wave in lab coordinates
(before multiplying by the packet size). -/
@[expose]
public def lab (v : j.Venue) (i : j.Id) (k δ : ℝ) (u : Payload m) : Pt → Mat 4 :=
  tensor (pullTen j.base.psi (v.center k (harp j k δ u) i))

def sky (j : Job c) (i : j.Id) : Pt → Pt := (j.beam i).a.localize ∘ j.base.psi

def phase (j : Job c) (i : j.Id) (ω : X 3) (x : Pt) := ph j i (sky j i x) ω

def pull (j : Job c) (x : Pt) : Ten ℝ →L[ℝ] Mat 4 :=
  unpackCLM.comp (pullSym (jac j.base.psi x)).toContinuousLinearMap

variable [c.Ready] (h : Stage m v i)
include h
local notation "s" => site j i

lemma sky_site : sky j i s = X.cons (j.tv i) 0 := by
  simp [sky, h.psi, Job.vertex, Axis.localize_pos]

lemma sky_ok :
    CAt ⊤ (sky j i) s ∧ jac (sky j i) s = (port v i).B.inv := by
  have ha : CAt ⊤ (j.beam i).a.localize (j.base.psi s) := by
    rw [h.psi]
    exact Axis.GoodAt.localize_reg (x := j.vertex i) h.axis
  have hp := psi_reg h.deck s
  refine ⟨ha.comp _ hp, ?_⟩
  rw [sky, jac_comp (ha.differentiableAt (by simp)) (hp.differentiableAt (by simp)),
    h.psi, Job.vertex, h.axis.jac_localize, h.B_inv]
  rfl

lemma phase_zero (ω : X 3) : phase j i ω s = 0 := by simp [phase, ph, sky_site h]

lemma phase_grad (ω : X 3) (l : Fin 4) :
    pd l (phase j i ω) s = freq (port v i).B ω l := by
  have e : phase j i ω = fun x => sky j i x ⬝ᵥ X.cons 1 (-ω) - j.tv i := by
    funext x
    rw [phase, ← X.cons_tail (sky j i x)]
    simp [ph, X.dot_cons, dotProduct_comm ω, sub_eq_add_neg, -X.cons_tail]
  have hs := (sky_ok h).1
  rw [e, freq, ← (sky_ok h).2]
  unfold dotProduct
  pdiff
  rw [sub_zero]; rfl

def pol (v : j.Venue) (i : j.Id) (δ : ℝ) (l : Fin 2) (ω : X 3) (x : Pt) : Mat 4 :=
  pull j x (base v i δ (sky j i x) ω l)

lemma pol_site (δ : ℝ) (l : Fin 2) (ω : X 3) :
    pol v i δ l ω s = unpack ((port v i).v ω l) := by
  rw [pol, base, sky_site h, X.cons_zero, envelope_center, one_smul]
  rfl

def stroke (v : j.Venue) (i : j.Id) (k δ : ℝ) (u : Payload m) (n : Fin m) (l : Fin 2)
    (x : Pt) (ω : X 3) : Mat 4 :=
  pull j x (line v i k δ u n l (sky j i x) ω)

section
variable (k δ : ℝ) {u : Payload m} (hu : COn ⊤ u (shell 3))
include hu

lemma stroke_reg (n : Fin m) (l : Fin 2) (ω : X 3) (hω : ω ∈ shell 3) :
    CAt ⊤ (Function.uncurry (stroke v i k δ u n l)) (s, ω) := by
  have ha := (line_reg k δ h hu n l (sky j i s) ω hω).comp
    (f := fun z : Pt × X 3 => (sky j i z.1, z.2)) (s, ω)
    (((sky_ok h).1.comp (f := Prod.fst) (s, ω) contDiffAt_fst).prodMk contDiffAt_snd)
  have hb := (jac_reg («k» := ⊤) (psi_reg h.deck s)).comp (f := Prod.fst) (s, ω) contDiffAt_fst
  change CAt ⊤ (fun z => unpack (pullSym _ _)) _
  simp only [unpack_pullSym]
  exact (CAt.unpack ha).pull hb

/-- Integrate the sum over harmonics to get each lab derivative. -/
lemma lab_pds (w : List (Fin 4)) :
    HasIntegral (area 3)
      (fun ω => ∑ n, ∑ l, pds w (fun x => stroke v i k δ u n l x ω) s)
      (pds w (lab v i k δ u) s) := by
  let f x ω := ∑ n, ∑ l, stroke v i k δ u n l x ω
  have e : lab v i k δ u = fun x => ∫ ω, f x ω ∂(area 3) := by
    funext x
    rw [lab, tensor, pullTen_eq]
    exact ((profileInt k δ h hu (sky j i x)).clm (pull j x)).congr
      (Eventually.of_forall (fun ω => by simp [f, stroke])) |>.eq.symm
  rw [e]
  have hi : IntJet ⊤ (area 3) f s := intJet_area fun ω hω =>
    ContDiffAt.sum fun n _ => ContDiffAt.sum fun l _ => stroke_reg h k δ hu n l ω hω
  refine (hi.has_pds w le_top).congr ((ae_area 3).mono fun ω hω => ?_)
  have hr (n) (l) := (stroke_reg h k δ hu n l ω hω).left.lower
    (le_top (a := (w.length:ℕ∞)))
  refine (pds_sum w (fun n _ => ContDiffAt.sum (fun l _ => hr n l))).trans ?_
  exact Finset.sum_congr rfl fun n _ => pds_sum w (fun l _ => hr n l)

end

variable (hd : Duty K N) {u : ℋ (Payload m)} (hu : Payload.OK (port v i) N u)
include hd
local notation "k" => K.val
local notation "δ" => N.val⁻¹

lemma pol_sym (l : Fin 2) {ω : ℋ (X 3)} (hω : Ev (ω ∈ shell 3)) :
    K.g.Sym ⊤ (pol v i δ l ω) s 1 1 := by
  have hs : K.g.Sym ⊤ (sky j i) s 1 1 :=
    fixed_sym (sky_ok h).1 cv_const
  have hb := (loosen hd.slower (base_sym h N l (cv_const (a := sky j i s)) hω)).comp
    hs.drift.fits_one
  exact (pull_sym hb
    (fixed_sym (jac_reg («k» := ⊤) (psi_reg h.deck s)) cv_const)).clm unpackCLM

include hu

lemma stroke_read (r : ℕ) (hr : r ≤ m) (w : Fin r → Fin 4) (n : Fin m) (l : Fin 2)
    (ω : ℋ (X 3)) (hω : Ev (ω ∈ shell 3)) :
    K.g.Dom
      ((k^r)⁻¹ • pds (List.ofFn w) (fun y => stroke v i k δ u n l y ω) s -
        Gate.Core.floorJet (pureTone (port v i) n l ω (u ω n l)) hr w) (a k) := by
  have hs : K.g.Sym ⊤ (sky j i) s 1 1 :=
    fixed_sym (sky_ok h).1 cv_const
  have hp : K.g.Sym ⊤ (phase j i ω) s 1 1 :=
    (ph_sym K i (cv_const (a := sky j i s)) hω).comp hs.drift.fits_one
  have hv := pol_sym h hd l hω
  have hb := (((boost hd.slower (hu.sym hω)).apply n).apply l).val
  have e [Cur] : (fun y => stroke v i k δ u n l y ω) =
      Song.line k (harmonic n) (u ω n l) (phase j i ω) (pol v i δ l ω) := by
    funext y
    rw [stroke, line, map_smul]
    rfl
  have hjet := Song.jet (harmonic n) hb hp hv (f := fun y => stroke v i k δ u n l y ω)
    (by simp only [e, sub_self]; exact .zero) (List.ofFn w)
  simp only [List.length_ofFn, phase_grad h, Song.tone, phase_zero h, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, List.map_ofFn, List.prod_ofFn,
    pol_site h] at hjet
  exact hjet

open Gate.Core in
/-- The synthesis readout, up to a power gain in `k`. -/
public lemma read (r : ℕ) (hr : r ≤ m) :
    K.g.Dom ((k^r)⁻¹ • htape r (lab v i k δ u) s -
      floorJet ((port v i).target u) hr) (a k) := by
  refine Gauge.Dom.pi fun w => area_dom
    (f := fun ω => ∑ n, ∑ l,
      ((k^r)⁻¹ • pds (List.ofFn w) (fun x => stroke v i k δ u n l x ω) s -
      floorJet (pureTone (port v i) n l ω (u ω n l)) hr w))
    (fun ω hω => Gauge.Dom.sum Finset.univ fun n _ =>
      Gauge.Dom.sum Finset.univ fun l _ => stroke_read h hd hu r hr w n l ω hω)
    (hu.smooth.mono fun hs => ?_)
  have ht := (integrable_area fun ω hω =>
    (h.good.voice_cont hω (hs ω hω).continuousAt).continuousWithinAt).hasIntegral
  have hv := ht.clm (ContinuousLinearMap.proj (⟨r, by omega⟩ : Fin (m+1))) |>.clm
    (ContinuousLinearMap.proj w)
  refine (((lab_pds h k δ hs (List.ofFn w)).smul ((k^r)⁻¹)).sub hv).congr ?_
  exact Eventually.of_forall fun ω => by
    simp [voice_def, floorJet, Finset.smul_sum, Finset.sum_sub_distrib]

end Choir

/-! ## Duty estimates for the aligned expansion -/

/-- Carving experiment before nonlinear correction. -/
public structure Gig (m : ℕ) (v : j.Venue) (i : j.Id) (K N : Scale)
    (u : ℋ (Payload m)) (p : ℋ (Play c)) : Prop extends Stage m v i where
  duty : Duty K N
  ok : Payload.OK (port v i) N u
  lead : Lead v K (harp j K.val N.val⁻¹ u) p

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : ℕ∞} {f : ℋ (E → F)} {x : ℋ E} {d : ℋ (ι → ℝ)} {s t : ℋ ℝ}

/-- Spend one fixed positive frequency power to change gauge. -/
public lemma spend (hf : K.g.Sym l f x d s)
    (h : K.g.Dom s (t * K.val ^ (-0.01 : ℝ))) :
    N.g.Sym l f x d t := by
  refine .of_ordinary ⟨hf.uc, fun w hw _ => ?_⟩
  dominance only [hf.bound w hw trivial, h]

/-- A slow term plus a fast wave with one extra frequency gain. -/
@[expose]
public def Duple (K N : Scale) (l : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) (r : ℝ) : Prop :=
  ∃ g : ℋ (E → F), N.g.Sym l g x 1 (fee K N r) ∧
    N.g.Sym l (f-g) x (fun _ => K.val) (K.val⁻¹ * fee K N r)

end

local notation "k" => K.val
local notation "δ" => N.val⁻¹
local notation "τ" => (a k ^ j.order)

public lemma Stage.size (h : Stage m v i) : Ev (τ = (k^m)⁻¹) := by
  apply Ev.all
  intro
  rw [h.order, pow_mul, a, ← Real.rpow_mul_natCast K.pos.le]
  norm_num
  rw [Real.rpow_neg_one, inv_pow]

public lemma Duty.free (hd : Duty K N) (r : ℝ) : K.Mag 0 (N.val^r) := by
  dominance only [hd.slower]

lemma Stage.error (h : Stage m v i) (hd : Duty K N) (r : ℝ) :
    K.g.Dom (τ * a k ^ (1/4 : ℝ)) (fee K N r * k ^ (-0.01 : ℝ)) := by
  unfold a fee
  dominance only [hd.free r, h.big]

lemma Stage.size_fee (h : Stage m v i) {r : ℝ} (hr : 0 ≤ r) :
    N.g.Dom τ (fee K N r) := by
  unfold fee
  dominance only [N.val_mag, hr, show Ev (1 ≤ k) from Ev.all K.one_lt.le,
    h.size (K := K), h.high]

/-- Recover a duty estimate from leading order: the remainder is
cheap, and outside the duty band with respect to `clock`, even
the leading part vanishes locally. -/
lemma Stage.recover (h : Stage m v i) (hd : Duty K N)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {f g : ℋ (E → Ten ℝ)} {x : ℋ E} {d : ℋ (ι → ℝ)} {r : ℝ}
    (he : K.g.Sym ⊤ (f - τ • g) x d (τ * a k ^ (1/4 : ℝ)))
    (hg : N.g.Sym ⊤ g x d 1)
    (clock : E → ℝ) (hc : Ev (ContinuousAt clock x))
    (hr : 0 ≤ r ∨ Ev (δ < |clock x - j.tv i|))
    (hz : Ev (∀ y, envelope δ (j.tv i) (clock y) = 0 → g y = 0)) :
    N.g.Sym ⊤ f x d (fee K N r) := by
  refine (spend he (h.error hd r)).along_add ?_
  rcases hr with hr | hr
  · simpa using! (Gauge.Sym.const (h.size_fee hr)).smul hg
  · refine Gauge.Sym.zero.congr ?_
    evt [hc, hr, hz] with hc hr hz
    filter_upwards [(hc.sub continuousAt_const).abs.eventually (lt_mem_nhds hr)] with y hy
    have hh : g y = 0 := hz y (by
      by_contra hn
      exact (envelope_support (inv_pos.mpr N.pos) hn).not_ge hy.le)
    simp [hh]

variable [c.Ready] {P : ℋ (Play c)} {u : ℋ (Payload m)} {x : ℋ Pt} {r : ℝ}

/-- Uniform local size and off-duty gain near vertex. -/
public lemma Gig.vertex_est (h : Gig m v i K N u P) (hx : Cv x (j.vertex i))
    (hr : 0 ≤ r ∨ Ev (δ < |x 0 - j.tv i|)) :
    N.g.Sym ⊤ (P.pull - j.base.pull) x (fun _ => k) (fee K N r) := by
  by_cases ho : Ev (a k ^ 3 ≤ radius ((j.beam i).a.localize x))
  · exact spend (h.lead.outer i x hx ho) (h.error h.duty r)
  have ha := h.lead.center i x hx ((Ev.not_iff.mpr ho).mono fun h => le_of_not_ge h)
  refine h.recover h.duty ha (Choir.center_sym h.toStage h.duty h.ok hx)
    (fun y => y 0) (Ev.all (fun [_] => (continuous_apply 0).continuousAt)) hr ?_
  refine h.ok.smooth.mono fun hs y he => ?_
  rw [Job.Venue.center, Function.comp_apply, ← (Choir.profileInt _ _ h.toStage hs _).eq]
  simp [Choir.line, Choir.base, Axis.localize_time, he]

namespace Gig
open scoped Price

variable (h : Gig m v i K N u P) {x₀ : Pt}
include h

omit [c.Ready] in
public lemma beam_ok : (j.beam i).Good j.G j.arena j.w :=
  h.beam_of (by price only [h.pos]) i

local notation "unit" f:max => N.g.Sym ⊤ f x (fun _ => k) 1

lemma chord (hx : Cv x x₀) (hx₀ : x₀ ∈ j.arena)
    (h₀ : x₀ ∈ (j.beam i).punct j.G j.w)
    (hp : Ev (x ∈ (j.beam i).punct j.G j.w))
    (θ : ℋ ℝ) :
    N.g.Sym ⊤ (v.chord (harp j k δ u) i) (x, θ) (Sum.elim (fun _ => k) 1) 1 := by
  have hb : N.g.Sym ⊤ (j.beam i).dec x 1 1 :=
    fixed_sym (h.beam_ok.dec_reg h₀) hx
  have hc := h.voice.regular i x₀ ⟨hx₀, Beam.punct_mono (by price only [h.pos]) h₀⟩
  have ha : unit (v.amp i) := (fixed_sym hc hx).cost_iso K.one_dom
  let d : ℋ (Fin 4 ⊕ Unit → ℝ) := Sum.elim (fun _ => k) 1
  have hf : N.g.Fits ⊤ id (x, θ) d d := .id
  refine Gauge.Sym.pi fun l => ?_
  refine Gauge.Sym.clm ?_ Complex.reCLM
  refine Gauge.Sym.sum _ fun t _ => ?_
  have hd : unit (harp j k δ u i t.k ∘ (j.beam i).dec) :=
    ((harp_blow K h.ok i t.k (hp.mono fun hy => (h.beam_ok.mem hy).1)).comp
      (hb.drift.raise_unit N.one_dom).fits_inv).cost_iso h.duty.dom
  simpa only [one_mul] using! (hf.snd.postSym
    (Tone.cis_est (i := t) (Gauge.Dom.const _) θ)).mul ((hf.fst.postSym (blend.sym ha hd)).apply l)

/-- For the regular part: assume that in phase region on
infinitesimal aperture, one is on the packet (reference echo)
and, if gain requested, off-duty in phase. -/
public lemma regular_est (hx : Cv x x₀) (hx₀ : x₀ ∈ j.arena) (ho : j.Outer x)
    (ha : j.Optic x → (∀ ε > 0, Ev (x ∈ j.tubes ε)) →
      x₀ ∈ (j.beam i).punct j.G j.w ∧ Ev (x ∈ (j.beam i).punct j.G j.w) ∧
      (0 ≤ r ∨ Ev (δ < |(j.beam i).phase x - j.tv i|))) :
    Duple K N ⊤ (P.pull - j.base.pull) x r := by
  have hc := j.cost_local (G := K.g) h.deck.sound hx₀.2 hx
  have hd : K.g.Dom (j.drift k) (fee K N r * k^(-0.01:ℝ)) := by
    unfold Job.drift fee a; dominance only [h.big, h.duty.free r]
  obtain ⟨f, hf, lead⟩ := h.lead.image
  refine ⟨f.slow - j.base.pull, spend ((hf.slow x ho).cost hc) hd, ?_⟩
  simp only [sub_sub_sub_cancel_right]
  refine hf.wave_of_sym h.toSound h.deck ho (fun l => ?_) ?_
  · dominance only [j.cost_local (G := N.g) h.deck.sound hx₀.2 hx l]
  intro hl hthin θ
  obtain ⟨h₀, hp, hr⟩ := ha hl hthin
  have ht := hp.mono fun hy => Beam.punct_tube hy
  refine h.recover h.duty ((lead i x θ hl ht ⟨_, hx₀, hx⟩).cost ?_)
    (h.chord hx hx₀ h₀ hp θ)
    (fun y => (j.beam i).dec y.1 0) ?_ hr ?_
  · rintro (_ | _)
    · exact K.one_dom
    · exact Gauge.Dom.refl
  · exact hp.mono fun hx => (h.beam_ok.phase_reg hx).continuousAt.comp
      (f := Prod.fst) (x := (x, θ)) continuousAt_fst
  · refine Ev.all (fun y he => ?_)
    funext l
    simp [Job.Venue.chord, Job.Venue.strum, blend.zero, harp, he]

end Gig

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
