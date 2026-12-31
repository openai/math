module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelRelay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector.SecondDetector
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Grip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform

-- internal

/-!
# Signed links at contacts ([V] I4)

For chronological ray contact, keep receiver fixed; adjust emitter
to make the twice-tested kernel **equal** any given target. Detector
axes as well as rays are prescribed at contact: the emitter detector
itself will be perturbed arbitrarily little.

Transport this targeting problem to `Crossing.Scene.Good.hits`. We
already have the crossing coordinates and equation;
here we match the kernel by choosing the integration weight. Account
for the smooth remainder of the kernel by adjusting the target; we
needn't ourselves analyze any singular asymptotics.

Main result `Station.Good.contact`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

-- begin internal

noncomputable section

namespace Grip.Hub
open Station.Extensions

open Set Kernel Veil ER Weak Filter Topology MeasureTheory
open StereoHess Detector
open Weak.Crossing (place)
open scoped Accelerate FastAdditive

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}
variable (h : Hub s R)

namespace Join

/-! ## Choosing the integration weight

On the t-lines use a fixed short actual-time cutoff. The patch also
needs an extension away from the t-lines; there use the same formulas
in t and the transverse-displacement coordinates. Taper off by an
additional spatial bump to stay in the crossing patch. -/

variable {h} (j : h.Join)

/-- Plant a listening device: patch has the required t-line weight
times χ(actual time). -/
structure Bug extends j.Patch where
  χ : ℝ → ℝ
  χ_test : Test (Icc (h.p.x 0) h.T) χ
  χ_one : ∀ᶠ t in 𝓝 h.τ, χ t = 1
  partial_line : ∀ᶠ z in 𝓝 ((0, 0) : Plane × Plane), ∀ t : ℝ,
    wt (z.1, place 0 t (z.2 - j.μ z.1)) =
      χ (j.time z.1 + t) • (weight z.1 * weight z.2) • s.beam (h.P z.2) (j.time z.1 + t)

/-- Integration weight in this chart (before cutoffs). -/
def gain (z : Plane × Pt) :=
  (weight z.1 * weight (j.label z).1) • s.beam (h.P (j.label z).1) (j.label z).2

lemma gain_near : ∀ᶠ z in 𝓝 (0, 0), CAt ⊤ j.label z ∧ CAt ⊤ j.gain z := by
  have b := h.rel.beamOpen h.exit _ (mem_of_mem_nhds h.span)
  have r := grip b (j.label_near.mono fun z a =>
    ((h.p.port_reg.contDiffAt.comp z a.fst).prodMk a.snd)) (by simp [j.label_zero])
  filter_upwards [j.label_near, r] with z a d
  exact ⟨a, ((weight_smooth.contDiffAt.comp z contDiffAt_fst).mul
    (weight_smooth.contDiffAt.comp z a.fst)).smul d⟩

lemma bug : Nonempty j.Bug := by
  obtain ⟨V, D, vo, v0, op, d0, hw⟩ := mem_nhds_prod_iff'.mp (j.apt.and j.gain_near)
  obtain ⟨ψ, hψ, one⟩ := exists_test_one isCompact_singleton
    (singleton_subset_iff.mpr (op.interior_eq.symm ▸ d0))
  have one := one 0 rfl
  -- ψ is one on nearby lines for short enough actual time
  let loc := fun z : (Plane × Plane) × ℝ =>
    place 0 (z.2 - j.time z.1.1) (z.1.2 - j.μ z.1.1)
  have lc : Tendsto loc (𝓝 ((0, 0), h.τ)) (𝓝 0) := by
    have ct := j.time_near.self_of_nhds.continuousAt
    have cm := j.μ_near.self_of_nhds.continuousAt
    have ce : loc ((0, 0), h.τ) = 0 := by simp [loc, j.time_zero, j.μz, place_zero]
    have cl : ContinuousAt loc ((0, 0), h.τ) := by unfold loc place; fun_prop
    rwa [ContinuousAt, ce] at cl
  obtain ⟨U, hu, I, hi, ru⟩ := mem_nhds_prod_iff.mp (lc.eventually one)
  obtain ⟨χ, hχ, ch⟩ := exists_test_one isCompact_singleton (singleton_subset_iff.mpr
    (mem_interior_iff_mem_nhds.mpr (inter_mem hi h.span)))
  have ch := ch h.τ rfl

  let wt := fun z => ψ z.2 • χ (j.label z).2 • j.gain z
  refine ⟨⟨⟨V, D, v0, d0, vo, op, fun _ hz => (hw hz).1, wt, ?_, ?_⟩,
    χ, hχ.mono inter_subset_right, ch, ?_⟩⟩
  · apply hψ.mul_family
    intro z hz
    obtain ⟨l, g⟩ := (hw hz).2
    exact (hχ.smooth.contDiffAt.comp z l.snd).smul g
  · rw [j.line_zero]
    simp only [wt, gain, j.label_zero, ch.self_of_nhds, one.self_of_nhds, one_smul,
      dotProduct_smul]
    exact mul_ne_zero (mul_ne_zero (weight_pos _).ne' (weight_pos _).ne') h.horn_beam

  · filter_upwards [hu] with z hz t
    simp only [wt, gain, j.label_out]
    by_cases hc : χ (j.time z.1 + t) = 0
    · simp [hc]
    · have e : ψ (loc (z, j.time z.1 + t)) = 1 := ru ⟨hz, (hχ.mem hc).1⟩
      simp only [loc, add_sub_cancel_left] at e
      rw [e, one_smul]

end Join

/-! ## Splitting off the crossing-reading term

Off contact `K` is smooth by the relay theorem. In stereo coordinates
the weighted K is scene reading plus a function smooth even at contact:
the latter uses the relay with complementary cutoff. -/

/-- Vary receiver and emitter angles, in ambient coordinates. -/
def key (F : Port × Port → ℝ) (z : X 3 × X 3) :=
  F ((h.p.x, z.2), (h.q.x, z.1))

/-- The weighted kernel on our two pencils. -/
def text := lens h.q.a h.p.a (h.key (Function.uncurry s.K))

variable {v u : Plane}

omit [c.Ready] in
lemma key_reg {F : Port × Port → ℝ} (r : CAt ⊤ F (h.P u, h.Q v)) :
    CAt ⊤ (h.key F) (h.q.a.peek v, h.p.a.peek u) :=
  r.gcomp ((contDiffAt_const.prodMk contDiffAt_snd).prodMk
    (contDiffAt_const.prodMk contDiffAt_fst))

omit [c.Ready] in
lemma tap_split {F : TenF} {p : Port} {T : ℝ} {w : ℝ → ℝ}
    (hi : IntegrableOn (fun t => F (p.hit s.glass t) ⬝ᵥ s.beam p t) (Icc p.time T))
    (hw : Continuous w) :
    s.tap F p T 1 - s.tap F p T (1 - w) = s.tap F p T w := by
  simp only [tap, Pi.one_apply, Pi.sub_apply, sub_mul, one_mul]
  rw [integral_sub hi (hi.continuousOn_mul hw.continuousOn isCompact_Icc), sub_sub_cancel]

namespace Join.Bug

variable {h} {j : h.Join} (b : j.Bug)

def rest : 𝒲 (Port × Port → ℝ) :=
  fun z => s.tap (s.direct.field z.2) z.1 h.T (1 - b.χ)

def remnant := lens h.q.a h.p.a (h.key (wread b.rest))

lemma regular (hp : s.Outlet R (h.P u)) (hq : s.Inlet R (h.Q v))
    (he : s.Exit (h.P u) h.T) (hc : s.Contact (h.P u) (h.Q v) → v = 0 ∧ u = 0) :
    Kernel.Regular (fun _ : Unit => b.rest) (h.P u, h.Q v) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (1 - b.χ) := contDiff_const.sub b.χ_test.smooth
  apply h.rel.tap_regular (m := s.direct) (fun _ => hq) hp (fun _ => .inl h.ch)
    he (fun z => 1 - b.χ z.2)
    (fun _ _ => Eventually.of_forall fun _ => (hw.comp contDiff_snd).contDiffAt)
  intro _ H t ht hqt eh
  obtain ⟨rfl, rfl⟩ := hc H
  rw [h.meet_unique ht hqt.le eh]
  exact (continuousAt_snd.eventually b.χ_one).mono fun _ e => sub_eq_zero.mpr e.symm

lemma rem_reg : CAt ⊤ b.remnant (0, 0) := by
  obtain ⟨_, nh, hr⟩ := (b.regular h.out h.in_ h.exit (fun _ => ⟨rfl, rfl⟩)).limit
  exact lens_reg (h.key_reg (hr.smooth () _ (mem_of_mem_nhds nh)))

/-- Identify kernel in terms of scene reading, off contact. -/
lemma reading_near :
    ∀ᶠ z in 𝓝 ((0, 0) : Plane × Plane), ¬ s.Contact (h.P z.2) (h.Q z.1) →
      CAt ⊤ (h.key (Function.uncurry s.K)) (h.q.a.peek z.1, h.p.a.peek z.2) ∧
      b.scene.reading z.1 z.2 = h.text z - b.remnant z := by
  filter_upwards [b.partial_line, continuousAt_fst.eventually h.in_near,
    continuousAt_snd.eventually h.out_near] with z hl hq hp miss
  obtain ⟨r, near⟩ := h.hs.pin h.hl hp.1 hq h.ch miss hp.2
  refine ⟨h.key_reg r, ?_⟩
  obtain ⟨tk, hi⟩ := near.self_of_nhds
  have tr := (b.regular hp.1 hq hp.2 (fun a => (miss a).elim)).tendsto ()
  rw [text, remnant, lens, lens, ← mul_sub]
  apply wlim_eq
  apply ((tk.sub tr).const_mul _).congr'
  refine Eventually.of_forall fun n => ?_

  -- At each stage, the difference of the two taps
  -- is exactly the local reading integral (up to weights).
  let := Tick.mk n
  change _ * (s.tap (s.direct.field (h.Q z.1)) (h.P z.2) _ 1 -
    s.tap _ _ _ (1 - b.χ)) =
    ∫ t, s.direct.field (h.Q z.1) (j.chart z.1 (place 0 t (z.2 - j.μ z.1))) ⬝ᵥ
      b.wt (z.1, place 0 t (z.2 - j.μ z.1))
  rw [tap_split hi b.χ_test.smooth.continuous, tap,
    setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← integral_add_left_eq_self _ (j.time z.1), ← integral_const_mul]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [j.line_out, hl, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_left_comm ..
  · intro t ht
    have e : b.χ t = 0 := not_ne_iff.mp fun g => ht (b.χ_test.mem g)
    rw [e, zero_mul]

/-! ## Detector extraction -/

/-- Thus for small nonzero emitter offset, the twice-tested kernel
is the detector of the scene, up to weights and smooth correction. -/
lemma detector : ∀ᶠ u in 𝓝 0, u ≠ 0 →
    h.q.a.test (fun y => (h.p.a.peeks u).test fun x => s.K (h.p.x, x) (h.q.x, y)) =
      weight (0 : Plane) * (weight u * (b.scene.detect u + pds cuts b.remnant (0, u))) := by
  have f := (continuousAt_const (y := (0 : Plane))).prodMk
    (continuousAt_id (x := (0 : Plane)))
  filter_upwards [f.eventually b.reading_near.eventually_nhds,
    f.eventually (CAt.ev_nat (n := 4) (b.rem_reg.lower le_top))]
    with u near r hn
  have miss := h.not_contact hn
  have mn : ∀ᶠ z in 𝓝 ((0 : Plane), u), ¬ s.Contact (h.P z.2) (h.Q z.1) := by
    have c : Continuous (fun z : Plane × Plane => (h.p.port z.2, h.q.port z.1)) := by fun_prop
    have e := h.hl.not_contact_near h.hs (p := h.P u) (q := h.Q 0)
      h.p_tube (ne_zero_of_mem_shell (h.emit.peek_mem u)) h.q_tube h.in_.ne miss
    have t := (c.continuousAt (x := (0, u))).eventually e
    exact t

  have k := (near.self_of_nhds miss).1.lower (show 4 ≤ _ from le_top)
  have ht : CAt 4 h.text (0, u) := lens_reg k
  have he : Function.uncurry b.scene.reading =ᶠ[𝓝 (0, u)] fun z => h.text z - b.remnant z := by
    filter_upwards [near, mn] with z e m using (e m).2

  have d : b.scene.detect u = pds cuts h.text (0, u) - pds cuts b.remnant (0, u) :=
    (cuts_eq (CAt.congr (ht.sub r) he)).symm.trans
      ((pds_congr _ he).trans (pds_sub cuts ht r))
  rw [d, sub_add_cancel]
  have p := peeks_double h.recv h.emit k
  rw [Detector.peeks_zero] at p
  exact p

end Join.Bug

lemma hits (V : Set Detector) (hv : V ∈ 𝓝 h.p.a) (r : ℝ) :
    ∃ d ∈ V, d.Good ∧ ¬ s.Contact (h.p.x, d.d) (h.q.x, h.q.a.d) ∧
      h.q.a.test (fun y => d.test fun x => s.K (h.p.x, x) (h.q.x, y)) = r := by
  obtain ⟨j⟩ := h.join
  obtain ⟨b⟩ := j.bug
  let c := weight (0 : Plane)
  let target := fun u => r / c / weight u - pds cuts b.remnant (0, u)
  have tr : CAt ⊤ target 0 :=
    (contDiffAt_const.div weight_smooth.contDiffAt (weight_pos _).ne').sub
      (b.rem_reg.pds cuts le_top).right
  have nh : ∀ᶠ u in 𝓝 0, h.p.a.peeks u ∈ V :=
    h.p.a.peeks_cont.continuousAt (by rwa [Detector.peeks_zero])
  obtain ⟨u, ⟨uv, det⟩, hn, e⟩ := b.good.hits tr (nh.and b.detector)
  refine ⟨_, uv, h.emit.peeks_good _, ?_, ?_⟩
  · rw [← h.q.a.peek_zero]
    exact h.not_contact hn
  · dsimp only [target, c] at e
    rw [det hn, e, sub_add_cancel, mul_div_cancel₀ _ (weight_pos u).ne',
      mul_div_cancel₀ _ (weight_pos _).ne']

end Grip.Hub

end

-- end internal

public section
noncomputable section

open Kernel Veil Topology
variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}

/-- Tune the link between two detectors in contact to any prescribed strength. -/
theorem Good.contact (hs : s.Good) (hl : s.Lobby R) {x y : Pt} {a b : Detector} :
    a.Good → b.Good → s.Outlet R (x, a.d) → s.Inlet R (y, b.d) →
    Cyl.Ch (s.G .inner) x y → s.Contact (x, a.d) (y, b.d) →
    ∀ V ∈ 𝓝 a, ∀ r : ℝ, ∃ c ∈ V, c.Good ∧ ¬ s.Contact (x, c.d) (y, b.d) ∧
      b.test (fun v => c.test fun u => s.K (x, u) (y, v)) = r := /-impl-/ by
  intro ha hb hp hq ch hm V hv r
  let p : Grip.Pencil := ⟨x, a⟩
  let q : Grip.Pencil := ⟨y, b⟩
  have ep : p.port 0 = (x, a.d) := Prod.ext rfl a.peek_zero
  have eq : q.port 0 = (y, b.d) := Prod.ext rfl b.peek_zero
  rw [← ep] at hp hm
  rw [← eq] at hq hm
  obtain ⟨h, e, f⟩ := Grip.Hub.of_contact (p := p) (q := q) hs hl ha hb hp hq ch hm
  have hv' : V ∈ 𝓝 h.p.a := by rw [e]; exact hv
  have := h.hits V hv' r
  rw [e, f] at this
  exact this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
