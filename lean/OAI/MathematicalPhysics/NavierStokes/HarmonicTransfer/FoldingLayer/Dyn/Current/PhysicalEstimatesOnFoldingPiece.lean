module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Current.Works
import OAI.Analysis.AsymptoticField.Stress.Bounds

/-!
# Physical estimates on a folding piece

## Returning to space

Over the physical chart we can still evaluate the fields kept in labels.
The physical fields lose full-parameter disc behavior, but have it after
shrinking by a fixed factor depending on the final frequency bound.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Current
open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix

variable [Scale]

section
variable [Params] [Setup]

omit [Scale] [Setup] in
lemma rough_inv_pos : 0 < rough⁻¹ := inv_pos.mpr rough_pos

omit [Scale] [Setup] in
lemma rough_inv_le_one [FarApart] : rough⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ one_lt_rough.le

omit [Setup] in
lemma shrunk [FarApart] {δ : 𝓡} (hδ : ‖δ‖ ≤ rough⁻¹) {z : 𝓡} (hz : ‖z‖ < 1) :
    ‖δ * z‖ < 1 :=
  (um_mul_left (hδ.trans rough_inv_le_one) le_rfl).trans_lt hz

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Test conditions, common to physical space and label fields. -/
structure Tested (f : Sheet Y) (A : ℝ := 1) : Prop where
  ni {P : Type} {P₀ : ℕ → Type} [Model P P₀] {D : Set P} {s}
      (hs : Scene.Family s D) :
    NearlyInternalOn (fun w => f (s w.1) w.2) (D ×ˢ univ)
  le {s} (hs : Scene.Ready s) (x) : ‖f s x‖ ≤ A
  disc {s} (hs : Scene.Plot s) {δ : 𝓡} (hδ : ‖δ‖ ≤ rough⁻¹)
      {x p} (hp : WDisc x rough⁻¹ p) :
    Disc fun z => f (s (δ * z)) (p z)

section

lemma Tested.mono {f : Sheet Y} {A B} (hf : Tested f A) (h : A ≤ B) : Tested f B :=
  { hf with le := fun hs x => (hf.le hs x).trans h }

lemma Tested.prod {W : Type} {W₀ : ℕ → Type} [Model W W₀]
    [NormedAddCommGroup W] [NormedSpace 𝓡 W]
    [IsUltrametricDist Y] [IsUltrametricDist W]
    {f : Sheet Y} {l : Sheet W} {A} (hf : Tested f A) (hl : Tested l A) :
    Tested (fun s x => (f s x, l s x)) A where
  ni hs := (hf.ni hs).prod (hl.ni hs)
  le hs x := max_le (hf.le hs x) (hl.le hs x)
  disc {_} hs {_} hδ {_ _} hp := (hf.disc hs hδ hp).prodMk (hl.disc hs hδ hp)

variable [FarApart]

lemma Silk.tested [ModelVectorSpace Y Y₀] [Fabric Y] {f : Sheet Y} {k A} (hf : Silk f k A) :
    Tested f A where
  ni hs := hf.ni hs
  le hs := hf.le hs
  disc {s} hs {δ} hδ {_ _} hp := hp.disc.compose_cjet_param (f := fun z => f (s (δ * z)))
    rough_inv_pos (fun _ hz => by rw [hp.center]; exact hp.width hz)
    (fun _ hz => (hf.reg (hs.ready (shrunk hδ hz))).mono (subset_univ _))
    (fun x _ r hr => by simpa only [mul_assoc] using hf.disc hs x _ (shrunk hδ hr))
    (fun _ hz => ⟨A, fun x _ => hf.jet (hs.ready (shrunk hδ hz)) x⟩)

omit [FarApart] in
lemma site_width {s} (hs : Scene.Plot s) (x) :
    WDisc (Z (s 0) x) 1 (fun z => Z (s z) x) :=
  .of_bdisc ((plot_Z hs x).bdisc (fun _ hz => (good (hs.ready hz)).bound x)) rfl

private lemma plot_chart {s} (hs : Scene.Plot s) {δ : 𝓡} (hδ : ‖δ‖ ≤ rough⁻¹) :
    DeckChart.Plot (fun z => chart (s (δ * z))) rough⁻¹ where
  pos := rough_inv_pos
  small := rough_inv_le_one
  good _ hz := good (hs.ready (shrunk hδ hz))
  level _ hz := by rw [mul_zero]; exact plot_level hs (shrunk hδ hz)
  site {x p} hp := by
    rw [mul_zero]
    refine ⟨by rw [hp.center, mul_zero], silk_Z.tested.disc hs hδ hp, ?_⟩
    intro z hz
    rw [← sub_add_sub_cancel _ ((chart (s (δ * z))).site x)]
    refine um_add (((good (hs.ready (shrunk hδ hz))).lip ..).trans (hp.width hz)) ?_
    exact ((site_width hs x).lipschitz (shrunk hδ hz)).trans (by
      rw [mul_one]; exact um_mul_right hδ hz.le)

lemma Tested.push [ModelVectorSpace Y Y₀] {f : Sheet Y} {A} (hf : Tested f A)
    (hi : ∀ {s}, Scene.Ready s → (chart s).Ink (f s)) :
    Tested (fun s => (chart s).push (f s)) A where
  ni hs := DeckChart.ni_push (fun _ h => good (hs.ready h)) (ni_level hs) (ni_Z hs)
    (fun _ h => hi (hs.ready h)) (hf.ni hs)
  le hs := DeckChart.norm_push (hf.le hs)
  disc {_} hs {_} hδ {_ _} hp := (plot_chart hs hδ).push
    (fun _ hz => hi (hs.ready (shrunk hδ hz))) (fun _ _ => hf.disc hs hδ) hp

end

/-! ### Reading raw fields and tags -/

lemma raw_vort (s y) : (raw s).ω y = (q s)⁻¹ • Omega s y := rfl

lemma ink_pigment {s} (hs : Scene.Ready s) (p) : (chart s).Ink (pigment p s) :=
  (silk_pigment p).ink hs rfl (fun _ hx => pigment_zero hs (hx.trans (by norm_num)) p)

lemma ink_tagged {s} (hs : Scene.Ready s) : (chart s).Ink (tagged s) :=
  silk_tagged.ink hs rfl (fun _ hx => tagged_zero hs (hx.trans (by norm_num)))

variable [FarApart]

lemma ink_masked {s} (hs : Scene.Ready s) : (chart s).Ink (masked s) :=
  silk_masked.ink hs rfl (fun _ hx => masked_zero hs (hx.trans (by norm_num)))

lemma tested_pigment (p) : Tested (fun s => (chart s).push (pigment p s)) :=
  (silk_pigment p).tested.push (fun hs => ink_pigment hs p)

lemma tested_tag : Tested tag :=
  (tested_pigment .flag).prod (silk_tagged.tested.push ink_tagged)

lemma tested_Omega : Tested Omega rough :=
  silk_omega.tested.push ink_omega

lemma tested_vort : Tested (fun s => (raw s).ω) rough where
  ni hs := (((ni_q hs).inv (fun _ h => q_ne (hs.ready h))).comp NearlyInternalOn.id.fst
    (fun _ h => h.1)).smul (tested_Omega.ni hs)
  le hs y := um_smul_left (by rw [norm_inv]; exact hs.data.norm_q_inv_le) (tested_Omega.le hs y)
  disc {s} hs {_} hδ {_ _} hp :=
    ((Disc.const (q (s 0))⁻¹).smul (tested_Omega.disc hs hδ hp)).congr fun z hz => by
      rw [raw_vort, plot_q hs (shrunk hδ hz)]

lemma tested_raw : Tested raw rough :=
  tested_vort.prod (((silk_masked.tested.push ink_masked).prod
    (tested_pigment .a)).mono one_lt_rough.le)

section
variable {s} (hs : Scene.Ready s) {x} (hx : 1 ≤ level s x)
include hs hx

omit [FarApart] in
lemma eval_a : (raw s).a (Z s x) = pigment .a s x :=
  (ink_pigment hs .a).eval (good hs) hx

lemma eval_W : (raw s).W (Z s x) = masked s x :=
  (ink_masked hs).eval (good hs) hx

lemma eval_vort : (raw s).ω (Z s x) = (q s)⁻¹ • omega s x := by
  rw [raw_vort, eval_Omega hs hx]

lemma eval_raw : raw s (Z s x) =
    ((q s)⁻¹ • omega s x, masked s x, pigment .a s x) :=
  Prod.ext (eval_vort hs hx) (Prod.ext (eval_W hs hx) (eval_a hs hx))

omit [FarApart] in
lemma eval_tag : tag s (Z s x) = (pigment .flag s x, tagged s x) :=
  Prod.ext ((ink_pigment hs .flag).eval (good hs) hx) ((ink_tagged hs).eval (good hs) hx)

end

/-- Joint observation. -/
@[expose] def observe (s : Scene) (y : AsymptoticVector3) := (raw s y, tag s y)

lemma observe_eval {s} (hs : Scene.Ready s) {x} (hx : 1 ≤ level s x) :
    observe s (Z s x) = (((q s)⁻¹ • omega s x, masked s x, pigment .a s x),
      pigment .flag s x, tagged s x) :=
  Prod.ext (eval_raw hs hx) (eval_tag hs hx)

set_option backward.isDefEq.respectTransparency false in
/-- Nonzero observations are covered at high clearance. -/
lemma cover {s} (hs : Scene.Ready s) {y} (hy : observe s y ≠ 0) :
    ∃ x, 60 ≤ level s x ∧ Z s x = y := by
  classical
  by_cases h : ∃ x, 1 ≤ level s x ∧ Z s x = y
  · obtain ⟨x, hx, rfl⟩ := h
    refine ⟨x, le_of_not_gt fun hlo => hy ?_, rfl⟩
    rw [observe_eval hs hx, omega_zero hs hlo, masked_zero hs hlo, pigment_zero hs hlo,
      pigment_zero hs hlo, tagged_zero hs hlo, smul_zero]; rfl
  apply (hy _).elim
  unfold observe raw tag DeckChart.push
  simp only [chart, dite_eq_right h, smul_zero]
  rfl

variable {s} (hs : Scene.Ready s)
include hs

lemma support : Function.support (observe s) ⊆ Metric.closedBall 0 1 := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := cover hs hy
  exact mem_closedBall_zero_iff.mpr ((good hs).bound x)

lemma support_raw : Function.support (raw s) ⊆ Metric.closedBall 0 1 :=
  fun _ hy => support hs (fun h => hy (congrArg Prod.fst h))

lemma support_tag : Function.support (tag s) ⊆ Metric.closedBall 0 1 :=
  fun _ hy => support hs (fun h => hy (congrArg Prod.snd h))

lemma read_W (hf : s.u.Full) {x} (hx : 1 ≤ level s x) (ha : pigment .a s x ≠ 0) :
    (raw s).W (Z s x) = strand s x := by
  have e : pigment .g s x = 1 := (full_iff s.u s.i).mp hf x ha
  rw [eval_W hs hx, masked, e, one_smul]

lemma safe (hf : s.u.Full) {y} (ha : (raw s).a y ≠ 0) : ‖(raw s).W y‖ = 1 := by
  obtain ⟨x, hx, rfl⟩ := cover hs (y := y) (fun h => ha (congrArg (·.1.2.2) h))
  have hx' := le_trans (by norm_num : (1 : 𝓡) ≤ 60) hx
  rw [eval_a hs hx'] at ha
  rw [read_W hs hf hx' ha]
  exact norm_strand hs hx'

end

/-!
## One folding piece

We call the abstract path (in labels) a step path. It gives a physical piece
by taking the raw fields and tags in space.
-/

@[expose] section

structure StepPath where
  i : 𝓡
  tension : 𝓡
  state : 𝓡 → State

variable [Params] [Setup]

namespace StepPath
variable (r : StepPath)

def atTime (t : 𝓡) : Scene := ⟨r.i, t, 1, r.tension, r.state t⟩

def piece : Piece := ⟨raw ∘ r.atTime, tag ∘ r.atTime⟩

/-- The q-factor is constant on a piece. -/
def factor := route.q r.i

def clock := μ / r.factor

structure Runs : Prop where
  family : Scene.Family r.atTime times
  full {t} (ht : t ∈ times) : (r.state t).Full
  plot {t} (ht : t ∈ times) {p} (hp : WDisc t waveWidth p) :
    Scene.Plot (r.atTime ∘ p)
  deriv {t} (ht : t ∈ times) (x) :
    HasDerivAt (fun s => r.state s x) (r.clock • rhs (r.atTime t) x) t

theorem place (t x) :
    (r.atTime t).place x = (play r.i).f t (route.place r.i x) := by
  simp [Scene.place, atTime]

theorem far {t y} (hy : (play r.i).Far route r.i t y) :
    (pose (r.atTime t)).Far 2 y := by
  intro x hx
  change 1 ≤ ‖y - (r.atTime t).place x‖
  rw [r.place, norm_sub_rev]
  exact hy x hx

end StepPath
end

/-!
## Spacetime estimates on a step path

Convert the tests into regularity on the piece, at a coarse rate in
both space and time. Also track distant regions in spacetime, where
the fields vanish and the induced wind has much better control.
-/

open Metric
open scoped Topology

abbrev arena : Set (𝓡 × AsymptoticVector3) := times ×ˢ univ

lemma arena_open : IsOpen arena := times_open.prod isOpen_univ

lemma arena_near {t} (ht : t ∈ times) (x) : arena ∈ 𝓝 (t, x) :=
  arena_open.mem_nhds ⟨ht, trivial⟩

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma band {U : Set (𝓡 × AsymptoticVector3)} {a b} (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ t x, (t, x) ∈ U → ∀ t' x', ‖t' - t‖ < a → ‖x' - x‖ < b → (t', x') ∈ U)
    {f : 𝓡 × AsymptoticVector3 → Y} {A} (hn : NearlyInternalOn f U) (h : ∀ p ∈ U, ‖f p‖ ≤ A)
    (hd : ∀ t x, (t, x) ∈ U → ∀ s v, ‖s‖ ≤ a → ‖v‖ ≤ b →
      Disc (fun z => f (t + z * s, x + z • v))) :
    RegularOn f U ∧ ∀ p ∈ U, JetBound (closedBall 0 a ×ˢ closedBall 0 b) f p A := by
  have r : DiscRegion 𝓡 U (closedBall 0 a ×ˢ closedBall 0 b) := by
    refine ⟨prod_mem_nhds (closedBall_mem_nhds _ ha) (closedBall_mem_nhds _ hb), ?_⟩
    rintro ⟨t, x⟩ ⟨s, v⟩ hp ⟨hs, hv⟩ z hz
    exact hu t x hp _ _
      ((WDisc.line t (mem_closedBall_zero_iff.mp hs)).lt ha hz)
      ((WDisc.line x (mem_closedBall_zero_iff.mp hv)).lt hb hz)
  have d : DiscMap 𝓡 U (closedBall 0 a ×ˢ closedBall 0 b) f A := by
    rintro ⟨t, x⟩ hp ⟨s, v⟩ hv
    exact (hd _ _ hp _ _ (mem_closedBall_zero_iff.mp hv.1)
       (mem_closedBall_zero_iff.mp hv.2)).bdisc (fun _ hz => h _ (r.add_smul hp hv hz))
  exact ⟨d.regOn r hn, fun _ => d.cjet r hn⟩
end

section
variable [Params]

omit [Scale] in
lemma coarse_inv_pos : 0 < coarse⁻¹ := inv_pos.mpr coarse_pos

variable [FarApart]

section

omit [Scale]

lemma one_le_coarse : 1 ≤ coarse := one_lt_rough.le.trans rough_le_coarse

lemma coarse_inv_le : coarse⁻¹ ≤ rough⁻¹ :=
  inv_anti₀ rough_pos rough_le_coarse

lemma coarse_inv_wave : coarse⁻¹ ≤ waveWidth := by trop

end

lemma scale_time {s : 𝓡} (hs : ‖s‖ ≤ coarse⁻¹) :
    ∃ u δ : 𝓡, s = δ * u ∧ ‖u‖ ≤ waveWidth ∧ ‖δ‖ ≤ rough⁻¹ := by
  obtain ⟨δ, u, h, hδ, hu⟩ := NormSurj.normalize 𝓡 waveWidth_pos s
  exact ⟨u, δ, h, hu, by trop [hs, hδ]⟩

end

variable [Params] [Setup]

@[expose] def StepPath.track {Y : Type} (r : StepPath) (f : Sheet Y) : 𝓡 → Lab → Y :=
  fun t => f (r.atTime t)

variable {r : StepPath}

lemma StepPath.Runs.ready (h : r.Runs) {t} (ht : t ∈ times) :
    (r.atTime t).Ready := h.family.ready ht

open Function

section
variable [FarApart] {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {f : Sheet Y} {A} (hf : Tested f A) (h : r.Runs)
include hf h

namespace Tested

private lemma arena_band :
    RegularOn (uncurry (r.track f)) arena ∧ ∀ p ∈ arena,
      JetBound (closedBall 0 coarse⁻¹ ×ˢ closedBall 0 coarse⁻¹) (uncurry (r.track f)) p A := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine band (U := arena) coarse_inv_pos coarse_inv_pos
    (fun _ _ ht _ _ hd _ => ⟨times_move ht.1 (hd.le.trans coarse_inv_wave), trivial⟩)
    (hf.ni h.family) (fun _ hp => hf.le (h.ready hp.1) _) ?_
  intro t x ht s v hs hv
  obtain ⟨u, δ, rfl, hu, hδ⟩ := scale_time hs
  refine (hf.disc (h.plot ht.1 (.line t hu)) hδ (.line x (hv.trans coarse_inv_le))).congr ?_
  intro z _
  rw [← mul_assoc, mul_comm z]
  rfl

lemma regOn : RegularOn (uncurry (r.track f)) arena := (hf.arena_band h).1

variable {t} (ht : t ∈ times)
include ht

lemma localReg (x) : RegularAt (uncurry (r.track f)) (t, x) :=
  (hf.regOn h).regAt (arena_near ht x)

lemma slice : Regular (f (r.atTime t)) :=
  (hf.regOn h).comp ((RegularOn.const t).prod .id) (fun _ hx => ⟨ht, hx⟩)

lemma jet (x) :
    JetBound (closedBall 0 coarse⁻¹) (uncurry (r.track f)) (t, x) A := by
  rw [← Prod.mk_zero_zero, ← closedBall_prod_same]
  exact (hf.arena_band h).2 _ ⟨ht, trivial⟩

lemma jet_slice (x) : JetBound (closedBall 0 coarse⁻¹) (f (r.atTime t)) x A :=
  ((hf.arena_band h).2 (t, x) ⟨ht, trivial⟩).comp (f := fun y => (t, y))
    ((PositiveOrderJetBound.const t (mem_closedBall_self coarse_inv_pos.le)).prod
      (PositiveOrderJetBound.id (mem_closedBall_self coarse_inv_pos.le) Subset.rfl))

end Tested
end

/-! ### Far regions -/

omit [Params] [Setup] in
private lemma separate {x y z : AsymptoticVector3} (h : 1 ≤ ‖x - y‖) (d : ‖z - y‖ < 1) :
    1 ≤ ‖x - z‖ :=
  le_of_not_gt fun h' => h.not_gt (um_trans_lt h' d)

lemma far_pose {s} (hs : Scene.Ready s) {a y} (hy : (pose s).Far a y) :
    (chart s).Far a y := fun x hx => separate (hy x hx) (Z_close hs x)

lemma far_weaken {s : Scene} {a b y} (hy : (chart s).Far a y) (h : a ≤ b) :
    (chart s).Far b y := fun x hx => hy x (h.trans hx)

lemma far_vacuum [FarApart] {s} (hs : Scene.Ready s) {y}
    (hy : (chart s).Far 22 y) :
    observe s y = 0 := by
  by_contra hn
  obtain ⟨x, hx, rfl⟩ := cover hs hn
  exact (hy x (le_trans (by norm_num) hx)).not_gt (by change ‖Z s x - Z s x‖ < _; simp)

namespace StepPath

@[expose] def farSet (r : StepPath) (a : 𝓡) : Set (𝓡 × AsymptoticVector3) :=
  {p | p.1 ∈ times ∧ (chart (r.atTime p.1)).Far a p.2}

namespace Runs
variable (h : r.Runs) {t} (ht : t ∈ times)
include h ht

lemma site_move {u : 𝓡} (hu : ‖u - t‖ < waveWidth) (x) :
    ‖Z (r.atTime u) x - Z (r.atTime t) x‖ < 1 := by
  refine lt_of_le_of_lt (WDisc.norm_sub_of_line
    (f := fun t => Z (r.atTime t) x) (A := 1) ?_ hu) ?_
  · intro v hv
    simpa only [comp_apply, zero_smul, add_zero] using site_width (h.plot ht (.line t hv)) x
  rw [mul_one]; exact (div_lt_one waveWidth_pos).mpr hu

lemma far_move {a x} (hx : (chart (r.atTime t)).Far a x) {u y}
    (hu : ‖u - t‖ < waveWidth) (hy : ‖y - x‖ < 1) :
    (u, y) ∈ r.farSet a := by
  refine ⟨times_move ht hu.le, fun z hz => ?_⟩
  apply separate _ (h.site_move ht hu z)
  rw [norm_sub_rev]
  exact separate ((hx z hz).trans_eq (norm_sub_rev ..)) hy

lemma far_zero [FarApart] {x} (hx : (chart (r.atTime t)).Far 22 x) :
    uncurry (r.track observe) =ᶠ[𝓝 (t, x)] (fun _ => 0) := by
  filter_upwards [prod_mem_nhds (ball_mem_nhds t waveWidth_pos)
    (ball_mem_nhds x (show (0 : ℝ) < 1 from zero_lt_one))]
  rintro ⟨u, y⟩ ⟨hu, hy⟩
  obtain ⟨hu', hy'⟩ := h.far_move ht hx ((dist_eq_norm ..).symm.trans_lt hu)
    ((dist_eq_norm ..).symm.trans_lt hy)
  exact far_vacuum (h.ready hu') hy'

end Runs
end StepPath

/-! ### The window and physical wind -/

open scoped Matrix.Norms.Elementwise

variable [FarApart]

lemma div_vort {s} (hs : Scene.Ready s) (y) : cdiv univ (raw s).ω y = 0 := by
  rw [funext (raw_vort s), cdiv_smul_post, div_Omega hs, smul_zero]

lemma StepPath.Runs.window (h : r.Runs) {t} (ht : t ∈ times) :
    Raw.Window coarse (raw (r.atTime t)) where
  large := one_le_coarse
  reg := tested_raw.slice h ht
  jetNorm := (tested_raw.mono rough_le_coarse).jet_slice h ht
  support := (support_raw (h.ready ht)).trans (closedBall_subset_closedBall one_le_coarse)
  safe _ hx := (inv_le_one_of_one_le₀ one_le_coarse).trans
    (safe (h.ready ht) (h.full ht) hx).ge
  div := div_vort (h.ready ht)

variable [NearlyInternal.ColKernelTheory]

section
variable {s} (hs : Scene.Ready s)
include hs

lemma wind_eq : (raw s).b = fun y => (q s)⁻¹ • wind s y :=
  NearlyInternal.cBs_op.smul (q s)⁻¹ (regular_Omega hs) ((good hs).bounded_push (omega s))

lemma calm_b (y) : ‖(raw s).b y‖ ≤ 1 := by
  rw [wind_eq hs]
  exact um_smul_left (by rw [norm_inv]; exact hs.data.norm_q_inv_le) (bound_wind hs y)

lemma calm_jac {y} (hy : ‖(raw s).ω y‖ ≤ 1) :
    ‖jacobianWithin univ (raw s).b y‖ ≤ 1 := by
  have e (b : ℝ) : ‖q s‖⁻¹ * b ≤ 1 ↔ b ≤ ‖q s‖ := by
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (q_ne hs)), mul_one]
  rw [raw_vort, norm_smul, norm_inv, e] at hy
  rw [wind_eq hs, jacobianWithin_smul_left, norm_smul, norm_inv, e]
  exact calm_wind hs hy

lemma small_b {y} (hy : (chart s).Far 2 y) : ‖(raw s).b y‖ ≤ quiet := by
  rw [wind_eq hs, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (q_ne hs))]
  exact distant_wind hs hy

end

lemma StepPath.Runs.regularOn_b (h : r.Runs) :
    RegularOn (uncurry (r.track (fun s => (raw s).b))) arena :=
  Raw.regularOn_b times_open (tested_raw.regOn h) (fun _ ht => support_raw (h.ready ht))

open DeckChart
lemma far_disc {s} (hs : Scene.Plot s) {x} (hx : (chart (s 0)).Far 2 x)
    {p} (hp : WDisc x 1 p) :
    Disc fun z => (raw (s z)).b (p z) := by
  have hd : Disc (fun z => wind (s z) (p z)) :=
    (test hs).deformation.disc_far (far_weaken hx (by norm_num)) hp
  exact ((Disc.const (q (s 0))⁻¹).smul hd).congr fun z hz => by
    rw [wind_eq (hs.ready hz), plot_q hs hz]

lemma StepPath.Runs.far_jet (h : r.Runs) {t} (ht : t ∈ times) {x}
    (hx : (chart (r.atTime t)).Far 2 x) :
    JetBound (closedBall 0 waveWidth ×ˢ closedBall 0 1)
      (uncurry (r.track (fun s => (raw s).b))) (t, x) quiet := by
  refine (band (U := r.farSet 2) waveWidth_pos one_pos
    (fun _ _ hp _ _ => h.far_move hp.1 hp.2)
    (h.regularOn_b.ni.mono (fun _ hp => ⟨hp.1, trivial⟩))
    (fun _ hp => small_b (h.ready hp.1) hp.2) ?_).2 _ ⟨ht, hx⟩
  intro u y hy a v ha hv
  exact far_disc (h.plot hy.1 (.line u ha))
    (by simpa only [comp_apply, zero_smul, add_zero] using hy.2) (.line y hv)

end HarmonicTransfer.FoldingLayer.Dyn.Current

end

end OAI.MathematicalPhysics.NavierStokes
