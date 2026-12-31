module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Track
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMixedGround
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Basic
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Quarters and their readings

We work with a deck as before, now with a choir of quartets attached.
This gives us incident data of the sort needed for tracks. To apply
the crossing calculation we need also to know how the change in the
background looks on the rays. Its principal-symbol change is the
one that really matters: we identify it to first order and control
the remainder to arbitrary spacetime derivative order.
-/

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Beam Stabilization.Cross
open scoped Stabilization.Fixed
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-! ## Taylor remainder -/

section

private theorem square_rem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 0, ‖f x - f 0 - x • fderiv ℝ f 0 1‖ ≤ C * x ^ 2 := by
  obtain ⟨C, t, ht, h⟩ := (hf.fderiv_right (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r, hr, g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem ht (hf.eventually (by decide)))
  refine ⟨C, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with x hx
  let s : Set ℝ := Metric.closedBall 0 ‖x‖
  have z : (0 : ℝ) ∈ s := Metric.mem_closedBall_self (norm_nonneg _)
  have m : s ⊆ Metric.closedBall 0 r :=
    Metric.closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hx)
  have estimate (y) (hy : y ∈ s) : ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ (C : ℝ) * ‖x‖ := by
    rw [← dist_eq_norm]
    exact (h.dist_le_mul _ (g (m hy)).1 _ (g (m z)).1).trans
      (mul_le_mul_of_nonneg_left hy C.coe_nonneg)
  have a := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (show ContDiffAt ℝ 2 f y from (g (m hy)).2).differentiableAt (by decide)) estimate z
    (show x ∈ s from mem_closedBall_zero_iff.mpr le_rfl)
  rw [sub_zero, mul_assoc, ← sq, Real.norm_eq_abs, sq_abs] at a
  rwa [← map_smul, smul_eq_mul, mul_one]

private theorem gauge_square {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {f : ℝ → E} (h : p.CdAt 2 f 0) :
    ∃ C, ∀ᶠ x in 𝓝 0,
      p (f x - f 0 - x • p.mixG (fun _ => 1) f 0 {()}) (C * x ^ 2) := by
  let := h.strong.normed
  obtain ⟨C, g⟩ := square_rem h.cd
  refine ⟨C, ?_⟩
  filter_upwards [g, h.lifts] with x g e
  rw [h.strong.mixG_eq, mixD_singleton]
  have a := Gauge.Valid.Space.ball_iff.mpr g
  rwa [Gauge.Valid.Space.val_sub, Gauge.Valid.Space.val_sub,
    Function.comp_apply, Function.comp_apply, e, h.lifts.self_of_nhds] at a

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def onset (f : ℝ → Ground E) : Ground E :=
  mixMap₂ (fun _ => 1) f 0 {()}

private theorem cyclic_square [CompleteSpace E] {P : ℝ} {f : ℝ → Ground E} {k : ℕ}
    (h : Gauge.ofNorm.SmoothNear (Cyclic P k) 3 f 0) :
    (Cyclic P k).mem (onset f) ∧ ∃ C, ∀ᶠ x in 𝓝 0,
      Cyclic P k (f x - f 0 - x • onset f) (C * x ^ 2) := by
  have c := h.cdAt cyclic_strong (show 2 < 3 by decide)
  rw [onset, ← c.cyclic_mixG (by simp)]
  exact ⟨cyclic_strong.mixG_mem, gauge_square c⟩

variable [CompleteSpace E] [Zoom] [Early]
  {P : Hy ℝ} {f : Hy (ℝ → Ground E)}

theorem Roll.onset_bound (h : Roll P f) (k : ℕ) :
    onset f ≲g[subp, Cyclic P k] 1 :=
  std_mem_bound (h.period.map fun P => Cyclic P k) (h.std.map onset)
    ((h.smooth k 3).mono fun h => (cyclic_square h).1)

theorem Roll.taylor (h : Roll P f) {x : Hy ℝ} (hx : Ev (x ∈ bar)) (k : ℕ) :
    f (b * x) - f 0 - (b * x) • onset f ≲g[subp, Cyclic P k] b ^ 2 := by
  obtain ⟨C, sC, g⟩ := local_test (near_tick hx)
    (h.period.map₂ h.std fun P f C x =>
      Cyclic P k (f x - f 0 - x • onset f) (C * x ^ 2))
    ((h.smooth k 3).mono fun h => (cyclic_square h).2)
  exact ⟨_, g, by ugrow [hx.mono fun h => bar_abs h, sC.level_bound, mac_subp]⟩

end

/-! ## The stage -/

variable {d m : ℕ}

/-- Identification of a beam background with a deck. -/
structure Platform (c : Hy (Deck d)) (B : Hy BackgroundE) : Prop extends Station c where
  shop : Ev (c.h.shop = shopE 0.196)
  u : Ev (B.u = c.h.u.uncurry)
  p : Ev (B.p = (c.scene.env c.h.u).uncurry)

open Stabilization.Branching.EAlg.Reduced (psym)
open scoped ContDiff

private def clipped (γ : ℕ) (v : Ten ℝ) : Mat 4 4 := (clip γ).form.a (0, v)

section
variable [ClipAPI]

private theorem clipped_cd (γ : ℕ) : ContDiff ℝ ∞ (clipped γ) :=
  (ClipAPI.a_cd γ).comp (contDiff_const.prodMk contDiff_id)

private theorem clipped_eq {γ : ℕ} {v : Ten ℝ} (h : Safe γ v) :
    clipped γ =ᶠ[𝓝 v] psym := by
  filter_upwards [(ClipAPI.isOpen_safe γ).mem_nhds h] with y hy
  exact congrArg psym ((ClipAPI.clips γ).eq y hy)

end

private def light (c : Deck d) (x : ℝ) : Ground (Mat 4 4) :=
  fun t y => clipped c.γ (c.field x t y)

section
variable [ClipAPI] {c : Deck d} {B : BackgroundE}
  (h : Ready c.γ univ c.h.u)
  (u : B.u = c.h.u.uncurry)
include h u

private theorem symbol : (light c 0).uncurry = B.a := by
  funext y
  rw [BackgroundE.a, u]
  simp only [light, uncurry, Deck.field_zero]
  exact (clipped_eq (h _ _ trivial)).self_of_nhds

private theorem symbol_change :
    (onset (light c)).uncurry = delta B c.first := by
  funext y
  rw [uncurry, onset, mixMap₂, mixD_singleton, fderiv_apply_one_eq_deriv, delta, u]
  have p : HasDerivAt (fun x => (c.field x).uncurry y) (c.first.uncurry y) 0 := by
    have f := ((hasDerivAt_const (0 : ℝ) (c.h.u.uncurry y)).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (c.first.uncurry y))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (c.second.uncurry y))
    simpa using! f
  have e := (((clipped_cd c.γ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    _ p).deriv
  rw [Deck.field_zero, (clipped_eq (show Safe c.γ (c.h.u.uncurry y) from
    h _ _ trivial)).fderiv_eq] at e
  exact e

private theorem frozen (p : B.p = (c.scene.env c.h.u).uncurry) :
    (op c.γ c.h).uncurry = B.L := by
  funext y
  have m := ClipAPI.match_ready (s := c.scene) h (fun _ _ => trivial)
  rw [op, uncurry, m.lc (h _ _ trivial), BackgroundE.L, p, u, ← uncurry_j2]
  rfl

end

theorem Roll.approach {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Zoom] [Early]
    {P : Hy ℝ} {f : Hy (ℝ → Ground E)} (h : Roll P f) {x : Hy ℝ} (hx : Ev (x ∈ bar)) :
    Cycle subp r P (f (b * x) - f 0) :=
  cycle fun k => (h.diff_at k hx).trans (by ugrow [Fixed.r_eq])

namespace Platform

variable {c : Hy (Deck d)} {B : Hy BackgroundE} (g : Platform c B)
include g

private theorem ready : Ev (Ready c.γ univ c.h.u) :=
  (g.base _ le_rfl).mono fun h => h.1.firm.ready

theorem inner : Ev (∀ t, c.h.shop.inner t = ballE 0.130) := by
  filter_upwards [g.shop] with _ e t
  rw [e]
  rfl

variable [ClipAPI]

theorem freeze : Ev ((op c.γ c.h).uncurry = B.L) :=
  filter_all _ => frozen ¡g.ready ¡g.u ¡g.p

variable [Trim.API]

private theorem quiet :
    Ev (∀ δ y, torRadF (sp y) < 0.130 → (op c.γ (c.cell δ)).uncurry y = B.L y) := by
  filter_upwards [g.inner, g.freeze, g.base _ le_rfl, g.field_change 0]
    with _ i e a h δ y hy
  rw [← e]
  exact congrArg c.D.form.lin (Src.same_state a.1.firm (h δ).1.safe
    (show sp y ∈ c.h.shop.inner (y 0) by rw [i]; exact hy))

variable [Zoom] [Early] {x : Hy ℝ}

private theorem principal (hx : Ev (x ∈ bar)) (y : Hy (V 4)) :
    AllJetAt subp 1 (x • delta B c.first) y ∧
    AllJetAt subp (r ^ 2)
      (fun z => ((op c.γ (c.cell (b * x))).uncurry z).a - B.a z -
        r • (x • delta B c.first) z) y := by
  have e := g.u
  have hl : Roll c.P (light c) :=
    g.field.pointwise (g.std.map fun c => clipped c.γ) (.of_forall (clipped_cd _))
  have cx : x ≲[subp] 1 := by ugrow [hx.mono fun h => bar_abs h]
  have m : Mild c.P (x • onset (light c)) := cycle fun k =>
    ((cyclic_evValid ..).smul cx (hl.onset_bound k)).trans (by ugrow [])
  constructor
  · apply (m.jet y).congr
    filter_upwards [g.ready, e] with _ h u
    rw [← symbol_change h u]
    exact Filter.EventuallyEq.refl _ _
  · have m : Cycle subp (r ^ 2) c.P
        (light c (b * x) - light c 0 - (b * x) • onset (light c)) :=
      cycle fun k => (hl.taylor hx k).trans (by ugrow [Fixed.r_eq])
    apply (m.jet y).congr
    filter_upwards [g.ready, e, Fixed.r_eq] with _ h u v
    rw [← symbol h u, ← symbol_change h u, v, mul_smul]
    exact Filter.EventuallyEq.refl _ _

theorem tune [Taylor.API] (hx : Ev (x ∈ bar)) :
    Tune B c.γ c.P c.h (c.cell (b * x)) (x • delta B c.first) := by
  have n := g.point hx
  refine ⟨g.base_point, n, g.inner, ⟨n.mild_lc, ?_, fun _ => (g.principal hx _).2,
    fun _ => (g.principal hx _).1, ?_⟩, ?_, g.freeze, g.quiet.mono fun h y _ => h _ y⟩
  · intro y _
    have v : Roll c.P (fun δ => op c.γ (c.cell δ)) := g.lc
    have m := (v.approach hx).jet y
    simp only [Deck.cell_zero] at m
    exact m.congr (g.freeze.mono (by intro _ e; rw [← e]; exact Filter.EventuallyEq.refl _ _))
  · filter_upwards [g.quiet] with _ h y p q
    apply h
    rw [torRadF_eq (mem_cube_of_radF (le_of_lt (lt_trans (by norm_num) p)))]
    exact q
  · intro y _
    have m := (g.field.approach hx).bound y
    simp only [Deck.field_zero] at m
    refine (Budget.Bound.of_abs_le ?_).trans m
    filter_upwards [g.u] with _ e
    rw [e]
    exact le_rfl

end Platform

/-! ## Quartets -/

structure Concert [Zoom] (c : Hy (Deck d)) (B : Hy BackgroundE)
    (q : Hy (Choir m)) : Prop extends Platform c B where
  sounding : Sounding B c.P q

namespace Concert

variable [Zoom] {c : Hy (Deck d)} {B : Hy BackgroundE} {q : Hy (Choir m)}
  (g : Concert c B q)
include g

theorem line (i : Fin 4) (a : Fin m) : Rhythm c.P (fun _ => q.w i a) := by
  refine .const (A := 1) .rfl fun k => ?_
  have p := g.sounding.prepared i a
  refine ((GBound.iso_univ_of_jet (p.slope k)).trans (.of_abs_le ?_)).map ?_
  · filter_upwards [Fixed.r_eq] with _ e
    rw [e, one_mul]
  · exact filter_all _ => fun _ h =>
      ⟨⟨¡p.faint.fast.space, ¡p.faint.fast.time⟩, h⟩

theorem lead (j : Fin 4 → Fin m) : Lead c (q.waves j) := by
  refine ⟨ev_each fun i => ev_each fun l => ?_, fun i => g.line i (j i)⟩
  filter_upwards [g.sounding.active.arranged, g.inner,
    (g.sounding.prepared i (j i)).hard, (g.sounding.prepared l (j l)).hard]
    with _ a e u v ne t x hx
  rw [e] at hx
  by_cases hi : tx t x ∉ q.stage.hard i (j i)
  · exact .inl (Shop.Torus.j2_of_blank (u _ hi))
  refine .inr (Shop.Torus.j2_of_blank (v _ fun h => ?_))
  have h := (a.clash ne (not_not.mp hi) h).2
  rw [sp_tx] at h
  exact not_lt_of_ge (le_of_lt (lt_trans (show torRadF x < 0.130 from hx) (by norm_num))) h

variable [Early] [Trim.API]

theorem tracks {x : Hy ℝ} (hx : Ev (x ∈ bar)) (i : Fin d) :
    Tracks c.P (c.chime 0 i) (c.chime (b * x) i) := by
  have v : Mild c.P (c.chime 0 i) := cycle (g.z_base _)
  have f : Cycle subp b c.P (c.chime (b * x) i - c.chime 0 i) :=
    cycle fun k => g.z_close _ k hx
  exact ⟨v, ((f.mono b_small.bound).add v).congr (.of_forall (sub_add_cancel ..)),
    fun y => (f.bound y).trans (by ugrow [Fixed.r_eq])⟩

variable [Taylor.API] [ClipAPI] [Cross.API]

theorem quiet (i : Fin 4) (a : Fin m) (k : ℕ) (y : Hy (V 4))
    (h : Ev (0.1275 < torRadF (sp y))) :
    jnorm k (c.D.deval c.scene c.h.u (q.w i a)).uncurry y ≺₀[poly] 1 :=
  .inr (Fixed.all_powers.mpr fun _ =>
    (Cross.API.residual g.sounding g.base_point g.freeze i a y (h.mono fun h => h.le) _ k).bound)

theorem reading [RegAPI] [Micro.TorBoxAPI]
    {x : Hy ℝ} (hx : Ev (x ∈ bar)) (j : Fin 4 → Fin m) :
    Reading B q (x • delta B c.first) (c.chime 0) j (c.voice (b * x) (q.waves j)) :=
  Cross.API.compute g.sounding (g.tune hx) (g.tracks hx)
    (acoustic g.toStation (g.lead j) hx)

end Concert

/-! ## Linearity of the phase reading

We identify the phase reading along any of our axes from the
readings on the center basis.
-/

open MeasureTheory

@[expose] def Deck.play (c : Deck d) (v : V d) : Deck d := { c with v }

theorem Concert.play [Zoom] {c : Hy (Deck d)} {B : Hy BackgroundE} {q : Hy (Choir m)}
    (g : Concert c B q) {v : Hy (V d)} (sv : Std 2 v) :
    Concert (c.play v) B q :=
  ⟨⟨⟨g.std.map₂ sv Deck.play, g.base⟩, g.shop, g.u, g.p⟩, g.sounding⟩

@[expose] def Deck.lin (c : Deck d) (i : Fin d) : U :=
  (c.play (Pi.single i 1)).first

@[expose] def note (B : BackgroundE) (q : Choir m) (lin : Fin d → U) (a : Fin m) : V d :=
  fun i => q.Y B (delta B (lin i)) a

section

private def variation (c : Deck d) (B : BackgroundE) :
    V d →ₗ[ℝ] V 4 → Mat 4 4 where
  toFun v := delta B (c.t.Y c.γ c.P c.h v)
  map_add' u v := by
    rw [map_add]; exact funext fun y => map_add (fderiv ℝ psym (B.u y)) _ _
  map_smul' x v := by
    rw [map_smul]; exact funext fun y => map_smul (fderiv ℝ psym (B.u y)) _ _

private def weigh (B : BackgroundE) (l : Lane) (t : ℝ) :
    (V 4 → Mat 4 4) →ₗ[ℝ] ℝ where
  toFun Δ := B.Y l Δ t
  map_add' u v := by
    simp only [BackgroundE.Y, bil, Pi.add_apply, Matrix.add_mulVec, dotProduct_add]
    ring
  map_smul' x v := by
    simp only [BackgroundE.Y, bil, Pi.smul_apply, Matrix.smul_mulVec,
      dotProduct_smul, RingHom.id_apply, smul_eq_mul]
    ring

variable {c : Deck d} {B : BackgroundE}

private theorem lane_sum {l : Lane}
    (h : ∀ i, IntervalIntegrable (B.Y l (delta B (c.lin i))) volume l.gate₂ l.event)
    (x : ℝ) :
    radialY B l (x • delta B c.first) =
      x * ∑ i, radialY B l (delta B (c.lin i)) * c.v i := by
  have base : c.v = ∑ i, c.v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have expand (t) :
      B.Y l (x • delta B c.first) t =
        x * ∑ i, c.v i * B.Y l (delta B (c.lin i)) t := by
    change weigh B l t (x • variation c B c.v) = _
    conv_lhs => rw [base, map_sum, map_smul, map_sum]
    simp_rw [map_smul]
    rfl
  unfold radialY
  simp_rw [expand]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  · exact fun i _ => (h i).const_mul _

end

open scoped Matrix

section
variable [Zoom] [Early] {B : Hy BackgroundE}

private theorem continuous_lane {l : Hy Lane} (h : Base B l)
    {Δ : Hy (V 4 → Mat 4 4)} (hd : OnTube l 1 Δ) :
    Ev (IntervalIntegrable (B.Y l Δ) volume l.gate₂ l.event) := by
  have f : Ev (∀ t ∈ l.interval, ContinuousAt (B.Y l Δ) t) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.Y_jet hd ht 1).cd.mono fun h => h.continuousAt
  filter_upwards [f, h.order, h.event_mem] with _ g ⟨a, b, c, d⟩ e
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (c.trans d).le]
  exact fun t ht => (g t ⟨(a.trans b).trans_le ht.1, ht.2.trans_lt e.2⟩).continuousWithinAt

variable [ClipAPI] [Trim.API] {c : Hy (Deck d)} {q : Hy (Choir m)}

private theorem lane (g : Concert c B q) {l : Hy Lane} (h : Base B l) :
    Ev (∀ x : ℝ, radialY B l (x • delta B c.first) =
      x * ∑ i, radialY B l (delta B (c.lin i)) * c.v i) := by
  have z : Ev (∀ i, IntervalIntegrable (B.Y l (delta B (c.lin i))) volume l.gate₂ l.event) := by
    refine ev_each fun i => continuous_lane h (fun y _ => ?_)
    have p := g.play (Std.const (Pi.single i (1 : ℝ)))
    have t := (p.toPlatform.principal (x := 1) (.of_forall (by intro; constructor <;> norm_num)) y).1
    simp only [one_smul] at t
    exact t
  exact z.mono fun h => lane_sum h

theorem Concert.phase (g : Concert c B q) (a : Fin m) :
    Ev (∀ x : ℝ, q.Y B (x • delta B c.first) a =
      x * (note B q c.lin a ⬝ᵥ c.v)) := by
  have h := ev_each (fun i => lane g (g.sounding.active.base i a))
  filter_upwards [h] with _ h x
  simp_rw [dotProduct, note, Choir.Y, h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_mul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots
