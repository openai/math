module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half.Centers
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.One.ResetTame
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI
import OAI.MathematicalPhysics.NewtonianGravity.One.Guard
import OAI.MathematicalPhysics.NewtonianGravity.One.Inverse
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special

/-!
# Launch and signal

Transfer through the chart and apply the terminal theory.
Tameness and predictability via the formula kit, using here
the compact margins at references. This gives
* the estimates for `z` in ticket coordinates,
* the launch map,
* covariance under reset,
* the key comparison of the actual launch signal to
  the kit's expected signal, on the inverse-length scale.

Argument outline:
1. At seat and ticket near references, the kit parameters are
   tame, actual and synthetic differing on inverse-length scale.
   The effect of changing the pole is of this size even though
   the installing yaw angle needn't be bounded: after combining
   yaws, compare fixed spinors made with bounded yaw; the possibly
   big angle then acts only on the spinor deviation, by bounded
   linear map, with no discrepancy.
2. Thus kit limits on fibers are the same as at references;
   the stamp argument gives good limits. This supplies all guards
   and non-degeneracy for the kit formulas.
3. Thus the look is tame, we fall into the terminal domain and
   we can compose with dispatch maps. These compositions give
   the tame `z` with regular ticket Jacobian, and tame `launch`.
4. The same also applies at a reset call; label invariance
   and dispatch symmetry give the exact reset formulas.
5. Compare the signal from `launch` to baseline: first to the image,
   by composing with the terminal error estimate. Then the image
   is an emission with actual kit; toggling to synthetic changes
   this on inverse-length scale; this last emission is exactly the
   baseline by the chart identity.
6. For computation with ticket input, all the same margins.
   We just need the synthetic kit, look, and evaluation from the
   terminal theory. Also the reference ticket is cheap.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half

open Geographic NC Filter Topology
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord
open scoped HalfChartCache LaunchCache

set_option maxSynthPendingDepth 3

public section Tools

/-! ### Preparing for the long-flight estimates -/

@[expose] section

variable {P : Problem} {s : Side}

/-- Render §K output as middle coordinates in common units. -/
def render {κ : Type} {d : ℕ} [Fintype κ] (g : Gain) (p : K.Out κ d) :
    Middle κ d :=
  (Y.scale g.1 g.2 p.1.2, showRay g.2 p.1.1.ray)

section
variable (h : P.Half s)

def launch (x : Args P.D) := h.dispatch.launch (h.call x)

irreducible_def prediction (n : ℕ) (x : Args P.D) :=
  K.predict P.t P.m h.q.site s h.q.L n (h.launch x)

def clearance := h.q.u⁻¹

abbrev permit := h.dispatch.permit

abbrev Allowed (n : ℕ) (x : Args P.D) :=
  K.Allowed P.t P.m h.q.site s h.q.L n (h.launch x)
    h.permit.j h.permit.R h.permit.S h.permit.C h.clearance

end

variable {α : Type} (l : Filter α) (h : α → P.Half s) (g : α → Gr P.D.d)
    (x : α → Args P.D) (n : α → ℕ)

abbrev errorScale := fun i => (h i).q.L⁻¹

/-- The conclusions at launch proved in `ToK`: domain for §K, and estimates
through its straight prediction. -/
structure LaunchEstimates : Prop where
  allowed : ∀ᶠ i in l, (h i).Allowed (n i) (x i)
  front : ∀ᶠ i in l, 0 < ⟪axis _ 0, ((h i).prediction (n i) (x i)).1.1.n⟫
  reset : ∀ᶠ i in l, (h i).launch ((g i).resetView (x i)) =
    K.moveInput (g i).sigma (g i).R ((h i).launch (x i))
  launch : Tame 3 l (scale h) x (fun i => (h i).launch)
  error : Tame 3 l (scale h) x (fun i z =>
    render (h i).gain ((h i).prediction (n i) z) - (h i).straight ((h i).count (n i)) z)
    (errorScale h)
  duration : Tiny l (scale h) (fun i =>
    ((h i).prediction (n i) (x i)).2 - s.time ((g i).timeFactor * (h i).q.ownTime s / 2))

end

variable {P : Problem} {s : Side}

/-! ### Gains and display in common units -/

section
variable (h : P.Half s)

lemma gain_pos : h.gain.Pos := by
  cases s
  · exact ⟨zero_lt_one, zero_lt_one⟩
  · exact h.dep.song.step_pos _

private lemma next_L (q : P.Query) : q.next.L = q.gain.ratio * q.L := by
  have e := q.song.L_step (edge q.i)
  rw [src_edge, dst_edge] at e
  exact e

private lemma next_V (q : P.Query) : q.next.V = q.gain.2 * q.V := by
  have e := q.song.V_step (edge q.i)
  rw [src_edge, dst_edge] at e
  exact e

lemma L_eq : h.q.L = h.gain.ratio * h.dep.L := by
  cases s
  · simp [gain, dep, Gain.ratio]
  · have e := next_L h.q.prev
    rw [Query.prev_next] at e
    exact e

lemma V_eq : h.q.V = h.gain.2 * h.dep.V := by
  cases s
  · simp [gain, dep]
  · have e := next_V h.q.prev
    rw [Query.prev_next] at e
    exact e

private lemma convert_eq {κ : Type} {d : ℕ} [Fintype κ] {g : Gain}
    (hg : g.Pos) (out : K.Out κ d) :
    Train.convert g.2⁻¹ g.ratio out.1 = render g out := by
  have e : g.ratio * g.2⁻¹ ^ 2 = g.1 := by
    rw [Gain.ratio, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg.2.ne'), mul_one]
  rw [Train.convert, e, inv_inv]
  rfl

attribute [local irreducible] Train.report Train.convert in
lemma middle_eq (w : Setup P) (n : ℕ) (x : Args P.D) :
    h.middle n x = render h.gain (h.flight n x) := by
  have r := w.k.reports P.t P.m_pos h.dep.L_pos h.dep.V_pos P.D.hd
  rw [middle_def, endpoint_def, r.convert h.q.L_pos h.q.V_pos,
    h.L_eq, h.V_eq, mul_div_cancel_right₀ _ h.dep.L_pos.ne',
    mul_comm _ h.dep.V, ← div_div, div_self h.dep.V_pos.ne', one_div,
    convert_eq h.gain_pos]

end

/-! ### Tools on micro families -/

variable {α β : Type} {l : Filter α} {l' : Filter β}
    {h : α → P.Half s} {g : α → Gr P.D.d} {x : α → Args P.D} {n : α → ℕ}
    {p : β → α}

lemma Active.reindex (a : Active l h) (hp : Tendsto p l' l) :
    Active l' (h ∘ p) := ⟨a.query.comp hp, hp.eventually a.panel⟩

lemma CountNear.reindex (hc : CountNear l h g n) (hp : Tendsto p l' l) :
    CountNear l' (h ∘ p) (g ∘ p) (n ∘ p) :=
  Tiny.comp_tendsto hc hp

lemma Near.reindex (hx : Near l h g x) (hp : Tendsto p l' l) :
    Near l' (h ∘ p) (g ∘ p) (x ∘ p) :=
  ⟨hx.active.reindex hp, hp.eventually hx.mem, hx.tiny.comp_tendsto hp⟩

abbrev refs (h : α → P.Half s) (g : α → Gr P.D.d) :=
  fun i => (h i).ref (g i)

lemma Near.move (hx : Near l h g x) {y}
    (hy : Tiny l (scale h) (fun i => y i - x i)) :
    Near l h g y :=
  ⟨hx.active, hx.mem, hy.trans hx.tiny⟩

lemma Near.on_micro (hx : Near l h g x) :
    Near (micro l (scale h) x) (h ∘ Prod.fst) (g ∘ Prod.fst) Prod.snd :=
  (hx.reindex micro_fst).move tiny_micro

lemma Near.center (hx : Near l h g x) : Near l h g (refs h g) :=
  ⟨hx.active, hx.mem, by simp only [refs, sub_self]; exact Tiny.zero⟩

namespace Active
variable (a : Active l h)
include a

lemma above : Above l (design h) (scale h) := P.above_a.comp_tendsto a.query

lemma error_tiny : Tiny l (scale h) (errorScale h) := by
  have hq : Tiny P.queries Query.a (fun q => q.L⁻¹) := by growth [P.sep_a_L]
  exact hq.comp_tendsto a.query

lemma clearance_unit : ModUnit l (scale h) (fun i => (h i).clearance) := by
  have hq : ModUnit P.queries Query.a (fun q => q.u⁻¹) := by
    growth [P.sep_u_a, P.above_u.tendsto]
  exact hq.comp_tendsto a.query

lemma sound (w : Setup P) : ∀ᶠ i in l,
    Terminal.Sound (h i).q (h i).p s (h i).dispatch :=
  ((a.query.eventually (w.terminals s).sound).and a.panel).mono fun _ hi => hi.1 _ hi.2

lemma dep_tendsto : Tendsto (fun i => (h i).dep) l P.queries := by
  cases s
  · exact a.query
  · exact P.tendsto_prev.comp a.query

lemma gains :
    InCompact l (design h) (fun i => (h i).gain) {v | Gain.Pos v} := by
  cases s
  · refine ⟨fun _ => {(1, 1)}, fun _ => ⟨isCompact_singleton, ?_⟩,
      Eventually.of_forall fun _ => rfl⟩
    exact Set.singleton_subset_iff.mpr ⟨zero_lt_one, zero_lt_one⟩
  · exact P.gain_compact.comp_tendsto a.dep_tendsto

lemma permits (w : Setup P) :
    ∃ S : P.Outer → Set Permit, (∀ o, (S o).Finite) ∧
      ∀ᶠ i in l, (h i).permit ∈ S (design h i) := by
  obtain ⟨T, N, H⟩ := (w.terminals s).table
  refine ⟨fun o => T o '' Set.Iio (N o), fun o => (Set.finite_Iio _).image _, ?_⟩
  filter_upwards [a.query.eventually H, a.panel] with i ht hp
  exact ⟨_, (ht _ hp).1, (ht _ hp).2.symm⟩

lemma permit_bound (w : Setup P) (f : Permit → ℝ) :
    OuterBound l (design h) (fun i => f (h i).permit) := by
  obtain ⟨S, hs, hm⟩ := a.permits w
  exact OuterCompact.bound (s := fun _ => Set.univ)
    ⟨fun o => f '' S o,
      fun o => ⟨((hs o).image _).isCompact, Set.subset_univ _⟩,
      hm.mono fun _ hi => Set.mem_image_of_mem _ hi⟩

end Active

lemma Near.moderate_gr (hx : Near l h g x) : Moderate l (scale h) g := by
  apply OuterBound.moderate _ hx.active.above
  exact OuterCompact.bound (s := fun _ => Set.univ)
    ⟨fun _ => box _, fun _ => ⟨isCompact_closedBall .., Set.subset_univ _⟩, hx.mem⟩

lemma Near.moderate (hx : Near l h g x) (w : Setup P) :
    Moderate l (scale h) x := by
  have hr : Moderate l (scale h) (refs h g) :=
    (Moderate.const 0).prod (((Moderate.const 0).prod
      ((hx.moderate_gr.prod (Moderate.const 0)).prod (Moderate.const 0))).prod
      ((hx.active.ticket_bound w).moderate hx.active.above))
  simpa only [refs, sub_add_cancel] using hx.tiny.moderate.add hr

lemma gain_cheap (w : Setup P) {S : Late P.Outer α} (a : Aware S h) :
    Cheap S (fun i => (h i).gain) := by
  cases s
  · exact Cheap.one.pair Cheap.one
  · exact (w.legible a.toSeen.prev).gain

lemma Active.moderate_log (a : Active l h) :
    Moderate l (scale h) (fun i => Real.log (h i).q.L) := by
  have hm : Moderate P.queries Query.a (fun q => Real.log q.L) := by
    have hn : Moderate P.queries Query.a (fun q => (q.n : ℝ)) :=
      P.sep_n_u.subscale.trans P.sep_u_a.subscale
    simpa only [Query.L, Song.L, Real.log_pow] using hn.mul (Moderate.const (Real.log 2))
  exact hm.comp_tendsto a.query

end Tools

/-! ### Comparison -/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

variable {α : Type}

public section Comparison
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For book-keeping of $C^3$ comparisons with tiny error scale. -/
structure Compare (l : Filter α) (a ε : α → ℝ) (x : α → E) (f g : α → E → F) : Prop where
  baseline : Tame 3 l a x g
  error : Tame 3 l a x (fun i z => f i z - g i z) ε

namespace Compare

variable {l : Filter α} {a ε : α → ℝ} {x : α → E} {f g : α → E → F}

@[elab_without_expected_type]
lemma same (hf : Tame 3 l a x f) : Compare l a ε x f f :=
  ⟨hf, by simp only [sub_self]; exact Tame.zero⟩

@[elab_without_expected_type]
lemma prod {p q : α → E → G} (h : Compare l a ε x f g) (h' : Compare l a ε x p q) :
    Compare l a ε x (fun i z => (f i z, p i z)) (fun i z => (g i z, q i z)) :=
  ⟨h.baseline.prod h'.baseline, h.error.prod h'.error⟩

@[elab_without_expected_type]
lemma post (h : Compare l a ε x f g) {p : α → F → G}
    (hp : Tame 4 l a (fun i => g i (x i)) p) (hε : Tiny l a ε) :
    Compare l a ε x (fun i z => p i (f i z)) (fun i z => p i (g i z)) :=
  ⟨h.baseline.trans (hp.of_le (by decide)), h.baseline.trans_sub hp h.error hε⟩

private lemma mkLeft (h : Tame 3 l a x f)
    (he : Tame 3 l a x (fun i z => f i z - g i z) ε) (hε : Tiny l a ε) :
    Compare l a ε x f g :=
  ⟨(h.sub (he.unit hε.moderate)).congr (Eventually.of_forall fun _ => sub_sub_cancel ..), he⟩

lemma other (h : Compare l a ε x f g) (hε : Tiny l a ε) : Tame 3 l a x f :=
  ((h.error.unit hε.moderate).add h.baseline).congr
    (Eventually.of_forall fun _ => sub_add_cancel ..)

lemma congr (h : Compare l a ε x f g) {f' g'}
    (he : ∀ᶠ p in micro l a x, f p.1 p.2 = f' p.1 p.2 ∧ g p.1 p.2 = g' p.1 p.2) :
    Compare l a ε x f' g' :=
  ⟨h.baseline.congr (he.mono fun _ => And.right),
    h.error.congr (he.mono fun _ hi => congrArg₂ (· - ·) hi.1 hi.2)⟩

lemma tiny (h : Compare l a ε x f g) (hε : Tiny l a ε) :
    Tiny l a (fun i => f i (x i) - g i (x i)) :=
  hε.of_modLe h.error.modLe

end Compare
end Comparison

private lemma moderate_yaw (d : ℕ) (l : Filter α) (a u : α → ℝ) :
    Moderate l a (fun i => @Spinor.yaw d (u i)) := by
  have hc : Moderate l a (fun i => Real.cos (u i / 2)) :=
    ModLe.of_bound (Eventually.of_forall fun _ =>
      (Real.abs_cos_le_one _).trans (le_abs_self 1))
  have hs : Moderate l a (fun i => Real.sin (u i / 2)) :=
    ModLe.of_bound (Eventually.of_forall fun _ =>
      (Real.abs_sin_le_one _).trans (le_abs_self 1))
  exact (hc.smul (.const (1 : Spinor d →L[ℝ] Spinor d))).add
    (hs.smul (.const Spinor.halfTurnGen))

private lemma cheap_yaw {κ : Type} {S : Late κ α} (d : ℕ) {u} (hu : Cheap S u) :
    Cheap S (fun i => @Spinor.yaw d (u i)) := by
  unfold Spinor.yaw
  nc
  exact .const (by intro _ _; nc)

-- Keep heavy gauge and dispatch formulas folded while passing through kits.
attribute [local irreducible] Enc.y makeY showRay Kit.ray Kit.expect Train.request
attribute [local irreducible] Gr.resetBase Query.dispatch Query.signal Query.image Kit.emit

variable {P : Problem} {s : Side} {l : Filter α} {h : α → P.Half s}
    {g : α → Gr P.D.d} {x : α → Args P.D}

/-! ### Comparing kit inputs

At fixed seat and ticket, the synthetic kit and real kit agree
except for
* sticking-data error, estimated by the input theory,
* change of pole in the fixed spinor, controlled by the stamp.
-/

private lemma Active.ink (a : Active l h) (W : Setup P) :
    NCFixed l (design h) (fun i => (h i).stamp.ink) Ink.w := by
  filter_upwards [a.limits W] with u hu
  obtain ⟨_, _, _, _, ht, hv⟩ := hu
  exact ⟨_, ht.snd_nhds.fst_nhds, hv.ink.nc_w P.D.hd⟩

namespace Near
variable (r : Near l h g x) (W : Setup P)
include r W

public lemma tame_id : Tame 3 l (scale h) x (fun _ z => z) :=
  Tame.id (r.moderate W)

private lemma spinor :
    Compare l (scale h) (errorScale h) x
      (fun i z => ((h i).realKit z).w) (fun i z => ((h i).kit z).w) := by
  have hf := (r.active.ink W).tame (n := 1) r.active.above
  have hc := r.active.centered W
  have hd : ModLe l (scale h) (fun i => (h i).realInk - (h i).stamp.ink) (errorScale h) := by
    refine .of_bound (hc.mono ?_)
    intro i hi
    rw [← dist_eq_norm, dist_comm]
    exact hi.ink_dist.trans (le_abs_self _)
  have he := (hf.lip (r.active.error_tiny.of_modLe hd)).trans hd
  have hu := moderate_yaw P.D.d l (scale h) (fun i => (h i).p.angle s)
  constructor
  · have hb := (r.tame_id W).snd.fst.snd.snd
    exact ((Tame.const hf.moderate).add ((Tame.const hu).clm_apply hb)).congr
      ((micro_fst.eventually hc).mono fun _ hi => (hi.w _).symm)
  · refine (Tame.const_weight he).congr ?_
    filter_upwards [micro_fst.eventually hc] with i hi
    rw [hi.w, Centered.real_w, add_sub_add_right_eq_sub]

private lemma sticking :
    Compare l (scale h) (errorScale h) x
      (fun i z => ((h i).realKit z).y) (fun i z => ((h i).kit z).y) := by
  have t := W.input.tame (r.active.batch r.mem)
  have ht := (r.tame_id W).snd.fst
  have hd := r.tiny.snd.fst
  have hy := t.y.comp ht hd
  have he := t.y_err.comp ht hd
  exact Compare.mkLeft hy he r.active.error_tiny

private lemma kits :
    Compare l (scale h) (errorScale h) x (fun i => (h i).realKit) (fun i => (h i).kit) := by
  have t := r.tame_id W
  open Compare in
  exact (((same (Tame.const (.const P.m))).prod (r.sticking W)).prod
      ((same t.fst).prod ((same t.snd.fst.snd.fst.fst).prod (r.spinor W)))).prod
    (same t.snd.snd)

end Near

/-! ### Compact margins for the kit -/

@[expose] public section

/-- Fiber limit data. -/
structure Frame (u : Ultrafilter α) (h : α → P.Half s) (x : α → Args P.D) where
  b : Booth P
  k : Kit P
  v : Gain
  booth : ∀ᶠ i in u, (h i).booth = b
  kit : Tendsto (fun i => (h i).kit (x i)) u (𝓝 k)
  gain : Tendsto (fun i => (h i).gain) u (𝓝 v)
  good : k.Good s b
  pos : v.Pos

def expect (h : P.Half s) (x : Args P.D) := (h.kit x).expect h.booth

end

public lemma Near.frames (r : Near l h g x) (W : Setup P) :
    ∀ᶠ u in fibers l (design h), Nonempty (Frame u.2 h x) := by
  have ht := (r.center.kits W).baseline.tiny r.tiny
  filter_upwards [ht.fibers r.active.above, r.active.limits W, r.active.gains.fibers,
    fibers_eventually (design h) ((r.active.centered W).and r.mem)] with u ht hu hv hc
  obtain ⟨b, z, δ, hb, hz, hs⟩ := hu
  obtain ⟨v, hv, hg⟩ := hv
  obtain ⟨g₀, h₀, hf⟩ := compact_limit (isCompact_closedBall ..) (hc.mono fun _ => And.right)
  refine ⟨⟨b, _, v, hb, ?_, hg, hs.kit_good h₀, hv⟩⟩
  refine tendsto_of_sub_tendsto ht ((hs.kit_limit h₀ hz hf).congr' ?_)
  filter_upwards [hc, hb] with i hc hb
  rw [← hb]
  exact (hc.1.kit _).symm

namespace Frame

variable {u : Ultrafilter α} (f : Frame u h x)

private lemma apply {E : Type} [TopologicalSpace E] {p : Booth P → Kit P → E}
    (hp : ContinuousAt (p f.b) f.k) :
    Tendsto (fun i => p (h i).booth ((h i).kit (x i))) u (𝓝 (p f.b f.k)) :=
  (hp.tendsto.comp f.kit).congr' (f.booth.mono fun _ hi => by rw [← hi]; rfl)

private lemma look :
    Tendsto (fun i => (h i).look (x i)) u (𝓝 (f.k.look s f.b)) :=
  f.apply (p := Kit.look s) f.good.nc_look.continuousAt

public lemma baseline :
    Tendsto (fun i => (h i).expect (x i)) u (𝓝 (f.k.expect f.b)) :=
  f.apply (p := Kit.expect) f.good.nc_expect.continuousAt

public lemma mass : f.k.m = P.m :=
  tendsto_nhds_unique f.kit.fst_nhds.fst_nhds.fst_nhds tendsto_const_nhds

private lemma nc_show :
    NCAt (Function.uncurry showRay) (f.v.2, f.k.ray) := by
  unfold Function.uncurry
  nc [f.pos.2, f.good.front]

private lemma showEllipse :
    Tendsto (fun i => (h i).showEllipse (x i)) u (𝓝 (showRay f.v.2 f.k.ray)) := by
  simp only [kit_show]
  have t := f.nc_show.continuousAt.tendsto.comp
    (f.gain.snd_nhds.prodMk_nhds (f.good.nc_ray.continuousAt.tendsto.comp f.kit))
  exact t

end Frame

namespace Near

variable (r : Near l h g x) (W : Setup P)
include r W

public lemma kits_good :
    ∀ᶠ i in l, ((h i).kit (x i)).Good s (h i).booth := by
  refine (transfer (design h)).mp ((r.frames W).mono ?_)
  rintro u ⟨f⟩
  filter_upwards [f.booth, f.kit.eventually f.good.eventually] with i hb hk
  rw [hb]
  exact hk f.mass.symm

private lemma look_guard :
    NCGuard l (design h) (booths h) (fun i => (h i).kit (x i)) (Kit.look s) :=
  (r.frames W).mono fun _ ⟨f⟩ => ⟨_, _, f.booth, f.kit, f.good.nc_look⟩

public lemma show_tame :
    Tame 3 l (scale h) x (fun i => (h i).showEllipse) := by
  have kr : NCFixed l (design h) (fun i => (h i).kit (x i)) Kit.ray :=
    (r.frames W).mono fun _ ⟨f⟩ => ⟨_, f.kit, f.good.nc_ray⟩
  have sh : NCFixed l (design h) (fun i => ((h i).gain.2, ((h i).kit (x i)).ray))
      (Function.uncurry showRay) :=
    (r.frames W).mono fun _ ⟨f⟩ => ⟨_, f.gain.snd_nhds.prodMk_nhds
      (f.good.nc_ray.continuousAt.tendsto.comp f.kit), f.nc_show⟩
  have v := (r.active.gains.bound.moderate r.active.above).snd
  have tr := (r.kits W).baseline.trans (kr.tame r.active.above)
  exact (((Tame.const v).prod tr).trans (sh.tame r.active.above)).congr
    (Eventually.of_forall fun _ => (kit_show ..).symm)

public lemma unshow_tame :
    Tame 3 l (scale h) (fun i => ((x i).c.gr, (h i).showEllipse (x i)))
      (fun _ p => unshow p.1 p.2) := by
  have sh : NCFixed l (design h) (fun i => ((x i).c.gr, (h i).showEllipse (x i)))
      (Function.uncurry unshow) :=
    (r.frames W).mono fun _ ⟨f⟩ => ⟨_, f.kit.fst_nhds.snd_nhds.snd_nhds.fst_nhds.prodMk_nhds
      f.showEllipse, f.good.nc_unshow _⟩
  exact sh.tame r.active.above

/-! ### The call -/

private lemma look_tame : Tame 3 l (scale h) x (fun i => (h i).look) :=
  (r.kits W).baseline.trans ((r.look_guard W).tame r.active.above)

private lemma call_tame : Tame 3 l (scale h) x (fun i => (h i).call) :=
  have t := r.tame_id W
  t.fst.prod (t.snd.fst.prod (r.look_tame W))

private lemma call_near :
    Terminal.Near l (qs h) (panels h) s g (fun i => (h i).call (x i)) := by
  refine ⟨r.active.query, r.active.panel, (r.active.batch r.mem).box,
    ((r.center.call_tame W).tiny r.tiny).congr ?_⟩
  filter_upwards [r.active.centered W, r.mem] with i c hm
  rw [c.call hm]

private lemma bounds : Terminal.Bounds l (qs h) (panels h) s
    (fun i => (h i).dispatch) (fun i => (h i).call (x i)) :=
  (W.terminals s).bounds (r.call_near W)

public lemma call_good :
    ∀ᶠ i in l, (h i).call (x i) ∈ (h i).dispatch.good :=
  (r.bounds W).good

public lemma z_tame :
    Tame 3 l (scale h) x (fun i => (h i).z) :=
  ((r.call_tame W).trans (r.bounds W).z).congr
    (Eventually.of_forall fun _ => by rw [z_def])

public lemma launch_tame :
    Tame 3 l (scale h) x (fun i => (h i).launch) :=
  (r.call_tame W).trans (r.bounds W).launch

private lemma iso :
    ModIso l (scale h) (fun i => ((h i).kit (x i)).dlook s (h i).booth) :=
  .of_lim r.active.above ((r.frames W).mono fun _ ⟨f⟩ =>
    ⟨_, f.apply (p := Kit.dlook s) f.good.continuous_dlook, f.good.invertible⟩)

end Near

private lemma chain {A B C D E F : Type}
    [FastBox A] [FastBox B] [FastBox C] [FastBox D] [FastBox E] [FastBox F]
    {f : A × B → C} {a : A} {b : B}
    {g : D × E × C → F} {d : D} {e : E}
    (hf : AnalyticAt ℝ f (a, b)) (hg : AnalyticAt ℝ g (d, e, f (a, b))) :
    fderiv ℝ (fun t => g (d, e, f (a, t))) b =
      (fderiv ℝ (fun y => g (d, e, y)) (f (a, b))).comp
        (fderiv ℝ (fun t => f (a, t)) b) :=
  fderiv_comp (f := fun t => f (a, t)) (g := fun y => g (d, e, y)) b
    (hg.differentiableAt.comp (f := fun y => (d, e, y)) _ ((differentiableAt_const _).prodMk
      ((differentiableAt_const _).prodMk differentiableAt_id)))
    (hf.differentiableAt.comp _ ((differentiableAt_const _).prodMk differentiableAt_id))

private lemma dz_eq (h : P.Half s) (x : Args P.D)
    (hk : (h.kit x).Good s h.booth) (hz : AnalyticAt ℝ h.dispatch.z (h.call x)) :
    h.dz x = (h.dispatch.dz (h.call x)).comp ((h.kit x).dlook s h.booth) := by
  have t := chain (d := x.1) (e := x.2.1) (a := (h.kit x).1) (b := x.ticket)
    hk.nc_look.analyticAt hz
  simp only [dz, z_def]
  exact t

public lemma Near.dz_iso (r : Near l h g x) (W : Setup P) :
    ModIso l (scale h) (fun i => (h i).dz (x i)) := by
  refine ((r.bounds W).iso.comp (r.iso W)).congr ?_
  filter_upwards [r.active.sound W, r.call_good W, r.kits_good W] with i s c k
  exact (dz_eq _ _ k (s.at_good c).analytic_z).symm

/-! ### Resetting -/

private lemma tiny_zero {a} {E : Type} [SeminormedAddCommGroup E] {y : α → E} :
    Tiny l a y ↔ Tiny l a (fun i => y i - 0) := by
  simp only [sub_zero]

private lemma reset (h : P.Half s) (g : Gr P.D.d) (x : Args P.D)
    (hs : Terminal.Sound h.q h.p s h.dispatch) (r : g.Ready x.c.gr)
    (hc : h.call x ∈ h.dispatch.good) (hd : g.resetView (h.call x) ∈ h.dispatch.good) :
    h.z (g.resetView x) = h.z x ∧
    h.launch (g.resetView x) = K.moveInput g.sigma g.R (h.launch x) := by
  rw [z_def, z_def, launch, launch, h.reset_call x r]
  exact hs.reset g _ r.pos (h.r.reset_base r _) hc hd

public lemma Near.reset_and_exact (r : Near l h g x) (W : Setup P) :
    ∀ᶠ i in l, (h i).Exact (g i) (x i) ∧
      (h i).launch ((g i).resetView (x i)) =
        K.moveInput (g i).sigma (g i).R ((h i).launch (x i)) := by
  have visit : Seating.Visit l (qs h) (panels h) g (fun i => (x i).1)
      (fun i => (x i).2.1.1) (fun i => (x i).c) :=
    ⟨r.active.batch r.mem, tiny_zero.mpr r.tiny.fst,
      tiny_zero.mpr r.tiny.snd.fst.fst, r.tiny.snd.fst.snd⟩
  have hz : Tiny l (scale h) (fun i => g i - g i) := by
    simp only [sub_self]; exact .zero
  have v := visit.reset (f := g) hz
  have c : Terminal.Near l (qs h) (panels h) s (fun i => Gr.atZeta _ (g i).zeta)
      (fun i => (g i).resetView ((h i).call (x i))) :=
    ⟨v.query, v.panel, v.box, (tiny_zero.mp v.energy).prod
      (((tiny_zero.mp v.angular).prod v.seat).prod (r.call_near W).tiny.snd.snd)⟩
  filter_upwards [r.active.sound W, (visit.resets (f := g) hz).ready,
    r.call_good W, ((W.terminals s).bounds c).good, r.kits_good W] with i hs hr hc hd hk
  have t := reset _ _ (x i) hs hr hc hd
  exact ⟨⟨unshow_eq _ _ hk, hc, t.1⟩, t.2⟩

/-! ### Signal comparison -/

@[expose] public def signal (h : P.Half s) (x : Args P.D) := h.q.signal s (h.launch x)

namespace Near

variable (r : Near l h g x) (W : Setup P)
include r W

private lemma emit_guard :
    NCGuard l (design h) (booths h)
      (fun i => ((h i).kit (x i), (h i).look (x i)))
      (fun b => Function.uncurry (Kit.emit s b)) :=
  (r.frames W).mono fun _ ⟨f⟩ =>
    ⟨_, _, f.booth, f.kit.prodMk_nhds f.look, f.good.nc_emit⟩

/-- Isolated signal from launch agrees with the straight prediction
to inverse-length scale (order three). -/
public lemma signal_compare :
    Compare l (scale h) (errorScale h) x (fun i => (h i).signal) (fun i => (h i).expect) := by
  have et := ((r.kits W).prod (.same (r.look_tame W))).post
    ((r.emit_guard W).tame r.active.above) r.active.error_tiny
  have t : Compare l (scale h) (errorScale h) x
      (fun i z => (h i).q.image (h i).p s ((h i).call z)) (fun i => (h i).expect) :=
    et.congr ((r.on_micro.kits_good W).mono fun _ hk => ⟨real_emit .., hk.emit_eq⟩)
  have e := (r.call_tame W).trans (r.bounds W).error
  exact ⟨t.baseline, (e.add t.error).congr
    (Eventually.of_forall fun _ => sub_add_sub_cancel ..)⟩

end Near

/-! ### Computing -/

namespace Setup

variable (W : Setup P) {S : Late P.Outer α} (b : Aware S h)
include W b

private lemma free_booth : Free S (booths h) :=
  (W.legible b.toSeen).site.pair (W.back.flip b.toHeard)

private lemma cheap_stamp (a : Active S.l h) : Cheap S (stamps h) := by
  have hq := W.legible b.toSeen
  have ht := b.tip s
  have hj := (W.input.refs b a.panel).1
  have hs := ((b.mass.pair hq.y).pair (hq.vel s)).pair
    (((hj.pair ht.snd.snd.fst).pair ht.snd.fst).pair ht.fst.snd.snd)
  exact hs

public lemma cheap_ticket (a : Active S.l h) : Cheap S (fun i => (h i).ticket) := by
  have g : NCGuard S.l (design h) (booths h) (stamps h) (Stamp.ticket s) :=
    (a.limits W).mono fun _ ⟨_, _, _, hb, hx, hv⟩ => ⟨_, _, hb, hx, hv.nc_ticket⟩
  exact (g.cheap b.proj (W.free_booth b) (W.cheap_stamp b a)).congr
    ((a.centered W).mono fun _ c => c.ticket)

variable (r : Near S.l h g x) (hx : Cheap S x)
include r hx

/-- Compute the call from a cheap input, hence invoke terminal prediction. -/
public lemma compute :
    Cheap S (fun i => (h i).z (x i)) ∧ Cheap S (fun i => (h i).launch (x i)) ∧
      Free S (fun i => (h i).dispatch.badge) := by
  -- Angular level and seat = ((group, shape), β)
  have c := hx.snd.fst
  have hw : Cheap S (fun i => ((h i).kit (x i)).w) := by
    have uang : Cheap S (fun i => (h i).p.angle s) :=
      (b.tip s).snd.snd.fst.sub (b.tip .past).snd.snd.snd
    have β := (cheap_yaw _ uang).clm_apply c.snd.snd
    have w := (r.active.ink W).cheap b.proj (W.cheap_stamp b r.active).snd.fst
    exact (w.add β).congr ((r.active.centered W).mono fun _ c => (c.w _).symm)
  -- Compute sticking array by layout chart
  have hy : Cheap S (fun i => (h i).y (x i)) := by
    have ha := (P.sep_a_L.subscale.comp_tendsto b.query).trans b.toHere.subscale_L
    have d := r.tiny.snd.fst
    exact (W.layouts.fit.reindex b.query).cheap_encode (r.active.batch r.mem).box ha
      (W.legible b.toSeen).y (c.fst.pair c.snd.fst) (d.fst.prod d.snd.fst)
  -- Assemble kit and call
  have hk : Cheap S (fun i => (h i).kit (x i)) :=
    ((b.mass.pair hy).pair (hx.fst.pair (c.snd.fst.fst.pair hw))).pair hx.snd.snd
  have hl := (r.look_guard W).cheap b.proj (W.free_booth b) hk
  have p := (W.terminals s).predict b (r.call_near W) (hx.fst.pair (c.pair hl))
  simp only [z_def]
  exact ⟨p.2.1, p.2.2, p.1⟩

end Setup

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half
