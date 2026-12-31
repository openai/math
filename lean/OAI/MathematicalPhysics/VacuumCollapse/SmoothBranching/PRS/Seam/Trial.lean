module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Boat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Coil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Trial secants through gas transform and radial update

PRS I.D. Secant estimates for trial metrics. The bulk input is tested
at synchronized times (including, to undo the shear, at times depending
on the radial coordinate). At this level we need radial observations
to be synchronized too; integration in radius lets us remove that
requirement. The backwards ODE for the horizon is treated by
`Lens.BackHyp`, after which we can use the gas transform (`Fleet.API`).

* `Stern.sails`, `Stern.geo`: properties of trial metrics and gas in
  each window.
* Radial integration: `Cord.roll`. This gives the bulk update
  `Cord.output` and also `Cord.pulse` (all fields in raw coordinates).
* `Cord.Spun`: hypotheses through execution on one ordinary input;
  see `Stern.spun`. Causality from the shear via `Cord.Coincide`.
* `Stern.lit_roll` etc.: for good secant panels, control through the
  radial integration. Gives compactness because secant tests allow
  varying the observations (both time and space) slightly across lanes.
* `Boat.model_works`: this gives everything but the mode test for
  pacing the paired cap model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open scoped FilterAll RealArith

open Ultra

open Sphere Pace Sphere.Adia Finish
open scoped FastInstances.Normed Swift

/-! ## Primitives -/

theorem tinyInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → E)} {a b : Hy ℝ} {t}
    (ha : a ⇢ t) (hb : b ⇢ t)
    (h : ∀ x : Hy ℝ, x ⇢ t → Ev (x ∈ uIcc a b) → ‖f x‖ ≲ 1) :
    (∫ x in a..b, f x) ⇢ 0 := by
  have h' (x : Hy ℝ) (hx : Ev (x ∈ uIcc a b)) : ‖f x‖ ≲ 1 := by
    obtain ⟨u, hu, hx'⟩ := ha.uIccS hb hx
    rw [uIcc_self, mem_singleton_iff] at hu
    subst u
    exact h x hx' hx
  have e := boundInt (f := f) h'
  simp only [one_mul] at e
  exact (e.trans_strict (hb.diffV ha).tinyS).zeroV

/-- Integrating lets us perturb the endpoint independently in the lanes. -/
theorem lit_prim {p : Fan} {f : Hy (Tri → Bool → ℝ → ℝ)} {g : ℝ → ℝ}
    (hf : ∀ (i : Tri) (j : Bool), Ev (Continuous (f i j)))
    (hg : Continuous g)
    (h : ∀ (t) (x : Hy ℝ), x ⇢ t → p.Lit (g t) (fun i j => f i j x))
    {y : Hy (Tri → ℝ)} {u} (hy : ∀ i : Tri, y i ⇢ u) :
    p.Lit (prim g u) (fun i j => prim (f i j) (y i)) := by
  have lit := Fan.Lit.integral (f := f) (a := 1) (b := u)
    (fun i j => filter_all _ => (¡(hf i j)).intervalIntegrable _ _) hg.continuousOn
    (fun t _ x _ hx => h t x hx)
  have tiny : p.Lit 0 (fun i j => ∫ t in u..(y i), f i j t) := by
    refine ⟨?_, Fan.Beam.of_tiny ?_⟩
    · exact fun i j => tinyInt (.const _) (hy i) (fun x hx _ => ((h _ x hx).lim i j).bV)
    intro i
    have l := tinyInt (f := fun t => sec (p.d i) (f i true t) (f i false t))
      (.const _) (hy i) (fun x hx _ => (h _ x hx).beam.b i)
    exact l.congr (filter_all _ => sec_integral _
      ((¡(hf i true)).intervalIntegrable _ _) ((¡(hf i false)).intervalIntegrable _ _))
  apply (lit.add tiny).conv (add_zero _)
  exact fun i j => filter_all _ => intervalIntegral.integral_add_adjacent_intervals
    ((¡(hf i j)).intervalIntegrable _ _) ((¡(hf i j)).intervalIntegrable _ _)

namespace Stern
variable (B : Stern) {P : Panel B.scene}

lemma lit_χ (h : B.eye.Fits P) {t x : Hy ℝ} (ht : t ≲ 1) {v} (hx : x ⇢ v) :
    P.Lit ((B.camp P.a).χ 0 v)
      (fun i j => (B.cord (P.u i j)).χ (P.s i + t) x) := by
  have e : B.D * max (x-1) 0 ⇢ B.D * max (v-1) 0 :=
    hx.map (continuous_const.mul ((continuous_id.sub continuous_const).max
      continuous_const)).continuousAt
  have l := (B.plays_bulk h _ (ht.sub e.bS)).evalC
    (hx.map B.deck.continuous_clamp.continuousAt)
  have k : P.Lit (B.deck.taper v) (fun _ _ => B.deck.taper x) :=
    .flat (fun _ => hx.map B.deck.continuous_taper.continuousAt)
  apply (k.mul l).conv (by rw [Cord.χ, B.camp_bulk P.mem])
  intro i j
  exact filter_all _ => by rw [Cord.χ, shear, add_sub_assoc]

lemma lit_k (h : B.eye.Fits P) {t : Hy ℝ} (ht : t ≲ 1)
    {x : Hy (Tri → ℝ)} {v} (hx : ∀ i : Tri, x i ⇢ v) :
    P.Lit ((B.camp P.a).k 0 v)
      (fun i j => (B.cord (P.u i j)).k (P.s i + t) (x i)) := by
  have l := lit_prim (f := fun i j => (B.cord (P.u i j)).χ (P.s i + t))
    (fun i j => filter_all _ => (¡(B.input (P.mark i j).good)).chi_s _)
    ((B.camp_input P.mem).chi_s 0) (fun _ _ e => B.lit_χ h ht e) hx
  rw [Cord.k, B.camp_port_k P.mem]
  have a := (B.plays_k h t ht).add l
  exact a

lemma lit_m (h : B.eye.Fits P) {t : Hy ℝ} (ht : t ≲ 1)
    {x : Hy (Tri → ℝ)} {v} (hx : ∀ i : Tri, x i ⇢ v) :
    P.Lit ((B.camp P.a).m 0 v)
      (fun i j => (B.cord (P.u i j)).m (P.s i + t) (x i)) := by
  have l := lit_prim (f := fun i j => (B.cord (P.u i j)).k (P.s i + t))
    (fun i j => filter_all _ => (¡(B.input (P.mark i j).good)).k_s _)
    ((B.camp_input P.mem).k_s 0)
    (fun _ y e => B.lit_k h ht (x := fun _ => y) (fun _ => e)) hx
  exact l

lemma plays_coef :
    B.eye.Plays (fun p => (B.cord p).coef) (fun a => (B.S a).r.q 0 / (B.S a).h) := by
  intro Q h t ht
  beta_reduce
  rw [← B.camp_coef Q.mem 0]
  exact B.lit_m h ht (x := fun _ => 0) (fun _ => .const _)

/-- Backward determination of horizon height. -/
lemma back_h :
    B.eye.BackHyp
      (fun p => (B.cord p).coef) (fun a => (B.S a).r.q 0 / (B.S a).h)
      (fun p => (B.cord p).port.q) (fun a => (B.S a).r.q 0)
      (fun p => (B.cord p).h) :=
  B.plays_q.backHyp B.c_pos B.plays_coef (fun _ => B.ratio)
    (fun _ hp => filter_all _ => (¡(B.input hp)).port_q)
    (fun _ hp => filter_all _ => (¡(B.input hp)).coef)

lemma glows_h :
    B.eye.Glows (fun p => (B.cord p).h) (fun a => (B.S a).h) := by
  have k := B.back_h.glows
  simp only [inv_div, smul_eq_mul, div_mul_cancel₀ _ (Shore.q_seam _).ne'] at k
  exact k

lemma plays_hd :
    B.eye.Plays (fun p => (B.cord p).hd) (fun _ => 0) := by
  intro Q h t ht
  have k := ((B.plays_coef h t ht).mul (B.glows_h.plays h t ht)).sub (B.plays_q h t ht)
  rw [div_mul_cancel₀ _ (B.S Q.a).h_pos.ne', sub_self] at k
  exact k

lemma lit_q (h : B.eye.Fits P) {t : Hy ℝ} (ht : t ≲ 1)
    {x : Hy (Tri → ℝ)} {v} (hx : ∀ i : Tri, x i ⇢ v) :
    P.Lit ((B.camp P.a).q 0 v)
      (fun i j => (B.cord (P.u i j)).q (P.s i + t) (x i)) := by
  rw [Cord.q, B.camp_port_q P.mem, B.camp_h P.mem]
  have l := (B.plays_q h t ht).sub ((B.glows_h.plays h t ht).mul (B.lit_m h ht hx))
  exact l

/-! ## On single trials -/

variable {p : Hy B.Path} {s : Hy ℝ} {a : ℝ}

lemma height (m : B.scene.Mark p s a) : (B.cord p).h s ⇢ (B.S a).h :=
  B.glows_h.plays.lim m

lemma y_lim (m : B.scene.Mark p s a) {x : Hy ℝ} {v} (hx : x ⇢ v) :
    (B.cord p).y s x ⇢ (B.S a).y v :=
  (B.height m).mul (hx.sub (.const _))

lemma x_lim (m : B.scene.Mark p s a) {y : Hy ℝ} {t} (hy : y ⇢ t) :
    (B.cord p).x s y ⇢ (B.S a).x t :=
  (Near.const _).add (hy.div (B.height m) (B.S a).h_pos.ne')

lemma camp_lim (m : B.scene.Mark p s a) {x : Hy ℝ} {v} (hx : x ⇢ v) :
    (B.cord p).q s x ⇢ (B.camp a).q 0 v ∧
    (B.cord p).k s x ⇢ (B.camp a).k 0 v ∧
    (B.cord p).χ s x ⇢ (B.camp a).χ 0 v := by
  -- Degenerate panel at this mark (even though we aren't comparing paths).
  obtain ⟨_, _, _, k⟩ := B.eye.single m
  rw [show @s = fun [UIdx] => s+0 by simp]
  exact ⟨(B.lit_q k Bound.zero (x := fun _ => x) (fun _ => hx)).lim 0 true,
    (B.lit_k k Bound.zero (x := fun _ => x) (fun _ => hx)).lim 0 true,
    (B.lit_χ k Bound.zero hx).lim 0 true⟩

lemma coords_lim (m : B.scene.Mark p s a) {y : Hy ℝ} {t} (hy : y ⇢ t) :
    coords (B.cord p).pot (s, y) ⇢ coords (B.camp a).pot (0, t) := by
  have x := B.x_lim m hy
  rw [← B.camp_x m.mem 0] at x
  have h := B.height m
  rw [← B.camp_h m.mem 0] at h
  obtain ⟨q, k, c⟩ := B.camp_lim m x
  have ky := c.div h (by rw [B.camp_h m.mem]; exact (B.S a).h_pos.ne')
  have l := q.prodMk (k.prodMk ky)
  exact l

lemma ready (hp : B.scene.good p) : Ev ((B.cord p).Ready B.n) := by
  have low := B.back_h.coef.lower_real B.back_h.ratio hp
  have pos := B.glows_h.plays.lower_real (fun a _ => (B.S a).half) hp
  obtain ⟨K, -, e⟩ := uniformizeBound
    (fun v : ℝ × ℝ => v.2 ∈ Icc (B.deck.left-1) (B.deck.right+1))
    (fun v => max |(B.cord p).k v.1 v.2| |(B.cord p).χ v.1 v.2 / (B.cord p).h v.1|)
    (fun _ => 1) (by
      intro v hv
      obtain ⟨a, m⟩ := Scene.cover hp v.1
      obtain ⟨x, -, hx⟩ := (Near.const _).rectS (.const _) hv
      obtain ⟨-, k, χ⟩ := B.camp_lim m hx
      exact (k.norm.max ((χ.div (B.height m) (B.S a).h_pos.ne').norm)).bS)
  simp only [abs_one, mul_one] at e
  filter_upwards [B.input hp, low, pos, B.back_h.result _ hp, e] with _ g l h r b
  refine ⟨g, ⟨_, mul_pos zero_lt_two B.c_pos, l⟩, r,
    fun s => lt_of_lt_of_le (by norm_num) (h s), K, fun s u hu => ?_⟩
  exact max_le_iff.mp ((le_abs_self _).trans (b (s, u) hu))

lemma camp_ready (ha : a ∈ span) : (B.camp a).Ready B.n :=
  ev_const.mp (B.ready (B.base.still_mark ha 0).good)

lemma steep (hp : B.scene.good p) : Ev (Steep B.deck B.D (B.cord p).drift) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hu => ?_
  obtain ⟨a, m⟩ := Scene.cover hp t
  obtain ⟨v, hv, e⟩ := (Near.const _).rectS (.const _) hx
  have gt := B.steep_at m.mem hv ((Near.const _).le e hu)
  have q := (B.camp_lim m e).1
  rw [B.camp_q m.mem _ hv] at q
  have l := ((q.sub ((B.plays_hd.lim m).mul (e.sub (.const 1)))).div
    (B.height m) (B.S a).h_pos.ne')
  rw [zero_mul, sub_zero] at l
  have g := (Near.const 1).ev_lt ((Near.const B.D).mul l) gt
  filter_upwards [g, B.ready hp] with _ h r
  rw [Drift.speed, r.drift_q]
  exact h

/-! ## Gas -/

lemma freezes (m : B.scene.Mark p s a) :
    Fleet.Freezes (B.cord p).drift s (B.S a) (B.camp a).pot where
  h t ht := ⟨B.height (Base.move m ht), B.plays_hd.lim (Base.move m ht)⟩
  pot := by
    rintro ⟨t, v⟩ y hy
    rw [B.camp_stationary m.mem]
    exact B.coords_lim (Base.move m hy.fst.bS) hy.snd
  feed := B.works.profile B.i m
  marked u z hu := B.works.marked B.i (Base.move m hu) z

def fleet : Fleet B.Path where
  deck := B.deck
  shore := B.S
  ext u := (B.camp u).pot
  drift z := (B.cord z).drift

lemma ambient {x v} (h : Fleet.Ambient B.deck x v) : v ∈ B.deck.J :=
  (h.lim 0).closed B.deck.compact.isClosed (h.inDeck 0)

lemma sound : B.fleet.Sound B.eye where
  cost := B.cheap
  ref u hu := ⟨B.safe hu, (B.camp_ready hu).good, B.camp_stationary hu,
    fun s _ => B.camp_pot hu s⟩
  nice _ h := filter_all _ => (¡(B.ready h)).nice
  freeze := by intro _ _ _ m; exact B.freezes m
  h := B.glows_h.plays
  hd := B.plays_hd
  pot := by
    intro Q h t ht x v hx
    have hv := B.ambient hx
    refine ⟨(B.lit_q h ht hx.lim).conv (B.camp_q Q.mem _ hv) ?_,
      (B.lit_k h ht hx.lim).conv (B.camp_k Q.mem _ hv) ?_⟩
    · exact fun i j => filter_all _ => ((¡(B.ready (Q.mark i j).good)).drift_q _ _).symm
    · exact fun i j => filter_all _ => ((¡(B.ready (Q.mark i j).good)).drift_k _ _).symm
  feed := B.works.feed B.i

variable [Fleet.API]

theorem sails : B.fleet.Sails B.eye := Fleet.API.sail B.sound

theorem flows (hp : B.scene.good p) : Ev ((B.cord p).Flows B.n) :=
  filter_all _ => ⟨¡(B.ready hp), B.D_pos, ¡(B.steep hp), ¡(B.sails.arrival hp)⟩

lemma camp_flows (ha : a ∈ span) : (B.camp a).Flows B.n :=
  ev_const.mp (B.flows (B.base.still_mark ha 0).good)

lemma shadow (m : B.scene.Mark p s a) :
    Fleet.Shadow B.deck (B.cord p).drift s (B.S a) := B.sails.window m

lemma lit_fit (h : B.eye.Fits P)
    {u : Hy (Tri → ℝ)} {t} (ht : ∀ i : Tri, u i ⇢ t) {x w}
    (hx : Fleet.Ambient B.deck x w)
    {z : Hy (Tri → ℝ)} {v} (hz : ∀ i : Tri, z i ⇢ v) (hv : 0 < v) :
    P.Lit ((B.S P.a).r.f ((B.S P.a).y w) v)
      (fun i j => (B.cord (P.u i j)).drift.fit (P.s i + u i) (x i) (z i)) :=
  B.sails.gas h u t ht hx z v hz hv

lemma lit_load (h : B.eye.Fits P)
    {u : Hy (Tri → ℝ)} {t} (ht : ∀ i : Tri, u i ⇢ t) {x w}
    (hx : Fleet.Ambient B.deck x w) :
    P.Lit (loadAt w ((B.S P.a).r.f ((B.S P.a).y w)))
      (fun i j => (B.cord (P.u i j)).drift.load (P.s i + u i) (x i)) :=
  B.sails.load h u t ht hx

lemma bound_fit (h : B.eye.Fits P) (i : Tri) (t x z : Hy ℝ) (ht : t ≲ 1) (hx : Ev (x ∈ B.deck.J)) :
    (B.cord (P.u i true)).drift.fit (P.s i+t) x z -
      (B.cord (P.u i false)).drift.fit (P.s i+t) x z ≲ P.d i :=
  B.sails.bound h i t x z ht hx

lemma camp_fit (ha : a ∈ span) (s₀) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).drift.fit s₀ x = (B.S a).r.f ((B.S a).y x) := by
  ext z
  by_cases hz : 0 < z
  · obtain ⟨_, _, _, k⟩ := B.eye.single (B.base.still_mark ha s₀)
    have hw : Fleet.Ambient B.deck (fun _ => x) x :=
      ⟨fun _ => .const _, fun _ => ev_const.mpr hx⟩
    have h := (B.lit_fit k (u := fun _ => 0) (fun _ => .const _) hw (z := fun _ => z)
      (fun _ => .const _) hz).lim 0 true
    rw [← add_zero s₀]
    exact (Near.const _).unique h
  rw [Drift.fit, Drift.f, ite_eq_right hz]
  exact (not_ne_iff.mp (fun h => hz (((B.S a).frozen (B.mem ha hx)).support z h).1)).symm

lemma camp_load (ha : a ∈ span) (s₀) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).drift.load s₀ x = loadAt x ((B.S a).r.f ((B.S a).y x)) :=
  congrArg (loadAt x) (B.camp_fit ha s₀ hx)

lemma camp_feed (ha : a ∈ span) (s₀) (z) (hz : 0 < z) :
    (B.camp a).port.feed (s₀, z) = (B.S a).r.f 0 z := by
  have e := congrFun (B.camp_fit ha s₀ B.deck.one_mem) z
  rw [Shore.y_one, Drift.fit, show (B.camp a).drift.y s₀ 1 = 0 from (B.camp a).y_one s₀,
    (B.camp_flows ha).arrival.feed _ _ hz] at e
  exact e

omit [Fleet.API] in
lemma same_port {p' : Hy B.Path} (hp : B.scene.good p) (hp' : B.scene.good p') :
    Ev (∀ s, (∀ t, s ≤ t → (p t).1 = (p' t).1 ∧ (p t).2.1 = (p' t).2.1) →
      (B.cord p).port.Same (B.cord p').port s) :=
  B.works.agree B.i p p' hp hp'

lemma coincide {p' : Hy B.Path} (hp : B.scene.good p) (hp' : B.scene.good p') :
    Ev (∀ r, (∀ s, r ≤ s → p s = p' s) → Cord.Coincide B.n (B.cord p) (B.cord p') r) := by
  filter_upwards [B.flows hp, B.flows hp', B.same_port hp hp'] with _ g g' same r h
  refine ⟨g, g', fun s hs => ?_, fun s hs => same s (fun t ht => ?_)⟩
  · change B.read₁ B.i (p s).2.2 = B.read₁ B.i (p' s).2.2
    rw [h s hs]
  · rw [h t (hs.trans ht)]
    exact ⟨rfl, rfl⟩

end Stern

/-! ## Support margins and coverage -/

namespace Cord
variable {d : Deck} {D : ℝ} {n : ℕ}
variable {b : Cord d D} {s t z u : ℝ}

lemma f_pos (h : b.drift.f s t z ≠ 0) : 0 < z :=
  by_contradiction fun hn => h (by rw [Drift.f, ite_eq_right hn])

lemma fit_pos (h : b.drift.fit s t z ≠ 0) : 0 < z := f_pos h

lemma gas_f (h : b.drift.gas ((s, t), u) ≠ 0) : b.drift.f s t (√u) ≠ 0 :=
  left_ne_zero_of_mul h

lemma gas_pos (h : b.drift.gas ((s, t), u) ≠ 0) : 0 < u :=
  Real.sqrt_pos.mp (f_pos (gas_f h))

lemma Ready.fit_x (g : b.Ready n) (s t z) :
    b.drift.fit s (b.x s t) z = b.drift.f s t z := by
  change b.drift.f s (b.y s (b.x s t)) z = _
  rw [g.y_x]

lemma Flows.feed (g : b.Flows n) (s) (hz : 0 < z) :
    b.drift.f s 0 z = b.port.feed (s, z) := g.arrival.feed s z hz

lemma Flows.gas_seam (g : b.Flows n) (s u) :
    b.drift.gas ((s, 0), u) = b.port.gas (s, u) := by
  change b.drift.f s 0 (√u) / _ = b.port.feed (s, √u) / _
  rcases lt_or_ge 0 u with hp | hn
  · rw [g.feed s (Real.sqrt_pos.mpr hp)]
  simp [Real.sqrt_eq_zero_of_nonpos hn]

lemma Flows.nonneg (g : b.Flows n) (s t u) : 0 ≤ b.drift.gas ((s, t), u) :=
  div_nonneg (g.arrival.nonneg ..) (sq_nonneg _)

lemma Flows.trans (g : b.Flows n) (p) (r) :
    b.drift.gas p = b.pot.factor 1 p r * b.drift.gas (b.pot.fly p r) :=
  g.arrival.flow ..

lemma Flows.trans_ne (g : b.Flows n) {p} (h : b.drift.gas p ≠ 0) (r) :
    b.drift.gas ((r, b.pot.Y p r), b.pot.U p r) ≠ 0 := by
  rw [g.trans p r] at h
  exact right_ne_zero_of_mul h

lemma Flows.feed_hit (g : b.Flows n) {p r} (h : b.drift.gas p ≠ 0)
    (hy : b.pot.Y p r = 0) : ∃ z, 0 < z ∧ b.port.feed (r, z) ≠ 0 := by
  have hf := gas_f (g.trans_ne h r)
  have hp := f_pos hf
  rw [hy, g.feed r hp] at hf
  exact ⟨_, hp, hf⟩

end Cord

namespace Stern

/-- For a fixed path, station at time via selector. -/
def target (B : Stern) (p : B.Path) (s : ℝ) : Shore := B.S (p s).1

structure Geo (B : Stern) (p : B.Path) : Prop where
  root : ∀ s, -(B.cord p).h s ∈ Ioo (-B.L) B.c
  cover : ∀ s, ∀ y ∈ Icc (-B.L) B.c,
    (B.cord p).x s y ∈ Ioo B.deck.left B.deck.right
  near : ∀ s y, |y| ≤ B.c → B.c < (B.cord p).pot.q (s, y)
  support : ∀ s x z, x ∈ B.deck.J → (B.cord p).drift.fit s x z ≠ 0 →
    let y := (B.cord p).y s x
    z^2 < 121 ∧
    -B.L + 1 < y ∧
    -3.5 < y + (B.target p s).m ∧
    (|y| ≤ B.c → B.η < z^2)
  cone : ∃ K, 0 < K ∧ ∀ s x z, x ∈ B.deck.J → (B.cord p).drift.fit s x z ≠ 0 →
    |(B.cord p).h s * x| ≤ K*z

variable (B : Stern)
variable {p : Hy B.Path} {s : Hy ℝ} {a : ℝ}

lemma selector (m : B.scene.Mark p s a) : (p s).1 ⇢ a :=
  (Base.eval0 m).fst

lemma window_pot (m : B.scene.Mark p s a)
    {y : Hy ℝ} {t} (hy : y ⇢ t) (hx : (B.S a).x t ∈ B.deck.J) :
    (B.cord p).pot.q (s, y) ⇢ (B.S a).r.q t ∧
    (B.cord p).pot.k (s, y) ⇢ (B.S a).r.k t ∧
    (B.cord p).pot.ky (s, y) ⇢ deriv (B.S a).r.k t := by
  obtain ⟨q, k⟩ := B.camp_pot m.mem 0 hx
  have ky := B.camp_pot_ky m.mem 0 hx
  rw [Shore.y_x] at q k ky
  rw [← q, ← k, ← ky]
  have l := B.coords_lim m hy
  exact ⟨l.fst, l.snd.fst, l.snd.snd⟩

lemma collar_inside {y} (hy : |y| ≤ B.c) : y ∈ Icc (-B.L) B.c :=
  ⟨by rarith [(abs_le.mp hy).1, B.deep, B.hundred], (abs_le.mp hy).2⟩

section
variable [Fleet.API]

lemma geo (hp : B.scene.good p) : Ev (B.Geo p) := by
  refine filter_all _ => ⟨¡?root, ¡?cover, ¡?near, ¡?support, ¡?cone⟩
  case root =>
    refine ev_forall.mpr fun r => ?_
    obtain ⟨a, m⟩ := Scene.cover hp r
    exact (B.height m).neg.open isOpen_Ioo
      ⟨(B.room_at m.mem).horizon, (neg_lt_zero.mpr (B.S a).h_pos).trans B.c_pos⟩
  case cover =>
    refine ev_forall.mpr fun r => ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
    obtain ⟨a, m⟩ := Scene.cover hp r
    obtain ⟨v, hv, e⟩ := (Near.const _).rectS (.const _) h
    exact (B.x_lim m e).open isOpen_Ioo ((B.room_at m.mem).x_open hv)
  case near =>
    refine ev_forall.mpr fun r => ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
    obtain ⟨a, m⟩ := Scene.cover hp r
    obtain ⟨v, hv, e⟩ := (Near.const _).rectS (.const _)
      (w := y) (filter_all _ => B.collar_inside ¡h)
    exact (Near.const _).ev_lt (B.window_pot m e ((B.room_at m.mem).x_mem hv)).1
      (B.near m.mem (e.norm.le (.const _) h))
  case support =>
    refine ev_forall.mpr fun r => ev_forall.mpr fun x => ev_forall.mpr fun z =>
      ev_imp.mpr fun hx => ev_imp.mpr fun hf => ?_
    obtain ⟨a, m⟩ := Scene.cover hp r
    -- On the limiting momentum (possibly zero) we have the frozen
    -- support constraint 'Marked'. Convert it to strict inequalities.
    obtain ⟨-, w, v, e, ez, hv⟩ := (B.shadow m).support x z hx hf
    have hj := e.closed B.deck.compact.isClosed hx
    have ey := B.y_lim m e
    have bnd := Boat.marked_bound hv ((B.S a).q_upper (B.mem m.mem hj))
    have deep : -3.5 < (B.S a).y w + (B.S a).m :=
      lt_of_not_ge (fun h => ((B.S a).q_deep h).not_ge (Boat.marked_floor hv))
    have lo : -B.L+1 < (B.S a).y w :=
      lt_of_add_lt_add_right (((B.room_at m.mem).floor.trans (by norm_num)).trans deep)
    have em := (B.selector m).map (B.m B.i).continuous.continuousAt
    refine ev_and.mpr ⟨(ez.pow 2).ev_lt (.const _) bnd, ev_and.mpr
      ⟨(Near.const _).ev_lt ey lo, ev_and.mpr
        ⟨(Near.const _).ev_lt (ey.add em) deep, ev_imp.mpr fun h => ?_⟩⟩⟩
    exact (Near.const _).ev_lt (ez.pow 2)
      (B.marked_gap hv (B.near m.mem (ey.norm.le (.const _) h)))
  case cone =>
    obtain ⟨K, hK, e⟩ := uniformizeBound
      (fun q : ℝ × ℝ × ℝ => q.2.1 ∈ B.deck.J ∧ (B.cord p).drift.fit q.1 q.2.1 q.2.2 ≠ 0)
      (fun q => (B.cord p).h q.1 * q.2.1)
      (fun q => q.2.2) (by
        intro q h
        obtain ⟨a, m⟩ := Scene.cover hp q.1
        obtain ⟨hx, hf⟩ := ev_and.mp h
        exact (B.height m).bS.mulLS ((B.shadow m).support q.2.1 q.2.2 hx hf).1)
    filter_upwards [e] with _ h
    refine ⟨K, hK, fun s x z hx hf => ?_⟩
    have l := h (s, x, z) ⟨hx, hf⟩
    rwa [abs_of_pos (Cord.fit_pos hf)] at l

end

end Stern

/-! ## Radial integration

Coordinate x = X⁵. Integrate the radial rows for (R, l, P) in X;
the Jacobian regularizes the input D-moment. Here we use the gas
obtained from the *trial* metric; it does not change in response to
the radial integration.
-/

namespace Spin

/-- R, l, P -/
abbrev Triple := ℝ × ℝ × ℝ

/-- Height, Jacobian, moment load -/
abbrev Drive := (ℝ × ℝ) × (ℝ × ℝ)

def A (z : Triple) : ℝ := 2 * z.2.1 * z.2.2

def row (C D : ℝ) (z : Triple) : Triple :=
  (-z.2.1 * z.1, z.2.1^2 - D, (1 - 2*A z - C)/2)

def rhs (p : Drive × Triple) : Triple :=
  let h := p.1.1.1
  let j := p.1.1.2
  let z := p.2
  let C := z.1^2*p.1.2.1
  let jD := z.1^2*p.1.2.2
  (h*j*(-z.2.1 * z.1), h*(j*z.2.1^2 - jD), h*j*((1 - 2*A z - C)/2))

def update (p : Drive × Triple) : ℝ :=
  p.1.1.1 * (-2 + 3*A p.2 + 3*(p.2.1^2 * p.1.2.1))

lemma cd_A : ContDiff ℝ ∞ A := (contDiff_const.mul contDiff_snd.fst).mul contDiff_snd.snd

lemma cd_rhs : ContDiff ℝ ∞ rhs := by
  have z : ContDiff ℝ ∞ (Prod.snd : Drive × Triple → _) := contDiff_snd
  have d : ContDiff ℝ ∞ (Prod.fst : Drive × Triple → _) := contDiff_fst
  have C := (z.fst.pow 2).mul d.snd.fst
  have jD := (z.fst.pow 2).mul d.snd.snd
  have hj := d.fst.fst.mul d.fst.snd
  have a := cd_A.comp z
  refine (hj.mul (z.snd.fst.neg.mul z.fst)).prodMk (ContDiff.prodMk ?_ ?_)
  · exact d.fst.fst.mul ((d.fst.snd.mul (z.snd.fst.pow _)).sub jD)
  · exact hj.mul (((contDiff_const.sub (contDiff_const.mul a)).sub C).div_const _)

lemma cd_update : ContDiff ℝ ∞ update := by
  have z : ContDiff ℝ ∞ (Prod.snd : Drive × Triple → _) := contDiff_snd
  have d : ContDiff ℝ ∞ (Prod.fst : Drive × Triple → _) := contDiff_fst
  have C := (z.fst.pow 2).mul d.snd.fst
  have a := cd_A.comp z
  exact d.fst.fst.mul
    ((contDiff_const.add (contDiff_const.mul a)).add (contDiff_const.mul C))

def coil : Coil Drive Triple := ⟨rhs, cd_rhs⟩

lemma velocity (h x : ℝ) (f : ℝ → ℝ) (z : Triple) :
    coil.v (((h, jac x), loadAt x f), z) =
      (h * jac x) • row (z.1^2*Radial.moment 0 f) (z.1^2*Radial.moment (-2) f) z := by
  exact Prod.ext rfl (Prod.ext (by
    dsimp only [coil, rhs, row, loadAt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rarith) rfl)

end Spin

open Spin
open scoped unitInterval

def Shore.triple (s : Shore) (y : ℝ) : Triple := (s.r.R y, s.r.l y, s.r.P y)

lemma Shore.d_triple (s : Shore) {y} (hy : y ∈ s.chart) :
    HasDerivAt s.triple (row (s.r.C y) (s.r.D y) (s.triple y)) y := by
  have h := s.frozen hy
  have d := h.dR.prodMk ((s.dl hy).prodMk h.dP)
  exact d

lemma fifth_deriv (x) : HasDerivAt fifth (jac (fifth x)) x := by
  rw [jac, fifth.symm_apply_apply]
  norm_cast
  exact hasDerivAt_pow 5 x

lemma jac_ne {x} (hx : x ≠ 0) : jac x ≠ 0 := by
  have hn : fifth.symm x ≠ 0 := fun h => hx ((fifth.symm_apply_eq.mp h).trans fifth_zero)
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)

lemma fifth_inv_deriv {x} (hx : x ≠ 0) : HasDerivAt fifth.symm (jac x)⁻¹ x := by
  have h := fifth_deriv (fifth.symm x)
  rw [fifth.apply_symm_apply] at h
  exact HasDerivAt.of_local_left_inverse fifth.symm.continuous.continuousAt h
    (jac_ne hx) (Eventually.of_forall fifth.apply_symm_apply)

lemma fifth_between {x U} (h : U ∈ uIcc 1 (fifth.symm x)) : fifth U ∈ uIcc 1 x := by
  simpa only [fifth_one, fifth.apply_symm_apply] using fifth.monotone.mapsTo_uIcc h

namespace Cord
variable {d : Deck} {D : ℝ} (b : Cord d D)

def init (s : ℝ) : Triple := (b.port.R s, b.port.l s, b.port.P s)

def data (s x : ℝ) : Drive := ((b.h s, jac x), b.drift.load s x)

def drive (v : ℝ × ℝ) : Drive := b.data v.1 (d.clamp (fifth v.2))

/-- Parameter including continuous drive read on the normalized ODE interval. -/
def pack (s x : ℝ) : Coil.Param Drive Triple :=
  Coil.pack 1 b.drive b.init (s, fifth.symm x)

/-- Triple via ODE, coordinates s, X (x = X⁵). -/
def ride : ℝ × ℝ → Triple := coil.ride 1 b.drive b.init

/-- Triple in s, x. -/
def roll (s x : ℝ) : Triple := b.ride (s, fifth.symm x)

/-- Unsheared update of χ. -/
def renew (s x : ℝ) : ℝ := update (b.data s x, b.roll s x)

/-- Updated bulk, with shear to restore causality. -/
def output : ℝ → C(d.J, ℝ) := d.page (fun t x => b.renew (clock D t x) x)

/-- Triple in raw coordinates. -/
def triple (s y : ℝ) : Triple := b.roll s (b.x s y)

def pulse : Pulse where
  q := b.pot.q
  k := b.pot.k
  R t := (b.triple t.1 t.2).1
  l t := (b.triple t.1 t.2).2.1
  P t := (b.triple t.1 t.2).2.2
  gas := b.drift.gas

lemma drive_mem (s U : ℝ) (h : fifth U ∈ d.J) :
    b.drive (s, U) = b.data s (fifth U) := by simp only [drive, d.clamp_mem h]

lemma ride_roll (s U) : b.ride (s, U) = b.roll s (fifth U) := by
  rw [roll, fifth.symm_apply_apply]

lemma roll_start (s) : b.roll s 1 = b.init s := by
  rw [roll, fifth.symm_apply_eq.mpr fifth_one.symm]
  exact Coil.ride_start

lemma triple_seam (s) : b.triple s 0 = b.init s := by rw [triple, x_zero, roll_start]

lemma pulse_q_seam (s) : b.pulse.q (s, 0) = b.port.q s := b.pot_q_seam _
lemma pulse_k_seam (s) : b.pulse.k (s, 0) = b.port.k s := b.pot_k_seam _
lemma pulse_R_seam (s) : b.pulse.R (s, 0) = b.port.R s := congrArg Prod.fst (b.triple_seam s)
lemma pulse_l_seam (s) : b.pulse.l (s, 0) = b.port.l s :=
  congrArg (fun z => z.2.1) (b.triple_seam s)
lemma pulse_P_seam (s) : b.pulse.P (s, 0) = b.port.P s :=
  congrArg (fun z => z.2.2) (b.triple_seam s)

lemma pulse_f (s t) : b.pulse.f (s, t) = b.drift.f s t := by
  ext z
  rw [Pulse.f]
  split_ifs with hz
  · change z^2 * (b.drift.f s t (√(z^2)) / (√(z^2))^2) = _
    rw [Real.sqrt_sq hz.le, mul_div_cancel₀ _ (pow_ne_zero _ hz.ne')]
  exact (not_ne_iff.mp fun h => hz (f_pos h)).symm

lemma pulse_A (s t) : b.pulse.A (s, t) = A (b.triple s t) := rfl

lemma pulse_μ (j s t) :
    b.pulse.μ j (s, t) = Radial.moment (2*(j:ℤ)-2) (b.drift.f s t) := by
  rw [← b.pulse_f]
  exact Pulse.moment_eq_radial _ _ (fun _ hu => not_ne_iff.mp fun h => hu.not_gt (gas_pos h))
    (fun _ hz => ite_eq_left hz) _

lemma pulse_D (s t) :
    b.pulse.D (s, t) = (b.triple s t).1^2 * Radial.moment (-2) (b.drift.f s t) := by
  rw [Pulse.D, pulse_μ]
  rfl

lemma pulse_C (s t) :
    b.pulse.C (s, t) = (b.triple s t).1^2 * Radial.moment 0 (b.drift.f s t) := by
  rw [Pulse.C, pulse_μ]
  rfl

lemma pulse_U (s t) :
    b.pulse.U (s, t) = (b.triple s t).1^2 * Radial.moment 2 (b.drift.f s t) := by
  rw [Pulse.U, pulse_μ]
  rfl

lemma pulse_A_seam (s) : b.pulse.A (s, 0) = b.port.A s := by
  rw [pulse_A, triple_seam]; rfl

structure Spun (n : ℕ) : Prop extends b.Flows n where
  live : ∀ s, ∀ x ∈ d.J, coil.Live (b.pack s x)

variable {b} {n : ℕ}

namespace Flows
variable (g : b.Flows n)
include g

lemma pulse_feed (s z) (hz : 0 < z) : b.pulse.f (s, 0) z = b.port.feed (s, z) := by
  rw [pulse_f, g.feed s hz]

lemma seam_moment (j s) :
    Radial.moment j (b.drift.f s 0) = Radial.moment j (fun z => b.port.feed (s, z)) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  beta_reduce
  rw [g.feed s hz]

lemma seam_D (s) : b.pulse.D (s, 0) = b.port.D s := by
  rw [pulse_D, triple_seam, g.seam_moment]
  rfl

lemma seam_C (s) : b.pulse.C (s, 0) = b.port.C s := by
  rw [pulse_C, triple_seam, g.seam_moment]
  rfl

lemma seam_U (s) : b.pulse.U (s, 0) = b.port.U s := by
  rw [pulse_U, triple_seam, g.seam_moment]
  rfl

lemma load_x (s t) :
    b.drift.load s (b.x s t) = loadAt (b.x s t) (b.drift.f s t) :=
  congrArg (loadAt _) (funext (g.fit_x s t))

lemma renew_x (s t) :
    b.renew s (b.x s t) = b.h s * (-2 + 3*b.pulse.A (s, t) + 3*b.pulse.C (s, t)) := by
  rw [renew, data, g.load_x, pulse_A, pulse_C]
  rfl

lemma velocity_x (s t) :
    coil.v (b.data s (b.x s t), b.triple s t) =
      (b.h s * jac (b.x s t)) •
        row (b.pulse.C (s, t)) (b.pulse.D (s, t)) (b.triple s t) := by
  rw [data, g.load_x, pulse_C, pulse_D, velocity]

lemma cont_data (s) {x} (hx : x ∈ d.J) :
    ContinuousAt (Function.uncurry b.data) (s, x) := by
  have c := (((g.cont_h.comp continuous_fst).prodMk
    (continuous_jac.comp continuous_snd)).continuousAt).prodMk (g.arrival.load s x hx)
  exact c

lemma cont_drive : Continuous b.drive := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have d0 := (continuous_fst.prodMk (continuous_subtype_val.comp
    (d.continuous_clamp.comp (fifth.continuous.comp continuous_snd)))).continuousAt (x := p)
  have c := (g.cont_data p.1 (d.clamp (fifth p.2)).property).comp_of_eq d0 rfl
  exact c

lemma cont_drive_s (s) : Continuous (fun r => b.drive (s, r)) := by
  have c := g.cont_drive.comp ((continuous_const (y := s)).prodMk continuous_id)
  exact c

lemma pack_apply (s x) (u : I) :
    (b.pack s x).2.2 u = b.drive (s, pathTime 1 (fifth.symm x) u) :=
  Coil.pack_apply (g.cont_drive_s s).continuousOn u

lemma cont_init : Continuous b.init :=
  g.port.R.cd.continuous.prodMk (g.port.l.cd.continuous.prodMk g.port.P.cd.continuous)

end Flows

namespace Spun
variable (g : b.Spun n)
include g

lemma cont_roll (s) {x} (hx : x ∈ d.J) :
    ContinuousAt (Function.uncurry b.roll) (s, x) := by
  have hc := Coil.cd_ride (n := 0) (g.live s x hx)
    (fun _ _ => (contDiff_zero.mpr g.cont_drive).contDiffAt)
    ((contDiff_zero.mpr g.cont_init).contDiffAt)
  have c := hc.continuousAt.comp_of_eq
    ((continuous_fst.prodMk (fifth.symm.continuous.comp continuous_snd)).continuousAt
      (x := (s, x))) rfl
  exact c

lemma cont_triple {s t} (hx : b.x s t ∈ d.J) :
    ContinuousAt (Function.uncurry b.triple) (s, t) := by
  have c := (g.cont_roll s hx).comp_of_eq
    ((continuous_fst.prodMk g.cont_x).continuousAt (x := (s, t))) rfl
  exact c

lemma cont_renew (s) {x} (hx : x ∈ d.J) :
    ContinuousAt (Function.uncurry b.renew) (s, x) := by
  have c := cd_update.continuous.continuousAt.comp ((g.cont_data s hx).prodMk (g.cont_roll s hx))
  exact c

lemma output : Continuous b.output ∧
    ∀ t x, b.output t x = b.renew (clock D t x) x := by
  have c : Continuous (Function.uncurry (clock D)) :=
    continuous_fst.add (continuous_const.mul
      ((continuous_snd.sub continuous_const).max continuous_const))
  obtain ⟨e, h⟩ := d.page_spec (fun t x => b.renew (clock D t x) x) (s := univ)
    (fun t _ x hx => by
      have k := (g.cont_renew (clock D t x) hx).comp_of_eq
        ((c.prodMk continuous_snd).continuousAt (x := (t, x))) rfl
      exact k)
  exact ⟨continuousOn_univ.mp e, fun t => h t trivial⟩

lemma output_shear (s) (x : d.J) : b.output (shear D s x) x = b.renew s x := by
  rw [g.output.2, clock_shear]

lemma d_ride (s) {x} (hx : x ∈ Ioo d.left d.right) :
    HasDerivAt (fun U => b.ride (s, U))
      (coil.v (b.data s x, b.roll s x)) (fifth.symm x) := by
  let J := fifth ⁻¹' Ioo d.left d.right
  have ho : IsOpen J := isOpen_Ioo.preimage fifth.continuous
  have cj : J.OrdConnected := ordConnected_Ioo.preimage_mono fifth.monotone
  have hj : 1 ∈ J := by
    unfold J
    rw [mem_preimage, fifth_one]
    exact ⟨d.left_neg.trans zero_lt_one, d.right_gt⟩
  have ht : fifth.symm x ∈ J := by
    unfold J
    rwa [mem_preimage, fifth.apply_symm_apply]
  have live U (hU : U ∈ J) :
      coil.Live (Coil.pack 1 b.drive b.init (s, U)) := by
    have h := g.live s (fifth U) (Ioo_subset_Icc_self hU)
    rwa [pack, fifth.symm_apply_apply] at h
  have h := Coil.ride_deriv ho cj hj (g.cont_drive_s s).continuousOn live ht
  rw [b.drive_mem _ _ (Ioo_subset_Icc_self ht), fifth.apply_symm_apply] at h
  exact h

theorem d_triple {s t} (hx : b.x s t ∈ Ioo d.left d.right) (hn : b.x s t ≠ 0) :
    HasDerivAt (b.triple s)
      (row (b.pulse.C (s, t)) (b.pulse.D (s, t)) (b.triple s t)) t := by
  have u := (fifth_inv_deriv hn).comp t (b.dx s t)
  have h := (g.d_ride s hx).scomp t u
  have e := g.velocity_x s t
  change coil.v (_, b.roll s _) = _ at e
  rw [e, smul_smul, one_div, ← mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero (g.pos s).ne' (jac_ne hn)),
    one_smul] at h
  exact h

end Spun

namespace Coincide

variable [Fleet.API]
variable {c : Cord d D} {r s x : ℝ} (e : Coincide n b c r)
include e

lemma data (h : Future d D r s x) : b.data s x = c.data s x := by
  rw [Cord.data, Cord.data, e.height h.now, e.load h]

lemma roll (h : Future d D r s x) : b.roll s x = c.roll s x := by
  have hp := e.port s h.now
  have hr := Coil.ride_congr (R := coil) (c := b.drive) (d := c.drive) (s := s) (s' := s)
    (a := 1) (t := fifth.symm x) (f := b.init) (g := c.init)
    (fun U hU => by
      have k := h.between (fifth_between hU)
      rw [b.drive_mem _ _ k.mem, c.drive_mem _ _ k.mem, e.data k])
    (by rw [init, init, hp.R, hp.l, hp.P])
  exact hr

lemma renew (h : Future d D r s x) : b.renew s x = c.renew s x := by
  rw [Cord.renew, Cord.renew, e.data h, e.roll h]

lemma out (gb : b.Spun n) (gc : c.Spun n) (hs : r ≤ s) :
    b.output s = c.output s := by
  ext x
  rw [gb.output.2, gc.output.2]
  exact e.renew ⟨e.first.slope, x.property, by rwa [shear_clock]⟩

end Coincide
end Cord

namespace Stern
variable (B : Stern) {a : ℝ}

lemma camp_init (ha : a ∈ span) (s) :
    (B.camp a).init s = (B.S a).triple 0 := by
  rw [Cord.init, Shore.triple, B.camp_port_R ha, B.camp_port_l ha,
    B.camp_port_P ha, Shore.R_seam]

variable [Fleet.API]

section
variable (ha : a ∈ span)
include ha

private lemma camp_d (s U : ℝ) (hu : fifth U ∈ B.deck.J) :
    let g := fun V => (B.S a).triple ((B.S a).y (fifth V))
    HasDerivAt g (coil.v ((B.camp a).drive (s, U), g U)) U := by
  dsimp only
  rw [(B.camp a).drive_mem _ _ hu, Cord.data, B.camp_h ha, B.camp_load ha s hu, velocity]
  have d := ((B.S a).dy (fifth U)).comp U (fifth_deriv U)
  have h := ((B.S a).d_triple (B.mem ha hu)).scomp U d
  exact h

private lemma camp_ride (s) {x} (hx : x ∈ B.deck.J) :
    coil.Live ((B.camp a).pack s x) ∧
    (B.camp a).roll s x = (B.S a).triple ((B.S a).y x) := by
  have h := coil.run (a := 1) (t := fifth.symm x) (f := (B.camp a).init)
    ((B.camp_flows ha).cont_drive_s s).continuousOn
    (z := fun V => (B.S a).triple ((B.S a).y (fifth V)))
    (by rw [B.camp_init ha, fifth_one, Shore.y_one])
    (fun _ hv => B.camp_d ha _ _
      (ordConnected_Icc.uIcc_subset B.deck.one_mem hx (fifth_between hv)))
  rw [fifth.apply_symm_apply] at h
  exact h

lemma camp_spun : (B.camp a).Spun B.n :=
  ⟨B.camp_flows ha, fun s _ hx => (B.camp_ride ha s hx).1⟩

lemma camp_roll (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).roll s x = (B.S a).triple ((B.S a).y x) :=
  (B.camp_ride ha s hx).2

lemma camp_renew (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).renew s x = (B.S a).χ x := by
  rw [Cord.renew, B.camp_roll ha s hx, Cord.data, B.camp_h ha, B.camp_load ha s hx, Shore.χ,
    ((B.S a).frozen (B.mem ha hx)).dk.deriv]
  rfl

/-- Fixed point at stationary input. -/
lemma camp_output (s) : (B.camp a).output s = B.arc B.i a := by
  ext x
  rw [(B.camp_spun ha).output.2, B.camp_renew ha _ x.property]
  exact (B.arc_eq _ _ ha x).symm

end

/-! ## Secants through radial integration -/

section
variable {P : Panel B.scene} (h : B.eye.Fits P)
variable {u : Hy (Tri → ℝ)} {t : ℝ} (ht : ∀ i : Tri, u i ⇢ t)
include h ht

lemma lit_data {x w} (hx : Fleet.Ambient B.deck x w) :
    P.Lit ((B.camp P.a).data 0 w)
      (fun i j => (B.cord (P.u i j)).data (P.s i + u i) (x i)) := by
  rw [Cord.data, B.camp_h P.mem, B.camp_load P.mem _ (B.ambient hx)]
  have j : P.Lit (jac w) (fun i _ => jac (x i)) :=
    .flat (fun i => (hx.lim i).map continuous_jac.continuousAt)
  have l := ((B.glows_h h u ht).pair j).pair (B.lit_load h ht hx)
  exact l

lemma lit_drive {x : Hy (Tri → ℝ)} {w} (hx : ∀ i : Tri, x i ⇢ w) :
    P.Lit ((B.camp P.a).drive (0, w))
      (fun i j => (B.cord (P.u i j)).drive (P.s i + u i, x i)) := by
  have c := continuous_subtype_val.comp (B.deck.continuous_clamp.comp fifth.continuous)
  have k : Fleet.Ambient B.deck (fun i => B.deck.clamp (fifth (x i))) (B.deck.clamp (fifth w)) :=
    ⟨fun i => (hx i).map c.continuousAt,
      fun i => filter_all _ => (B.deck.clamp (fifth (x i))).property⟩
  have l := B.lit_data h ht k
  exact l

lemma lit_pack {x : Hy (Tri → ℝ)} {w} (hx : ∀ i : Tri, x i ⇢ w) :
    P.Lit ((B.camp P.a).pack 0 w)
      (fun i j => (B.cord (P.u i j)).pack (P.s i + u i) (x i)) := by
  have init : P.Lit ((B.camp P.a).init 0)
      (fun i j => (B.cord (P.u i j)).init (P.s i + u i)) := by
    rw [B.camp_init P.mem, Shore.triple, Shore.R_seam]
    have l := (B.glows_R h u ht).pair ((B.glows_l h u ht).pair (B.glows_P h u ht))
    exact l
  have len (i : Tri) : fifth.symm (x i) - 1 ⇢ fifth.symm w - 1 :=
    ((hx i).map fifth.symm.continuous.continuousAt).sub (.const _)
  have drive : P.Lit ((B.camp P.a).pack 0 w).2.2
      (fun i j => ((B.cord (P.u i j)).pack (P.s i + u i) (x i)).2.2) := by
    refine Fan.Lit.piC fun r v hv => ?_
    rw [(B.camp_flows P.mem).pack_apply]
    have time (i : Tri) : pathTime 1 (fifth.symm (x i)) v ⇢ pathTime 1 (fifth.symm w) r := by
      simp only [pathTime_apply]
      exact (Near.const _).add ((hv.map continuous_subtype_val.continuousAt).mul (len i))
    exact (B.lit_drive h ht (x := fun i => pathTime 1 (fifth.symm (x i)) v) time).congr
      (fun i j => filter_all _ => ((¡(B.flows (P.mark i j).good)).pack_apply _ _ _).symm)
  have l := init.pair ((Fan.Lit.flat len).pair drive)
  exact l

/-- Lit into radial output by smooth dependence on the packed input. -/
lemma lit_roll {x : Hy (Tri → ℝ)} {w} (hx : ∀ i : Tri, x i ⇢ w) (hw : w ∈ B.deck.J) :
    P.Lit ((B.S P.a).triple ((B.S P.a).y w))
      (fun i j => (B.cord (P.u i j)).roll (P.s i + u i) (x i)) := by
  rw [← B.camp_roll P.mem 0 hw]
  have cd := ((B.camp_spun P.mem).live 0 w hw).local_data.1
  have k := (B.lit_pack h ht hx).map (cd.of_le (by simp))
  exact k

lemma lit_renew {x w} (hx : Fleet.Ambient B.deck x w) :
    P.Lit ((B.S P.a).χ w)
      (fun i j => (B.cord (P.u i j)).renew (P.s i + u i) (x i)) := by
  have hw := B.ambient hx
  have r := B.lit_roll h ht hx.lim hw
  rw [← B.camp_roll P.mem 0 hw] at r
  have k := ((B.lit_data h ht hx).pair r).map
    ((cd_update.of_le (by simp)).contDiffAt)
  rw [← B.camp_renew P.mem 0 hw]
  exact k

end

variable {p : Hy B.Path} {s : Hy ℝ}

lemma roll_lim (m : B.scene.Mark p s a)
    {x : Hy ℝ} {w} (hx : x ⇢ w) (hw : w ∈ B.deck.J) :
    (B.cord p).roll s x ⇢ (B.S a).triple ((B.S a).y w) := by
  obtain ⟨_, _, _, k⟩ := B.eye.single m
  rw [show @s = fun [UIdx] => s+0 by simp]
  exact (B.lit_roll k (u := fun _ => 0) (fun _ => .const _)
    (x := fun _ => x) (fun _ => hx) hw).lim 0 true

/-- Existence through the radial integration, by openness at stationary data. -/
lemma spun (hp : B.scene.good p) : Ev ((B.cord p).Spun B.n) := by
  refine filter_all _ => ⟨¡(B.flows hp), ¡?_⟩
  refine ev_forall.mpr fun r => ev_forall.mpr fun x => ev_imp.mpr fun h => ?_
  obtain ⟨a, m⟩ := Scene.cover hp r
  obtain ⟨w, hw, hx⟩ := (Near.const _).rectS (.const _) h
  have l : (B.cord p).pack r x ⇢ (B.camp a).pack 0 w := by
    obtain ⟨_, _, _, k⟩ := B.eye.single m
    rw [show @r = fun [UIdx] => r+0 by simp]
    exact (B.lit_pack k (u := fun _ => 0) (fun _ => .const _)
      (x := fun _ => x) (fun _ => hx)).lim 0 true
  exact l.ev ((B.camp_spun m.mem).live 0 w hw).local_data.2

/-- One side's output. -/
def page (q : B.Path) : ℝ → B.Sheet := (B.cord q).output

/-- Time and x may now vary across lanes; note we apply even a lane-varying shear. -/
lemma lit_page {P : Panel B.scene} (h : B.eye.Fits P)
    {u : Hy (Tri → ℝ)} {t} (ht : ∀ i : Tri, u i ⇢ t)
    {x : Hy (Tri → B.deck.J)} {w : B.deck.J} (hx : ∀ i : Tri, x i ⇢ w) :
    P.Lit (B.arc B.i P.a w)
      (fun i j => B.page (P.u i j) (P.s i + u i) (x i)) := by
  have k : Fleet.Ambient B.deck (fun i => x i) w :=
    ⟨fun i => (hx i).map continuous_subtype_val.continuousAt,
      fun i => filter_all _ => (x i).property⟩
  have c (i : Tri) : Cord.clock B.D (u i) (x i) ⇢ Cord.clock B.D t w :=
    (ht i).add ((Near.const _).mul (((k.lim i).sub (.const _)).max (.const _)))
  have l := B.lit_renew h (u := fun i => Cord.clock B.D (u i) (x i)) c k
  apply l.conv (B.arc_eq _ _ P.mem w).symm
  intro i j
  filter_upwards [B.spun (P.mark i j).good] with _ g
  rw [page, g.output.2, Cord.clock, Cord.clock, add_assoc]

lemma glows_page : B.eye.Glows B.page (B.arc B.i) :=
  fun _ h _ _ ht => Fan.Lit.piC fun _ x hx => B.lit_page h ht (x := fun _ => x) (fun _ => hx)

lemma channel_page (a : ℝ) : Channel a B.eye B.page where
  beam _ _ k := (B.glows_page.plays.here k).beam
  compact P _ k h := by
    apply Fan.shadow h (f := fun i => sec (P.d i)
      (B.page (P.u i true) (P.s i)) (B.page (P.u i false) (P.s i)))
    intro w x hx
    have l := B.lit_page k (u := fun _ => 0) (fun _ => .const _) hx
    simp only [add_zero] at l
    exact l.beam

lemma causal_page : B.base.Causal B.page := by
  intro p p' hp hp' s e
  filter_upwards [B.coincide hp hp', B.spun hp, B.spun hp', e] with _ c g g' k
  exact (c s k).out g g' le_rfl

omit [Fleet.API] in
lemma fits {P : Panel B.scene} (h : B.base.raw.Fits P) : B.eye.Fits P :=
  B.works.raw _ P h

omit [Fleet.API] in
lemma channel_raw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : B.Path → ℝ → E} (h : Channel a B.eye f) : Channel a B.base.raw f where
  beam _ e k := h.beam _ e (B.fits k)
  compact _ e k := h.compact _ e (B.fits k)

lemma raw_glows_page : B.base.raw.Glows B.page (B.arc B.i) := by
  intro _ k
  exact B.glows_page (B.fits k)

end Stern

/-! ## Model for pacing -/

namespace Boat
variable (B : Boat)

def arc₂ (a : ℝ) : B.Y := (B.arc false a, B.arc true a)

def model : Model Frame.X B.Y where
  arc a := (0, B.arc₂ a)
  update p s := ((B.side false).page p s, (B.side true).page p s)

lemma good {p : Hy B.Path} (h : B.model.Slow p) : B.scene.good p := ⟨h.cont, h.frozen⟩

/-- Remaining requirement. -/
def Modes : Prop :=
  ∀ a ∈ span, ∀ lam : ℂ, 0 ≤ lam.re → (lam.re = 0 ∨ a = 1) →
    ∃ L, B.model.Symbol B.c a lam L ∧ Function.Surjective L

variable [Fleet.API]

lemma causal_update : B.base.Causal B.model.update := by
  intro p p' hp hp' s e
  have k (i) := (B.side i).causal_page hp hp' s e
  exact filter_all _ => Prod.ext ¡(k false) ¡(k true)

lemma glows_update : B.base.raw.Glows B.model.update B.arc₂ := by
  intro P h t u ht
  have k (i) := (B.side i).raw_glows_page h u ht
  have l := (k false).pair (k true)
  exact l

lemma compact_update (P : Panel B.scene) (h : B.base.raw.Fits P) (e : P.w = link) :
    ∃ v, sec (P.d 0) (B.model.update (P.u 0 true) (P.s 0))
      (B.model.update (P.u 0 false) (P.s 0)) ⇢ v := by
  have k i := ((B.side i).channel_page P.a).compact P rfl ((B.side i).fits h) e
  obtain ⟨v, hv⟩ := k false
  obtain ⟨w, hw⟩ := k true
  exact ⟨(v, w), hv.prodMk hw⟩

theorem model_works (m : B.Modes) : B.model.Works B.c where
  pos := B.c_pos
  arc := continuousOn_const.prodMk ((B.arc_cont false).prodMk (B.arc_cont true))
  stationary a ha := by
    funext s
    have k i := (B.side i).camp_output ha s
    exact sub_eq_zero.mpr (Prod.ext (k false).symm (k true).symm)
  cont p h := by
    have k i := (B.side i).spun (B.good h)
    exact filter_all _ => (¡(k false)).output.1.prodMk (¡(k true)).output.1
  lip _ _ hp hp' _ _ hc :=
    Base.lip B.causal_update B.glows_update.plays (B.good hp) (B.good hp') hc
  smooth _ _ hp hp' _ _ _ hd he hc :=
    Base.smooth_test B.causal_update B.glows_update B.compact_update
      (B.good hp) (B.good hp') hd he hc
  modes := m

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
