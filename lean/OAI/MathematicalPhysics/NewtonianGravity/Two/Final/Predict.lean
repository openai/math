module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session.SessionTour
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Poincare

/-!
# Window to the root

Follow a mark from depth to depth. The read one step closer to the
root contracts spatially, though we must carry parameters unchanged.
We use one invariant window, a product with sufficiently narrow parameter
intervals. This works at arbitrary depth with no loss per step.

The argument is used for charts (follow embeddings back to the root chart)
and for all physical prefixes before atoms (follow the position back to
the root word). There is no need to follow inverse maps, even for a
receiving link: at the initial step we read `linkPlace`, which doesn't
have to contract; then enter a through word and follow that marked position
toward the root in exactly the same way as for throughs.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
namespace Session

open Set Filter Renewal
open scoped FastBox FastNormed

set_option maxSynthPendingDepth 3

/-! ## Window estimate -/

section
variable {P E F : Type} [FastBox P] [FastBox E] [FastBox F] {R : ℝ}
  {x : P × E} {f : P × E → F}

/-- Window bound, expressed by testing after any small input motion.
Width `R^(-4)`, parameter width `R^(-7)`, cost `R`.
Throughout, `R` can be any sufficiently large constant. -/
def Window (R : ℝ) (f : P × E → F) (x : P × E) : Prop :=
  ∀ ⦃r : ℝ⦄ ⦃z : P × E⦄ ⦃w : P × E → P × E⦄, w z = x →
    ABound r (fun y => (w y).1 - x.1) z ((R^7)⁻¹) →
    ABound r (fun y => w y - x) z ((R^4)⁻¹) →
    ABound r (f ∘ w) z R

theorem window (h : ABound R⁻¹ f x R) (hR : 10 ≤ R) : Window R f x := by
  rintro _ _ w rfl - hw
  exact h.comp (hw.mono (by est [hR])) (by est [hR])

theorem Window.bound (h : Window R f x) (hR : 10 ≤ R) :
    ABound ((R^7)⁻¹) f x R :=
  h (w := id) rfl ABound.sub_center.fst (ABound.sub_center.mono (by est [hR]))

variable {g : P × E → E}

theorem Window.pre (h : Window R f (x.1, g x)) (hR : 10 ≤ R)
    (hg : ABound R⁻¹ g x R) (hd : ‖fderiv ℝ (fun v => g (x.1, v)) x.2‖ < 1/10) :
    Window R (fun y => f (y.1, g y)) x := by
  intro r z w h0 hp hw
  suffices hb : ABound r (fun y => g (w y) - g x) z ((R^4)⁻¹) from
    h (w := fun y => ((w y).1, g (w y))) (by rw [h0]) hp
      ((hp.prodMk hb).mono (max_le (by est [hR]) le_rfl))

  have hr : 0 < R⁻¹ := by est [hR]
  let A := fderiv ℝ g x
  let B := fderiv ℝ (fun v => g (x.1, v)) x.2
  have db (v : E) : B v = A (0, v) :=
    congrArg (fun L : E →L[ℝ] E => L v) (((hg.analyticAt hr).differentiableAt.hasFDerivAt.comp
      x.2 (f := fun v => (x.1, v)) ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id _))).fderiv)
  have lin := (((hp.prodMk (ABound.zero (F := E))).mono
    (max_le le_rfl (by est [hR]))).clm A).add (hw.snd.clm B)
  have ht := hg.linear_error hr (s := (R^4)⁻¹) (by est [hR])
  subst x
  have ha : ‖A‖ ≤ _ := hg.norm_fderiv_le hr
  change ‖B‖ < _ at hd
  refine (((ht.comp hw (by est [hR])).add lin).mono (by est [hR, ha, hd])).congr fun y _ => ?_
  dsimp only
  rw [db, ← map_add]
  have e : ((w y).1 - (w z).1, 0) + (0, (w y - w z).2) = w y - w z :=
    Prod.ext (add_zero _) (zero_add _)
  rw [e]
  exact (sub_add_cancel ..).symm

/-- Initial entry into the window: one non-contracting read allowed. -/
theorem Window.enter (h : Window R f (x.1, g x)) (hR : 10 ≤ R)
    (hg : ABound R⁻¹ g x R) :
    ABound ((R^7)⁻¹) (fun y => f (y.1, g y)) x R := by
  have hs := hg.variation (s := (R^7)⁻¹) (by est [hR])
  have hp := (ABound.sub_center (r := (R^7)⁻¹) (x := x)).fst
  exact h (w := fun y => (y.1, g y)) rfl hp
    ((hp.prodMk hs).mono (max_le (by est [hR]) (by est [hR])))

end

theorem tailA {E F : Type} [FastBox E] [FastBox F] {s : Set E} {f : ℕ → E → F}
    (h : AAll s f 1) :
    ∀ᶠ R in atTop, ∀ i, ∀ x ∈ s, ABound R⁻¹ (f i) x R := by
  obtain ⟨r, hr, C, _, hh⟩ := h.one
  filter_upwards [eventually_ge_atTop r⁻¹, eventually_ge_atTop C] with R hs hc i x hx
  exact ((hh i x hx).shrink (by est [hr, hs])).mono hc

/-! ## Charts -/

variable {d : ℕ} {m : Machine d} {D : Session m}

namespace Valid
variable (h : D.Valid)
include h

theorem patch_disk : IsCompact (D.patch ×ˢ m.disk) :=
  h.root.compact.prod (isCompact_closedBall ..)

theorem root_bound :
    ∀ᶠ R in atTop, ∀ a, ∀ x ∈ D.patch ×ˢ m.disk, ABound R⁻¹ (D.anchor 0 a).push.eval x R := by
  have := h.regular.finite
  refine eventually_all.mpr fun a => ?_
  have hf : AnalyticOnNhd ℝ (D.anchor 0 a).push.eval (D.patch ×ˢ m.disk) :=
    fun x hx => analyticAt_fst.prod (h.root.nc a x hx).analyticAt
  exact (tailA (AAll.of_fixed h.patch_disk hf)).mono fun _ h => h 0

theorem emb_maps (i a) : MapsTo (fun x : Loc d => (x.1, D.s.emb (D.table i x.1) a x.2))
    (D.patch ×ˢ m.disk) (D.patch ×ˢ m.disk) :=
  fun x hx => ⟨hx.1, interior_subset ((h.safe i x.1 hx.1).emb_in a hx.2)⟩

theorem anchor_eval (a) :
    AAll (D.patch ×ˢ m.disk) (fun i => (D.anchor i a).push.eval) 1 := by
  have := h.regular.finite
  obtain ⟨R, hR, h0, he⟩ := ((eventually_ge_atTop (10 : ℝ)).and
    (h.root_bound.and (eventually_all.mpr fun a => tailA (h.emb a).bound))).exists
  have hw (i a) : ∀ x ∈ D.patch ×ˢ m.disk, Window R (D.anchor i a).push.eval x := by
    induction i generalizing a with
    | zero => exact fun x hx => window (h0 a x hx) hR
    | succ i ih =>
      exact fun x hx => (ih m.cut _ (h.emb_maps i a hx)).pre
        (f := (D.anchor i m.cut).push.eval) (g := fun x => D.s.emb (D.table i x.1) a x.2)
        (x := x) hR
        (he a i x hx) ((h.safe i _ hx.1).emb_contracts a _ hx.2)
  have hr : 0 < R := by est [hR]
  exact aAll_one.mpr ⟨_, inv_pos.mpr (pow_pos hr _), R, hr, fun i x hx => (hw i a x hx).bound hR⟩

theorem anchor_here (i a) :
    ∀ x ∈ D.patch ×ˢ m.disk, D.cut.At ((D.anchor i a).push.eval x) := by
  induction i generalizing a with
  | zero => exact h.root.here a
  | succ i ih => exact fun _ hx => ih m.cut _ (h.emb_maps i a hx)

theorem chart_disjoint (i) (p) (hp : p ∈ D.patch) :
    Pairwise fun a b => Disjoint (D.chart i a p '' m.disk) (D.chart i b p '' m.disk) := by
  cases i with
  | zero => exact h.root.disjoint p hp
  | succ i =>
    intro a b hn
    have he := disjoint_image_of_injective (D.chart i m.cut p).injective
      ((h.safe i p hp).separated a b hn)
    rw [← image_comp, ← image_comp] at he
    exact he

end Valid

/-! ## Following a mark -/

/-- Visits to the core before each physical passage, with property P
of each such visit's reduced map. -/
def Visits (D : Session m) (T : Trip d) (rev : Bool) (x : Loc d)
    (P : (Loc d → Loc d) → Prop) : Prop :=
  ∀ n a, T.word[n]? = some a →
    a ∈ range D.atom ∧ (T.toStop rev (.mark n)).eval x ∈ a.core ∧
      P (T.toStop rev (.mark n)).eval

def VisitsBound (D : Session m) (t : ℕ → Trip d) (rev : Bool)
    (s : Set (PC d)) : Prop :=
  ∃ r > 0, ∃ C, ∀ i, ∀ x ∈ D.patch ×ˢ s, D.Visits (t i) rev x (fun f => ABound r f x C)

def Follows (D : Session m) (T : Trip d) (rev : Bool) (i : ℕ) (l : List m.Edge)
    (g : List m.Edge → Loc d → PC d) : Prop :=
  ∀ n a, T.word[n]? = some a →
    ∃ u e k, u ++ [e] <+: l ∧ (D.trip i e).word[k]? = some a ∧
      (T.toStop rev (.mark n)).eval =
        fun x => ((D.trip i e).toStop false (.mark k)).eval (x.1, g u x)

theorem split_flat {A B : Type} {f : A → List B} {l : List A} {n : ℕ} {a : B}
    (h : (l.flatMap f)[n]? = some a) :
    ∃ u e v k, l = u ++ e :: v ∧ (f e)[k]? = some a ∧ n = (u.flatMap f).length + k := by
  induction l generalizing n with
  | nil => rw [List.flatMap_nil, List.getElem?_nil] at h; contradiction
  | cons c l ih =>
    rw [List.flatMap_cons] at h
    rcases lt_or_ge n (f c).length with hn | hn
    · rw [List.getElem?_append_left hn] at h
      exact ⟨[], c, l, n, rfl, h, (Nat.zero_add _).symm⟩
    · rw [List.getElem?_append_right hn] at h
      obtain ⟨u, e, v, k, rfl, he, hn'⟩ := ih h
      refine ⟨c :: u, e, v, k, rfl, he, ?_⟩
      rw [List.flatMap_cons, List.length_append, Nat.add_assoc, ← hn', Nat.add_sub_cancel' hn]

theorem trail_left {u v : List m.Edge} {e : m.Edge} {a b}
    (hl : m.Trail a (u ++ e :: v) b) :
    m.Trail a u e.src := by
  induction u generalizing a with
  | nil =>
    rw [List.nil_append, Machine.Trail] at hl
    rw [Machine.Trail]
    exact hl.1
  | cons c u ih =>
    rw [List.cons_append, Machine.Trail] at hl
    rw [Machine.Trail]
    exact ⟨hl.1, ih hl.2⟩

namespace Valid
variable (h : D.Valid)
include h

/-- Excursion along a tour at depth i, after starting with `B`. -/
theorem follows {T : Trip d} {rev i l a b} {g : List m.Edge → Loc d → PC d} (hl : m.Trail a l b) (B : Arr d)
    (hw : T.word = l.flatMap (D.word i))
    (hp : ∀ n, T.toStop rev (.mark n) = (D.tour i a l b).pref n * B)
    (hg : ∀ u x, g u x = run (D.table i x.1).act u (B.red x.1 x.2)) :
    D.Follows T rev i l g := by
  intro n c hc
  rw [hw] at hc
  obtain ⟨u, e, v, k, rfl, he, rfl⟩ := split_flat hc
  refine ⟨u, e, k, ⟨v, by rw [List.append_assoc]; rfl⟩, he, ?_⟩
  have hk : k < (D.trip i e).word.length := (List.getElem?_eq_some_iff.mp he).choose
  rw [hp]
  have heq := D.pref_tour i a u e v b hk.le
  change (D.tour i a _ b).pref ((u.flatMap (D.word i)).length + k) = _ at heq
  rw [heq, mul_assoc, Trip.toStop_false]
  funext x
  rw [Arr.eval_mul, hg, ← h.tour_red i (trail_left hl)]
  rfl

theorem follows_trip (i e) :
    D.Follows (D.trip (i+1) e) false i (D.s.sub e)
      (fun u x => D.s.place (D.table i x.1) e u x.2) := by
  refine h.follows (h.planned.trail e) (D.dip i e.src).go ?_ (fun n => ?_) (fun u x => ?_)
  · rw [trip, word]
  · rw [Trip.toStop_false]
    exact D.pref_trip_succ ..
  · rw [dip_red]
    rfl

theorem follows_link (i b) :
    D.Follows (D.link i b) b i (D.s.linkPath b)
      (fun u x => D.s.linkPlace (D.table i x.1) b u x.2) := by
  cases b
  · refine h.follows h.planned.send (D.dip i m.gate).go rfl (fun n => ?_) (fun u x => ?_)
    · let T := D.dip i m.gate
      let S := D.tour i m.cut (D.s.linkPath false) m.gate
      have hp := Trip.pref_append_right (T := T) (S := S) rfl n
      rw [show T.word.length = 0 from rfl, Nat.zero_add] at hp
      rw [Trip.toStop_false]
      exact hp
    · rw [dip_red]
      rfl
  · refine h.follows h.planned.recv ((D.link i true).map true) rfl (fun _ => rfl)
      (fun u x => ?_)
    rw [h.link_red]
    rfl

end Valid

/-! ## The window induction -/

theorem prefixes {α : Type} [Finite α] {l : List α} {P : ℝ → List α → α → Prop}
    (h : ∀ u a, u ++ [a] <+: l → ∀ᶠ R in atTop, P R u a) :
    ∀ᶠ R in atTop, ∀ u a, u ++ [a] <+: l → P R u a := by
  suffices hh : ∀ᶠ R in atTop, ∀ u ∈ {u | u ∈ l.inits}, ∀ a, u ++ [a] <+: l → P R u a by
    exact hh.mono fun _ hr u a hp =>
      hr u ((List.mem_inits ..).mpr (List.IsPrefix.trans ⟨[a], rfl⟩ hp)) a hp
  refine (eventually_all_finite l.inits.finite_toSet).mpr fun u _ => eventually_all.mpr fun a => ?_
  by_cases hp : u ++ [a] <+: l
  · exact (h u a hp).mono fun _ hr _ => hr
  · exact Eventually.of_forall fun _ hx => (hp hx).elim

namespace Valid
variable (h : D.Valid)
include h

theorem window_visits :
    ∀ᶠ R in atTop, ∀ i (e : m.Edge), ∀ x ∈ D.patch ×ˢ e.K,
      D.Visits (D.trip i e) false x (fun f => Window R f x) := by
  have := h.regular.finite_edge
  let g (e u i) (x : Loc d) := D.s.place (D.table i x.1) e u x.2
  have hh : ∀ᶠ R in atTop, ∀ e u a, u ++ [a] <+: D.s.sub e → ∀ i, ∀ x ∈ D.patch ×ˢ e.K,
      ABound R⁻¹ (g e u i) x R :=
    eventually_all.mpr fun e => prefixes fun u a hp => tailA (h.place e u a hp).bound
  filter_upwards [eventually_ge_atTop 10, h.root_bound, hh] with R hR h0 hh i
  induction i with
  | zero =>
    intro e x hx n c hc
    change [D.atom e][n]? = some c at hc
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    rw [Trip.toStop_false, Trip.node, Trip.pref_zero]
    exact ⟨⟨e, rfl⟩, h.root.core e x hx, window (h0 _ _ ⟨hx.1, h.edge_disk e hx.2⟩) hR⟩
  | succ i ih =>
    intro e x hx n c hc
    obtain ⟨u, a, k, hp, ha, he⟩ := h.follows_trip i e n c hc
    rw [he]
    have hs := (h.safe i x.1 hx.1).through e u a hp
    obtain ⟨hr, hm, hw⟩ := ih a (x.1, g e u i x) ⟨hx.1, interior_subset (hs.1 hx.2)⟩ k c ha
    exact ⟨hr, hm, hw.pre (x := x) (g := g e u i) hR (hh e u a hp i x hx) (hs.2.2 _ hx.2)⟩

theorem trip_visits (e : m.Edge) : D.VisitsBound (fun i => D.trip i e) false e.K := by
  obtain ⟨R, hR, hv⟩ := ((eventually_ge_atTop 10).and h.window_visits).exists
  refine ⟨(R^7)⁻¹, by est [hR], R, fun i x hx n c hc => ?_⟩
  obtain ⟨hr, hm, hw⟩ := hv i e x hx n c hc
  exact ⟨hr, hm, hw.bound hR⟩

theorem link_visits (b) :
    D.VisitsBound (fun i => D.link i b) b (D.q.band D.M) := by
  have := h.regular.finite_edge
  let g (u i) (x : Loc d) := D.s.linkPlace (D.table i x.1) b u x.2
  have hh : ∀ᶠ R in atTop, ∀ u a, u ++ [a] <+: D.s.linkPath b → ∀ i,
      ∀ x ∈ D.patch ×ˢ D.q.band D.M, ABound R⁻¹ (g u i) x R :=
    prefixes fun u a hp => tailA (h.linkPlace b u a hp).bound
  obtain ⟨R, hR, hv, hh⟩ := ((eventually_ge_atTop 10).and (h.window_visits.and hh)).exists
  refine ⟨(R^7)⁻¹, by est [hR], R, fun i x hx n c hc => ?_⟩
  obtain ⟨u, a, k, hp, ha, he⟩ := h.follows_link i b n c hc
  rw [he]
  have hs := (h.safe i _ hx.1).link_read b u a hp
  obtain ⟨hr, hm, hw⟩ := hv i a (x.1, g u i x) ⟨hx.1, interior_subset (hs.1 hx.2)⟩ k c ha
  exact ⟨hr, hm, hw.enter (x := x) (g := g u i) hR (hh u a hp i x hx)⟩

end Valid
open Symp
open scoped Topology FastBoxCLM

/-! ## Radial primitive -/

/-- The gap 1-form with parameters carried along. -/
def gap (f : Loc d → PC d) (s t : Prim d) (p : Param) (z : PC d) : PC d →L[ℝ] ℝ :=
  (t.beta (p, f (p, z))).comp (AAll.d₂ f (p, z)) - s.beta (p, z)

section
variable {s t : Prim d} {x : Loc d} {f : Loc d → PC d}

theorem slice (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun z => f (x.1, z)) x.2 :=
  hf.comp (f := Prod.mk x.1) (analyticAt_const.prod analyticAt_id)

theorem closed_gap (hf : AnalyticAt ℝ f x)
    (hp : Preserves (s.scale x.1 • std d) (t.scale x.1 • std d)
      (fderiv ℝ (fun z => f (x.1, z)) x.2)) :
    ContDiffAt ℝ 1 (gap f s t x.1) x.2 ∧ d1 (gap f s t x.1) x.2 = 0 := by
  have he : gap f s t x.1 =ᶠ[𝓝 x.2] s.gap t x.1 (fun z => f (x.1, z)) := by
    have hc : Tendsto (Prod.mk x.1) (𝓝 x.2) (𝓝 x) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
    have hd : fderiv ℝ (fun z => f (x.1, z)) z = AAll.d₂ f (x.1, z) :=
      ContinuousLinearMap.ext (Arr.Reg.slice hz)
    rw [Prim.gap, Pi.sub_apply, pull1, hd]
    rfl
  refine ⟨?_, (d1_congr he).trans ((s.d1_gap t _ (slice hf)).mpr hp)⟩
  exact ((contDiffAt_pull1 (m := 1) (t.analyticAt_slice _ _).contDiffAt
    (slice hf).contDiffAt le_rfl).sub (s.analyticAt_slice _ _).contDiffAt).congr_of_eventuallyEq he

def ray (x : Loc d) (r : ℝ) : Loc d := (x.1, r • x.2)

theorem exact_radialK {A : Arr d} (hk : A.K = radialK A.f s t)
    (ha : AnalyticAt ℝ A.K x)
    (h : ∀ r ∈ Icc (0:ℝ) 1, AnalyticAt ℝ A.f (ray x r) ∧
      Preserves (s.scale x.1 • std d) (t.scale x.1 • std d)
        (fderiv ℝ (A.red x.1) (r • x.2))) :
    A.Exact s t x := by
  have hh r (hr : r ∈ Icc (0:ℝ) 1) := closed_gap (s := s) (t := t) (h r hr).1 (h r hr).2
  have hd : HasFDerivAt (fun z => A.K (x.1, z)) (gap A.f s t x.1 x.2) x.2 := by
    rw [hk]
    exact hasFDerivAt_radial (x := x.2) (α := gap A.f s t x.1)
      (fun _ hr => (hh _ hr).1) (fun _ hr => (hh _ hr).2)
  intro v
  rw [← Arr.Reg.slice ha v, hd.fderiv]
  rfl

end

namespace Valid
variable (h : D.Valid)
include h

theorem s_bound : AAll D.patch D.S 1 :=
  h.S.relax fun i => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (D.τ_pos i).le (D.τ_le_one i)

theorem chart_bound (a) :
    AAll (D.patch ×ˢ m.disk) (fun i => D.chartMap i a) 1 :=
  (h.anchor_eval a).twoProj

theorem ray_mem {x : Loc d} (hx : x ∈ D.patch ×ˢ m.disk) {r} (hr : r ∈ Icc (0:ℝ) 1) :
    ray x r ∈ D.patch ×ˢ m.disk :=
  ⟨hx.1, (convex_closedBall ..).smul_mem_of_zero_mem
    (Metric.mem_closedBall_self h.radius_pos.le) hx.2 hr⟩

theorem scalar_bound (a) :
    AAll (D.patch ×ˢ m.disk) (fun i => (D.anchor i a).push.K) 1 := by
  have hi := AAll.ident (h.patch_disk.prod (isCompact_uIcc (a := (0:ℝ)) (b := 1)))
  have hv := hi.oneProj.twoProj
  have he := hi.oneProj.oneProj.pair ((hi.twoProj.scale hv).switch (one_mul _))
  have hm : MapsTo (fun z => ray z.1 z.2) ((D.patch ×ˢ m.disk) ×ˢ uIcc 0 1)
      (D.patch ×ˢ m.disk) := by
    rw [uIcc_of_le zero_le_one]; exact fun _ hz => h.ray_mem hz.1 hz.2
  have hf := (h.chart_bound a).pre he (fun _ => hm)
  have hd := ((h.chart_bound a).secondD.pre he (fun _ => hm)).applyL hv |>.switch (one_mul _)
  have hs := h.s_bound.pre hi.oneProj.oneProj (fun _ _ hz => hz.1.1)
  have h₁ := (AAll.constant (1:ℝ)).scale (hf.biline (Prim.bil (epochPrim d).wt) hd)
  have h₂ := hs.scale (he.twoProj.biline (Prim.bil 0) hv)
  exact ((h₁.minus h₂).integrate.switch (by rw [one_mul, one_mul]))

theorem chart_germ (i a) : ∀ x ∈ D.patch ×ˢ m.disk, Germ (D.chart i a) (D.S i) x := by
  induction i generalizing a with
  | zero =>
    rw [show D.S 0 = D.scale from funext D.S_zero]
    exact h.root.germ a
  | succ i ih =>
    intro x hx
    have he := (h.emb a).bound.analytic_on i x hx
    have hy := h.emb_maps i a hx
    have hf := (h.chart_bound m.cut).analytic_on i _ hy
    have hc := continuousAt_fst.prodMk he.continuousAt
    filter_upwards [h.germ i a x hx, he.eventually_analyticAt,
      hc.eventually (ih m.cut _ hy), hc.eventually hf.eventually_analyticAt]
        with y ge he gf hf
    rw [D.S_succ, mul_smul]
    have hd : fderiv ℝ (D.chart (i+1) a y.1) y.2 = _ :=
      fderiv_comp y.2 (f := D.s.emb (D.table i y.1) a) (g := D.chart i m.cut y.1)
        (slice hf).differentiableAt (slice he).differentiableAt
    rw [hd]
    exact gf.comp (ge.smul _)

theorem reg_anchor (i a) : ∀ x ∈ D.patch ×ˢ m.disk, (D.anchor i a).Reg x := by
  intro x hx
  have hf := (h.chart_bound a).analytic_on i
  have hk := (h.scalar_bound a).analytic_on i x hx
  refine ⟨h.positive _ _ hx.1, Prim.good_cut _ _, hf _ hx, hk, ?_⟩
  have he : ∀ᶠ y in 𝓝 x, ∀ r ∈ Icc (0:ℝ) 1,
      AnalyticAt ℝ (D.chartMap i a) (ray y r) ∧
        Preserves (D.S i y.1 • std d) (std d) (fderiv ℝ (D.chart i a y.1) (r • y.2)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have hc : ContinuousAt (fun z => ray z.1 z.2) (x, r) :=
      continuousAt_fst.fst.prodMk (continuousAt_snd.smul continuousAt_fst.snd)
    have hz := h.ray_mem hx hr
    exact hc.eventually ((hf _ hz).eventually_analyticAt.and (h.chart_germ i a _ hz))
  filter_upwards [hk.eventually_analyticAt, he] with y hk he
  refine exact_radialK rfl hk fun r hr => ?_
  rw [show (epochPrim d).scale y.1 = 1 from rfl, one_smul]
  exact he r hr

end Valid

/-! ## Including the endpoint marks -/

theorem Visits.stock {T rev x P} (hv : D.Visits T rev x P) :
    ∀ a ∈ T.word, a ∈ range D.atom := by
  intro a ha
  obtain ⟨_, hn⟩ := List.mem_iff_getElem?.mp ha
  exact (hv _ a hn).1

section
variable {T : Trip d} {x y : Loc d}

theorem forward (h : D.Valid) (hw : ∀ a ∈ T.word, a ∈ range D.atom)
    (hs : T.src.Reg x) (ht : T.dst.Reg y)
    (cs : T.src.cut = D.cut) (ct : T.dst.cut = D.cut)
    (he : T.go.eval x = y)
    (hc : ∀ n a, T.word[n]? = some a → (T.pref n).eval x ∈ a.core) :
    T.Forward x y := by
  have hv (a : Atom d) (ha : a ∈ T.word) : a.Valid := by
    obtain ⟨e, rfl⟩ := hw a ha
    exact (h.root.legit e).valid
  have hh n (hn : n ≤ T.word.length) : T.cut n = D.cut := by
    cases n with
    | zero => exact cs
    | succ n =>
      obtain ⟨e, he⟩ := hw _ (List.getElem_mem (show n < T.word.length from hn))
      rw [Trip.cut_succ (List.getElem?_eq_getElem (show n < T.word.length from hn)),
        ← he, h.root.dst]
  refine ⟨he, hs, ht, hv, fun {n a} hn => ?_, hc _ _, (hh _ le_rfl).trans ct.symm⟩
  obtain ⟨e, rfl⟩ := hw _ (List.mem_of_getElem? hn)
  rw [h.root.src, hh n (List.getElem?_eq_some_iff.mp hn).choose.le]

theorem Visits.hit {rev P} (hv : D.Visits T rev x P) (h : D.Valid)
    (hs : (T.start rev).Reg x) (ht : (T.finish rev).Reg ((T.map rev).eval x))
    (cs : (T.start rev).cut = D.cut) (ct : (T.finish rev).cut = D.cut) :
    T.Hit rev x ((T.map rev).eval x) := by
  cases rev
  · refine forward h hv.stock hs ht cs ct rfl fun n a hn => ?_
    have hh := (hv n a hn).2.1
    rw [Trip.toStop_false] at hh
    exact hh
  · exact forward h hv.stock ht hs ct cs (Arr.eval_eval_inv ..) fun n a hn => (hv n a hn).2.1

theorem mark_of_ge {n} (hn : T.word.length ≤ n) (b) :
    T.toStop b (.mark n) = T.toStop b (.mark T.word.length) := by
  change T.pref n * _ = _
  rw [Trip.pref_of_ge hn]
  rfl

end

theorem shift {E F : Type} [FastBox E] [FastBox F] {s : Set E} {f : ℕ → E → F}
    (h : AAll s f 1) (j) : AAll s (fun i => f (i+j)) 1 :=
  h.rebase _ wide_mem

def price (D : Session m) (i : ℕ) := (D.τ i ^ 2)⁻¹

theorem price_ge (D : Session m) (i) : 1 ≤ D.price i :=
  (inv_one (G := ℝ)).symm.trans_le (inv_anti₀ (pow_pos (D.τ_pos i) _)
    (pow_le_one₀ (D.τ_pos i).le (D.τ_le_one i)))

theorem price_bound (D : Session m) (j) : AAll D.patch (fun i _ => D.price (i+j)) D.price := by
  have hp i := one_pos.trans_le (D.price_ge i)
  refine (aAll_iff (fun i => (hp i).le)).mpr
    ⟨1, one_pos, _, hp j, fun i _ _ => (ABound.const _).mono ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (hp _), Nat.add_comm]
  simp only [price, τ, pow_add, mul_inv, mul_pow, le_refl]

namespace Valid
variable (h : D.Valid)
include h

theorem book {ι : Type} {l : Filter ι} (n : ι → ℕ) (j a) {x : ι → Loc d}
    (hx : ∀ᶠ i in l, x i ∈ D.patch ×ˢ m.disk) :
    Trip.Book (fun i => D.τ (n i)) 2 l (fun i => D.anchor (n i+j) a) x := by
  have hs : AAll D.patch (fun i => D.S (i+j)) D.price :=
    (shift h.s_bound j).relax fun i => by rw [Pi.one_apply, abs_one]; exact D.price_ge i
  have ht : AAll D.patch (fun i => (D.S (i+j))⁻¹) D.price := by
    refine (((shift h.inv j).times (D.price_bound j)).switch (one_mul _)).via fun i p => ?_
    rw [Pi.inv_apply, factor, div_eq_mul_inv, mul_inv, mul_assoc, price,
      inv_mul_cancel₀ (inv_ne_zero (pow_pos (D.τ_pos _) _).ne'), mul_one]
  have hp : ∀ᶠ i in l, (x i).1 ∈ D.patch := hx.mono fun _ hz => hz.1
  exact ⟨Eventually.of_forall fun _ => rfl, hs.rebase n hp, ht.rebase n hp,
    (shift (h.scalar_bound a) j).rebase n hx⟩

/-- Assemble slimness from visits and output estimates. -/
theorem slim {t : ℕ → Trip d} {rev s} (hv : D.VisitsBound t rev s)
    (j a b)
    (ha : ∀ i, (t i).start rev = D.anchor (i+j) a)
    (hb : ∀ i, (t i).finish rev = D.anchor i b)
    (hl : ∃ C, ∀ i, (t i).word.length ≤ C * D.price i)
    (hs : s ⊆ m.disk)
    (hm : ∀ i, MapsTo ((t i).map rev).eval (D.patch ×ˢ s) (D.patch ×ˢ m.disk))
    (he : AAll (D.patch ×ˢ s) (fun i => ((t i).map rev).eval) 1) :
    D.Slim t rev s := by
  have := h.regular.finite_edge
  have hs' : D.patch ×ˢ s ⊆ D.patch ×ˢ m.disk := prod_mono_right hs
  obtain ⟨C, hl⟩ := hl
  obtain ⟨r, hr, B, hv⟩ := hv
  have hz : AAll (D.patch ×ˢ s)
      (fun i => ((t i).toStop rev (.mark (t i).word.length)).eval) 1 := by
    cases rev
    · refine ((h.anchor_eval b).pre he hm).via fun i x => ?_
      change ((t i).toStop _ ((t i).first (!false))).eval x = _
      rw [Trip.toStop_last, hb, Arr.eval_mul]
    · refine ((shift (h.anchor_eval a) j).subdomain hs').via fun i x => ?_
      change ((t i).toStop true ((t i).first true)).eval x = _
      rw [Trip.toStop_first, ha]
  refine Trip.slim_of_marks (Eventually.of_forall fun _ => ⟨D.τ_pos _, D.τ_le_one _⟩)
    ?_ ?_ ⟨C, Eventually.of_forall fun _ => hl _⟩ ((AAll.ident h.patch_disk).subdomain hs') he ?_ ?_ ?_
  · refine wide_mem.mono fun z hz => (hv z.1 z.2 hz).hit h ?_ ?_ ?_ ?_
    · rw [ha]; exact h.reg_anchor _ _ _ (hs' hz)
    · rw [hb]; exact h.reg_anchor _ _ _ (hm _ hz)
    · rw [ha]; rfl
    · rw [hb]; rfl
  · refine ⟨_, finite_range D.atom, ?_, wide_mem.mono fun z hz => (hv _ _ hz).stock⟩
    rintro _ ⟨_, rfl⟩
    exact h.root.legit _
  · obtain ⟨s, hs, C, _, hz⟩ := hz.one
    refine ⟨_, lt_min hr hs, max B C, wide_mem.mono fun z hx n => ?_⟩
    rcases lt_or_ge n (t z.1).word.length with hn | hn
    · exact ((hv z.1 z.2 hx n _ (List.getElem?_eq_getElem hn)).2.2.shrink
        (min_le_left _ _)).mono (le_max_left _ _)
    · rw [mark_of_ge hn]
      exact ((hz z.1 z.2 hx).shrink (min_le_right _ _)).mono (le_max_right _ _)
  · simp only [ha]
    exact h.book _ j a (wide_mem.mono fun _ hx => hs' hx)
  · simp only [hb]
    exact h.book _ 0 b (wide_mem.mono fun _ hx => hm _ hx)

/-! ## The three basic families -/

theorem slim_nil (a) : D.Slim (fun i => .nil (D.anchor i a)) false m.disk := by
  refine h.slim ?_ 0 a a (fun _ => rfl) (fun _ => rfl) ⟨0, ?_⟩ (Subset.refl _) ?_ ?_
  · refine ⟨1, one_pos, 1, fun _ _ _ n c hc => ?_⟩
    rw [Trip.nil_word, List.getElem?_nil] at hc; contradiction
  · simp
  · intro i
    rw [Trip.nil_map]
    exact fun _ hx => hx
  · refine (AAll.ident h.patch_disk).via fun _ _ => ?_
    rw [Trip.nil_map, Arr.eval_one]

theorem len_bound (i) : (D.s.len : ℝ) ^ i ≤ D.price i := by
  rw [price, τ, inv_pow, inv_inv]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h.planned.len_ub _).trans
    (le_self_pow₀ (one_le_pow₀ D.one_le_M) two_ne_zero)

theorem slim_trip (e : m.Edge) : D.Slim (fun i => D.trip i e) false e.K := by
  refine h.slim (h.trip_visits e) 0 e.src e.tgt (fun _ => rfl) (fun _ => rfl)
    ⟨1, fun i => ?_⟩ (h.edge_disk e) (fun i x hx => ?_) ?_
  · rw [h.trip_length, Nat.cast_pow, one_mul]
    exact h.len_bound _
  · rw [Trip.map_false, Arr.eval, Arr.f, h.trip_red]
    exact ⟨hx.1, interior_subset ((h.safe i _ hx.1).actual_in e hx.2)⟩
  · have hp := ((AAll.ident h.patch_disk).subdomain (prod_mono_right (h.edge_disk e))).oneProj
    refine (hp.pair ((h.table e false).bound.follow e.word.contDiff_act)).via fun _ _ => ?_
    rw [Trip.map_false, Arr.eval, Arr.f, h.trip_red]
    rfl

theorem slim_link (b) : D.Slim (fun i => D.link i b) b (D.q.band D.M) := by
  refine h.slim (h.link_visits b) 1 (m.port b) (m.port b)
    (fun _ => Trip.start_oriented ..) (fun _ => Trip.finish_oriented ..)
    ⟨(D.s.linkPath b).length, fun i => ?_⟩ h.band_disk (fun i x hx => ?_) ?_
  · rw [h.link_length, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (h.len_bound _) (Nat.cast_nonneg _)
  · rw [Arr.eval, Arr.f, h.link_red]
    exact ⟨hx.1, interior_subset ((h.safe i _ hx.1).link_in b hx.2)⟩
  · have hp := ((AAll.ident h.patch_disk).subdomain (prod_mono_right h.band_disk)).oneProj
    refine (hp.pair (h.link b).bound).via fun _ _ => ?_
    rw [Arr.eval, Arr.f, h.link_red]

end Valid
end Session

public theorem predict : PredictSpec :=
  fun h => ⟨h.reg_anchor, h.anchor_here, h.chart_disjoint, h.chart_bound, h.scalar_bound,
    h.slim_nil, h.slim_trip, h.slim_link⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
