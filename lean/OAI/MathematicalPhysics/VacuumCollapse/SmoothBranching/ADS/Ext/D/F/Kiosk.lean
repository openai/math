module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutCounters
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Compatible and dual rotations

We use a (not necessarily orthogonal) decomposition of glider
rotation rows into compatible ones, with no jump across connectors,
and rows dual to connectors. Here we verify the requisite identities
and estimates. We also interpolate these rows for use with an
auxiliary scalar parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Kiosk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.TabOp Function J
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom]

section
variable (k : Kiosk)

/-- The rotation induced on blocks. -/
def sumSpin (u : k.Glider → K) (m : k.Stop × Fin 2) : K :=
  ∑ i : Fin k.c.singers, u (m.1, m.2, i)

theorem compat_eq : k.compat = eye k.Glider - mm (tm k.jump) k.dual := by
  funext i j
  simp only [compat, Pi.sub_apply, eye]
  split <;> simp [*, mm, dot, tm]

theorem sumSpin_lift {u} (hu : Lifts u) : Lifts (k.sumSpin u) :=
  LiftsOn.sum fun i _ => (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const i))).post hu

theorem crew_sumSpin (u) (p) : (k.crew p).dot u = tap (k.sumSpin u) p :=
  k.crew_dot p u

theorem sumSpin_dual (i) : k.sumSpin (k.dual i) = k.circuit.dual i := by
  funext m
  simp [sumSpin, dual, mul_div_cancel₀ _ (NeZero.ne (k.c.singers : K))]

variable [GenericTheory]

theorem jump_dot (u) (i) :
    dot (k.jump i) u =
      (k.crew (k.circuit.src (.inr i))).dot u - (k.crew (k.circuit.dst i)).dot u := by
  simp only [dot, jump, sub_mul, integralZ_sub]
  exact congrArg₂ (· - ·) (tabInt_word _ u) (tabInt_word _ u)

theorem gap (u) (i) :
    k.circuit.gap (k.sumSpin u) i = dot u (k.jump i) := by
  rw [Circuit.gap, dot_comm, jump_dot, crew_sumSpin, crew_sumSpin]

namespace Good
variable {k} {H} (h : k.Good H)
include h

theorem lift_compat : Lifts (uncurry k.compat) := by
  rw [compat_eq]
  exact lifts_eye.tabSub (h.lift_jump.tabTM.tabMM h.lift_dual)

theorem lift_axial : Lifts k.axial := by
  unfold axial
  simp only [div_eq_mul_inv]
  exact ((LiftsOn.const _).word_dot (h.lift_compat.restrict _)).mul (.const _)

theorem mm_dual_jump : mm k.dual (tm k.jump) = eye k.Connector := by
  funext i j
  rw [mm_apply, tm_tm, ← Kiosk.gap, sumSpin_dual]
  exact h.ok.left_inv i j

theorem mm_compat_jump : mm k.compat (tm k.jump) = 0 := by
  rw [compat_eq, sub_mm, eye_mm, mm_assoc h.lift_jump.tabTM h.lift_dual h.lift_jump.tabTM,
    h.mm_dual_jump, mm_eye, sub_self]

theorem mm_dual_compat : mm k.dual k.compat = 0 := by
  rw [compat_eq, mm_sub, mm_eye, ← mm_assoc h.lift_dual h.lift_jump.tabTM h.lift_dual,
    h.mm_dual_jump, eye_mm, sub_self]

theorem mm_compat : mm k.compat k.compat = k.compat := by
  conv => lhs; arg 2; rw [compat_eq]
  rw [mm_sub, mm_eye, ← mm_assoc h.lift_compat h.lift_jump.tabTM h.lift_dual,
    h.mm_compat_jump, zero_mm, sub_zero]

open Classical in
theorem dual_jump (i j) :
    (∫ᶻ l, k.dual i l * k.jump j l ∂tabZ k.Glider) = if i = j then 1 else 0 :=
  congrFun (congrFun h.mm_dual_jump i) j

theorem compat_jump (j i) :
    (∫ᶻ l, k.compat j l * k.jump i l ∂tabZ k.Glider) = 0 :=
  congrFun (congrFun h.mm_compat_jump j) i

theorem dual_compat (i j) :
    (∫ᶻ l, k.dual i l * k.compat l j ∂tabZ k.Glider) = 0 :=
  congrFun (congrFun h.mm_dual_compat i) j

theorem compat_compat (i j) :
    (∫ᶻ l, k.compat i l * k.compat l j ∂tabZ k.Glider) = k.compat i j :=
  congrFun (congrFun h.mm_compat i) j

theorem compat_axial (j) (i : k.outside.Voice) :
    (k.crew (k.port (.inl i))).dot (k.compat j) =
      k.axial j * (k.outside.front i).freq := by
  have r := h.ok.rotates _ (k.sumSpin_lift (h.lift_compat.tabRow j))
    (fun i => (k.gap _ _).trans (h.compat_jump j i)) i
  rw [axial, crew_sumSpin, crew_sumSpin]
  exact r.trans (show _ = k.sumSpin (k.compat j) (k.circuit.base, 1) /
      (k.c.G * k.c.mz) * _ by rw [div_mul_eq_div_div]; ring)

end Good

end

/-! ## Conditioning -/

section

theorem jump_price (k : Kiosk) (i j) : Price 0 (k.jump i j) :=
  Price.sub (.intCast _) (.intCast _)

namespace Good
variable {k : Kiosk} {H} (h : k.Good H)
include h

theorem dual_price (i j) : Price (-k.c.circuitFee) (k.dual i j) := by
  unfold dual
  have t : Low 0 (k.c.singers : K) := by
    refine ExactPrice.one.low.of_abs_le ?_
    rw [abs_one]
    exact le_trans (by exact_mod_cast NeZero.one_le) (le_abs_self _)
  simpa only [sub_zero] using (h.ok.price_dual i (j.1, j.2.1)).div t

theorem glider_cost : Price (-k.c.circuitFee) (tabCard k.Glider) := by
  rw [tabCard_prod, tabCard_prod, tabCard_fin, tabCard_fin]
  zprice [h.ok.stations]

variable [GenericTheory]

theorem compat_price (i j) : Price (-2 * k.c.circuitFee) (k.compat i j) := by
  rw [compat]
  refine Price.sub ?_ ?_
  · split
    · exact Price.one.mono (by eprice [k.c.y.pos])
    · exact Price.zero
  · rw [show -2 * k.c.circuitFee =
      -k.c.circuitFee + (0 + -k.c.circuitFee) by ring]
    exact price_tabInt h.ok.connections
      ((h.lift_jump.tabCol i).mul (h.lift_dual.tabCol j))
      (fun l => (k.jump_price l i).mul (h.dual_price l j))

theorem axial_price (v : k.c.Valid) (i) : Price 0 (k.axial i) := by
  rw [axial, crew_sumSpin]
  have z : Price (-2 * k.c.circuitFee) (k.sumSpin (k.compat i) (k.circuit.base, 1)) :=
    Price.sum fun _ _ => h.compat_price i _
  exact (z.div v.ref_low).mono (by eprice [k.c.y.pos])

end Good
end

/-! ## Scrolls

We need to probe rotations parametrically and uniformly, even on
large tablets. Embed row indices into a single scalar parameter.
Keep interpolated rows multiples of individual rows; this way they
satisfy the same linear conditions. -/

structure Scroll (k : Kiosk) (I : Type) where
  coord : I → K
  rel : K → k.Glider → K
  shift : K → K

namespace Scroll
variable {k : Kiosk} {I R : Type}

structure Plays [Reps I R] (g : k.Scroll I) (u : I → k.Glider → K) (s : I → K) :
    Prop where
  coord : Lifts g.coord
  lift_rel : Lifts (uncurry g.rel)
  uniform_rel (j) : UniformZ 0 (fun t => g.rel t j)
  uniform_shift : UniformZ 0 g.shift
  price_rel (t j) : Price (-2 * k.c.circuitFee) (g.rel t j)
  price_shift (t) : Price 0 (g.shift t)
  rel (i) : g.rel (g.coord i) = u i
  shift (i) : g.shift (g.coord i) = s i
  multiple (t) : (g.rel t = 0 ∧ g.shift t = 0) ∨
    ∃ i b, g.rel t = b • u i ∧ g.shift t = b * s i

structure Compatible (g : k.Scroll I) : Prop where
  jump (t i) : dot (g.rel t) (k.jump i) = 0
  exterior (t i) :
    (k.crew (k.port (.inl i))).dot (g.rel t) = g.shift t * (k.outside.front i).freq

end Scroll

namespace Splice
omit [Request] [Design] [Forecast]

open ZoomCalc.K

private def bump (t : K) : K :=
  smoothTransition (1 - 2 * t) * smoothTransition (1 + 2 * t)

private theorem bump_zero : bump 0 = 1 := by simp [bump]

private theorem bump_price (t : K) : Price 0 (bump t) :=
  (zero_add (0 : ℝ)) ▸ (Price.smoothTransition _).mul (Price.smoothTransition _)

private theorem bump_supp {t : K} (h : bump t ≠ 0) : -1 < 2 * t ∧ 2 * t < 1 := by
  have p {u : K} (g : smoothTransition u ≠ 0) : 0 < u :=
    lt_of_not_ge fun a => g (smoothTransition.zero_of_nonpos a)
  constructor <;> linarith only [p (left_ne_zero_of_mul h), p (right_ne_zero_of_mul h)]

private theorem bump_sep {t x y : K} (i : IntK x) (j : IntK y)
    (hx : bump (t - x) ≠ 0) (hy : bump (t - y) ≠ 0) : x = y :=
  (lt_trichotomy x y).elim
    (fun h => by linarith only [i.add_one_le j h, bump_supp hx, bump_supp hy])
    (fun s => s.resolve_right fun h => by
      linarith only [j.add_one_le i h, bump_supp hx, bump_supp hy])

private theorem bump_lift : Lifts bump :=
  let t := ((LiftsOn.const 2).mul LiftsOn.id : Lifts fun x : K => 2 * x)
  ((LiftsOn.const 1).sub t).smoothTransition.mul ((LiftsOn.const 1).add t).smoothTransition

private theorem bump_hol [ElemTheory] (z x : K) :
    Hol (fun t => bump (t - x)) (disc 0 z) := by
  let f (t : K) := 2 * (t - x)
  have hf : Hol f (disc 0 z) := (Hol.const _).mul (Hol.id.sub (.const x))
  have s (t) (ht : t ∈ disc 0 z) : High 0 (f t - f z) := by
    rw [show f t - f z = 2 * (t - z) by unfold f; ring]
    zprice [mem_disc.mp ht]
  refine ((hol_smoothTransition (1 - f z)).comp ((Hol.const _).sub hf) ?_).mul
    ((hol_smoothTransition (1 + f z)).comp ((Hol.const _).add hf) ?_)
  · intro t ht; rw [mem_disc, sub_sub_sub_cancel_left]; exact (s t ht).sub_symm
  · intro t ht; rw [mem_disc, add_sub_add_left_eq_sub]; exact s t ht

variable {I R : Type} [Reps I R] [Tabular I] {e : I → K}

private def feed (e : I → K) (f : I → K) (t : K) : K :=
  ∫ᶻ i, bump (t - e i) * f i ∂tabZ I

open ZoomCalc.LiftsOn renaming id → lid

variable [GenericTheory]

private theorem feed_uniform [IntegrationTheory] [ElemTheory]
    (he : Lifts e) {f : I → K} (hf : Lifts f) :
    UniformZ 0 (feed e f) where
  lifts := (((lid.fst.sub (lid.snd.post he)).post bump_lift).mul (lid.snd.post hf)).tabInt
  hol _ := hol_integralZ (fun _ _ => (bump_hol ..).mul (.const _))
    (fun _ _ => Lifts.integrableZ ((((LiftsOn.const _).sub he).post bump_lift).mul hf) _)

variable (hi : Injective e) (hint : ∀ i, IntK (e i))
include hi hint

private theorem feed_here (f : I → K) {t i} (h : bump (t - e i) ≠ 0) :
    feed e f t = bump (t - e i) * f i := by
  refine tabInt_single i ?_
  intro j n
  refine mul_eq_zero_of_left (not_not.mp (fun b => ?_)) _
  exact n (hi (bump_sep (hint j) (hint i) b h))

private theorem feed_center (f : I → K) (i : I) :
    feed e f (e i) = f i := by
  rw [feed_here hi hint _ (i := i) (by rw [sub_self, bump_zero]; exact one_ne_zero),
    sub_self, bump_zero, one_mul]

omit [GenericTheory] hi hint in
private theorem feed_off (f : I → K) {t} (h : ∀ i, bump (t - e i) = 0) :
    feed e f t = 0 :=
  tabInt_zero fun i => mul_eq_zero_of_left (h i) _

private theorem feed_price {p : ℝ} {f : I → K} (h : ∀ i, Price p (f i)) (t : K) :
    Price p (feed e f t) := by
  by_cases g : ∀ i, bump (t - e i) = 0
  · rw [feed_off _ g]; exact Price.zero
  push Not at g
  obtain ⟨i, b⟩ := g
  rw [feed_here hi hint _ b]
  simpa only [zero_add] using (bump_price (t - e i)).mul (h i)

end Splice

variable [GenericTheory] [IntegrationTheory] [ElemTheory] {k : Kiosk}
open Splice

private theorem scrolls {I R : Type} [Reps I R] [Tabular I]
    {u : I → k.Glider → K} {s : I → K}
    (hu : Lifts (uncurry u)) (hs : Lifts s)
    (pu : ∀ i j, Price (-2 * k.c.circuitFee) (u i j)) (ps : ∀ i, Price 0 (s i)) :
    ∃ g : k.Scroll I, g.Plays u s := by
  obtain ⟨e, he, hi, hr⟩ := TableTheory.enumerate (A := I)
  have ht (i) : IntK (e i) := ((Set.ext_iff.mp hr _).mp ⟨_, rfl⟩).1
  refine ⟨⟨e, fun t j => feed e (tm u j) t, feed e s⟩, he, ?_,
    fun j => feed_uniform he (hu.tabCol j), feed_uniform he hs,
    fun _ j => feed_price hi ht (fun i => pu i j) _, feed_price hi ht ps,
    fun i => funext fun j => feed_center hi ht (tm u j) i, feed_center hi ht s, ?_⟩
  · exact (((LiftsOn.id.fst.fst.sub (LiftsOn.id.snd.post he)).post bump_lift).mul
      (hu.tabRead LiftsOn.id.snd LiftsOn.id.fst.snd)).tabInt
  · intro t
    by_cases h : ∀ i, Splice.bump (t - e i) = 0
    · exact Or.inl ⟨funext fun j => feed_off (tm u j) h, feed_off s h⟩
    push Not at h
    obtain ⟨i, b⟩ := h
    exact Or.inr ⟨i, _, funext fun j => feed_here hi ht (tm u j) b, feed_here hi ht s b⟩

omit [IntegrationTheory] [ElemTheory] in
private theorem crew_knob (u : k.Glider → K) (p : k.Port) (b : K) :
    (k.crew p).dot (b • u) = b * (k.crew p).dot u := by
  have e (v : k.Glider → K) : dot (fun i => k.crew p i) v = (k.crew p).dot v :=
    tabInt_word _ v
  rw [← e, ← e, dot_smul]

namespace Good
variable {H} (h : k.Good H)
include h

theorem compat_scroll (v : k.c.Valid) :
    ∃ g : k.Scroll k.Glider, g.Plays k.compat k.axial ∧ g.Compatible := by
  obtain ⟨g, pg⟩ := scrolls h.lift_compat h.lift_axial h.compat_price (h.axial_price v)
  refine ⟨g, pg, ?_, ?_⟩
  · intro t i
    rcases pg.multiple t with ⟨e, -⟩ | ⟨j, b, e, -⟩
    · rw [e, zero_dot]
    · rw [e, smul_dot]
      exact mul_eq_zero_of_right _ (h.compat_jump j i)
  · intro t i
    rcases pg.multiple t with ⟨e, d⟩ | ⟨j, b, e, d⟩
    · rw [d, zero_mul]
      rw [e, ← zero_smul K (0 : k.Glider → K), crew_knob, zero_mul]
    · rw [e, crew_knob, h.compat_axial, d, mul_assoc]

theorem dual_scroll :
    ∃ g : k.Scroll k.Connector, g.Plays k.dual 0 ∧ g.shift = 0 := by
  obtain ⟨g, pg⟩ := scrolls h.lift_dual (.const 0)
    (fun i j => (h.dual_price i j).mono (by eprice [k.c.y.pos])) (fun _ => .zero)
  refine ⟨g, pg, ?_⟩
  funext t
  rcases pg.multiple t with ⟨-, d⟩ | ⟨j, b, -, d⟩
  · exact d
  · exact d.trans (mul_zero _)

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Kiosk
