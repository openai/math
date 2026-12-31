module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Gauges and asymptotic comparisons

Open `Ultra`. In the nonstandard notation of `SmoothBranching.Ultra.Base` and
`SmoothBranching.Ultra.Budget`, a bound `x ≲g[b, p] r` means the gauge `p` of `x`
is finite and `≲[b]` the scale `r`. More precisely
`∃ s : Hy ℝ, Ev (p x s) ∧ s ≲[b] r`.
For little-o use `x ≺₀g[b, p] r`. Omit the budget to use base (standard constants).

API overview:

* If `hx : x ≲g[b, p] r` then
  `hx.mem` (eventually finite), `hx.congr he` (eventual equality of inputs),
  `hx.trans hrs` (with `hrs : r ≲[b] s`).
* If in addition `hp : EvValid p`, i.e. `Ev p.Valid`, then
  `hp.norm hx : p.norm x ≲[b] r`, `hp.add hx hy` (same scale),
  `hp.smul ha hx` (with `ha : a ≲[b] s`; gives scale `s * r`), ...
* Same for little-o: lemmas taking `GBound R p x r` work for both relations.
* `hp.uniform`, `hp.uniform_const` give uniformization of bounds.
* `hp.bound_iff`, `hp.little_iff` unfold base estimates with standard constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Ultra
open scoped FilterAll

open Filter

variable {E F : Hy (Type*)}

/-- A gauge bound up to losses (or with a little-oh gain, etc.). -/
def GBound (R : Hy ℝ → Hy ℝ → Prop) (p : [UIdx] → Gauge E) (x : [UIdx] → E)
    (r : Hy ℝ) : Prop :=
  ∃ s : Hy ℝ, Ev (p x s) ∧ R s r

scoped notation:50 x:51 " ≲g[" p "] " y:51 => GBound (Budget.Bound Budget.base) p x y
scoped notation:50 x:51 " ≲g[" b ", " p "] " y:51 => GBound (Budget.Bound b) p x y
scoped notation:50 x:51 " ≺₀g[" p "] " y:51 => GBound (Budget.Little Budget.base) p x y
scoped notation:50 x:51 " ≺₀g[" b ", " p "] " y:51 => GBound (Budget.Little b) p x y

/-- Eventually a valid gauge. -/
def EvValid [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E] (p : [UIdx] → Gauge E) : Prop :=
  Ev p.Valid

/-- Either `≲[b]` or `≺₀[b]`. -/
class GRel (R : Hy ℝ → Hy ℝ → Prop) (b : outParam Budget) : Prop where
  either : R = b.Bound ∨ R = b.Little

instance (b : Budget) : GRel b.Bound b := ⟨.inl rfl⟩
instance (b : Budget) : GRel b.Little b := ⟨.inr rfl⟩

/-! ## Scalar lemmas -/

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}

namespace GRel

variable [hr : GRel R b] {x y z w : Hy ℝ}

include hr

theorem zero : R 0 y := by
  rcases hr.either with rfl | rfl
  · exact b.of_bound .zero
  · exact .inl (.of_forall rfl)

theorem bound (h : R x y) : x ≲[b] y := by
  rcases hr.either with rfl | rfl
  · exact h
  · exact h.elim (fun h => b.of_bound ((bound_zero_iff.mpr h).trans .zero))
      (fun h => h.bound)

theorem pre (h : x ≲[b] y) (g : R y z) : R x z := by
  rcases hr.either with rfl | rfl
  · exact h.trans g
  · rcases g with g | g
    · exact .inl (by_contra fun hx => ev_not.mp (h.nz (ev_not.mpr hx)) g)
    · exact .inr (fun h' => g (h'.trans h))

theorem post (h : R x y) (g : y ≲[b] z) : R x z := by
  rcases hr.either with rfl | rfl
  · exact h.trans g
  · exact h.imp_right fun h h' => h (g.trans h')

theorem abs (h : R x y) : R |x| y := pre (b.of_bound (abs_same x).1) h

theorem add (h : R x z) (g : R y z) : R (x + y) z := by
  rcases bound_total x y with h' | h'
  · exact pre (b.of_bound (h'.add .rfl)) g
  · exact pre (b.of_bound (.add .rfl h')) h

theorem mul_left (h : R x y) (g : z ≲[b] w) : R (x*z) (y*w) := by
  apply post _ ((Budget.Bound.refl y).mul g)
  rcases hr.either with rfl | rfl
  · exact h.mul (.refl z)
  rcases h with h | h
  · exact .inl (h.mono fun hx => zero_mul z ▸ congrArg (· * z) hx)
  by_cases hz : Ev (z = 0)
  · exact .inl (hz.mono fun hz => by change x*z = 0; rw [hz, mul_zero])
  refine .inr ?_
  rintro ⟨C, hC, _, h'⟩
  apply h
  refine b.of_at hC ?_
  filter_upwards [h', ev_not.mpr hz] with i hi hz
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  simpa only [abs_mul, mul_assoc] using hi

theorem mul_right (h : x ≲[b] y) (g : R z w) : R (x*z) (y*w) := by
  simpa only [mul_comm] using mul_left g h

theorem scale (h : R x 1) (y : Hy ℝ) : R (x*|y|) y := by
  simpa only [one_mul] using mul_left h (b.of_bound (abs_same y).1)

theorem uniform {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι]
    (s : [UIdx] → ι → Prop) (f g : [UIdx] → ι → ℝ)
    (h : ∀ i : ([UIdx] → ι), Ev (s i) → R (f i) (g i)) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 < C) ∧ Ev (∀ i, s i → |f i| ≤ C * |g i|) := by
  rcases hr.either with rfl | rfl
  · obtain ⟨C, hC, h⟩ := b.uniform s f g h
    exact ⟨C, b.bound_one.mpr hC, h⟩
  · obtain ⟨C, hC, h⟩ := b.uniform_little s f g h
    exact ⟨C, hC.little, h⟩

end GRel

variable {p p' : [UIdx] → Gauge E} {q : [UIdx] → Gauge F}
variable {x y : [UIdx] → E} {r s : Hy ℝ}

/-! ## Basic gauge estimates -/

namespace GBound

theorem of_ball (h : Ev (p x r)) : x ≲g[b, p] r := ⟨r, h, .refl _⟩

theorem mem (h : GBound R p x r) : Ev (p.mem x) :=
  let ⟨_, hs, _⟩ := h; hs.mono fun hs => ⟨_, hs⟩

theorem congr (h : GBound R p x r) (hxy : Ev (x = y)) : GBound R p y r :=
  let ⟨s, hs, g⟩ := h; ⟨s, filter_all _i => show p y s from ¡hxy ▸ ¡hs, g⟩

theorem map {z : [UIdx] → F} (h : GBound R p x r) (g : Ev (∀ s, p x s → q z s)) :
    GBound R q z r :=
  let ⟨s, hs, h⟩ := h; ⟨s, filter_all _i => (¡g) _ ¡hs, h⟩

theorem mono {b' : Budget} (h : x ≲g[b, p] r) (hb : b ≤ b') : x ≲g[b', p] r :=
  let ⟨s, hs, g⟩ := h; ⟨s, hs, g.mono hb⟩

theorem little_mono {b' : Budget} (h : x ≺₀g[b, p] r) (hb : b' ≤ b) : x ≺₀g[b', p] r :=
  let ⟨s, hs, g⟩ := h; ⟨s, hs, g.imp_right fun g h => g (h.mono hb)⟩

variable [hr : GRel R b]
include hr

theorem bound (h : GBound R p x r) : x ≲g[b, p] r :=
  let ⟨s, hs, g⟩ := h; ⟨s, hs, GRel.bound g⟩

theorem trans (h : GBound R p x r) (hrs : r ≲[b] s) : GBound R p x s :=
  let ⟨t, ht, g⟩ := h; ⟨t, ht, GRel.post g hrs⟩

theorem trans_base (h : GBound R p x r) (hrs : r ≲ s) : GBound R p x s :=
  h.trans (b.of_bound hrs)

theorem trans_rel (h : x ≲g[b, p] r) (hrs : R r s) : GBound R p x s :=
  let ⟨t, ht, g⟩ := h; ⟨t, ht, GRel.pre g hrs⟩

theorem apply {f : [UIdx] → E → F} (hf : GBound R (p.op q) f r) (hx : x ≲g[b, p] s) :
    GBound R q (f x) (r * s) :=
  let ⟨r', hf, hr'⟩ := hf; let ⟨s', hx, hs'⟩ := hx
  ⟨r'*s', filter_all _i => (¡hf).2 ¡hx, GRel.mul_left hr' hs'⟩

theorem apply_right {f : [UIdx] → E → F} (hf : f ≲g[b, p.op q] r) (hx : GBound R p x s) :
    GBound R q (f x) (r * s) :=
  let ⟨r', hf, hr'⟩ := hf; let ⟨s', hx, hs'⟩ := hx
  ⟨r'*s', filter_all _i => (¡hf).2 ¡hx, GRel.mul_right hr' hs'⟩

end GBound

theorem gbound_ofNorm_iff [hr : GRel R b] [∀ [UIdx], SeminormedAddCommGroup E] :
    GBound R Gauge.ofNorm x r ↔ R ‖x‖ r := by
  refine ⟨?_, fun h => ⟨‖x‖, .of_forall (le_refl _), h⟩⟩
  rintro ⟨s, hs, g⟩
  exact GRel.pre (b.of_bound (.of_le (.of_forall (norm_nonneg x)) hs)) g

variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]

namespace EvValid

variable (hp : EvValid p)
include hp

theorem ev : Ev p.Valid := hp

theorem neg (hx : GBound R p x r) : GBound R p (-x) r :=
  hx.map (filter_all _i => fun _ => (¡hp).neg)

theorem zero_iff : x ≲g[b, p] 0 ↔ Ev (p x 0) := by
  refine ⟨?_, .of_ball⟩
  rintro ⟨s, hs, ⟨C, _, _, h⟩⟩
  have : Ev (s = 0) := by simpa using h
  exact filter_all _i => (¡hp).mono ¡hs (¡this).le

variable [hr : GRel R b]
include hr

theorem norm (hx : GBound R p x r) : R (p.norm x) r :=
  let ⟨_, hs, g⟩ := hx
  GRel.pre (b.of_bound (.of_le (filter_all _i => (¡hp).norm_nonneg _)
    (filter_all _i => (¡hp).norm_le ¡hs))) g

theorem iff : GBound R p x r ↔ Ev (p.mem x) ∧ R (p.norm x) r :=
  ⟨fun h => ⟨h.mem, hp.norm h⟩,
    fun ⟨hx, h⟩ => ⟨p.norm x, filter_all _i => (¡hp).self ¡hx, h⟩⟩

theorem zero : GBound R p 0 r :=
  ⟨0, filter_all _i => (¡hp).zero, GRel.zero⟩

theorem add (hx : GBound R p x r) (hy : GBound R p y r) :
    GBound R p (x + y) r :=
  let ⟨s, hx, hs⟩ := hx; let ⟨t, hy, ht⟩ := hy
  ⟨s+t, filter_all _i => (¡hp).add ¡hx ¡hy, GRel.add hs ht⟩

theorem sub (hx : GBound R p x r) (hy : GBound R p y r) :
    GBound R p (x - y) r := by
  simpa only [sub_eq_add_neg] using hp.add hx (hp.neg hy)

theorem smul {a : Hy ℝ} (ha : a ≲[b] s) (hx : GBound R p x r) :
    GBound R p (a • x) (s * r) :=
  let ⟨t, hx, ht⟩ := hx
  ⟨|a| * t, filter_all _i => (¡hp).smul a ¡hx, GRel.mul_right (GRel.abs ha) ht⟩

theorem smul_left {a : Hy ℝ} (ha : R a s) (hx : x ≲g[b, p] r) :
    GBound R p (a • x) (s * r) :=
  let ⟨t, hx, ht⟩ := hx
  ⟨|a| * t, filter_all _i => (¡hp).smul a ¡hx, GRel.mul_left (GRel.abs ha) ht⟩

theorem sum {ι : Type*} {z : [UIdx] → ι → E} {t : Finset ι}
    (h : ∀ i ∈ t, GBound R p (z i) r) : GBound R p (∑ i ∈ t, z i) r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hp.zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact hp.add (h _ (Finset.mem_insert_self ..)) (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem both_iff (hq : EvValid p') :
    GBound R (p.both p') x r ↔ GBound R p x r ∧ GBound R p' x r := by
  refine ⟨fun h => ⟨h.map (.of_forall fun _ h => h.1), h.map (.of_forall fun _ h => h.2)⟩, ?_⟩
  rintro ⟨⟨s, hs, h⟩, t, ht, g⟩
  refine ⟨s+t, ?_, GRel.add h g⟩
  exact filter_all _i => ⟨(¡hp).mono ¡hs (le_add_of_nonneg_right ((¡hq).nonneg ¡ht)),
    (¡hq).mono ¡ht (le_add_of_nonneg_left ((¡hp).nonneg ¡hs))⟩

end EvValid

section Uniformization

/-! ## Uniformization -/

variable {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι]
variable [hr : GRel R b]
include hr

/-- Testing bounds on hyper-inputs gives one common bound. -/
theorem gbound_uniform (s : [UIdx] → ι → Prop) (p : [UIdx] → ι → Gauge E)
    (x : [UIdx] → ι → E) (r : [UIdx] → ι → ℝ) (hp : Ev (∀ i, s i → (p i).Valid))
    (h : ∀ i : ([UIdx] → ι), Ev (s i) → GBound R (p i) (x i) (r i)) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 < C) ∧ Ev (∀ i, s i → p i (x i) (C * |r i|)) := by
  have hm : Ev (∀ i, s i → (p i).mem (x i)) :=
    ev_forall'.mpr fun i => ev_imp.mpr fun hi => (h i hi).mem
  obtain ⟨C, hC, hc, g⟩ := GRel.uniform (R := R) s (fun i => (p i).norm (x i)) r
    fun i hi => EvValid.norm (filter_all _i => (¡hp) i ¡hi) (h i hi)
  refine ⟨C, hC, hc, ?_⟩
  exact filter_all _i => fun i hi => ((¡hp) i hi).ball_iff.mpr
    ⟨(¡hm) i hi, (le_abs_self _).trans ((¡g) i hi)⟩

theorem EvValid.uniform (hp : EvValid p) (s : [UIdx] → ι → Prop) (x : [UIdx] → ι → E)
    (r : [UIdx] → ι → ℝ) (h : ∀ i : ([UIdx] → ι), Ev (s i) → GBound R p (x i) (r i)) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 < C) ∧ Ev (∀ i, s i → p (x i) (C * |r i|)) :=
  gbound_uniform s (fun _ => p) x r (filter_all _i => fun _ _ => ¡hp) h

theorem EvValid.uniform_const (hp : EvValid p) (s : [UIdx] → ι → Prop)
    (x : [UIdx] → ι → E) (r : Hy ℝ) (h : ∀ i : ([UIdx] → ι), Ev (s i) → GBound R p (x i) r) :
    ∃ t : Hy ℝ, R t r ∧ Ev (0 ≤ t) ∧ Ev (∀ i, s i → p (x i) t) :=
  let ⟨_, hC, hc, h⟩ := hp.uniform s x (fun _ => r) h
  ⟨_, GRel.scale hC r, hc.mono fun hc => mul_nonneg hc.le (abs_nonneg _), h⟩

theorem gbound_all_iff {p : [UIdx] → ι → Gauge E} (hp : Ev (∀ i, (p i).Valid)) :
    GBound R (Gauge.all p) x r ↔ ∀ i : ([UIdx] → ι), GBound R (p i) x r := by
  refine ⟨fun h i => h.map (.of_forall fun _ h => h.2 i), fun h => ?_⟩
  obtain ⟨C, hC, hc, g⟩ := gbound_uniform (fun _ => True) p (fun _ => x) (fun _ => r)
    (hp.mono fun hp i _ => hp i) (fun i _ => h i)
  refine ⟨_, ?_, GRel.scale hC r⟩
  exact filter_all _i => ⟨mul_nonneg (¡hc).le (abs_nonneg _), fun i => (¡g) i trivial⟩

theorem gbound_pi_iff {V : [UIdx] → ι → Type*} [∀ [UIdx] i, AddCommGroup (V i)]
    [∀ [UIdx] i, Module ℝ (V i)]
    {p : ∀ [UIdx] i, Gauge (V i)} (hp : Ev (∀ i, (p i).Valid)) {x : ∀ [UIdx] i, V i} :
    GBound R (Gauge.pi p) x r ↔ ∀ i : ([UIdx] → ι), GBound R (p i) (x i) r := by
  exact gbound_all_iff (E := ∀ i, V i) (p := fun i => (p i).pull (· i))
    (hp.mono fun hp i => (hp i).pull (fun _ _ => rfl) (fun _ _ => rfl))

variable [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]

theorem EvValid.prod_iff (hp : EvValid p) (hq : EvValid q) {z : [UIdx] → E × F} :
    GBound R (p.prod q) z r ↔ GBound R p z.1 r ∧ GBound R q z.2 r :=
  EvValid.both_iff (p := p.pull Prod.fst) (p' := q.pull Prod.snd)
    (hp.ev.mono fun hp => hp.pull (fun _ _ => rfl) (fun _ _ => rfl))
    (hq.ev.mono fun hq => hq.pull (fun _ _ => rfl) (fun _ _ => rfl))

theorem EvValid.op_of_unit (hp : EvValid p) (hq : EvValid q) {f : [UIdx] → E → F}
    (hf : Ev (∀ (a : ℝ) ⦃x⦄, p.mem x → f (a • x) = a • f x))
    (h : ∀ x : ([UIdx] → E), Ev (p x 1) → GBound R q (f x) r) :
    GBound R (p.op q) f r :=
  let ⟨t, ht, _, h'⟩ := hq.uniform_const (fun x => p x 1) f r h
  ⟨t, filter_all _i => Gauge.op_of_unit ¡hp ¡hq ¡hf fun _ => (¡h') _, ht⟩

theorem EvValid.op_iff (hp : EvValid p) (hq : EvValid q) {f : [UIdx] → E → F} :
    GBound R (p.op q) f r ↔
    ∀ x : ([UIdx] → E), ∀ s : Hy ℝ, (x ≲g[b, p] s) → GBound R q (f x) (r * s) := by
  refine ⟨fun h _ _ hx => h.apply hx, fun h => ?_⟩
  obtain ⟨C, hC, hc, h'⟩ :=
    hq.uniform (fun v : E × ℝ => p v.1 v.2) (fun v => f v.1) (fun v => r * v.2)
      fun v hv => h v.1 v.2 (.of_ball hv)
  refine ⟨_, ?_, GRel.scale hC r⟩
  filter_upwards [hp, hc, h'] with i hp hc h'
  refine ⟨mul_nonneg hc.le (abs_nonneg _), ?_⟩
  intro x s hx
  simpa only [abs_mul, abs_of_nonneg (hp.nonneg hx), mul_assoc] using h' (x, s) hx

theorem EvValid.out (hp : EvValid p) (h : GBound R p x r) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 < C) ∧ Ev (p x (C * |r|)) := by
  obtain ⟨C, hC, hc, h⟩ :=
    hp.uniform (fun _ : Unit => True) (fun _ => x) (fun _ => r) (fun _ _ => h)
  exact ⟨C, hC, hc, h.mono fun h => h () trivial⟩

end Uniformization

/-! ## Standard constants -/

namespace EvValid
variable (hp : EvValid p)
include hp

theorem bound_iff : x ≲g[p] r ↔ ∃ C : ℝ, 0 < C ∧ Ev (p x (C * |r|)) := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨C, hc, h⟩ := Budget.bound_base.mp h
    exact ⟨C, hc, filter_all _i => (¡hp).mono ¡hs ((le_abs_self _).trans ¡h)⟩
  · rintro ⟨C, _, h⟩
    exact ⟨_, h, Budget.base.of_bound (.const_mul C (abs_same r).1)⟩

theorem little_iff : x ≺₀g[p] r ↔ ∀ ε : ℝ, 0 < ε → Ev (p x (ε * |r|)) := by
  constructor
  · rintro ⟨s, hs, h⟩ ε hε
    exact filter_all _i => (¡hp).mono ¡hs ((le_abs_self _).trans ¡(Budget.little_base.mp h hε))
  · intro h
    rw [hp.iff, Budget.little_base]
    refine ⟨filter_all _i => ⟨_, ¡(h _ one_pos)⟩, ?_⟩
    intro ε hε
    exact filter_all _i => (abs_of_nonneg ((¡hp).norm_nonneg _)).le.trans
      ((¡hp).norm_le ¡(h ε hε))

theorem bound_one : x ≲g[p] 1 ↔ ∃ C : ℝ, 0 < C ∧ Ev (p x C) := by
  rw [hp.bound_iff]; simp only [abs_one, mul_one]

theorem little_one : x ≺₀g[p] 1 ↔ ∀ ε : ℝ, 0 < ε → Ev (p x ε) := by
  rw [hp.little_iff]; simp only [abs_one, mul_one]

end EvValid
end Ultra
end

namespace Gauge.Valid

open Ultra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
include hp

theorem evValid : EvValid p := Ev.of_forall hp

theorem tendsto_uf_iff {x : Hy E} {a : E} :
    p.Tendsto @x uf a ↔ x - a ≺₀g[p] 1 :=
  hp.evValid.little_one.symm

theorem bound_const {x : E} (hx : p.mem x) : x ≲g[p] 1 :=
  ⟨_, Ev.of_forall (hp.self hx), Budget.base.of_bound (.const _)⟩

end Gauge.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
