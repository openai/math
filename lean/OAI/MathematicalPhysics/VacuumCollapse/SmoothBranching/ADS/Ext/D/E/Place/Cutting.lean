module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Speed guarantees

Pass the lower bounds and relative variations for node-local blade
tests to codes and their active tag shears.

For sparse representatives this is a test on one ray, or on one ray
with offset from another single ray. The offset can also move under
the shear, controlled separately (its contribution is not too large
relative to the whole). Two-ray mass factors.

For wing representatives we can test the full local word; on a thin
wing (the test's exceptional locus), switch to a sparse representative,
using wiring to keep digits small.

Pass to codes by smallness of the remnant in a blade.

Poles need their separate longitudinal estimate: test the canonical
half edge, within a radix bound on relevant digits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Cutting

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith

open ZoomCalc

@[expose] public section

/-! ## Rates -/

section
variable [Request] [Design] [Forecast] [Zoom]

structure Gaps (b : Book) : Prop where
  box : 0 < b.i 3 ∧ 100 * b.i 3 < b.i 4
  shift : 0 < b.i 10 ∧ 100 * b.i 10 < b.i 11 ∧ 100 * b.i 11 < b.i 12
  mass : 0 < b.i 15 ∧ 100 * b.i 15 < b.i 21
  tiny : 0 < b.i 21 ∧ 1e6 * b.i 21 < b.d ∧ 1e6 * b.d < Rung.freq * b.d
  links : b.i 4 < b.i 10 ∧ b.i 12 < b.i 15
  pitch : 0 < Depth.pitch b.yr.x ∧ Depth.pitch b.yr.x < b.d
  narrow : 0 < b.f * Rung.narrow b.page ∧ b.f * Rung.narrow b.page < b.i 3
  count : Fintype.card (Index b.page) * b.i 4 < 0.000001 * b.d

omit [Forecast] [Zoom] in
private lemma card_dot : Fintype.card Dot ≤ Rung.order := by
  classical
  have : Fintype.card Dot ≤ 5 + Fintype.card Tag := by
    rw [← Fintype.card_fin 5, ← Fintype.card_sum]
    let f : Fin 5 ⊕ Tag → Dot := Sum.elim ![.head, .cash, .knot, .tick, .echo] Dot.foil
    apply Fintype.card_le_of_surjective f
    rintro (_|_|_|_|_|t)
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 2, rfl⟩
    · exact ⟨.inl 3, rfl⟩
    · exact ⟨.inl 4, rfl⟩
    · exact ⟨.inr t, rfl⟩
  rw [Dim.card_tag] at this
  change _ ≤ dims.order
  have := dims.big
  have := dims.base_bound
  omega

lemma gaps (b : Book) (hf : 0 < b.f) : Gaps b where
  box := by eprice [hf]
  shift := by eprice [hf]
  mass := by eprice [hf]
  tiny := by eprice [hf]
  links := by eprice [hf]
  pitch := by eprice [hf]
  narrow := by eprice [hf]
  count := by
    have hc : (Fintype.card (Index b.page) : ℝ) ≤
        ((Real.log b.page.ratio)^2 + 1) * Rung.order := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul (add_le_add_left (Rung.steps_bound _) _)
        (Nat.cast_le.mpr card_dot) (Nat.cast_nonneg _) (by positivity)
    eprice [hc, hf]

namespace Gaps
variable {b : Book} (g : Gaps b)
include g

lemma main :
    0 < b.i 3 ∧ b.i 3 < b.i 4 ∧ b.i 4 < b.i 10 ∧ b.i 10 < b.i 11 ∧
    b.i 11 < b.i 12 ∧ b.i 12 < b.i 15 ∧ b.i 15 < b.i 21 ∧
    1e6 * b.i 21 < b.d ∧ 1e6 * b.d < Rung.freq * b.d :=
  ⟨g.box.1, by karith [g.box], g.links.1, by karith [g.shift], by karith [g.shift],
    g.links.2, by karith [g.mass], g.tiny.2⟩

lemma d : 0 < b.d := by karith [g.tiny]
lemma zero : 0 < Rung.freq * b.d := by karith [g.tiny]
lemma cash : b.i 3 ≤ b.i 4 := by karith [g.box]

end Gaps
end

end

section

/-! ## Relative errors -/

variable [Zoom]

/-- Quantity surviving a tag shear, with lower bound and relative accuracy. -/
structure Steady (p q : ℝ) (x x' : K) : Prop where
  low : Low p x
  rel : Price q (x'/x - 1)

namespace Steady
variable {p q r s t : ℝ} {x x' y y' : K}

lemma mono (h : Steady p q x x') (hr : p ≤ r) (hs : s ≤ q) : Steady r s x x' :=
  ⟨h.low.mono hr, h.rel.mono hs⟩

lemma scale (h : Steady p q x x') (hy : Low 0 y) : Steady p q (y*x) (y*x') :=
  ⟨by simpa only [zero_add] using hy.mul h.low,
   by rw [mul_div_mul_left _ _ hy.ne_zero]; exact h.rel⟩

lemma mul (h : Steady p q x x') (g : Steady r q y y') (hq : 0 ≤ q) :
    Steady (p+r) q (x*y) (x'*y') := by
  refine ⟨h.low.mul g.low, ?_⟩
  rw [mul_div_mul_comm]
  convert (h.rel.add g.rel).add ((h.rel.mul g.rel).mono (by karith [hq])) using 1
  karith

lemma add_offset (h : Steady p q (x+y) (x'+y)) (g : Steady r q y y')
    (offset : Price t (y/(x+y))) (hs : s ≤ q) (ht : s ≤ q+t) :
    Steady p s (x+y) (x'+y') := by
  refine ⟨h.low, ?_⟩
  convert (h.rel.mono hs).add ((g.rel.mul offset).mono ht) using 1
  rw [← mul_div_assoc, sub_mul, div_mul_cancel₀ _ g.low.ne_zero]
  karith

lemma perturb (h : Steady p q x x')
    (e : Price r (x-y)) (e' : Price r (x'-y'))
    (hr : p < r) (hq : q ≤ r-p) : Steady p q y y' := by
  have hy : Low p y := by
    rw [← sub_sub_cancel x y]
    exact h.low.sub (e.high hr)
  have ratio : Price 0 (x/y) := by
    rw [← sub_add_cancel x y, add_div, div_self hy.ne_zero]
    exact ((e.div hy).mono (sub_nonneg.mpr hr.le)).add .one
  refine ⟨hy, ?_⟩
  rw [← sub_add_cancel y' x', add_div, add_sub_assoc]
  refine ((e'.sub_symm.div hy).mono hq).add ?_
  convert ((h.rel.mul ratio).mono (by karith)).add ((e.div hy).mono hq) using 1
  rw [← mul_div_assoc, sub_mul, div_mul_cancel₀ _ h.low.ne_zero, ← add_div,
    one_mul, sub_add_sub_cancel, sub_div, div_self hy.ne_zero]

end Steady

/-! ## Radix domination on optical charges -/

section

open Finset

public lemma unit_le {x : K} (hx : IntK x) (hne : x ≠ 0) : 1 ≤ |x| := by
  rcases hne.lt_or_gt with h | h
  · rw [abs_of_neg h]
    karith [hx.add_one_le .zero h]
  · rw [abs_of_pos h]
    karith [IntK.zero.add_one_le hx h]

public lemma radix {ι : Type} [Fintype ι] {H : K} {n : ι → ℕ} (hn : Function.Injective n)
    (huge : 1 ≤ H) (x : ι → K) (int : ∀ i, IntK (x i))
    (small : ∀ i, x i ≺ₖ H) (ne : x ≠ 0) :
    Low 0 (∑ i, H ^ n i * x i) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  let s := univ.filter (fun i => x i ≠ 0)
  obtain ⟨k, hk, max⟩ := exists_max_image s n ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hk' := unit_le (int k) (mem_filter.mp hk).2
  have pos := zero_lt_one.trans_le huge
  have dom : H ^ n k ≲ₖ H ^ n k * x k :=
    .of_abs_le (by rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) hk')
  have nz := pow_ne_zero (n k) pos.ne'
  have litt : ∑ i ∈ univ.erase k, H ^ n i * x i ≺ₖ H ^ n k := by
    refine (KLittle.sum ?_).strict nz
    intro i hi
    by_cases h : x i = 0
    · rw [h, mul_zero]; exact .zero
    have hi' : n i < n k :=
      (max i (mem_filter.mpr ⟨mem_univ _, h⟩)).lt_of_ne (hn.ne (mem_erase.mp hi).1)
    rw [mul_comm]
    refine ((small i).little.mul_bound KBound.rfl).trans_bound ?_
    rw [← pow_succ']
    exact .of_le (pow_nonneg pos.le _) (pow_le_pow_right₀ huge hi')
  rw [low_iff_kbound, mon_zero, ← add_sum_erase _ _ (mem_univ k)]
  exact KBound.up ((KBound.of_le zero_le_one (one_le_pow₀ huge)).trans
    (dom.trans (litt.trans_bound dom).add_same.symm.bound))

lemma rich {ι : Type} [Fintype ι] {H y : K} {x : ι → K}
    (large : 1 ≤ H) (price : Price 0 H)
    (int : IntK y) (ix : ∀ i, IntK (x i))
    (small : y ≺ₖ K.sqrt H) (sx : ∀ i, x i ≺ₖ K.sqrt H) :
    (Low 0 (y + ∑ i, H ^ ((Fintype.equivFin ι i).val + 1) * x i) ∧ Price 0 y)
      ∨ (y = 0 ∧ ∀ i, x i = 0) := by
  have pos := zero_le_one.trans large
  have h : K.sqrt H ≲ₖ H :=
    .of_le (K.sqrt_nonneg _) (le_of_sq_le_sq
      (by rw [K.sq_sqrt pos]; exact le_self_pow₀ large (by decide)) pos)
  let f : Option ι → K := fun i => i.elim y x
  by_cases z : f = 0
  · exact .inr ⟨congrFun z none, fun i => congrFun z (some i)⟩
  refine .inl ⟨?_, price.of_abs_le ((small.trans_bound h).lt.le)⟩
  let n : Option ι → ℕ := fun i => i.elim 0 fun t => (Fintype.equivFin ι t).val + 1
  have hn : Function.Injective n := by
    rintro (_|a) (_|b) e
    · rfl
    · exact (Nat.succ_ne_zero _ e.symm).elim
    · exact (Nat.succ_ne_zero _ e).elim
    · exact congrArg some ((Fintype.equivFin ι).injective (Fin.ext (Nat.succ.inj e)))
  have hk := radix hn large f (Option.rec int ix)
    (Option.rec (small.trans_bound h) (fun i => (sx i).trans_bound h)) z
  rw [Fintype.sum_option, show n none = 0 from rfl, pow_zero, one_mul] at hk
  exact hk

end

/-! ## Candidate word and tag shear

For speed tests fix a code whose first block is the rectification
of an integer word. We'll freely change this representative, under
`Permit`. Shears can be applied to that same representative, though
they need not be integral.
-/

variable [Request] [Design] [Forecast] {b : Book} {j : Job b.page}

abbrev fund (b : Book) := Fund.fixed b.page (-b.i 3)

structure Permit (j : Job b.page) (e : Code b.page K) (y : Slate b.page K) : Prop where
  owns : y.Owned j
  sees : y.Visible
  small : (fund b).Backs y
  eq : e.1 = rect y
  ne : e.1 ≠ 0

structure Shear (j : Job b.page) where
  d : Date b.page
  src : Dot
  h : Job b.page → Tag → K
  rule : src = .head ∨ (src = .knot ∧ j.kind = .cut ∧ d = 0)
  small : ∀ t, Price (-b.i 3) (h j t)

def test (j : Job b.page) : Shear j :=
  ⟨⊤, .head, 0, .inl rfl, fun _ => .zero⟩

variable {r s : Ray b.page} {e : Code b.page K} {y : Slate b.page K}

namespace Shear
variable (t : Shear j)

def Has (n : Node b.page) : Prop :=
  n.job = j ∧ n.date ≤ t.d

abbrev onCode := Code.shift t.d t.src t.h
abbrev onSlate := Slate.shift t.d t.src t.h
abbrev onRay (r : Ray b.page) := r.shift t.d t.src (t.h r.node.job)

lemma apply (y : Slate b.page K) (r) : t.onSlate y r = t.onRay r (y r) := rfl

lemma at_digit (r : Ray b.page) (x : Chit b.page K) (i) :
    t.onRay r x i =
      x i + if r.Sees i then
        (tagAt t.d i).elim 0 (fun u => t.h r.node.job u * x (t.d, t.src))
      else 0 := rfl

lemma law [Wire] : Wiring.Shift t.d t.src :=
  Wire.law.shift t.d (t.rule.imp id And.left)

lemma before (lt : r.node.date < t.d) (x : Chit b.page K) : t.onRay r x = x := by
  funext i
  rw [at_digit]
  split
  · rename_i h
    rw [tagAt_ne (lt_of_le_of_lt h.1 lt).ne, Option.elim_none, add_zero]
  · exact add_zero _

lemma rule_at {n : Node b.page} (job : n.job = j) (date : n.date = t.d) :
    t.src = .head ∨ n.kind = .cut ∧ t.src = .knot := by
  apply t.rule.imp id
  rintro ⟨src, cut, d⟩
  constructor
  · cases n using Node.cases with
    | root k =>
      change k = j at job
      change k.kind = _
      rwa [job]
    | kid r arm d' h =>
      exact (not_lt_of_ge ((date.trans d).le.trans (Fin.zero_le _)) h).elim
  · exact src

lemma rect_eq [Wire] (eq : e.1 = rect y) : (t.onCode e).1 = rect (t.onSlate y) := by
  have h := congrArg Prod.fst (t.law.through t.h 0 y)
  simp only [Code.shift_apply, wire_eq] at h
  unfold onCode
  rw [Code.shift_apply, eq]
  exact h

private lemma nonzero (ne : t.onSlate y r ≠ 0) : y r ≠ 0 := fun z =>
  ne (by rw [apply, z, map_zero])

lemma owned (h : y.Owned j) : (t.onSlate y).Owned j := fun r ne =>
  h r (t.nonzero ne)

lemma inside {s : Set (Ray b.page)} (h : y.In s) : (t.onSlate y).In s := fun r ne =>
  h r (t.nonzero ne)

lemma price (g : Gaps b) (h : Permit j e y) : Price (-b.i 4) (t.onSlate y) := by
  intro r
  by_cases z : t.onSlate y r = 0
  · rw [z]; exact .zero
  have job := h.owns r (t.nonzero z)
  intro i
  rw [apply, at_digit]
  apply ((h.small r i).2.mono (neg_le_neg g.cash)).add
  split
  · cases tagAt t.d i with
    | none => exact .zero
    | some u =>
      rw [Option.elim_some, job]
      exact ((t.small u).mul (h.small r _).2).mono (by karith [g.box])
  · exact .zero

end Shear

lemma Permit.price (h : Permit j e y) (g : Gaps b) : Price (-b.i 4) y :=
  fun r i => (h.small r i).2.mono (neg_le_neg g.cash)

namespace Permit
variable [Wire]

lemma pole_info (p : Permit j e y) (he : e.Pole) :
    e.flag.node.job = j ∧ e.flag.node.date = j.date := by
  have gj := Wire.law.owned_rect p.owns
  rw [← p.eq] at gj
  have job := (Wire.law.pole_job he).symm.trans (Wire.law.job_eq gj p.ne)
  refine ⟨job, ?_⟩
  have k := (Wire.law.pole he).1
  rw [← job]
  generalize e.flag.node = n at k ⊢
  cases n using Node.cases with
  | root _ => rfl
  | kid => cases k

lemma earlier (p : Permit j e y) (he : e.Pole) (t : Shear j) (lt : j.date < t.d) :
    (t.onCode e).1 = e.1 := by
  have half := (Wire.law.pole he).2.2.2
  rw [t.rect_eq half]
  apply Eq.trans _ half.symm
  apply congrArg
  funext r
  rw [Shear.apply]
  by_cases z : e.flag.half e.color r = 0
  · rw [z, map_zero]
  have n : r.node = e.flag.node := Wire.law.half_in _ _ r z
  apply t.before
  rwa [n, (p.pole_info he).2]

lemma color (p : Permit j e y) : (fund b).Has e.color :=
  Wire.law.funded_color (by rw [p.eq]; exact Wire.law.funded_rect p.small)

lemma half (p : Permit j e y) (he : e.Pole) : Permit j e (e.flag.half e.color) where
  owns r hr :=
    have n : r.node = e.flag.node := Wire.law.half_in _ _ r hr
    (congrArg _ n).trans (p.pole_info he).1
  sees := Wire.law.visible_half _ _
  small := by
    change (fund b).Backs (∑ v ∈ dims.half, (e.flag.hit v).put e.color)
    intro r i
    rw [Finset.sum_apply, Finset.sum_apply]
    exact (fund b i).sum_mem (fun _ _ => p.color.put _ r i)
  eq := (Wire.law.pole he).2.2.2
  ne := p.ne

end Permit

variable {n : Node b.page}

lemma prior {arm : Bool} (h : n.prev? = some (r, arm)) :
    r.node.job = n.job ∧ r.node.date < n.date := by
  refine ⟨?_, Node.prior_lt h⟩
  cases n using Node.cases with
  | root => cases h
  | kid => cases h; rfl

lemma owned_wing (job : n.job = j) (i : y.In n.wing) : y.Owned j := by
  intro r hr
  rcases i r hr with h | ⟨_, h⟩
  · rwa [h]
  · exact (prior h).1.trans job

lemma owned_cross (jr : r.node.job = j) (js : s.node.job = j)
    (i : y.In {r, s}) : y.Owned j := by
  intro u hu
  rcases i u hu with h|h
  · rwa [h]
  · rw [show u = s from h, js]

lemma only_info (h : Permit j e y) (one : y.In {r}) :
    y r ≠ 0 ∧ e.Single := by
  have eq : e.1 = rect (r.put (y r)) := by
    rw [h.eq]
    apply congrArg
    funext s; rw [Ray.put_apply]
    split
    · subst s; exact (h.sees r).eq.symm
    · rename_i ne; exact not_ne_iff.mp (fun w => ne (one s w))
  have nz : y r ≠ 0 := fun z => h.ne (by rw [eq, z, map_zero, map_zero])
  exact ⟨nz, r, y r, h.sees r, nz, eq⟩

/-! ## Splitting blades into node and ray parts -/

variable {a : Atlas b} {c : a.Cell}
open Finset

@[expose] public section
def coeff (a : Atlas b) (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) :=
  b.boost r.node.date * a.weight c r x

def impulse (a : Atlas b) (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) :=
  coeff a c r x • (a.line c r).momentum

lemma weight_zero : a.weight c r 0 = 0 :=
  zero_dotProduct _

lemma impulse_zero : impulse a c r 0 = 0 := by
  rw [impulse, coeff, weight_zero, mul_zero, zero_smul]

lemma impulse_long (x : Chit b.page K) :
    impulse a c r x 0 = coeff a c r x := mul_one _

lemma blade_eq : a.blade c y = ∑ u, impulse a c u (y u) := rfl

lemma blade_only (one : y.In {r}) : a.blade c y = impulse a c r (y r) := by
  rw [blade_eq]
  exact sum_eq_single_of_mem _ (mem_univ r) (by
    intro s _ h
    rw [show y s = 0 from not_ne_iff.mp (fun z => h (one s z)), impulse_zero])

end

lemma blade_pair (pair : y.In {r, s}) (ne : r ≠ s) :
    a.blade c y = impulse a c r (y r) + impulse a c s (y s) := by
  rw [blade_eq, ← add_sum_erase _ _ (mem_univ r)]
  apply congrArg
  apply sum_eq_single_of_mem s (mem_erase.mpr ⟨ne.symm, mem_univ _⟩)
  intro u hu us
  have z : y u = 0 := not_ne_iff.mp fun nz =>
    us ((pair u nz).resolve_left (mem_erase.mp hu).1)
  rw [z, impulse_zero]

def core (a : Atlas b) (c : a.Cell) (n : Node b.page) (y : Slate b.page K) :=
  ∑ v, a.weight c (n.ray v) (y (n.ray v)) • (a.line c (n.ray v)).momentum

def spill (a : Atlas b) (c : a.Cell) (n : Node b.page) (y : Slate b.page K) :=
  n.prev?.elim 0 (fun p => impulse a c p.1 (y p.1))

private lemma sum_here :
    ∑ u ∈ univ.filter (fun u => u.node = n), impulse a c u (y u) =
      b.boost n.date • core a c n y := by
  rw [core, smul_sum]
  symm
  refine sum_bij (fun v _ => n.ray v) (fun v _ => mem_filter.mpr ⟨mem_univ _, rfl⟩) ?_ ?_ ?_
  · rintro v _ w _ eq; cases eq; rfl
  · rintro ⟨m, i⟩ hm
    have e : m = n := (mem_filter.mp hm).2
    subst m; exact ⟨i, mem_univ _, rfl⟩
  · intros; rw [smul_smul]; rfl

lemma blade_wing (wing : y.In n.wing) :
    a.blade c y = b.boost n.date • core a c n y + spill a c n y := by
  rw [blade_eq, ← sum_filter_add_sum_filter_not _ (fun u => u.node = n), sum_here]
  apply congrArg
  unfold spill
  cases h : n.prev? with
  | none =>
    apply sum_eq_zero
    intro u hu
    have z : y u = 0 := by
      by_contra nz
      obtain ⟨_, e⟩ := (wing u nz).resolve_left (mem_filter.mp hu).2
      rw [h] at e; cases e
    rw [z, impulse_zero]
  | some p =>
    have diff : p.1.node ≠ n := fun e =>
      (Node.prior_lt h).ne (congrArg _ e)
    apply sum_eq_single_of_mem p.1 (mem_filter.mpr ⟨mem_univ _, diff⟩)
    intro u hu ne
    have z : y u = 0 := by
      by_contra nz
      obtain ⟨_, e⟩ := (wing u nz).resolve_left (mem_filter.mp hu).2
      rw [h] at e; exact ne (congrArg Prod.fst (Option.some.inj e).symm)
    rw [z, impulse_zero]

lemma shear_spill (t : Shear j) (has : t.Has n) :
    spill a c n (t.onSlate y) = spill a c n y := by
  unfold spill
  cases h : n.prev? with
  | none => rfl
  | some p =>
    rw [Option.elim_some, Option.elim_some, Shear.apply,
      t.before ((Node.prior_lt h).trans_le has.2)]

lemma blade_here (here : y.In {r | r.node = n}) :
    a.blade c y = b.boost n.date • core a c n y := by
  rw [blade_eq, ← sum_here]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro u hu nh
  rw [show y u = 0 from not_ne_iff.mp (fun nz =>
    nh (mem_filter.mpr ⟨hu, here u nz⟩)), impulse_zero]

omit [Zoom] [Forecast] in
private lemma star_hits {k : Kind} (hk : k = .star) (e : Edge k) (v : Leg k) :
    dims.hit e (dims.part v) = v := by subst k; rfl

lemma core_half [Wire] (f : Ask b.page) (k : f.node.kind = .star)
    (visible : ∀ v i, ¬(f.node.ray v).Sees i → (a.line c (f.node.ray v)).level i = 0)
    (x : Chit b.page K) :
    core a c f.node (f.half x) =
      ∑ v, if dims.part v ∈ dims.half then
        a.weight c (f.node.ray v) x • (a.line c (f.node.ray v)).momentum else 0 := by
  unfold core
  apply sum_congr rfl
  intro v _
  have hm := Wire.law.half_hit f x (dims.part v)
  rw [Ask.hit, star_hits k] at hm
  rw [hm]
  split
  · congr 1
    unfold Atlas.weight dotProduct
    apply sum_congr rfl
    intro i _
    rw [Ray.cap_at]
    split
    · rfl
    · rename_i h; rw [visible _ _ h, mul_zero, mul_zero]
  · rw [weight_zero, zero_smul]

end

open Place.Bazaar

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
variable {c : a.Cell} {j : Job b.page} {t : Shear j}
variable {r s : Ray b.page} {n : Node b.page} {x : Chit b.page K}
variable {e : Code b.page K} {y : Slate b.page K}

/-! ## Scaling local tests -/

lemma shear_move (g : Gaps b) (ht : t.Has n)
    {w w' : Word n} (eq : ∀ i, w' i = t.onRay (n.ray i) (w i)) :
    Move b n w w' := by
  rcases ht.2.lt_or_eq with earlier | same
  · refine ⟨0, .head, fun _ => .zero, .inl rfl, ?_⟩
    intro i k _
    rw [eq, t.before earlier]
    cases tagAt n.date k with
    | none => rw [Option.elim_none, add_zero]
    | some => rw [Option.elim_some, Pi.zero_apply, zero_mul, add_zero]
  · refine ⟨t.h n.job, t.src, ?_, t.rule_at ht.1 same, ?_⟩
    · rw [ht.1]; exact fun u => (t.small u).mono (neg_le_neg g.cash)
    · intro i k sees
      rw [eq, t.at_digit, ite_eq_left sees, same]

omit [Request] [Design] [Forecast] in
lemma square_scale (k : K) (p : KV 4) :
    square (k • p) = k^2 * square p := by
  simp only [square, Pi.smul_apply, smul_eq_mul]; karith

def Tested (b : Book) (ξ ξ' fee : K) : Prop :=
  Steady (b.i 15) (b.i 12) ξ ξ' ∧ Price (-b.i 10) (fee / ξ)

lemma Tested.scale {ξ ξ' fee k : K} (h : Tested b ξ ξ' fee) (l : Low 0 k) :
    Tested b (k*ξ) (k*ξ') (k*fee) :=
  ⟨h.1.scale l, by rw [mul_div_mul_left _ _ l.ne_zero]; exact h.2⟩

section
variable {w w' : Word n} {δ : KV 4}
variable (h : Speed b n (a.lines c n) δ)
variable (small : ∀ i, Small b (w i)) (move : Move b n w w')
include h small move

lemma local_long (he : ¬ ∀ k, Hem n w k) :
    Tested b (blade n (a.lines c n) δ w 0) (blade n (a.lines c n) δ w' 0) (δ 0) := by
  obtain ⟨l, p, r⟩ := h.long w small he
  exact ⟨⟨l, r w' move⟩, p⟩

lemma local_square (he : ¬ ∃ v, ∀ k, Bazaar.Row n w k {v}ᶜ)
    {k : K} (l : Low 0 k) :
    Steady (b.i 15) (b.i 12) (square (k • blade n (a.lines c n) δ w))
      (square (k • blade n (a.lines c n) δ w')) := by
  obtain ⟨low, r⟩ := h.mass w small he
  rw [square_scale, square_scale]
  exact Steady.scale ⟨low, r w' move⟩ (by simpa using l.pow 2)

end

structure Solo (r : Ray b.page) (x : Chit b.page K) : Prop where
  sees : r.Visible x
  small : Small b x
  ne : x ≠ 0

lemma local_single_apply (δ : KV 4) :
    blade r.node (a.lines c r.node) δ (Pi.single r.leg x) 0 = a.weight c r x + δ 0 := by
  rw [blade, Finset.sum_eq_single_of_mem r.leg (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply]
    exact congrArg (· + _) (mul_one _)
  · intro i _ ne
    rw [Pi.single_eq_of_ne ne, zero_dotProduct, zero_smul]

lemma local_single [Test] (g : Gaps b) {δ : KV 4}
    (h : Speed b r.node (a.lines c r.node) δ)
    (ht : t.Has r.node) (solo : Solo r x) :
    Tested b (a.weight c r x + δ 0) (a.weight c r (t.onRay r x) + δ 0) (δ 0) := by
  rw [← local_single_apply, ← local_single_apply]
  apply local_long h _ _ (Test.single _ _ _ solo.sees solo.ne)
  · intro i
    by_cases e : i = r.leg
    · rw [e, Pi.single_eq_same]; exact solo.small
    · rw [Pi.single_eq_of_ne e]
      exact fun _ => ⟨.zero, .zero⟩
  · apply shear_move g ht
    intro i
    by_cases e : i = r.leg
    · rw [e, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, map_zero]

def Allows (a : Atlas b) (c : a.Cell) (n : Node b.page) (fee : KV 4) : Prop :=
  ∃ δ, Speed b n (a.lines c n) δ ∧ b.boost n.date • δ = fee

lemma Allows.earlier (before : a.Before c r.node n) (low : Low 0 (b.boost n.date))
    (small : Small b x) : Allows a c n (impulse a c r x) := by
  refine ⟨_, before.2 r.leg x small, ?_⟩
  rw [smul_smul, ← mul_assoc, mul_div_cancel₀ _ low.ne_zero]
  rfl

/-! ## Algebra of passing to codes -/

def Stable (e : Code b.page K) (p p' : KV 4) : Prop :=
  (¬e.Single → Steady (b.i 21) (b.i 11) (square p) (square p')) ∧
  (¬e.Pole → Steady (b.i 21) (b.i 11) (p 0) (p' 0))

def Near (b : Book) (p q : KV 4) : Prop :=
  Price (-b.i 21) p ∧ Price (0.5*Rung.freq*b.d) (p-q)

omit [Request] [Design] [Forecast] in
private lemma err_mul {f d : ℝ} {z z' v v' : K}
    (hz : Price f z) (hv : Price f v')
    (ez : Price d (z-z')) (ev : Price d (v-v')) :
    Price (d+f) (z*v - z'*v') := by
  convert (ez.mul hv).add (ev.mul hz) using 1
  karith

lemma Near.square (g : Gaps b) {p q : KV 4} (h : Near b p q) :
    Price b.d (square p - square q) := by
  have err (i k) : Price b.d (p i * p k - q i * q k) := by
    have qk : Price (-b.i 21) (q k) := by
      rw [← sub_sub_cancel (p k) (q k)]
      exact (h.1 k).sub ((h.2 k).mono (by karith [g.tiny]))
    exact (err_mul (h.1 i) qk (h.2 i) (h.2 k)).mono (by karith [g.tiny])
  convert ((err 1 1).add (err 2 2)).sub ((err 0 3).add (err 0 3)) using 1
  unfold Bazaar.square; karith

lemma Stable.transfer {p p' q q' : KV 4} (h : Stable e p p')
    (g : Gaps b) (e₀ : Near b p q) (e₁ : Near b p' q') : Stable e q q' :=
  ⟨fun ns => (h.1 ns).perturb (e₀.square g) (e₁.square g) (by karith [g.tiny]) (by karith [g.main]),
   fun np => (h.2 np).perturb (e₀.2 0) (e₁.2 0) (by karith [g.tiny]) (by karith [g.main])⟩

lemma finish {u u' : K} (g : Gaps b) (h : Steady (b.i 15) (b.i 12) u u') :
    Steady (b.i 21) (b.i 11) u u' :=
  h.mono (by karith [g.mass]) (by karith [g.shift])

/-! ## Two-ray factorization -/

def factor (l m : Line b.page) : K :=
  - ((l.vX - m.vX)^2 + (l.vZ - m.vZ)^2)

lemma factor_low {l m : Line b.page} (h : Low 0 (l.vX - m.vX)) :
    Low 0 (factor l m) := by
  have p : Low 0 ((l.vX - m.vX)^2) := by simpa using h.pow 2
  apply p.of_abs_le
  rw [factor, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_abs_self _)

lemma factor_eq (l m : Line b.page) (A B : K) :
    square (A • l.momentum + B • m.momentum) = factor l m * (A * B) := by
  simp [square, Line.momentum, Line.cost, factor]
  karith

/-! ## Workshop at one cell and job -/

lemma small_of_has (g : Gaps b) (hx : (fund b).Has x) : Small b x :=
  fun i => ⟨(hx i).1, (hx i).2.mono (neg_le_neg g.cash)⟩

structure Desk (a : Atlas b) (c : a.Cell) (j : Job b.page) : Prop where
  gap : Gaps b
  boost (n : Node b.page) : Low 0 (b.boost n.date)
  near {y : Slate b.page K} : y.Owned j → Price (-b.i 4) y →
    Near b (a.blade c y) (a.blade c (rect y))
  speed {n : Node b.page} : n.job = j → Speed b n (a.lines c n) 0
  turf : a.TurfOK c j
  order {n m : Node b.page} : n.job = j → m.job = j → n ≠ m → a.Before c n m ∨ a.Before c m n

variable [FrameTheory] {roll : G.Head.Roll b.page K} {pose : Sprite b roll} {assay : Assay}
variable {tests : List Touch.Test}
variable (rec : a.Record pose assay tests) (works : a.works c j)
include rec works in
lemma workshop : Desk a c j where
  gap := gaps b rec.tariff.f
  boost n := rec.tariff.boost_low n.date
  near own price :=
    ⟨((rec.receipt works).clear own price).blade, rec.remnant works own price⟩
  speed h := (rec.prepared _ (by rwa [h])).speed
  turf := rec.turf works
  order hn hm := rec.order (by rwa [hn]) (hm.trans hn.symm)

def Result (a : Atlas b) (c : a.Cell) (t : Shear j) (e : Code b.page K) : Prop :=
  Stable e (a.blade c e.1) (a.blade c (t.onCode e).1)

namespace Desk
omit [FrameTheory]
variable (d : Desk a c j)
include d

lemma solo (p : Permit j e y) (ne : y r ≠ 0) : Solo r (y r) :=
  ⟨p.sees r, small_of_has d.gap (p.small r), ne⟩

lemma pass [Wire] (p : Permit j e y)
    (h : Stable e (a.blade c y) (a.blade c (t.onSlate y))) :
    Result a c t e := by
  unfold Result
  rw [p.eq, t.rect_eq p.eq]
  exact h.transfer d.gap
    (d.near p.owns (p.price d.gap)) (d.near (t.owned p.owns) (t.price d.gap p))

/-! ### One or two rays -/

section
variable [Test]

lemma weight (ht : t.Has r.node) (ok : Solo r x) :
    Steady (b.i 15) (b.i 12) (a.weight c r x) (a.weight c r (t.onRay r x)) := by
  have := (local_single d.gap (d.speed ht.1) ht ok).1
  rwa [Pi.zero_apply, add_zero, add_zero] at this

lemma unit (ht : t.Has r.node) (ok : Solo r x) :
    Steady (b.i 15) (b.i 12) (coeff a c r x) (coeff a c r (t.onRay r x)) :=
  (d.weight ht ok).scale (d.boost r.node)

lemma pair (hr : t.Has r.node) (hs : t.Has s.node) (ne : r ≠ s)
    (ord : a.Before c s.node r.node) {z : Chit b.page K} (hx : Solo r x) (hz : Solo s z) :
    Stable e (impulse a c r x + impulse a c s z)
      (impulse a c r (t.onRay r x) + impulse a c s (t.onRay s z)) := by
  have older := d.unit hs hz
  constructor
  · intro _
    unfold impulse
    rw [factor_eq, factor_eq]
    have h := (d.unit hr hx).mul older (by karith [d.gap.shift])
    exact (h.scale (factor_low (d.turf.slope hr.1 hs.1 ne))).mono
      (by karith [d.gap.mass]) (by karith [d.gap.shift])
  · intro _
    have low := d.boost r.node
    obtain ⟨δ, speed, eq⟩ := Allows.earlier ord low hz.small
    have eq' : b.boost r.node.date * δ 0 = coeff a c s z := by
      rw [← impulse_long, ← eq]; rfl
    have h := (local_single d.gap speed hr hx).scale low
    rw [mul_add, mul_add, eq'] at h
    simp only [Pi.add_apply, impulse_long]
    exact (h.1.add_offset older h.2 (s := b.i 11)
      (by karith [d.gap.shift]) (by karith [d.gap.shift])).mono
        (by karith [d.gap.mass]) le_rfl

variable [Wire]

lemma single (p : Permit j e y) (hr : t.Has r.node) (i : y.In {r}) : Result a c t e := by
  obtain ⟨ne, one⟩ := only_info p i
  apply d.pass p
  rw [blade_only i, blade_only (t.inside i), t.apply]
  refine ⟨fun f => (f one).elim, fun _ => ?_⟩
  rw [impulse_long, impulse_long]
  exact finish d.gap (d.unit hr (d.solo p ne))

lemma two (p : Permit j e y) (hr : t.Has r.node) (hs : t.Has s.node)
    (ne : r.node ≠ s.node) (i : y.In {r, s}) : Result a c t e := by
  by_cases zr : y r = 0
  · apply d.single p hs
    exact fun u hu => (i u hu).resolve_left (fun eq => hu (eq.symm ▸ zr))
  by_cases zs : y s = 0
  · apply d.single p hr
    intro u hu
    rcases i u hu with h|h
    · exact h
    · exact (hu ((show u = s from h).symm ▸ zs)).elim
  have diff : r ≠ s := fun eq => ne (congrArg Ray.node eq)
  apply d.pass p
  rw [blade_pair i diff, blade_pair (t.inside i) diff, t.apply, t.apply]
  rcases d.order hs.1 hr.1 ne.symm with h|h
  · exact d.pair hr hs diff h (d.solo p zr) (d.solo p zs)
  · rw [add_comm, add_comm (impulse _ _ r _)]
    exact d.pair hs hr diff.symm h (d.solo p zs) (d.solo p zr)

end

/-! ### Wing -/

lemma permits_spill (p : Permit j e y) (job : n.job = j) :
    Allows a c n (spill a c n y) := by
  unfold spill
  cases h : n.prev? with
  | none => exact ⟨0, d.speed job, smul_zero _⟩
  | some z =>
    obtain ⟨jr, lt⟩ := prior h
    have ne : z.1.node ≠ n := fun eq => lt.ne (congrArg Node.date eq)
    rcases d.order (jr.trans job) job ne with g|g
    · exact Allows.earlier g (d.boost n) (small_of_has d.gap (p.small _))
    · exact (not_le_of_gt lt g.1).elim

abbrev word (n : Node b.page) (y : Slate b.page K) : Word n := fun v => y (n.ray v)

def Thin (n : Node b.page) (y : Slate b.page K) : Prop :=
  ∃ v, ∀ k, Bazaar.Row n (word n y) k {v}ᶜ

omit d in
lemma thin_of_hem (h : ∀ k, Hem n (word n y) k) (ns : n.kind ≠ .star) : Thin n y := by
  obtain ⟨v⟩ : Nonempty (Leg n.kind) := inferInstance
  refine ⟨v, fun k => ?_⟩
  obtain ⟨z, _, hz⟩ := h k
  refine ⟨z, fun i _ sees => ?_⟩
  rw [hz i sees, ite_eq_right (fun g => ns g.1), add_zero]

omit d in
lemma wing_eq {δ : KV 4} (i : y.In n.wing)
    (eq : b.boost n.date • δ = spill a c n y) :
    a.blade c y = b.boost n.date • blade n (a.lines c n) δ (word n y) := by
  rw [blade_wing i, blade, smul_add, eq]; rfl

variable [Wire]

lemma thick (p : Permit j e y) (ht : t.Has n) (i : y.In n.wing)
    (h : ¬Thin n y) : Result a c t e := by
  apply d.pass p
  obtain ⟨δ, speed, eq⟩ := d.permits_spill p ht.1
  rw [wing_eq i eq, wing_eq (t.inside i) (eq.trans (shear_spill t ht).symm)]
  have small (v) : Small b (word n y v) := small_of_has d.gap (p.small _)
  have move : Move b n (word n y) (word n (t.onSlate y)) :=
    shear_move d.gap ht (fun _ => rfl)
  constructor
  · exact fun _ => finish d.gap (local_square speed small move h (d.boost n))
  · intro np
    have not_hem (hem : ∀ k, Hem n (word n y) k) : False := by
      by_cases star : n.kind = .star
      · exact np ((Wire.law.hem_wing i p.sees p.eq star hem).resolve_right p.ne)
      · exact h (thin_of_hem hem star)
    exact finish d.gap ((local_long speed small move not_hem).1.scale (d.boost n))

variable [Test]

lemma tip (p : Permit j e y) (ht : t.Has n) {v : Leg n.kind} (i : y.In (n.tip v)) :
    Result a c t e := by
  have hr : t.Has (n.ray v).node := ht
  cases h : n.prev? with
  | none =>
    apply d.single p hr
    intro r nz
    rcases i r nz with hr|⟨_, hr⟩
    · exact hr
    · rw [h] at hr; cases hr
  | some z =>
    obtain ⟨job, lt⟩ := prior h
    have hs : t.Has z.1.node := ⟨job.trans ht.1, lt.le.trans ht.2⟩
    have ne : z.1.node ≠ n := fun eq => lt.ne (congrArg Node.date eq)
    apply d.two p hr hs ne.symm
    intro r nz
    rcases i r nz with h' | ⟨_, h'⟩
    · exact Or.inl h'
    · exact Or.inr (congrArg Prod.fst (Option.some.inj (h'.symm.trans h)))

lemma wing (p : Permit j e y) (ht : t.Has n) (i : y.In n.wing) :
    Result a c t e := by
  by_cases thin : Thin n y
  · obtain ⟨v, row⟩ := thin
    obtain ⟨y', i', sees, small, eq⟩ := Wire.law.thin_wing i p.sees p.small v row
    have owns : y'.Owned j := by
      apply owned_wing ht.1
      intro r nz
      rcases i' r nz with hr|hr
      · exact .inl (by rw [hr])
      · exact .inr hr
    exact d.tip ⟨owns, sees, small, p.eq.trans eq.symm, p.ne⟩ ht i'
  · exact d.thick p ht i thin

lemma solve (p : Permit j e y) (cl : Atlas.Cluster y j (Set.Iic t.d)) : Result a c t e := by
  rcases cl with ⟨n, job, date, i⟩ | ⟨r, s, jr, js, dr, ds, i⟩
  · exact d.wing p ⟨job, date⟩ i
  · by_cases eq : r.node = s.node
    · apply d.wing p ⟨jr, dr⟩
      intro u hu
      rcases i u hu with h|h
      · exact .inl (congrArg Ray.node h)
      · exact .inl ((congrArg Ray.node (show u = s from h)).trans eq.symm)
    · exact d.two p ⟨jr, dr⟩ ⟨js, ds⟩ eq i

end Desk

/-! ## Optical pole test -/

def Focus (a : Atlas b) (p : KV 4) : Prop :=
  Low (b.i 15) (p 0 / a.scale) ∧
    (∀ i, Price 0 (p i / (p 0 / a.scale))) ∧ Price 0 (p 1 / thin b / (p 0 / a.scale))

namespace Focus
omit [FrameTheory]
variable {p q : KV 4}

lemma scale {k : K} (h : Focus a p) (low : Low 0 k) : Focus a (k • p) := by
  unfold Focus
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc]
  refine ⟨by simpa only [zero_add] using low.mul h.1, fun i => ?_, ?_⟩
  · rw [mul_div_mul_left _ _ low.ne_zero]; exact h.2.1 i
  · rw [mul_div_assoc, mul_div_mul_left _ _ low.ne_zero]; exact h.2.2

omit [Request] [Design] [Forecast] in
private lemma ratios {r d : ℝ} {u v : K} (l : Low r u) (e : Price d (u-v))
    (h : r < d) :
    Low r v ∧ ∀ {x y}, Price 0 (x/u) → Price d (x-y) → Price 0 (y/v) := by
  have lv : Low r v := by
    rw [← sub_sub_cancel u v]
    exact l.sub (e.high h)
  have t : Price 0 (u/v) := by
    rw [← sub_add_cancel u v, add_div, div_self lv.ne_zero]
    exact ((e.div lv).mono (sub_nonneg.mpr h.le)).add .one
  refine ⟨lv, fun {x y} p err => ?_⟩
  have px := p.mul t
  rw [← mul_div_assoc, div_mul_cancel₀ _ l.ne_zero, zero_add] at px
  rw [← sub_sub_cancel x y, sub_div]
  exact px.sub ((err.div lv).mono (sub_nonneg.mpr h.le))

lemma transfer (h : Focus a p) (g : Gaps b)
    (scale : Low b.d a.scale) (near : Near b p q) : Focus a q := by
  have e : Price b.d (p 0 / a.scale - q 0 / a.scale) := by
    rw [← sub_div]
    exact ((near.2 0).div scale).mono (by karith [g.tiny])
  obtain ⟨l, rat⟩ := ratios h.1 e (by karith [g.main])
  refine ⟨l, fun i => rat (h.2.1 i) ((near.2 i).mono (by karith [g.tiny])), rat h.2.2 ?_⟩
  rw [← sub_div]
  have low : Low (b.f * Rung.narrow b.page) (thin b) := (ExactPrice.mon _).low
  exact ((near.2 1).div low).mono (by karith [g.main, g.narrow])

lemma reports (h : Focus a p) (g : Gaps b) :
    Low (b.i 21) (p 0 / a.scale) ∧
      Price 0 ((a.scale / p 0) • p) ∧ Price 0 (a.scale / p 0 * p 1 / thin b) := by
  refine ⟨h.1.mono (by karith [g.mass]), fun i => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← inv_div, mul_comm, ← div_eq_mul_inv]
    exact h.2.1 i
  · rw [mul_div_assoc, ← inv_div, mul_comm, ← div_eq_mul_inv]
    exact h.2.2

end Focus

variable [Wire]
include rec works

lemma pole (p : Permit j e y) (he : e.Pole)
    (head : e.color (j.date, .head) ≺ₖ K.sqrt a.hush)
    (foil : ∀ u, e.color (j.date, .foil u) ≺ₖ K.sqrt a.hush) :
    Focus a (a.blade c e.1) := by
  have d := workshop rec works
  have half := p.half he
  have near := d.near half.owns (half.price d.gap)
  rw [half.eq]
  apply Focus.transfer _ d.gap (rec.tariff.scale.low.mono (by karith [d.gap.pitch])) near
  obtain ⟨k, date, ne, _⟩ := Wire.law.pole he
  obtain ⟨job, day⟩ := p.pole_info he
  have w : a.works c e.flag.node.job := by rwa [job]
  have vis v i := (rec.line (e.flag.node.ray v) w).visible i
  rw [blade_here (Wire.law.half_in _ _), core_half _ k (fun v i hi => (vis v i hi).1)]
  apply Focus.scale _ (d.boost _)
  have paid := ((rec.prepared _ w).optic k).paid e.color
  have sm := small_of_has d.gap p.color
  apply paid sm date ne
  rw [← day] at head foil
  have large : 1 ≤ a.hush := by
    have h := rec.hush_long.lt
    rw [abs_one, abs_of_pos rec.hush_pos] at h
    exact h.le
  exact rich large rec.hush (sm _).1 (fun _ => (sm _).1) head foil

/-! ## Blade guarantees -/

variable [Test]

public lemma blades : a.Blades c j where
  sharp y e cl sees small eq ne := by
    have d := workshop rec works
    have own : y.Owned j := by
      rcases cl with ⟨n, g, _, i⟩|⟨r, s, hr, hs, _, _, i⟩
      · exact owned_wing g i
      · exact owned_cross hr hs i
    have p : Permit j e y := ⟨own, sees, small, eq, ne⟩
    have baseline : Result a c (test j) e :=
      d.solve p (by change Atlas.Cluster _ _ (Set.Iic ⊤); rwa [Set.Iic_top])
    exact {
      square ns := (baseline.1 ns).low
      long np := (baseline.2 np).low
      pole he head foil := (pole rec works p he head foil).reports d.gap
      shift date src h cl' rule price := by
        let t : Shear j := ⟨date, src, h, rule, price⟩
        have res := d.solve (t := t) p cl'
        exact ⟨fun ns => (res.1 ns).rel, fun np => (res.2 np).rel,
          fun he lt => congrArg (a.blade c) (p.earlier he t lt)⟩
    }
  weight r _ job sees small ne :=
    have ht : (test j).Has r.node := ⟨job, le_top⟩
    ((workshop rec works).weight ht ⟨sees, small, ne⟩).low

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Cutting
