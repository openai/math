module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Tame
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ValProper
import Mathlib.Order.Filter.FilterProduct

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Gauge

open Filter Space

variable {X : Space KB} {L : Line X} {g : Gauge X}

abbrev F : Filter ℕ := Ultrafilter.of (atTop : Filter ℕ)
abbrev H := Germ F ℝ
abbrev K := Germ F KB
def hg (x : ℕ → ℝ) : H := x
def kg (x : ℕ → KB) : K := x

theorem hg_eq {x y : ℕ → ℝ} (h : ∀ n, x n = y n) : hg x = hg y := congrArg hg (funext h)

structure Places where
  r : ℕ → RP
  v : ∀ n, Abs (r n)

namespace Places

variable (p : Places)

def cost (N : ℕ) : H := hg fun n => kCost (p.r n) N

theorem cost_pos {N : ℕ} (hN : 0 < N) : 0 < p.cost N :=
  Germ.coe_pos.mpr (Eventually.of_forall fun _ => kCost_pos _ hN)

/-- Moderate: bounded above by some fixed finite-support cost. -/
structure Small (x : H) : Prop where
  nonneg : 0 ≤ x
  bd : ∃ N, 0 < N ∧ x ≤ p.cost N

/-- Of unit size in the moderate scale. -/
structure Mid (x : H) : Prop where
  pos : 0 < x
  small : p.Small x
  invSmall : p.Small x⁻¹

variable {p} {x y : H}

theorem Small.mono (hx : p.Small x) (hy : 0 ≤ y) (h : y ≤ x) : p.Small y := by
  obtain ⟨N,hN,hxN⟩ := hx.bd
  exact ⟨hy,N,hN,h.trans hxN⟩

theorem Small.mul (hx : p.Small x) (hy : p.Small y) : p.Small (x*y) := by
  obtain ⟨N,hN,hNx⟩ := hx.bd
  obtain ⟨M,hM,hMy⟩ := hy.bd
  have e : p.cost (N*M) = p.cost N * p.cost M :=
    hg_eq (y := fun n => kCost (p.r n) N * _) (fun _ => kCost_mul ..)
  exact ⟨mul_nonneg hx.nonneg hy.nonneg, N*M, Nat.mul_pos hN hM,
    (mul_le_mul hNx hMy hy.nonneg (p.cost_pos hN).le).trans_eq e.symm⟩

theorem Small.max (hx : p.Small x) (hy : p.Small y) : p.Small (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Small.one : p.Small 1 :=
  ⟨zero_le_one, 1, Nat.zero_lt_one,
    (hg_eq (y := fun _ => 1) (fun n => kCost_one (p.r n))).ge⟩

theorem Small.of_sq (hx : 0 ≤ x) (h : p.Small (x^2)) : p.Small x := by
  rcases le_total x 1 with he|he
  · exact one.mono hx he
  · exact h.mono hx (by rw [sq]; exact le_mul_of_one_le_right hx he)

theorem Small.factorial {z : ℕ → ℝ} (hz : p.Small (hg z)) :
    ∀ᶠ n in F, z n ≤ kCost (p.r n) n.factorial := by
  obtain ⟨N,hN,h⟩ := hz.bd
  have h₁ : ∀ᶠ n in F, z n ≤ kCost (p.r n) N := Germ.coe_le.mp h
  have h₂ : ∀ᶠ n in F, N ≤ n := Ultrafilter.of_le _ (eventually_ge_atTop N)
  exact (h₁.and h₂).mono fun n hn =>
    hn.1.trans (kCost_mono _ n.factorial_pos (Nat.dvd_factorial hN hn.2))

theorem Mid.inv (hx : p.Mid x) : p.Mid x⁻¹ :=
  ⟨inv_pos.mpr hx.pos, hx.invSmall, (inv_inv x).symm ▸ hx.small⟩

theorem Mid.mul (hx : p.Mid x) (hy : p.Mid y) : p.Mid (x*y) :=
  ⟨mul_pos hx.pos hy.pos, hx.small.mul hy.small,
    by rw [mul_inv]; exact hx.invSmall.mul hy.invSmall⟩

theorem Mid.mono (hx : p.Mid x) (hy : p.Small y) (h : x ≤ y) : p.Mid y :=
  ⟨hx.pos.trans_le h, hy, hx.invSmall.mono (inv_nonneg.mpr hy.nonneg)
    (inv_anti₀ hx.pos h)⟩

theorem Mid.of_sq (hx : 0 < x) (h : p.Mid (x^2)) : p.Mid x :=
  ⟨hx, h.small.of_sq hx.le, Small.of_sq (inv_pos.mpr hx).le (by rw [inv_pow]; exact h.invSmall)⟩

theorem Mid.of_bounds {N : ℕ} (hN : 0 < N) (h : (p.cost N)⁻¹ ≤ x) (k : x ≤ p.cost N) :
    p.Mid x := by
  have h₁ := inv_pos.mpr (p.cost_pos hN)
  have hx := h₁.trans_le h
  exact ⟨hx, ⟨hx.le,N,hN,k⟩, ⟨(inv_pos.mpr hx).le,N,hN,
    (inv_anti₀ h₁ h).trans_eq (inv_inv _)⟩⟩

theorem Mid.factorial {z : ℕ → ℝ} (hz : p.Mid (hg z)) :
    ∀ᶠ n in F, (kCost (p.r n) n.factorial)⁻¹ ≤ z n := by
  filter_upwards [Germ.coe_pos.mp hz.pos, hz.invSmall.factorial (z := fun n => (z n)⁻¹)]
    with n h hn
  exact (inv_anti₀ (inv_pos.mpr h) hn).trans_eq (inv_inv _)

variable (p)

/-- The varying absolute value passed to ultrapowers. -/
def abs : K →*₀ H where
  toFun := Germ.map' (fun x n => (p.v n).abs (x n)) fun _ _ h =>
    h.mono fun _ e => congrArg _ e
  map_one' := hg_eq (y := fun _ => 1) (fun n => map_one (p.v n).abs)
  map_zero' := hg_eq (y := fun _ => 0) (fun n => map_zero (p.v n).abs)
  map_mul' x y := by
    refine Germ.inductionOn₂ x y fun a b => ?_
    exact hg_eq (fun n => map_mul (p.v n).abs (a n) (b n))

theorem abs_nonneg (a : K) : 0 ≤ p.abs a :=
  Germ.inductionOn a fun f => Germ.coe_nonneg.mpr (Eventually.of_forall
    fun n => (p.v n).abs.nonneg (f n))

theorem abs_pos {a : K} (ha : IsUnit a) : 0 < p.abs a :=
  lt_of_le_of_ne (p.abs_nonneg _) (ha.map p.abs).ne_zero.symm

theorem abs_neg (a : K) : p.abs (-a) = p.abs a :=
  Germ.inductionOn a fun f => hg_eq fun n => (p.v n).abs.map_neg (f n)

theorem abs_add_le (a b : K) :
    p.abs (a+b) ≤ p.cost 2 * max (p.abs a) (p.abs b) := by
  rw [Germ.max_def]
  refine Germ.inductionOn₂ a b fun x y => ?_
  change hg (fun n => (p.v n).abs (x n + y n)) ≤
    hg (fun n => kCost (p.r n) 2 * max ((p.v n).abs (x n)) ((p.v n).abs (y n)))
  refine Germ.coe_le.mpr (Eventually.of_forall fun n => ?_)
  have h : archLoss (p.r n) 2 ≤ kCost (p.r n) 2 := by
    simpa using archLoss_le_kCost (p.r n) (n := 2) (by decide)
  exact ((p.v n).add_le _ _).trans (mul_le_mul_of_nonneg_right h
    (((p.v n).abs.nonneg _).trans (le_max_left ..)))

def O : ValuationSubring K where
  carrier := {x | p.Small (p.abs x)}
  zero_mem' := by
    change p.Small _
    rw [map_zero]
    exact Small.one.mono le_rfl zero_le_one
  one_mem' := by
    change p.Small _
    rw [map_one]
    exact Small.one
  neg_mem' hx := by change p.Small _; rwa [abs_neg]
  mul_mem' hx hy := by change p.Small _; rw [map_mul]; exact Small.mul hx hy
  add_mem' hx hy := by
    have h : p.Small (p.cost 2) := ⟨(p.cost_pos (by decide)).le,2,by decide,le_rfl⟩
    exact (h.mul (Small.max hx hy)).mono (p.abs_nonneg _) (p.abs_add_le ..)
  mem_or_inv_mem' x := by
    rcases le_total (p.abs x) 1 with h|h
    · exact .inl (Small.one.mono (p.abs_nonneg _) h)
    · right
      apply Small.one.mono (p.abs_nonneg _)
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h

end Places

/-- K as a KB-algebra via constants. -/
local instance : Algebra KB K :=
  ((Germ.coeRingHom F).comp (algebraMap KB (ℕ → KB))).toAlgebra

theorem Places.closed (p : Places) (x : KB) : algebraMap KB K x ∈ p.O := by
  obtain ⟨N,hN,h⟩ := Abs.exists_le_kCost x
  exact ⟨p.abs_nonneg _, N, hN, Germ.coe_le.mpr (Eventually.of_forall fun n => h _ (p.v n))⟩

variable (p : Places)

local instance : Algebra KB p.O := ((algebraMap KB K).codRestrict p.O p.closed).toAlgebra

abbrev k := LR.self KB
abbrev S := LR.of KB K
abbrev Places.R := LR.of KB p.O
def grid : Grid (fun _ : ℕ => k) S := ⟨Germ.coeRingHom F, fun _ => rfl⟩
def Places.inc : p.R →ₐ[KB] S := ⟨p.O.subtype, fun _ => rfl⟩

theorem Places.small_inc (a : p.R) : p.Small (p.abs (p.inc a)) := a.property

theorem Places.mid_inc {a : p.R} (h : IsUnit a) : p.Mid (p.abs (p.inc a)) := by
  refine ⟨p.abs_pos (h.map p.inc), p.small_inc _, ?_⟩
  obtain ⟨b,hb⟩ := h.exists_right_inv
  have e : p.abs (p.inc a) * p.abs (p.inc b) = 1 := by rw [← map_mul, ← map_mul, hb, map_one, map_one]
  rw [inv_eq_of_mul_eq_one_right e]
  exact p.small_inc b

namespace Places

variable (x : ℕ → X k) (y : X p.R)

/-- Scale converting coordinates over the valuation ring to the sequence fibers. -/
def factor (L : Line X) : Kˣ :=
  L.act ⟨.one p.inc,fun _ => y⟩ / L.act ⟨grid,x⟩

def amp (L : Line X) (g : Gauge X) : H :=
  p.abs (p.factor x y L) * hg (fun n => g.weight (p.v n) (x n))

theorem factor_add (L M : Line X) :
    p.factor x y (L+M) = p.factor x y L * p.factor x y M := by
  unfold factor
  rw [Line.add_act, Line.add_act]
  exact mul_div_mul_comm ..

theorem factor_neg (L : Line X) :
    p.factor x y (-L) = (p.factor x y L)⁻¹ := by
  unfold factor
  rw [Line.neg_act, Line.neg_act]
  exact (inv_div' ..).symm

theorem amp_pos (L : Line X) (g : Gauge X) : 0 < p.amp x y L g :=
  mul_pos (p.abs_pos (Units.isUnit _)) (Germ.coe_pos.mpr
    (Eventually.of_forall fun n => g.pos (p.v n) (x n)))

theorem amp_add (L M : Line X) (g h : Gauge X) :
    p.amp x y (L+M) (g+h) = p.amp x y L g * p.amp x y M h := by
  unfold amp
  rw [factor_add, Units.val_mul, map_mul, mul_mul_mul_comm _ (hg _)]
  exact congrArg (_ * ·) (hg_eq fun n => weight_add g h (p.v n) (x n))

theorem amp_neg (L : Line X) (g : Gauge X) :
    p.amp x y (-L) (-g) = (p.amp x y L g)⁻¹ := by
  unfold amp
  rw [factor_neg, Units.val_inv_eq_inv_val, map_inv₀, mul_inv]
  exact congrArg (_ * ·) (hg_eq fun n => weight_neg g (p.v n) (x n))

variable (e : X.mapOne p.inc y = X.map grid x) {s t : X.Fn}
include e

theorem eval_eq (hs : s ∈ L.sects) :
    kg (fun n => s (x n)) = p.inc (s y) * (p.factor x y L : K) := by
  have hy : s (X.mapOne p.inc y) =
      (L.act ⟨.one p.inc,fun _ => y⟩ : K) * p.inc (s y) :=
    Line.mem_sects_grid.mp hs _ _
  rw [e, Line.mem_sects_grid.mp hs] at hy
  unfold factor
  rw [Units.val_div_eq_div_val, mul_div_assoc', eq_div_iff
    (Units.ne_zero _), mul_comm, mul_comm (p.inc (s y))]
  exact hy

theorem size_eq (g : Gauge X) (hs : s ∈ L.sects) :
    hg (fun n => (p.v n).abs (s (x n)) * g.weight (p.v n) (x n)) =
      p.abs (p.inc (s y)) * p.amp x y L g := by
  change p.abs (kg (fun n => s (x n))) * hg (fun n => g.weight (p.v n) (x n)) = _
  rw [p.eval_eq x y e hs, map_mul, mul_assoc]
  rfl

theorem amp_sq_eq
    (g : Gauge X) (hs : s ∈ (2 • L).sects) (ht : t ∈ (2 • L).sects) :
    max (p.abs (p.inc (s y))) (p.abs (p.inc (t y))) * p.amp x y L g ^ 2 =
      hg (fun n => max ((p.v n).abs (s (x n))) ((p.v n).abs (t (x n))) *
        g.weight (p.v n) (x n) ^ 2) := by
  have h : p.amp x y L g ^ 2 = p.amp x y (2 • L) (2 • g) := by
    rw [two_smul, two_smul, amp_add, sq]
  rw [h, max_mul_of_nonneg _ _ (p.amp_pos ..).le,
    ← p.size_eq x y e _ hs, ← p.size_eq x y e _ ht, Germ.max_def]
  let f (u : X.Fn) (n : ℕ) := (p.v n).abs (u (x n)) * (2 • g).weight (p.v n) (x n)
  change hg (fun n => max (f s n) (f t n)) = _
  refine hg_eq fun _ => ?_
  unfold f
  rw [weight_nsmul, max_mul_of_nonneg _ _ (sq_nonneg _)]

/-- The frame at the lift to the valuation ring has moderate-unit size
in any tame gauge. -/
theorem mid_amp (h : Tame L g) : p.Mid (p.amp x y L g) := by
  induction h with
  | @pencil L g s t hp =>
    apply Mid.of_sq (p.amp_pos ..)
    let m := max (p.abs (p.inc (s y))) (p.abs (p.inc (t y)))
    have hm : p.Mid m := by
      have hm' : p.Small m := (p.small_inc _).max (p.small_inc _)
      rcases hp.gen y with hs|ht
      · exact (p.mid_inc hs).mono hm' (le_max_left ..)
      · exact (p.mid_inc ht).mono hm' (le_max_right ..)
    have ha : p.Mid (m * p.amp x y L g ^ 2) := by
      unfold m
      rw [p.amp_sq_eq x y e g hp.left hp.right]
      obtain ⟨N,hN,hb⟩ := hp.bound
      exact Mid.of_bounds hN
        (Germ.coe_le.mpr (Eventually.of_forall fun n => (hb (p.v n) (x n)).1))
        (Germ.coe_le.mpr (Eventually.of_forall fun n => (hb (p.v n) (x n)).2))
    have h' := hm.inv.mul ha
    rwa [inv_mul_cancel_left₀ hm.pos.ne'] at h'
  | add _ _ ih₁ ih₂ =>
    rw [amp_add]
    exact ih₁.mul ih₂
  | neg _ ih =>
    rw [amp_neg]
    exact ih.inv

omit e in
theorem exists_lift [X.ValProper] : ∃ y' : X p.R, X.mapOne p.inc y' = X.map grid x :=
  (ValProper.bijective p.O p.inc (fun _ => rfl)).2 _

end Places

variable [X.ValProper]

/-- Uniform finite-support upper bound for any section. -/
public theorem Tame.bound {s : X.Fn} (h : Tame L g) (hs : s ∈ L.sects) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
      v.abs (s x) * g.weight v x ≤ kCost r N := by
  by_contra! bad
  choose r v x hx using fun n : ℕ => bad n.factorial n.factorial_pos
  let p : Places := ⟨r,v⟩
  obtain ⟨y,e⟩ := p.exists_lift x
  have hsmall := (p.small_inc (s y)).mul (p.mid_amp x y e h).small
  rw [← p.size_eq x y e g hs] at hsmall
  obtain ⟨n,hn⟩ := hsmall.factorial.exists
  exact (hx n).not_ge hn

/-- The other direction, for any generating family. -/
public theorem Tame.lower {ι : Sort*} (h : Tame L g) (s : ι → X.Fn)
    (hs : ∀ i, s i ∈ L.sects) (hgen : ∀ ⦃R⦄ (x : X R), ∃ i, IsUnit (s i x)) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
      ∃ i, (kCost r N)⁻¹ ≤ v.abs (s i x) * g.weight v x := by
  by_contra! bad
  choose r v x hx using fun n : ℕ => bad n.factorial n.factorial_pos
  let p : Places := ⟨r,v⟩
  obtain ⟨y,e⟩ := p.exists_lift x
  obtain ⟨i,hi⟩ := hgen y
  have hm := (p.mid_inc hi).mul (p.mid_amp x y e h)
  rw [← p.size_eq x y e g (hs i)] at hm
  obtain ⟨n,hn⟩ := hm.factorial.exists
  exact (hx n i).not_ge hn

end OAI.NumberTheory.BSD.RADCOM.AG.Gauge
