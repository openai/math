module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Double pole: raw transport and sandwich estimates

Part of the axial jet prescription (ADS dann; cf F D7).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

open ZoomCalc
open scoped Matrix

/-! ## Transport: Raw pole — the transport calculation -/

namespace Transport

open OpticK

/-! We work in raw Cart phase space on the slot itself (no averaging
in the estimates below). Profiles are analytic across a whole tube
after stripping the oscillation. A derivative costing the inverse
width can be estimated *on the same tube*. Thus we can solve sharp
inequalities for the prices of the profiles, by a finite bootstrap.
There is then a single leading bracket term, at a double pole.

Widths below are in price units (larger = narrower). -/

variable [Zoom]

abbrev V := Fin 4 → K
abbrev Z := Phase 4
abbrev Row := Z → KC

structure Tube where
  center : Z
  x : ℝ
  p : ℝ

namespace Tube

variable (t : Tube)

def set := disc t.x t.center.1 ×ˢ disc t.p t.center.2

theorem mem : t.center ∈ t.set :=
  ⟨mem_disc_self, mem_disc_self⟩

/-- Uniform (closed) price. -/
def Costs (q : ℝ) (f : Row) : Prop := ∀ ⦃z⦄, z ∈ t.set → Price q (f z)

theorem Costs.mono {t} {q q' : ℝ} {f : Row} (h : Costs t q f) (h' : q' ≤ q) :
    Costs t q' f :=
  fun _ hz => (h hz).mono h'

theorem wide : WideZ t.set :=
  (.prod (.disc ..) (.disc ..))

theorem dif [ArcTheory] {f : Row} (hf : Hol f t.set)
    {q r : ℝ} (hp : t.Costs q f)
    {z} (hz : z ∈ t.set)
    {v : Z} (vx : Price (t.x + r) v.1) (vp : Price (t.p + r) v.2) :
    Price (q + r) (difZ f z v) := by
  refine hf.price_difZ_scaled hp fun _ h => ⟨
    disc_subset hz.1 (mapsTo_line_disc _ (((Price.mon _).smul vx).mono (by rarith)) h),
    disc_subset hz.2 (mapsTo_line_disc _ (((Price.mon _).smul vp).mono (by rarith)) h)⟩

end Tube

/-- Removing oscillation of instantaneous wave covector λ k (c = i λ). -/
structure Strip (t : Tube) (c : KC) (k : Z → V) (e : Row) : Prop where
  localHol {z} : z ∈ t.set → HolAt e z
  unit {z} : z ∈ t.set → ExactPrice 0 (e z)
  grad {z} : z ∈ t.set → ∀ v, difZ e z v = -c * ↑(k z ⬝ᵥ v.1) * e z

theorem strip_one (t : Tube) (c : KC) : Strip t c 0 1 where
  localHol _ := HolAt.const 1
  unit _ := .one
  grad _ v := by change difZ (fun _ => (1 : KC)) _ v = _; simp

/-- A profile regular after stripping. -/
structure Silk (t : Tube) (c : KC) (k : Z → V) (e f : Row) : Prop where
  strip : Strip t c k e
  hol : Hol (fun z => e z * f z) t.set

theorem silk_zero_phase {t : Tube} {f : Row} (c : KC) (hf : Hol f t.set) :
    Silk t c 0 1 f :=
  ⟨strip_one t c, (.mul (.const 1) hf)⟩

/-- Momentum derivative in a given direction. -/
def poke (f : Row) (z : Z) (l : V) : KC :=
  difZ f z (0, l)

section
variable {t : Tube} {c : KC} {k : Z → V} {e f g : Row} {p : ℝ} {z : Z}

theorem Silk.add (hf : Silk t c k e f) (hg : Silk t c k e g) :
    Silk t c k e (fun z => f z + g z) :=
  ⟨hf.strip, (hf.hol.add hg.hol).congr fun _ _ => (mul_add ..).symm⟩

theorem Silk.mul_left (hf : Silk t c k e f) (hg : Hol g t.set) :
    Silk t c k e (fun z => g z * f z) :=
  ⟨hf.strip, (hg.mul hf.hol).congr fun _ _ => mul_left_comm ..⟩

variable [ArcTheory]

theorem Silk.atZ (hf : Silk t c k e f) (hz : z ∈ t.set) : HolAt f z :=
  let n := t.wide.near hz
  ((hf.hol.atZ n).div (hf.strip.localHol hz) (hf.strip.unit hz).low.ne_zero).congr
    (Filter.mem_of_superset n fun _ hw => mul_div_cancel_left₀ _ (hf.strip.unit hw).low.ne_zero)

theorem Silk.price (hf : Silk t c k e f) (hp : t.Costs p f)
    (hz : z ∈ t.set) {r : ℝ} {v : Z}
    (vx : Price (t.x + r) v.1) (vp : Price (t.p + r) v.2) :
    Price (p + r) (difZ f z v - c * ↑(k z ⬝ᵥ v.1) * f z) := by
  have fee : t.Costs p (fun z => e z * f z) :=
    fun _ hw => ((hf.strip.unit hw).price.mul (hp hw)).mono (by rarith)
  have a := (t.dif hf.hol fee hz vx vp).div (hf.strip.unit hz).low
  rw [sub_zero, (hf.strip.localHol hz).difZ_mul (hf.atZ hz), hf.strip.grad hz] at a
  refine (congrArg (Price _) ?_).mp a
  rw [div_eq_iff (hf.strip.unit hz).low.ne_zero]
  ring

theorem Silk.poke (hf : Silk t c k e f) (hp : t.Costs p f)
    (hz : z ∈ t.set) {q : ℝ} {l : V} (hl : Price q l) :
    Price (p + (q - t.p)) (poke f z l) := by
  have h := hf.price hp hz (r := q - t.p) (v := (0, l)) .zero (hl.mono (by rarith))
  simpa [Transport.poke] using h

omit [ArcTheory] in
private theorem price_single (i : Fin 4) : Price 0 (Pi.single i 1 : V) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem poke_zero (hf : HolAt f z) : poke f z 0 = 0 :=
  map_zero hf.difZLinear

theorem poke_sum (hf : HolAt f z) (l : V) :
    poke f z l = ∑ i, ↑(l i) * dp f z i := by
  simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, KC.smul_def, poke,
    HolAt.difZLinear_apply, dp] using map_eq_xp hf.difZLinear (0, l)

theorem Silk.dp (hf : Silk t c k e f) (hp : t.Costs p f)
    (hz : z ∈ t.set) (i : Fin 4) :
    Price (p - t.p) (dp f z i) :=
  (hf.poke hp hz (price_single i)).mono (by rarith)

theorem Silk.dx (hf : Silk t c k e f) (hp : t.Costs p f)
    (hz : z ∈ t.set) (i : Fin 4) :
    Price (p - t.x) (OpticK.dx f z i - c * ↑(k z i) * f z) := by
  have h := hf.price hp hz (r := -t.x) (v := (Pi.single i 1, 0))
    ((price_single i).mono (by rarith)) .zero
  simpa [OpticK.dx, sub_eq_add_neg] using h

/-- Error in keeping just the terms differentiating a carrier. -/
theorem price_error {l : Z → V} {a : Row} {q : ℝ}
    (hf : Silk t c k e f) (hp : t.Costs p f)
    (hg : Silk t c l a g) (hq : t.Costs q g)
    (hz : z ∈ t.set) :
    Price (p + q - t.x - t.p)
      (brC f g z - c * (poke f z (l z) * g z - f z * poke g z (k z))) := by
  rw [brC, poke_sum (hf.atZ hz), poke_sum (hg.atZ hz), Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [show _ - c * _ =
    dp f z i * (OpticK.dx g z i - c * ↑(l z i) * g z)
    - (OpticK.dx f z i - c * ↑(k z i) * f z) * dp g z i from by ring]
  exact .sub (((hf.dp hp hz i).mul (hg.dx hq hz i)).mono (by rarith))
    (((hf.dx hp hz i).mul (hg.dp hq hz i)).mono (by rarith))

end

/-! ### Binary splits -/

section
omit [Zoom]

variable {σ : Type}

def Child [DecidableEq σ] (I : Finset σ) :=
  (I.powerset.erase ∅).erase I

theorem mem_child [DecidableEq σ] {U I : Finset σ} :
    U ∈ Child I ↔ U.Nonempty ∧ U ⊂ I := by
  rw [Child, Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty, ssubset_iff_subset_ne]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨a, b, c⟩ => ⟨c, a, b⟩⟩

theorem diff_child [DecidableEq σ] {U I : Finset σ} (h : U ∈ Child I) :
    I \ U ∈ Child I := by
  rw [mem_child] at *
  obtain ⟨_, hm⟩ := h.1
  exact ⟨Finset.sdiff_nonempty.mpr h.2.2, Finset.sdiff_subset,
    fun s => (Finset.mem_sdiff.mp (s (h.2.1 hm))).2 hm⟩

variable [Fintype σ]

def Proper (I : Finset σ) : Prop :=
  I.Nonempty ∧ I ≠ Finset.univ

theorem proper_child [DecidableEq σ] {U I : Finset σ} (h : U ∈ Child I) :
    Proper U :=
  ⟨(mem_child.mp h).1, ne_of_lt (lt_of_lt_of_le (mem_child.mp h).2 (Finset.subset_univ _))⟩

/-- Two complementary half sets. -/
structure Pair (σ : Type) [Fintype σ] where
  left : Finset σ
  right : Finset σ
  proper_left : Proper left
  proper_right : Proper right
  disj : Disjoint left right
  cover : ∀ i, i ∈ left ∨ i ∈ right

namespace Pair

variable (P : Pair σ)

def Half (I : Finset σ) : Prop := I = P.left ∨ I = P.right

/-- Contains neither half. -/
def Simple (I : Finset σ) : Prop := ∀ ⦃J⦄, P.Half J → ¬ J ⊆ I

variable {P} {I J U : Finset σ}

theorem half_left : P.Half P.left := .inl rfl
theorem half_right : P.Half P.right := .inr rfl

theorem Half.not_simple (h : P.Half I) : ¬ P.Simple I :=
  fun s => s h (Finset.Subset.refl I)

theorem Half.proper (h : P.Half I) : Proper I := by
  rcases h with rfl | rfl
  · exact P.proper_left
  · exact P.proper_right

theorem Half.disjoint (h : P.Half I) (g : P.Half J) (n : I ≠ J) : Disjoint I J := by
  rcases h with rfl | rfl <;> rcases g with rfl | rfl
  · exact (n rfl).elim
  · exact P.disj
  · exact P.disj.symm
  · exact (n rfl).elim

theorem Half.eq_of_subset (h : P.Half I) (g : P.Half J) (s : I ⊆ J) : I = J := by
  by_contra n
  obtain ⟨_, hm⟩ := h.proper.1
  exact Finset.disjoint_left.mp (h.disjoint g n) hm (s hm)

theorem ne (P : Pair σ) : P.left ≠ P.right := by
  obtain ⟨_, hm⟩ := P.proper_left.1
  exact fun h => Finset.disjoint_left.mp P.disj hm (h ▸ hm)

theorem exists_half (h : ¬ P.Simple I) : ∃ J, P.Half J ∧ J ⊆ I := by
  by_contra hn
  exact h (fun _ j s => hn ⟨_, j, s⟩)

variable [DecidableEq σ]

theorem simple_child (h : P.Simple I ∨ P.Half I) (u : U ∈ Child I) :
    P.Simple U := by
  have s := (mem_child.mp u).2
  intro J g r
  rcases h with h | h
  · exact h g (r.trans s.1)
  · exact s.2 ((g.eq_of_subset h (r.trans s.1)) ▸ r)

theorem left_union (P : Pair σ) : P.left ∪ P.right = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun i => Finset.mem_union.mpr (P.cover i)

theorem Half.union (h : P.Half I) (g : P.Half J) (n : I ≠ J) : I ∪ J = Finset.univ := by
  rcases h with rfl | rfl <;> rcases g with rfl | rfl
  · exact (n rfl).elim
  · exact P.left_union
  · rw [Finset.union_comm, P.left_union]
  · exact (n rfl).elim

/-- Either one summand is simple or this is a top-order half pair. -/
theorem classify {P : Pair σ} (u : U ∈ Child I) :
    (P.Simple U ∨ P.Simple (I \ U)) ∨ (I = Finset.univ ∧ P.Half U) := by
  by_cases x : P.Simple U ∨ P.Simple (I \ U)
  · exact .inl x
  obtain ⟨A, a, s⟩ := exists_half (not_or.mp x).1
  obtain ⟨B, b, t⟩ := exists_half (not_or.mp x).2
  have r := (mem_child.mp u).2.1
  have ne : A ≠ B := by
    rintro rfl
    obtain ⟨_, hm⟩ := a.proper.1
    exact (Finset.mem_sdiff.mp (t hm)).2 (s hm)
  have all := a.union b ne
  have eq : A = U := by
    refine Finset.Subset.antisymm s fun i hi => ?_
    rcases Finset.mem_union.mp (all ▸ Finset.mem_univ i : i ∈ A ∪ B) with y | y
    · exact y
    exact ((Finset.mem_sdiff.mp (t y)).2 hi).elim
  have sub := Finset.union_subset (s.trans r) (t.trans (Finset.sdiff_subset : I \ U ⊆ I))
  rw [all] at sub
  exact .inr ⟨Finset.Subset.antisymm (Finset.subset_univ _) sub, eq ▸ a⟩

end Pair
end

/-! ### The transport equation -/

variable {σ : Type}

/-- A family of squarefree coefficients. The empty H is the free
Hamiltonian, G used only on proper nonempty subsets. -/
structure Series (σ : Type) where
  H : Finset σ → Row
  G : Finset σ → ℕ → Row

/-- Unit mass at ℓ=0. -/
def unit (ℓ : ℕ) : KC := if ℓ = 0 then 1 else 0

theorem price_unit (ℓ : ℕ) : Price 0 (unit ℓ) := by
  unfold unit
  split
  · exact .one
  · exact .zero

/-- Backward difference (multiplication by 1−t). -/
def back (f : ℕ → KC) : ℕ → KC
  | 0 => f 0
  | n + 1 => f (n + 1) - f n

def integrate (N : ℕ) (f : ℕ → KC) : KC :=
  ∑ ℓ ∈ Finset.range N, ((ℓ : KC) + 1)⁻¹ * f ℓ

theorem back_add (f g : ℕ → KC) (ℓ) :
    back (fun j => f j + g j) ℓ = back f ℓ + back g ℓ := by
  cases ℓ
  · rfl
  · exact add_sub_add_comm ..

theorem price_back {f : ℕ → KC} {q : ℝ} (hf : ∀ j, Price q (f j)) (ℓ) :
    Price q (back f ℓ) := by
  cases ℓ
  · exact hf 0
  · exact (hf _).sub (hf _)

theorem integrate_add (N : ℕ) (f g : ℕ → KC) :
    integrate N (fun j => f j + g j) = integrate N f + integrate N g := by
  simp only [integrate, mul_add, Finset.sum_add_distrib]

theorem integrate_back_unit {N} (h : 2 ≤ N) (u : KC) :
    integrate N (back (fun j => unit j * u)) = u / 2 := by
  induction N, h using Nat.le_induction with
  | base =>
    simp only [integrate, Finset.sum_range_succ, back, Finset.sum_range_zero, unit,
      Nat.cast_zero, ite_true]
    norm_num
    ring
  | succ N h ih =>
    rw [integrate, Finset.sum_range_succ, ← integrate, ih]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [back, unit]

theorem price_integrate (N : ℕ) {f : ℕ → KC} {q : ℝ} (hf : ∀ j, Price q (f j)) :
    Price q (integrate N f) := by
  refine Price.sum fun ℓ _ => ?_
  have hr : Low 0 ((ℓ : K) + 1) := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_abs_self _))
  have hc : Low 0 ((ℓ : KC) + 1) := by simpa using hr.ofK
  exact (hc.inv.mul (hf ℓ)).mono (by rarith)

variable [Fintype σ] [DecidableEq σ]

namespace Series

variable (s : Series σ)

/-- Source sum from smaller subsets. -/
def mix (I : Finset σ) (z : Z) (ℓ : ℕ) : KC :=
  ∑ U ∈ Child I, back (fun j => brC (s.H U) (s.G (I \ U) j) z) ℓ

/-- Proper coefficient transport equation at a slot. -/
def Carries (z : Z) : Prop :=
  ∀ ⦃I⦄, Proper I → ∀ ℓ,
    brC (s.H ∅) (s.G I ℓ) z + unit ℓ * s.H I z + s.mix I z ℓ = 0

/-- Full-set output before averaging over clock. -/
def load (z : Z) : KC :=
  s.H Finset.univ z + integrate (Fintype.card σ) (s.mix Finset.univ z)

end Series

/-! ### Hypotheses for pole extraction -/

structure Scale (σ : Type) [Fintype σ] where
  pair : Pair σ
  tube : Tube
  c : KC
  k : Finset σ → Z → V
  rate : Finset σ → Row
  strip : Finset σ → Row
  ε : ℝ
  d : ℝ
  T : ℝ
  fee : Finset σ → ℝ

variable (a : Scale σ) (s : Series σ)

local notation "ε" => a.ε
local notation "d" => a.d
local notation "T" => a.T
local notation "t" => a.tube
local notation "z₀" => a.tube.center
local notation "P" => a.pair

/-- A tube meeting the geometric, analytic, and transport conditions.
The thresholds ε ≪ d ≪ T track tiny fees, half delay, and carrier scale. -/
structure Resonates : Prop where
  positive : 0 < ε
  gap : 1000 * ε ≤ d
  width : (t).x + 30 * d ≤ T
  momentum : (t).p ≤ ε
  add {U W} : Disjoint U W → a.fee (U ∪ W) = a.fee U + a.fee W
  carrier : Price (-T - ε) a.c
  low : Low (-T + ε) a.c
  covector {I z} : Proper I → z ∈ (t).set → Price (-ε) (a.k I z)
  ident {I z} : Proper I → z ∈ (t).set → poke (s.H ∅) z (a.k I z) = a.rate I z
  speed {I z} : Proper I → z ∈ (t).set → Low (d + ε) (a.rate I z)
  fast {I z} : Proper I → ¬ (P).Half I → z ∈ (t).set → Low ε (a.rate I z)
  holD {I} : (P).Half I → Hol (a.rate I) (t).set
  pokeD {I J} : (P).Half I → (P).Half J → I ≠ J →
    Price (2 * d - ε) (poke (a.rate I) z₀ (a.k J z₀))
  ground : Hol (s.H ∅) (t).set
  base : (t).Costs (-3 * d) (s.H ∅)
  phase {I} : Proper I → Strip t a.c (a.k I) (a.strip I)
  twistH {I} : Proper I → Hol (fun z => a.strip I z * s.H I z) (t).set
  twistG {I} : Proper I → ∀ ℓ, Hol (fun z => a.strip I z * s.G I ℓ z) (t).set
  rough {I : Finset σ} : I.Nonempty → (t).Costs (a.fee I + 100 * ε - 2 * d) (s.H I)
  simple {I : Finset σ} : I.Nonempty → (P).Simple I → (t).Costs (a.fee I + 100 * ε) (s.H I)
  pokeH {I J} : (P).Half I → (P).Half J → I ≠ J →
    Price (a.fee I + 100 * ε) (poke (s.H I) z₀ (a.k J z₀))
  bound {I} : Proper I → ∀ ℓ, ∃ q, (t).Costs q (s.G I ℓ)
  equation {z} : z ∈ (t).set → s.Carries z

/-- The ordered double-pole product (derivative falls on the speed for W). -/
def product (U W : Finset σ) : KC :=
  s.H U z₀ * s.H W z₀ * poke (a.rate W) z₀ (a.k U z₀) / (a.rate W z₀) ^ 2

variable {a s}
namespace Resonates

variable (h : Resonates a s) {I U W : Finset σ} {z : Z}
include h

theorem dpos : 0 < d := by rarith [h.positive, h.gap]

theorem add_child (u : U ∈ Child I) :
    a.fee I = a.fee U + a.fee (I \ U) := by
  rw [← h.add Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (mem_child.mp u).2.1]

theorem silkH (i : Proper I) :
    Silk t a.c (a.k I) (a.strip I) (s.H I) :=
  ⟨h.phase i, h.twistH i⟩

theorem silkG (i : Proper I) (ℓ) :
    Silk t a.c (a.k I) (a.strip I) (s.G I ℓ) :=
  ⟨h.phase i, h.twistG i ℓ⟩

variable [ArcTheory]

theorem price_br {p q : ℝ} (u : Proper U) (hf : (t).Costs p (s.H U))
    (w : Proper W) {ℓ} (hg : (t).Costs q (s.G W ℓ))
    (hz : z ∈ (t).set) :
    Price (p + q - T - 4 * ε) (brC (s.H U) (s.G W ℓ) z) := by
  have f := h.silkH u
  have g := h.silkG w ℓ
  have lead₁ := (f.poke hf hz (h.covector w hz)).mul (hg hz)
  have lead₂ := (hf hz).mul (g.poke hg hz (h.covector u hz))
  have lead := h.carrier.mul (lead₁.sub (lead₂.mono (by rarith)))
  have err := price_error f hf g hg hz
  have tot := (err.mono (p := _) (q := p + q - T - 4 * ε)
    (by rarith [h.width, h.dpos, h.positive, h.momentum])).add
    (lead.mono (by rarith [h.momentum, h.positive]))
  rwa [sub_add_cancel] at tot

theorem price_rem {q : ℝ} (i : Proper I)
    {ℓ} (hg : (t).Costs q (s.G I ℓ)) (hz : z ∈ (t).set) :
    Price (-3 * d + q - (t).x - (t).p)
      (brC (s.H ∅) (s.G I ℓ) z - a.c * a.rate I z * s.G I ℓ z) := by
  have g := h.silkG i ℓ
  have err := price_error (silk_zero_phase _ h.ground) h.base g hg hz
  rwa [Pi.zero_apply, poke_zero (g.atZ hz), mul_zero, sub_zero, h.ident i hz, ← mul_assoc] at err

/-- Invert transport on estimates. The desired price q for G follows
from the equation price with low thresholds added. -/
theorem solve (i : Proper I)
    {b q : ℝ} (bst : b ≤ d + ε)
    (lo : ∀ ⦃z⦄, z ∈ (t).set → Low b (a.rate I z))
    {ℓ} (src : ∀ ⦃z⦄, z ∈ (t).set →
      Price (q - T + ε + b) (unit ℓ * s.H I z + s.mix I z ℓ)) :
    (t).Costs q (s.G I ℓ) := by
  have step {x y : ℝ} (hx : (t).Costs x (s.G I ℓ)) (hy : y ≤ q) (hy' : y ≤ x + d) :
      (t).Costs y (s.G I ℓ) := by
    intro z hz
    have eq := h.equation hz i ℓ
    rw [add_assoc, add_eq_zero_iff_eq_neg] at eq
    have top : Price (y - T + ε + b) (brC (s.H ∅) (s.G I ℓ) z) := by
      rw [eq]
      exact (src hz).neg.mono (by rarith [hy])
    have prod := top.sub ((h.price_rem i hx hz).mono
      (by rarith [hy', bst, h.width, h.momentum, h.gap, h.positive]))
    rw [sub_sub_cancel] at prod
    have den := h.low.mul (lo hz)
    have est := prod.div den
    rw [mul_div_cancel_left₀ _ den.ne_zero] at est
    exact est.mono (by rarith)
  obtain ⟨x, hx⟩ := h.bound i ℓ
  have lim (n : ℕ) {y} (h₁ : y ≤ q) (h₂ : y ≤ x + n * d) :
      (t).Costs y (s.G I ℓ) := by
    induction n generalizing y with
    | zero => exact hx.mono (by simpa using h₂)
    | succ n ih =>
      rw [Nat.cast_succ] at h₂
      exact step (ih (y := y - d) (by rarith [h.dpos, h₁]) (by rarith [h₂])) h₁ (by rarith)
  obtain ⟨n, hn⟩ := Archimedean.arch (q - x) h.dpos
  rw [nsmul_eq_mul] at hn
  exact lim n le_rfl (by rarith [hn])

/-! ### Proper coefficients -/

private theorem simple_mix (good : (P).Simple I ∨ (P).Half I)
    (smaller : ∀ W ∈ Child I, ∀ j, (t).Costs (a.fee W + T) (s.G W j))
    (hz : z ∈ (t).set) (ℓ) :
    Price (a.fee I + 80 * ε) (s.mix I z ℓ) :=
  Price.sum fun _ u => price_back (fun j =>
    let w := diff_child u
    let hu := h.simple (proper_child u).1 (Pair.simple_child good u)
    (h.price_br (proper_child u) hu (proper_child w) (smaller _ w j) hz).mono
      (by rarith [h.add_child u, h.positive])) _

theorem simpleG (i : Proper I) (si : (P).Simple I) (ℓ) :
    (t).Costs (a.fee I + T) (s.G I ℓ) := by
  induction I using Finset.strongInductionOn generalizing ℓ with
  | _ I ih =>
    refine h.solve i (by rarith [h.dpos]) (fun _ => h.fast i (fun g => g.not_simple si))
      fun z hz => ?_
    have r := h.simple_mix (.inl si) (fun W w =>
      ih W (mem_child.mp w).2 (proper_child w) (Pair.simple_child (.inl si) w)) hz ℓ
    exact .add (((price_unit ℓ).mul (h.simple i.1 si hz)).mono (by rarith [h.positive]))
      (r.mono (by rarith [h.positive]))

theorem half_mix (g : (P).Half I) (hz : z ∈ (t).set) (ℓ) :
    Price (a.fee I + 80 * ε) (s.mix I z ℓ) :=
  h.simple_mix (.inr g) (fun _ w =>
    h.simpleG (proper_child w) (Pair.simple_child (.inr g) w)) hz ℓ

private theorem price_other (u : U ∈ Child I)
    (other : ¬(I = Finset.univ ∧ (P).Half U))
    {j} (hg : (t).Costs (a.fee (I \ U) + T - 3 * d) (s.G (I \ U) j))
    (hz : z ∈ (t).set) :
    Price (a.fee I + 80 * ε - 3 * d) (brC (s.H U) (s.G (I \ U) j) z) := by
  have l := proper_child u
  have r := proper_child (diff_child u)
  rcases (Pair.classify u).resolve_right other with su | sw
  · exact (h.price_br l (h.simple l.1 su) r hg hz).mono (by rarith [h.add_child u, h.positive])
  exact (h.price_br l (h.rough l.1) r (h.simpleG r sw j) hz).mono
    (by rarith [h.add_child u, h.positive, h.dpos])

/-- For a half we lose 2d in H and d for the transport inversion.
Above a half, the same 3d loss works since the inversion is cheap
again, and in each split at least one part is simple. -/
theorem roughG (i : Proper I) (ℓ) :
    (t).Costs (a.fee I + T - 3 * d) (s.G I ℓ) := by
  induction I using Finset.strongInductionOn generalizing ℓ with
  | _ I ih =>
    by_cases g : (P).Half I
    · exact h.solve i le_rfl (fun _ => h.speed i) fun _ hz =>
        .add (((price_unit ℓ).mul (h.rough i.1 hz)).mono (by rarith [h.positive]))
          ((h.half_mix g hz ℓ).mono (by rarith [h.positive, h.dpos]))
    refine h.solve i (by rarith [h.dpos]) (fun _ => h.fast i g) fun z hz =>
      .add (((price_unit ℓ).mul (h.rough i.1 hz)).mono (by rarith [h.positive, h.dpos])) ?_
    exact Price.sum fun _ u => price_back (fun j =>
      let w := diff_child u
      (h.price_other u (fun e => i.2 e.1)
        (ih _ (mem_child.mp w).2 (proper_child w) j) hz).mono (by rarith [h.positive])) _

/-! ### Double-pole term -/

end Resonates

variable (a s)

/-- Half-set transport error if only the leading carrier term is kept. -/
def residual (I : Finset σ) (ℓ : ℕ) (z : Z) : KC :=
  a.c * a.rate I z * s.G I ℓ z + unit ℓ * s.H I z

variable {a s}
namespace Resonates
variable (h : Resonates a s) {U W : Finset σ}
include h

theorem silk_residual (g : (P).Half W) (ℓ) :
    Silk t a.c (a.k W) (a.strip W) (residual a s W ℓ) :=
  ((h.silkG g.proper ℓ).mul_left (.mul (.const _) (h.holD g))).add
    ((h.silkH g.proper).mul_left (.const _))

variable [ArcTheory]

theorem price_residual (g : (P).Half W) (ℓ) :
    (t).Costs (a.fee W + 70 * ε) (residual a s W ℓ) := by
  intro z hz
  have i := g.proper
  have eq := h.equation hz i ℓ
  have mix := h.half_mix g hz ℓ
  have rem := h.price_rem i (h.roughG i ℓ) hz
  have identity :
      residual a s W ℓ z = -s.mix W z ℓ -
        (brC (s.H ∅) (s.G W ℓ) z - a.c * a.rate W z * s.G W ℓ z) := by
    rw [residual, ← add_eq_zero_iff_eq_neg.mp eq]
    abel
  rw [identity]
  exact .sub (mix.neg.mono (by rarith [h.positive]))
    (rem.mono (by rarith [h.width, h.gap, h.positive, h.momentum]))

theorem poke_residual (g : (P).Half W) (ℓ) (v : V) :
    poke (residual a s W ℓ) z₀ v =
      a.c * poke (a.rate W) z₀ v * s.G W ℓ z₀ +
        a.c * a.rate W z₀ * poke (s.G W ℓ) z₀ v +
        unit ℓ * poke (s.H W) z₀ v := by
  have hz := (t).mem
  have speed := (h.holD g).atZ ((t).wide.near hz)
  have f := (h.silkG g.proper ℓ).atZ hz
  have l := (h.silkH g.proper).atZ hz
  have b := (HolAt.const a.c).mul speed
  unfold poke residual
  rw [(b.mul f).difZ_add ((HolAt.const _).mul l), b.difZ_mul f,
    HolAt.difZ_mul (.const _) speed, HolAt.difZ_mul (.const _) l,
    difZ_const, zero_mul, zero_add, difZ_const, zero_mul, zero_add]

/-!
With u, v the two H, f the second G, b the bracket, and primes for
cross-pokes (so g = f'), residual r = c s f + j v.
The following identity rewrites
b + j product = bracket_error + c u' f + (u/s) (−r' + j v' + s' r/s).
-/

omit h [ArcTheory] in
private theorem identity (b c f g s₀ s' u u' v v' j : KC) (hne : s₀ ≠ 0) :
    b + j * (u * v * s' / s₀ ^ 2) =
      (b - c * (u' * f - u * g)) +
        c * u' * f +
        (u / s₀) *
          (-(c * s' * f + c * s₀ * g + j * v') + j * v' +
          s' * (c * s₀ * f + j * v) / s₀) := by
  field_simp
  ring

/-- Extract the ordered pair's leading bracket. All costs now at center. -/
theorem double (u : (P).Half U) (w : (P).Half W) (n : U ≠ W) (ℓ) :
    Price (a.fee Finset.univ - 3 * d)
      (brC (s.H U) (s.G W ℓ) z₀ + unit ℓ * product a s U W) := by
  have hz := (t).mem
  have den := h.speed w.proper hz
  have eq := identity (brC (s.H U) (s.G W ℓ) z₀) a.c (s.G W ℓ z₀)
    (poke (s.G W ℓ) z₀ (a.k U z₀)) _ (poke (a.rate W) z₀ (a.k U z₀)) (s.H U z₀)
    (poke (s.H U) z₀ (a.k W z₀)) (s.H W z₀) (poke (s.H W) z₀ (a.k U z₀)) (unit ℓ)
    den.ne_zero
  rw [product, eq, ← h.poke_residual w]
  rw [← u.union w n, h.add (u.disjoint w n)]
  have hf := h.rough u.proper.1
  have hg := h.roughG w.proper ℓ
  have rem := price_error (h.silkH u.proper) hf (h.silkG w.proper ℓ) hg hz
  have cheap := (h.carrier.mul (h.pokeH u w n)).mul (hg hz)
  refine .add (.add (rem.mono (by rarith [h.width, h.gap, h.positive, h.momentum]))
    (cheap.mono (by rarith [h.positive]))) ?_
  have res := h.price_residual w ℓ
  have res' := (h.silk_residual w ℓ).poke res hz (h.covector u.proper hz)
  have v' := (price_unit ℓ).mul (h.pokeH w u n.symm)
  have rate := ((h.pokeD w u n.symm).mul (res hz)).div den
  refine (((hf hz).div den).mul (q := a.fee W)
    (Price.add (.add (res'.neg.mono (by rarith [h.momentum, h.positive]))
      (v'.mono (by rarith [h.positive]))) (rate.mono (by rarith [h.dpos, h.positive])))).mono
        (by rarith [h.positive])

omit h [ArcTheory] in
private theorem complement (u : (P).Half U) (w : (P).Half W) (n : U ≠ W) :
    Finset.univ \ U = W := by
  rw [← u.union w n]
  ext i
  rw [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨b, c⟩ => b.resolve_left c, fun b => ⟨.inr b,
    fun c => Finset.disjoint_left.mp (u.disjoint w n) c b⟩⟩

omit h [ArcTheory] in
private theorem half_child (u : (P).Half U) : U ∈ Child Finset.univ :=
  mem_child.mpr ⟨u.proper.1, ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, u.proper.2⟩⟩

theorem double_back (u : (P).Half U) (w : (P).Half W) (n : U ≠ W) (ℓ) :
    Price (a.fee Finset.univ - 3 * d)
      (back (fun j => brC (s.H U) (s.G (Finset.univ \ U) j) z₀) ℓ +
        back (fun j => unit j * product a s U W) ℓ) := by
  rw [complement u w n, ← back_add]
  exact price_back (fun j => h.double u w n j) _

local notation "L" => a.pair.left
local notation "R" => a.pair.right

theorem top_mix (ℓ) :
    Price (a.fee Finset.univ - 3 * d)
      (s.mix Finset.univ z₀ ℓ +
        (back (fun j => unit j * product a s L R) ℓ +
         back (fun j => unit j * product a s R L) ℓ)) := by
  have l : (P).Half L := Pair.half_left
  have r : (P).Half R := Pair.half_right
  have n := (P).ne
  have m := Finset.mem_erase.mpr ⟨n.symm, half_child r⟩
  rw [Series.mix, ← Finset.add_sum_erase _ _ (half_child l),
    ← Finset.add_sum_erase _ _ m, add_add_add_comm]
  refine Price.add (h.double_back l r n ℓ) ?_
  rw [add_right_comm]
  refine Price.add (h.double_back r l n.symm ℓ) (Price.sum fun U hU => price_back (fun j => ?_) _)
  obtain ⟨ur, u⟩ := Finset.mem_erase.mp hU
  obtain ⟨ul, u⟩ := Finset.mem_erase.mp u
  have other : ¬ (P).Half U := not_or.mpr ⟨ul, ur⟩
  exact (h.price_other u (fun e => other e.2)
    (h.roughG (proper_child (diff_child u)) j) (t).mem).mono (by rarith [h.positive])

/-- The full slot field is minus the two half products with factor 1/2,
through price fee − 3d. -/
theorem pole :
    Price (a.fee Finset.univ - 3 * d)
      (s.load z₀ + (product a s L R / 2 + product a s R L / 2)) := by
  have se := (P).proper_left.1
  have n : 2 ≤ Fintype.card σ := by
    rw [← Finset.card_univ, ← (P).left_union, Finset.card_union_of_disjoint (P).disj]
    exact Nat.add_le_add se.card_pos (P).proper_right.1.card_pos
  rw [Series.load, add_assoc, ← integrate_back_unit n, ← integrate_back_unit n,
    ← integrate_add, ← integrate_add]
  exact Price.add ((h.rough (se.mono (Finset.subset_univ _)) (t).mem).mono
    (by rarith [h.dpos, h.positive])) (price_integrate _ h.top_mix)

end Resonates
end Transport

/-! ## Sandwich: Principal series and frame change -/

section Sandwich

variable [Zoom]

/-! Cartesian metric coefficients y and formal inverse coefficients b.
r is the sandwich of b between copies of the background metric;
it is covariant, and will be pulled to the Pen frame for prices.
This keeps the large frame components out of the recursion.
-/

namespace Sandwich

variable {σ : Type} [Finite σ] [DecidableEq σ]
open EE.Formal
open Transport (Child mem_child diff_child)

/-- Recursion after unraising both indices on a formal inverse. -/
structure Inverts (Y R : Finset σ → KM) : Prop where
  head : R ∅ = Y ∅
  tail {I} : I.Nonempty →
    R I = -Y I - ∑ U ∈ Child I, Y U * (Y ∅)⁻¹ * R (I \ U)

variable (f : Series σ MF) (x : K4)

def y (I) := f (MI.mark I) x
def b (I) := upper f (MI.mark I) x
def r (I) := y f x ∅ * b f x I * y f x ∅

local notation "Y" => y f x
local notation "B" => b f x
local notation "R" => r f x

omit [DecidableEq σ] in
theorem b_head : B ∅ = (Y ∅)⁻¹ := by
  rw [b, y, MI.mark_empty, upper_zero]

theorem sandwich (det : IsUnit (Y ∅).det) :
    Inverts Y R where
  head := by rw [r, b_head, Matrix.mul_nonsing_inv _ det, one_mul]
  tail {I} h := by
    classical
    have ne : (f 0 x).det ≠ 0 := by simpa [y] using det.ne_zero
    have inv : packM f x * packM (upper f) x = 1 := by
      rw [upper_eq_inv ne, Matrix.mul_nonsing_inv _ (isUnit_det ne)]
    have hz : MI.mark I ≠ 0 := by
      intro e
      have := congrArg MI.size e
      simp [h.ne_empty] at this
    have v : ∑ U ∈ I.powerset, Y U * B (I \ U) = 0 := by
      ext i j : 1
      have t := congrArg (fun m => m i j (MI.mark I)) inv
      simp only [Matrix.mul_apply, Series.sum_apply, Series.mul_mark,
        packM_apply, Matrix.one_apply] at t
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.zero_apply]
      rw [Finset.sum_comm]
      split at t
      · rw [Series.one_apply, ite_eq_right hz] at t; exact t
      · exact t
    have g : ∑ U ∈ I.powerset, Y U * (Y ∅)⁻¹ * R (I \ U) = 0 := by
      simpa only [r, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ det, Finset.sum_mul,
        zero_mul] using congrArg (· * Y ∅) v
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h.ne_empty,
        Finset.mem_powerset.mpr (Finset.Subset.refl I)⟩),
      Finset.sdiff_self, Finset.sdiff_empty, Matrix.mul_nonsing_inv _ det, one_mul,
      show R ∅ = Y ∅ by rw [r, b_head, Matrix.mul_nonsing_inv _ det, one_mul],
      mul_assoc, Matrix.nonsing_inv_mul _ det, mul_one] at g
    rw [sub_eq_add_neg, ← neg_add]
    exact eq_neg_of_add_eq_zero_left g

omit [Finite σ] in
theorem Inverts.vanish {F G : Finset σ → KM} (h : Inverts F G) (a)
    (ha : ∀ I, a ∈ I → F I = 0) (I) (i : a ∈ I) : G I = 0 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rw [h.tail ⟨a, i⟩, ha I i, neg_zero, Finset.sum_eq_zero, sub_zero]
    intro U u
    by_cases hm : a ∈ U
    · rw [ha U hm, zero_mul, zero_mul]
    rw [ih _ (mem_child.mp (diff_child u)).2 (Finset.mem_sdiff.mpr ⟨i, hm⟩), mul_zero]

omit [DecidableEq σ] in
theorem plain (det : IsUnit (Y ∅).det) (I) :
    (Y ∅)⁻¹ * R I * (Y ∅)⁻¹ = B I := by
  simp only [r, mul_assoc, Matrix.mul_nonsing_inv _ det, mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ det]

theorem zero (det : IsUnit (Y ∅).det) (a)
    (ha : ∀ I, a ∈ I → Y I = 0) (I) (i : a ∈ I) : B I = 0 := by
  rw [← plain f x det, (sandwich f x det).vanish a ha _ i, mul_zero, zero_mul]

end Sandwich

/-- Frame change between Cartesian and normalized Pen coordinates.
At a point. `j` is the *normalized* Jacobian there; `n` its inverse. -/
structure Ruler where
  g : Matrix (Fin 4) (Fin 4) K
  j : Matrix (Fin 4) (Fin 4) K
  n : Matrix (Fin 4) (Fin 4) K
  δ : K

namespace Ruler

abbrev cast : Matrix (Fin 4) (Fin 4) K →+* KM := (algebraMap K KC).mapMatrix
def v (p : K4) : Fin 4 → KC := fun i => p i

theorem cast_det (M) : (cast M).det = (M.det : KC) :=
  ((algebraMap K KC).map_det M).symm

theorem cast_T (M) : cast Mᵀ = (cast M)ᵀ := rfl

theorem v_dot (p q) : ((p ⬝ᵥ q : K) : KC) = v p ⬝ᵥ v q :=
  (algebraMap K KC).map_dotProduct p q

theorem v_mv (M p) : v (M *ᵥ p) = cast M *ᵥ v p :=
  funext ((algebraMap K KC).map_mulVec M p)

theorem v_smul (a : K) (p) : v (a • p) = (a : KC) • v p :=
  funext fun i => (algebraMap K KC).map_mul a (p i)

theorem v_add (p q) : v (p + q) = v p + v q :=
  funext fun i => (algebraMap K KC).map_add (p i) (q i)

def test (p : K4) (M : KM) (q : K4) := v p ⬝ᵥ M *ᵥ v q

theorem test_self (p M) : test p M p = Score.form M p := by
  simp only [test, Matrix.mulVec, dotProduct, v, Finset.mul_sum, mul_left_comm, mul_assoc,
    Score.form]

theorem test_smul (a : K) (p M q) :
    test (a • p) M q = (a : KC) * test p M q := by rw [test, v_smul, smul_dotProduct]; rfl

theorem test_smul' (a : K) (p M q) :
    test p M (a • q) = (a : KC) * test p M q := by
  rw [test, v_smul, Matrix.mulVec_smul, dotProduct_smul]; rfl

theorem test_add (p p' M q) : test (p + p') M q = test p M q + test p' M q := by
  rw [test, v_add, add_dotProduct]; rfl

theorem test_add' (p M q q') : test p M (q + q') = test p M q + test p M q' := by
  rw [test, v_add, Matrix.mulVec_add, dotProduct_add]; rfl

variable (r : Ruler)

def B := r.jᵀ * r.g * r.j
def hat : KM →+ KM where
  toFun U := (cast r.j)ᵀ * U * cast r.j
  map_add' _ _ := by rw [mul_add, add_mul]
  map_zero' := by rw [mul_zero, zero_mul]

def sharp (k) := r.B⁻¹ *ᵥ k

/-- Velocity in Pen coordinates, slowed by `δ`. -/
def w (p) := r.δ • (r.n *ᵥ r.g⁻¹ *ᵥ p)

/-- Phase covector in Cartesian coordinates, slowed by `δ`. -/
def kick (k) := r.δ • (r.nᵀ *ᵥ k)

def gap (p k) := 2 * (r.w p ⬝ᵥ k)

structure Good : Prop where
  det : IsUnit r.g.det
  symm : r.g.IsSymm
  jn : r.j * r.n = 1
  ne : r.δ ≠ 0

theorem hat_g : r.hat (cast r.g) = cast r.B := by rw [B, map_mul, map_mul]; rfl

theorem w_add (p q) : r.w (p + q) = r.w p + r.w q := by
  simp only [w, Matrix.mulVec_add, smul_add]

theorem w_smul (c : K) (p) : r.w (c • p) = c • r.w p := by
  simp only [w, Matrix.mulVec_smul]; rw [smul_comm]

namespace Good
variable {r} (h : r.Good)
include h

theorem cast_g_inv : (cast r.g)⁻¹ = cast (r.g⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv _ h.det, map_one]

theorem cd : IsUnit (cast r.g).det := by rw [cast_det]; exact h.det.map (algebraMap K KC)

theorem Binv_aux : (r.n * r.g⁻¹ * r.nᵀ) * r.B = 1 := by
  unfold B
  rw [mul_assoc, ← mul_assoc r.nᵀ, ← mul_assoc r.nᵀ,
    ← Matrix.transpose_mul, h.jn, Matrix.transpose_one, one_mul,
    mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ h.det]
  exact mul_eq_one_comm.mp h.jn

theorem Binv : r.B⁻¹ = r.n * r.g⁻¹ * r.nᵀ := Matrix.inv_eq_left_inv h.Binv_aux

theorem Binv_mul : r.B⁻¹ * r.B = 1 := by rw [h.Binv, h.Binv_aux]

theorem cast_B_inv : (cast r.B)⁻¹ = cast (r.B⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, h.Binv_mul, map_one]

theorem B_symm : r.Bᵀ = r.B := by
  rw [B, Matrix.transpose_mul, Matrix.transpose_mul, h.symm.eq,
    Matrix.transpose_transpose, mul_assoc]

theorem sandwich_hat (F G) :
    r.hat (F * (cast r.g)⁻¹ * G) = r.hat F * (cast r.B)⁻¹ * r.hat G := by
  have e : r.j * r.B⁻¹ * r.jᵀ = r.g⁻¹ := by
    rw [h.Binv, ← mul_assoc, ← mul_assoc, h.jn, one_mul, mul_assoc,
      ← Matrix.transpose_mul, h.jn, Matrix.transpose_one, mul_one]
  rw [h.cast_g_inv, h.cast_B_inv, ← e, map_mul cast, map_mul cast, cast_T]
  simp only [hat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_assoc]

theorem test_hat (M p q) :
    test (r.w p) (r.hat M) (r.w q) =
      (r.δ : KC) ^ 2 * test p ((cast r.g)⁻¹ * M * (cast r.g)⁻¹) q := by
  rw [w, w, test_smul, test_smul', ← mul_assoc, sq]
  congr 1
  simp only [test, hat, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ← Matrix.mulVec_mulVec, h.cast_g_inv]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← v_mv, ← v_mv]
  simp only [Matrix.mulVec_mulVec, ← mul_assoc, h.jn, one_mul, v_mv]
  symm
  rw [mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← cast_T, h.symm.inv.eq]

theorem w_kick (k) : r.w (r.kick k) = r.δ ^ 2 • r.sharp k := by
  rw [kick, w_smul, w, smul_smul, sq, sharp, h.Binv]
  simp only [Matrix.mulVec_mulVec, mul_assoc]

theorem gap_kick (k l) : r.gap (r.kick k) l = 2 * r.δ ^ 2 * (r.sharp k ⬝ᵥ l) := by
  rw [gap, h.w_kick, smul_dotProduct, smul_eq_mul, mul_assoc]

theorem sharp_test (k w) :
    test (r.sharp k) (cast r.B) w + test w (cast r.B) (r.sharp k)
      = ((2 * (w ⬝ᵥ k) : K) : KC) := by
  have e : cast r.B *ᵥ v (r.sharp k) = v k := by
    rw [← v_mv, sharp, Matrix.mulVec_mulVec, mul_eq_one_comm.mp h.Binv_mul, Matrix.one_mulVec]
  rw [two_mul, test, test, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← cast_T,
    h.B_symm, e, dotProduct_comm]
  rw [← v_dot]
  exact ((algebraMap K KC).map_add _ _).symm

end Good

open Transport (Row poke Z)

private theorem poke_poly [ArcTheory] {f : Row} {z : Z} {k : K4} {a b c : KC}
    (h : ∀ t : K, f (z.1, z.2 + t • k) = a + t • (b + t • c)) :
    poke f z k = b := by
  rw [poke, ← difZ_line]
  have e : (fun t : K => f (z + t • ((0, k) : Z))) = fun t : K => a + t • (b + t • c) := by
    funext t
    rw [← h, Prod.smul_mk, smul_zero]
    cases z
    rw [Prod.mk_add_mk, add_zero]
  have mono : HolAt (fun t : K => b + t • c) 0 := (.add (.const _) (.smul .id (.const _)))
  rw [e, (HolAt.const a).difZ_add (HolAt.id.smul mono), HolAt.id.difZ_smul mono,
    difZ_id, difZ_const, zero_smul, zero_smul, one_smul, zero_add, add_zero, add_zero]

theorem gap_poke [ArcTheory] {f : Row} {z : Z} {l} (h : ∀ p, f (z.1, p) = r.gap p l) (k) :
    poke f z (r.kick k) = r.gap (r.kick k) l := by
  refine poke_poly (a := r.gap z.2 l) (c := 0) fun t => ?_
  rw [h, gap, w_add, w_smul, add_dotProduct, smul_dotProduct,
    smul_zero, add_zero, mul_add, mul_smul_comm, smul_eq_mul, KC.smul_def, gap, gap]
  push_cast
  rfl

theorem Good.poke [ArcTheory] {f : Row} {z : Z} {M : KM}
    (g : r.Good)
    (h : ∀ p, (r.δ : KC) ^ 2 * f (z.1, p) = test (r.w p) M (r.w p)) (k) :
    poke f z (r.kick k) = test (r.sharp k) M (r.w z.2) + test (r.w z.2) M (r.sharp k) := by
  have ne : (r.δ : KC) ≠ 0 := by simpa using g.ne
  refine poke_poly (a := f (z.1, z.2)) (c := (r.δ : KC) ^ 2 * test (r.sharp k) M (r.sharp k))
    fun t => mul_left_cancel₀ (pow_ne_zero 2 ne) ?_
  rw [h, w_add, w_smul, g.w_kick, mul_add _ (f _), h]
  simp only [test_add, test_add', test_smul, test_smul', KC.smul_def]
  push_cast
  ring

variable {σ : Type} [DecidableEq σ]

/-- Curve of squarefree metric coefficients at one point; principal
Hamiltonian in the same frame. -/
structure Curve (Y : Finset σ → KM) (H : Finset σ → Row) (x : K4) : Type where
  R : Finset σ → KM
  start : Y ∅ = cast r.B
  invert : Sandwich.Inverts Y R
  principal (I p) :
    (r.δ : KC) ^ 2 * H I (x, p) = test (r.w p) (R I) (r.w p)

/-- Passing the principal Hamiltonian to Pen coordinates. -/
def curve [Finite σ] {Y : Finset σ → KM} {H : Finset σ → Row}
    (g : r.Good) (f : Series σ MF) (x : K4)
    (base : Sandwich.y f x ∅ = cast r.g)
    (waves : ∀ I, Y I = r.hat (Sandwich.y f x I))
    (cart : ∀ I p, H I (x, p) = Score.form (Sandwich.b f x I) p) :
    r.Curve Y H x :=
  have d := (base.symm ▸ g.cd : IsUnit (Sandwich.y f x ∅).det)
  have s := Sandwich.sandwich f x d
  have e : Y ∅ = cast r.B := by rw [waves, base, hat_g]
  { R := fun I => r.hat (Sandwich.r f x I)
    start := e
    invert := {
      head := by rw [s.head, waves]
      tail := by
        intro I hi
        rw [s.tail hi, map_sub, map_neg, waves, map_sum, e, base]
        simp only [waves, g.sandwich_hat] }
    principal I p := by
      rw [cart, g.test_hat, ← base, Sandwich.plain f x d, test_self] }

end Ruler

/-! ### Cost of the principal coefficients -/
namespace Ruler

open Transport

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Inputs to Hamiltonian estimates at an observation. Y metric coefficients
already pulled to normalized frame; slice row/column convention indexed from zero. -/
structure Perused (r : Ruler) (P : Pair σ) (d ε : ℝ) (fee : Finset σ → ℝ)
    (Y : Finset σ → KM) (H : Finset σ → Row) (z : Z) : Prop where
  good : r.Good
  curve : Nonempty (r.Curve Y H z.1)
  pos : 0 < ε
  gap : 1000 * ε ≤ d
  size : Low d r.δ
  add {U V} : Disjoint U V → fee (U ∪ V) = fee U + fee V
  pen : Price (-ε) r.B
  inv : Price (-ε) (r.B⁻¹)
  vel : Price (-ε) (r.w z.2)
  tail {i} : i ≠ 0 → Price (d - ε) (r.w z.2 i)
  price {I : Finset σ} : I.Nonempty → Price (fee I + 200 * ε) (Y I)
  slice {I : Finset σ} : I.Nonempty → P.Simple I → ∀ i, Y I 0 i = 0 ∧ Y I i 0 = 0

namespace Perused

variable {r : Ruler} {P : Pair σ} {d ε : ℝ} {fee : Finset σ → ℝ}
  {Y : Finset σ → KM} {H : Finset σ → Row} {z : Z}
  (h : r.Perused P d ε fee Y H z)
  (c : r.Curve Y H z.1) {I : Finset σ}
include h

theorem price_head : Price (-ε) (c.R ∅) := by
  rw [c.invert.head, c.start]
  exact fun i j => (h.pen i j).ofK

theorem price_R (i : I.Nonempty) : Price (fee I + 200 * ε) (c.R I) := by
  have inv : Price (-ε) (Y ∅)⁻¹ := by
    rw [c.start, h.good.cast_B_inv]
    exact fun j k => (h.inv j k).ofK
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rw [c.invert.tail i]
    refine Price.sub (h.price i).neg (Price.sum fun U u => ?_)
    obtain ⟨ne, w⟩ := mem_child.mp (diff_child u)
    obtain ⟨un, us⟩ := mem_child.mp u
    have e := h.add (Finset.disjoint_sdiff (s := U) (t := I))
    rw [Finset.union_sdiff_of_subset us.1] at e
    exact (((h.price un).mul inv).mul (ih _ w ne)).mono (by rarith [e, h.pos])

theorem row (i : I.Nonempty) (u : P.Simple I ∨ P.Half I) (k) :
    c.R I 0 k = -Y I 0 k := by
  rw [c.invert.tail i, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_eq_zero]
  · rw [sub_zero, Matrix.neg_apply]
  intro U a
  rw [mul_assoc, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rw [(h.slice (mem_child.mp a).1 (Pair.simple_child u a) l).1, zero_mul]

theorem col (i : I.Nonempty) (u : P.Simple I) (k) : c.R I k 0 = 0 := by
  induction I using Finset.strongInductionOn generalizing k with
  | _ I ih =>
    rw [c.invert.tail i, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_eq_zero]
    · rw [sub_zero, Matrix.neg_apply, (h.slice i u k).2, neg_zero]
    intro U a
    have b := diff_child a
    obtain ⟨ne, w⟩ := mem_child.mp b
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by
      rw [ih _ w ne (Pair.simple_child (.inl u) b), mul_zero]

omit h in
private theorem test_eq (p q M) :
    test p M q = ∑ i, ∑ j, M i j * ↑(p i) * ↑(q j) := by
  simp only [test, Matrix.mulVec, dotProduct, v, Finset.mul_sum, mul_left_comm, mul_assoc]

omit h in
private theorem test_price {p q M} {t u v : ℝ}
    (m : Price t M) (a : Price u p) (b : Price v q) :
    Price (t + u + v) (test p M q) := by
  rw [test_eq]
  exact .sum fun i _ => .sum fun j _ => ((m i j).mul (a i).ofK).mul (b j).ofK

private theorem bound (t : ℝ)
    (m : Price (t + 2 * d) (test (r.w z.2) (c.R I) (r.w z.2))) :
    Price t (H I z) := by
  rw [← c.principal] at m
  have nr := h.size.ofK.pow 2
  simpa only [Nat.cast_ofNat, add_sub_cancel_right, mul_div_cancel_left₀ _ nr.ne_zero]
    using m.div nr

theorem base : Price (-3 * d) (H ∅ z) := by
  obtain ⟨c⟩ := h.curve
  exact h.bound c _ ((test_price (h.price_head c) h.vel h.vel).mono (by rarith [h.gap, h.pos]))

theorem rough (i : I.Nonempty) :
    Price (fee I + 100 * ε - 2 * d) (H I z) := by
  obtain ⟨c⟩ := h.curve
  exact h.bound c _ ((test_price (h.price_R c i) h.vel h.vel).mono (by rarith [h.pos]))

theorem simple (i : I.Nonempty) (u : P.Simple I) :
    Price (fee I + 100 * ε) (H I z) := by
  obtain ⟨c⟩ := h.curve
  apply h.bound c
  rw [test_eq]
  refine .sum fun j _ => .sum fun k _ => ?_
  rcases eq_or_ne j 0 with rfl | nj
  · rw [h.row c i (.inl u), (h.slice i u k).1, neg_zero, zero_mul, zero_mul]
    exact .zero
  rcases eq_or_ne k 0 with rfl | nk
  · rw [h.col c i u, zero_mul, zero_mul]; exact .zero
  exact (((h.price_R c i j k).mul (h.tail nj).ofK).mul (h.tail nk).ofK).mono (by rarith [h.pos])

/-- Half: both external velocities contribute in their leading component. -/
theorem half (u : P.Half I) :
    Price (fee I + d)
      ((r.δ : KC) ^ 2 * H I z + Y I 0 0 * ↑(r.w z.2 0) ^ 2) := by
  obtain ⟨c⟩ := h.curve
  have i := u.proper.1
  change Price _ (_ * H I (z.1, z.2) + _)
  rw [c.principal, test_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), add_right_comm]
  refine Price.add ?_ (.sum fun j a => .sum fun k _ =>
    (((h.price_R c i j k).mul (h.tail (Finset.mem_erase.mp a).1).ofK).mul
      (h.vel k).ofK).mono (by rarith [h.pos]))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), add_right_comm,
    h.row c i (.inr u), mul_assoc, neg_mul, sq, neg_add_cancel, zero_add]
  exact .sum fun k a => (((h.price_R c i 0 k).mul (h.vel 0).ofK).mul
    (h.tail (Finset.mem_erase.mp a).1).ofK).mono (by rarith [h.pos])

variable [ArcTheory]

theorem pokeH (i : I.Nonempty) {k} (v : Price (-ε) (r.sharp k)) :
    Price (fee I + 100 * ε) (poke (H I) z (r.kick k)) := by
  obtain ⟨c⟩ := h.curve
  rw [h.good.poke r (z := z) (c.principal I)]
  exact (Price.add (test_price (h.price_R c i) v h.vel)
    (test_price (h.price_R c i) h.vel v)).mono (by rarith [h.pos])

theorem ident (k) :
    poke (H ∅) z (r.kick k) = r.gap z.2 k := by
  obtain ⟨c⟩ := h.curve
  rw [h.good.poke r (z := z) (c.principal ∅), c.invert.head, c.start]
  exact h.good.sharp_test ..

end Perused
end Ruler

end Sandwich

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
