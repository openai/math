module
public import Mathlib.Basic.Real.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondBeatDual
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Price filtrations on differential algebras

For the priced formal calculation of the canonical forcing.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Reckon.DualCache

open DualNumber

/-- Price on an algebra. Higher prices are weaker bounds. Unpriced
elements allowed; the axioms are just closure rules. -/
structure Worth (R : Type) [CommRing R] [Algebra ℚ R] where
  pay : ℝ → R → Prop
  mono' {a b x} : pay a x → a ≤ b → pay b x
  zero' {a} : pay a 0
  add' {a x y} : pay a x → pay a y → pay a (x+y)
  mul' {a b x y} : pay a x → pay b y → pay (a+b) (x*y)
  rat' (q : ℚ) : pay 0 (algebraMap ℚ R q)

variable {ι R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

/-- Graded transfer of differential calculations. An element at
grade a on the left represents the expression on the right at this
scale. Derivatives shift grade by d. -/
structure RateLink (d : ℝ) (D : Diff ι R) (E : Diff ι S) where
  rel : ℝ → R → S → Prop
  zero' {a} : rel a 0 0
  add' {a x y u v} : rel a x y → rel a u v → rel a (x+u) (y+v)
  mul' {a b x y u v} : rel a x y → rel b u v → rel (a+b) (x*u) (y*v)
  rat' (q : ℚ) : rel 0 (algebraMap ℚ R q) (algebraMap ℚ S q)
  diff' {a x y} (i : ι) : rel a x y → rel (a+d) (D i x) (E i y)

variable {d : ℝ} {D : Diff ι R} {E : Diff ι S}

namespace Worth

/-- Derivative loss bound. -/
def Slope (W : Worth R) (d : ℝ) (D : Diff ι R) : Prop :=
  ∀ ⦃a x⦄, W.pay a x → ∀ i, W.pay (a+d) (D i x)

/-- Reduction property. At each price a, the relation reads elements
priced at a, through tolerance a+q. -/
structure Cut (W : Worth R) (q : ℝ) (P : RateLink d D E) : Prop where
  unique {a x y z} : P.rel a x y → P.rel a x z → y = z
  domain {a x} : W.pay a x ↔ ∃ y, P.rel a x y
  kernel {a x} : W.pay (a+q) x ↔ P.rel a x 0

variable {W : Worth R} {q : ℝ} {P : RateLink d D E}
variable {a b : ℝ} {x : R} {y : S}

theorem Cut.cost (c : W.Cut q P) (h : P.rel a x y) : W.pay a x :=
  c.domain.mpr ⟨_, h⟩

theorem Cut.small (c : W.Cut q P) (h : P.rel a x y) :
    W.pay (a+q) x ↔ y = 0 :=
  c.kernel.trans ⟨c.unique h, fun e => e ▸ h⟩

namespace pay

theorem mono (h : W.pay a x) (e : a ≤ b) : W.pay b x := W.mono' h e

theorem zero : W.pay a 0 := W.zero'

theorem rat (z : ℚ) : W.pay 0 (algebraMap ℚ R z) := W.rat' z

theorem one : W.pay 0 1 := by simpa only [map_one] using W.rat' 1

theorem add {y : R} (h : W.pay a x) (g : W.pay a y) : W.pay a (x+y) := W.add' h g

theorem mul {y : R} (h : W.pay a x) (g : W.pay b y) : W.pay (a+b) (x*y) := W.mul' h g

theorem neg (h : W.pay a x) : W.pay a (-x) := by
  simpa only [map_neg, map_one, zero_add, neg_one_mul] using W.mul' (W.rat' (-1)) h

theorem sub {y : R} (h : W.pay a x) (g : W.pay a y) : W.pay a (x-y) :=
  (sub_eq_add_neg x y).symm ▸ h.add g.neg

theorem sum {σ : Type*} (s : Finset σ) {f : σ → R}
    (hf : ∀ i ∈ s, W.pay a (f i)) : W.pay a (∑ i ∈ s, f i) :=
  Finset.sum_induction f (W.pay a) (fun _ _ => add) zero hf

end pay

theorem Slope.mono (h : W.Slope a D) (e : a ≤ b) : W.Slope b D :=
  fun _ _ hx i => (h hx i).mono (add_le_add le_rfl e)

/-- Descend in fixed steps, assuming an initial (potentially expensive)
bound. -/
theorem bootstrap {P : ℝ → Prop} {target step : ℝ} (hs : 0 < step)
    (start : ∃ a, target ≤ a ∧ P a)
    (improve : ∀ a, target ≤ a → P a → P (max target (a-step))) :
    P target := by
  let prices := {a | target ≤ a ∧ P a}
  have bdd : BddBelow prices := ⟨target, fun _ h => h.1⟩
  have e : sInf prices < sInf prices + step := lt_add_of_pos_right _ hs
  obtain ⟨a, ⟨ha, p⟩, hlt⟩ := exists_lt_of_csInf_lt start e
  have new := improve a ha p
  rcases le_total (a-step) target with h | h
  · rwa [max_eq_left h] at new
  · rw [max_eq_right h] at new
    exact absurd (csInf_le bdd ⟨h, new⟩) (not_le.mpr (sub_lt_iff_lt_add.mpr hlt))

end Worth

namespace RateLink.rel
variable {P : RateLink d D E} {a b : ℝ} {x y : R} {u v : S}

theorem zero : P.rel a 0 0 := P.zero'

theorem rat (z : ℚ) : P.rel 0 (algebraMap ℚ R z) (algebraMap ℚ S z) := P.rat' z

theorem one : P.rel 0 1 1 := by simpa only [map_one] using P.rat' 1

theorem add (h : P.rel a x u) (g : P.rel a y v) : P.rel a (x+y) (u+v) := P.add' h g

theorem mul (h : P.rel a x u) (g : P.rel b y v) : P.rel (a+b) (x*y) (u*v) := P.mul' h g

theorem neg (h : P.rel a x u) : P.rel a (-x) (-u) := by
  simpa only [map_neg, map_one, zero_add, neg_one_mul] using P.mul' (P.rat' (-1)) h

theorem sub (h : P.rel a x u) (g : P.rel a y v) : P.rel a (x-y) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {σ : Type*} (s : Finset σ) {f : σ → R} {g : σ → S}
    (hf : ∀ i ∈ s, P.rel a (f i) (g i)) :
    P.rel a (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at hf
    exact hf.1.add (ih hf.2)

theorem diff (h : P.rel a x u) (i : ι) : P.rel (a+d) (D i x) (E i u) := P.diff' i h

theorem mul₀ (h : P.rel 0 x u) (g : P.rel 0 y v) :
    P.rel 0 (x*y) (u*v) := zero_add (0:ℝ) ▸ h.mul g

theorem pow₀ (h : P.rel 0 x u) (n : ℕ) : P.rel 0 (x^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact rel.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul₀ h

end RateLink.rel

variable {W : Worth R} {q : ℝ} {P : RateLink d D E}

/-! ## Prices as links (also for deriving the prices below) -/

/-- Left-side price bound preserved. Useful for applying
`Fields` to a funded sheet (it relates to itself). -/
def Worth.Slope.link {R : Type} [CommRing R] [Algebra ℚ R]
    {ι : Type} {d : ℝ} {D : Diff ι R} {W : Worth R} (s : W.Slope d D) : RateLink d D D where
  rel a x _ := W.pay a x
  zero' := W.zero'
  add' := W.add'
  mul' := W.mul'
  rat' := W.rat'
  diff' i h := s h i

/-- Dummy differential for purely algebraic transfers. -/
def Diff.silent (ι R : Type) [CommRing R] : Diff ι R where
  D _ _ := 0
  add _ _ _ := (zero_add 0).symm
  mul _ _ _ := by rw [zero_mul, mul_zero, add_zero]
  swap _ _ _ := rfl

theorem Worth.silent (W : Worth R) (d : ℝ) : W.Slope d (Diff.silent (Fin 4) R) :=
  fun _ _ _ _ => W.zero'

/-! ## Variation -/

def RateLink.dual (P : RateLink d D E) (k : ℝ) : RateLink d D.onDual E.onDual where
  rel a x y := P.rel a x.fst y.fst ∧ P.rel (a+k) x.snd y.snd
  zero' := ⟨P.zero', P.zero'⟩
  add' h g := ⟨h.1.add g.1, h.2.add g.2⟩
  mul' {a b _ _ _ _} h g := by
    refine ⟨h.1.mul g.1, ?_⟩
    rw [DualNumber.snd_mul, DualNumber.snd_mul]
    exact P.add' ((add_assoc a b k).symm ▸ h.1.mul g.2)
      (add_right_comm a k b ▸ h.2.mul g.1)
  rat' z := ⟨P.rat' z, P.zero'⟩
  diff' i h := ⟨h.1.diff i, add_right_comm _ k d ▸ h.2.diff i⟩

/-- Second component may cost k more. -/
def Worth.dual (W : Worth R) (k : ℝ) : Worth R[ε] where
  pay a x := W.pay a x.fst ∧ W.pay (a+k) x.snd
  mono' h e := ⟨h.1.mono e, h.2.mono (add_le_add e le_rfl)⟩
  zero' := ⟨W.zero', W.zero'⟩
  add' h g := ⟨h.1.add g.1, h.2.add g.2⟩
  mul' {_ _ x y} := ((W.silent 0).link.dual k).mul' (y := x) (v := y)
  rat' := ((W.silent 0).link.dual k).rat'

theorem Worth.Slope.dual (s : W.Slope d D) (k : ℝ) : (W.dual k).Slope d D.onDual :=
  fun _ x h i => (s.link.dual k).diff' (y := x) i h

theorem Worth.Cut.dual (c : W.Cut q P) (k : ℝ) :
    (W.dual k).Cut q (P.dual k) where
  unique h g := TrivSqZeroExt.ext (c.unique h.1 g.1) (c.unique h.2 g.2)
  domain := ⟨fun h => by
    obtain ⟨u, hu⟩ := c.domain.mp h.1
    obtain ⟨v, hv⟩ := c.domain.mp h.2
    exact ⟨⟨u, v⟩, hu, hv⟩,
    fun ⟨_, h⟩ => ⟨c.cost h.1, c.cost h.2⟩⟩
  kernel {a x} := and_congr c.kernel (by rw [add_right_comm]; exact c.kernel)

/-! ## Slot losses -/

variable {σ : Type}

def RateLink.nil (P : RateLink d D E) (k : σ → ℝ) :
    RateLink d (D.nil (σ := σ)) (E.nil (σ := σ)) where
  rel a x y := ∀ s, P.rel (a + ∑ i ∈ s, k i) (x.coeff s) (y.coeff s)
  zero' _ := P.zero'
  add' h g s := (h s).add (g s)
  mul' {a b _ _ _ _} h g s := by
    classical
    rw [Nil.coeff_mul, Nil.coeff_mul]
    refine RateLink.rel.sum _ fun t ht => ?_
    rw [← Finset.sum_sdiff (Finset.mem_powerset.mp ht)]
    rw [add_comm (∑ i ∈ _, _), add_add_add_comm a b]
    exact (h _).mul (g _)
  rat' z s := by
    classical
    rw [Nil.algebraMap_apply, Nil.coeff_C, Nil.algebraMap_apply, Nil.coeff_C]
    split
    · subst s; rw [Finset.sum_empty, add_zero]; exact P.rat' z
    · exact P.zero'
  diff' i h s := add_right_comm _ _ d ▸ (h s).diff i

/-- Losses per slot. -/
def Worth.nil (W : Worth R) (k : σ → ℝ) : Worth (Nil σ R) where
  pay a x := ∀ s, W.pay (a + ∑ i ∈ s, k i) (x.coeff s)
  mono' h e s := (h s).mono (add_le_add e le_rfl)
  zero' _ := W.zero'
  add' h g s := (h s).add (g s)
  mul' {_ _ x y} := ((W.silent 0).link.nil k).mul' (y := x) (v := y)
  rat' := ((W.silent 0).link.nil k).rat'

theorem Worth.Slope.nil (s : W.Slope d D) (k : σ → ℝ) :
    (W.nil k).Slope d D.nil :=
  fun _ x h i => (s.link.nil k).diff' (y := x) i h

theorem Worth.Cut.nil (c : W.Cut q P) (k : σ → ℝ) :
    (W.nil k).Cut q (P.nil k) where
  unique h g := Nil.ext fun s => c.unique (h s) (g s)
  domain := ⟨fun h => by
    choose f hf using fun t => c.domain.mp (h t)
    exact ⟨⟨f⟩, hf⟩,
    fun ⟨_, h⟩ s => c.cost (h s)⟩
  kernel := forall_congr' fun _ => by rw [add_right_comm]; exact c.kernel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
