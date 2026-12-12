module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Growth
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

universe u v
variable {X : Type u} {Y : Type v} {r : ThermalInput} {s t : GrowthTerm}

abbrev HeightBound.count (f : X → ℕ) : HeightBound X where
  withinBound _ n x := f x ≤ n
  extend h _ hs := le_trans h hs
  exists_height _ := ⟨_, le_rfl⟩

instance : HeightBound ℕ := .count id
instance : HeightBound ℤ := .count Int.natAbs

namespace WithinBound

theorem le {n : ℕ} (h : WithinBound r n t) : n ≤ t.eval r.m := h

theorem m : WithinBound r r.m .base := by
  unfold WithinBound; rw [GrowthTerm.eval]
  exact le_refl r.m

theorem num {n : ℕ} : WithinBound r n (.const n) := by
  unfold WithinBound; rw [GrowthTerm.eval]
  exact le_refl n

theorem smaller {a b : ℕ} (h : WithinBound r b t) (hab : a ≤ b) : WithinBound r a t :=
  le_trans hab h

theorem natAbs {z : ℤ} (h : WithinBound r z t) : WithinBound r z.natAbs t := h

theorem intCast {a : ℕ} (h : WithinBound r a t) : WithinBound r (a : ℤ) t := h

theorem max {a b : ℕ} (ha : WithinBound r a s) (hb : WithinBound r b t) : WithinBound r (max a b) (s.join t) :=
  max_le (ha.of_left (s := t)).le (hb.of_right (s := s)).le

theorem jump {a : ℕ} (ha : WithinBound r a t) :
    WithinBound r ((a+2)^(a+2)) (.chain .rise t) := by
  have := GrowthTerm.rise.mono ha.le
  unfold WithinBound; rw [GrowthTerm.eval]
  simp only [GrowthTerm.eval, Function.comp_apply] at this ⊢; exact this

theorem natPow {a b : ℕ} (ha : WithinBound r a s) (hb : WithinBound r b t) :
    WithinBound r (a^b) (.chain .rise (s.join t)) := by
  apply (ha.max hb).jump.smaller
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) (show b ≤ _ by omega))
  exact Nat.pow_le_pow_left (by omega) _

theorem natMul {a b : ℕ} (ha : WithinBound r a s) (hb : WithinBound r b t) :
    WithinBound r (a*b) (.chain .rise (s.join t)) := by
  apply (ha.max hb).jump.smaller
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) (show 2 ≤ _ by omega))
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem natAdd {a b : ℕ} (ha : WithinBound r a s) (hb : WithinBound r b t) :
    WithinBound r (a+b) (.chain .rise (s.join t)) := by
  apply (ha.max hb).jump.smaller
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) (show 2 ≤ _ by omega))
  rw [pow_two, Nat.mul_succ, Nat.mul_add]
  omega

end WithinBound

variable [HeightBound X] [HeightBound Y]

abbrev HeightBound.map {Z : Type*} (f : Z → X) : HeightBound Z where
  withinBound b n z := withinBound b n (f z)
  extend h := HeightBound.extend h
  exists_height z := HeightBound.exists_height (f z)

instance : HeightBound (X × Y) where
  withinBound b n z := HeightBound.withinBound b n z.1 ∧ HeightBound.withinBound b n z.2
  extend h hb hn := ⟨HeightBound.extend h.1 hb hn, HeightBound.extend h.2 hb hn⟩
  exists_height z := by
    obtain ⟨n,h⟩ := HeightBound.exists_height z.1
    obtain ⟨m,k⟩ := HeightBound.exists_height z.2
    exact ⟨max n m, HeightBound.extend h le_rfl (le_max_left ..), HeightBound.extend k le_rfl (le_max_right ..)⟩

variable {I : Type*} [Finite I] {Z : I → Type*} [∀ i, HeightBound (Z i)]

instance : HeightBound (∀ i, Z i) where
  withinBound b n f := ∀ i, HeightBound.withinBound b n (f i)
  extend h hb hn i := HeightBound.extend (h i) hb hn
  exists_height f := by
    let n i := (HeightBound.exists_height (f i)).choose
    let := Fintype.ofFinite I
    exact ⟨Finset.univ.sup n, fun i =>
      HeightBound.extend (HeightBound.exists_height (f i)).choose_spec le_rfl (Finset.le_sup (f := n) (Finset.mem_univ i))⟩

namespace WithinBound

theorem pair {x : X} {y : Y} (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (x,y) (s.join t) := ⟨hx.of_left, hy.of_right⟩

theorem fst {x : X × Y} (h : WithinBound r x t) : WithinBound r x.1 t := h.1

theorem snd {x : X × Y} (h : WithinBound r x t) : WithinBound r x.2 t := h.2

theorem pi {f : ∀ i, Z i} (h : ∀ i, WithinBound r (f i) t) : WithinBound r f t := h

theorem ap {f : ∀ i, Z i} (h : WithinBound r f t) (i : I) : WithinBound r (f i) t := h i

theorem ite (p : Prop) [Decidable p] {x y : X} (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (if p then x else y) (s.join t) := by
  split
  · exact hx.of_left
  · exact hy.of_right

end WithinBound

/-- Fixed-type operation affordable. -/
def Cheap (f : X → Y) :=
  BoundExists fun t => ∀ {b : Scale} {n : ℕ} {x}, HeightBound.withinBound b n x → HeightBound.withinBound b (t.eval n) (f x)

namespace Cheap

variable {f : X → Y}

theorem intro (h : BoundExists fun t => ∀ {r : ThermalInput} {x},
    WithinBound r x .base → WithinBound r (f x) t) : Cheap f := by
  obtain ⟨q,h⟩ := h
  refine ⟨q, fun {b n x} hx => @h ⟨n,b⟩ x ?_⟩
  unfold WithinBound
  rw [GrowthTerm.eval]
  exact hx

def bill (h : Cheap f) : GrowthTerm := BoundExists.bill h

theorem run (h : Cheap f) {x} (hx : WithinBound r x t) : WithinBound r (f x) (h.bill.chain t) := by
  unfold WithinBound; rw [GrowthTerm.eval]; exact BoundExists.pay h hx

end Cheap
