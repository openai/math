module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusRows

/-!
# Tick bidegree for focused-wave series
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

/-- Row index and primal/variation bit. Ordered componentwise. -/
@[ext] structure Tick where
  n : ℕ
  δ : Bool
  deriving DecidableEq

def Tone.tick (i : Tone) : Tick := ⟨i.n, i.δ⟩

namespace Tick
variable {x y z : Tick}

instance : PartialOrder Tick where
  le x y := x.n ≤ y.n ∧ x.δ ≤ y.δ
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Tick.ext (h.1.antisymm g.1) (h.2.antisymm g.2)

theorem le_iff : x ≤ y ↔ x.n ≤ y.n ∧ x.δ ≤ y.δ := Iff.rfl

instance : DecidableLE Tick := fun _ _ => decidable_of_iff _ le_iff.symm
instance : DecidableLT Tick := fun _ _ => decidable_of_iff _ lt_iff_le_and_ne.symm

instance : Zero Tick := ⟨⟨0, false⟩⟩
instance : OrderBot Tick where
  bot := 0
  bot_le _ := ⟨Nat.zero_le _, bot_le⟩

@[simp] theorem n_zero : n 0 = 0 := rfl
@[simp] theorem δ_zero : δ 0 = false := rfl
theorem bot_eq_zero : (⊥ : Tick) = 0 := rfl

@[simp] theorem zero_le (x : Tick) : 0 ≤ x := bot_le
@[simp] theorem le_zero : x ≤ 0 ↔ x = 0 := le_bot_iff
@[simp] theorem not_lt_zero : ¬x < 0 := (zero_le x).not_gt

def equivProd : Tick ≃o ℕ × Bool where
  toFun x := (x.n, x.δ)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

instance : LocallyFiniteOrder Tick :=
  letI : LocallyFiniteOrder Bool := .ofFiniteIcc fun _ _ => Set.toFinite _
  equivProd.locallyFiniteOrder

def degree (x : Tick) : ℕ := x.n + x.δ.toNat

private theorem bool_le {a b : Bool} : a ≤ b ↔ a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> decide

theorem le_toNat : x ≤ y ↔ x.n ≤ y.n ∧ x.δ.toNat ≤ y.δ.toNat := by
  rw [le_iff, bool_le]

theorem ext' (hn : x.n = y.n) (hd : x.δ.toNat = y.δ.toNat) : x = y :=
  le_antisymm (le_toNat.mpr ⟨hn.le, hd.le⟩) (le_toNat.mpr ⟨hn.ge, hd.ge⟩)

theorem strictMono_degree : StrictMono degree := by
  intro a b h
  simp only [lt_iff_le_not_ge, le_toNat] at h
  unfold degree
  omega

instance : WellFoundedLT Tick := strictMono_degree.wellFoundedLT

/-- Monomial multiplication relation. -/
structure Mix (x y z : Tick) : Prop where
  n : x.n + y.n = z.n
  d : x.δ.toNat + y.δ.toNat = z.δ.toNat

/-- Tick of product, immaterial if both variation. -/
def joint (x y : Tick) : Tick := ⟨x.n+y.n, x.δ || y.δ⟩

theorem mix_joint (h : x.δ.toNat + y.δ.toNat ≤ 1) : Mix x y (joint x y) := by
  refine ⟨rfl, ?_⟩
  simp only [joint]
  revert h
  cases x.δ <;> cases y.δ <;> decide

theorem Mix.swap (h : Mix x y z) : Mix y x z :=
  ⟨(add_comm ..).trans h.n, (add_comm ..).trans h.d⟩

theorem Mix.joint_eq (h : Mix x y z) : joint x y = z :=
  let m := mix_joint (h.d.trans_le (by cases z.δ <;> decide))
  ext' (m.n.symm.trans h.n) (m.d.symm.trans h.d)

@[simp] theorem mix_zero_left : Mix 0 y z ↔ y = z := by
  constructor
  · rintro ⟨hn, hd⟩
    exact ext' (by simpa using hn) (by simpa using hd)
  · rintro rfl; constructor <;> simp

@[simp] theorem mix_zero_right : Mix x 0 z ↔ x = z :=
  Iff.trans ⟨Mix.swap, Mix.swap⟩ mix_zero_left

theorem Mix.degree (h : Mix x y z) : x.degree + y.degree = z.degree := by
  cases h; unfold Tick.degree; omega

theorem Mix.le_left (h : Mix x y z) : x ≤ z := by
  rw [le_toNat]; cases h; omega

theorem Mix.le_right (h : Mix x y z) : y ≤ z := h.swap.le_left

theorem Mix.lt_left (h : Mix x y z) (hy : y ≠ 0) : x < z :=
  h.le_left.lt_of_ne (by
    rintro rfl; apply hy
    exact ext' (by simpa using h.n) (by simpa using h.d))

theorem Mix.lt_right (h : Mix x y z) (hx : x ≠ 0) : y < z := h.swap.lt_left hx

open Classical in
def splits (z : Tick) : Finset (Tick × Tick) :=
  ((Finset.Iic z) ×ˢ (Finset.Iic z)).filter fun p => Mix p.1 p.2 z

@[simp] theorem mem_splits {p : Tick × Tick} : p ∈ z.splits ↔ Mix p.1 p.2 z := by
  classical
  rw [splits, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
  exact and_iff_right_of_imp fun h => ⟨h.le_left, h.le_right⟩

def tones (z : Tick) : Finset Tone := (Tone.through z.n).filter fun i => i.tick = z
def through (z : Tick) : Finset Tone := (Tone.through z.n).filter fun i => i.tick ≤ z
def before (z : Tick) : Finset Tone := (Tone.through z.n).filter fun i => i.tick < z

variable {i : Tone}

@[simp] theorem mem_tones : i ∈ z.tones ↔ i.tick = z := by
  rw [tones, Finset.mem_filter, Tone.mem_through]
  exact and_iff_right_of_imp fun h => (le_iff.mp h.le).1

@[simp] theorem mem_through : i ∈ z.through ↔ i.tick ≤ z := by
  rw [through, Finset.mem_filter, Tone.mem_through]
  exact and_iff_right_of_imp fun h => (le_iff.mp h).1

@[simp] theorem mem_before : i ∈ z.before ↔ i.tick < z := by
  rw [before, Finset.mem_filter, Tone.mem_through]
  exact and_iff_right_of_imp fun h => (le_iff.mp h.le).1

end Tick

namespace Tone

@[simp] theorem tick_zero : tick 0 = 0 := rfl
@[simp] theorem tick_n (i : Tone) : i.tick.n = i.n := rfl
@[simp] theorem tick_δ (i : Tone) : i.tick.δ = i.δ := rfl
@[simp] theorem tick_opp (i : Tone) : i.opp.tick = i.tick := Tick.ext i.n_opp rfl

variable {i j t : Tone}

theorem ext_tick (h : i.tick = j.tick) (hk : i.k = j.k) : i = j :=
  ext' (congrArg Tick.n h) hk (congrArg Tick.δ h)

@[simp] theorem tick_eq_zero : i.tick = 0 ↔ i = 0 :=
  ⟨fun h => ext_tick h (by
    have hn : i.n = 0 := congrArg Tick.n h
    obtain ⟨_, _, _⟩ := i.admits
    rw [k_zero]; omega),
   by rintro rfl; rfl⟩

theorem Mix.tick (h : Mix i j t) : Tick.Mix i.tick j.tick t.tick := ⟨h.n, h.d⟩

theorem Mix.le_left (h : Mix i j t) : i.tick ≤ t.tick := h.tick.le_left
theorem Mix.le_right (h : Mix i j t) : j.tick ≤ t.tick := h.tick.le_right

theorem Mix.lt_left (h : Mix i j t) (hj : j ≠ 0) : i.tick < t.tick :=
  h.tick.lt_left (mt tick_eq_zero.mp hj)

theorem Mix.lt_right (h : Mix i j t) (hi : i ≠ 0) : j.tick < t.tick :=
  h.swap.lt_left hi

theorem tick_joint (i j : Tone) : (joint i j).tick = Tick.joint i.tick j.tick :=
  Tick.ext (by simp only [tick_n, joint, Tick.joint, n]; omega) rfl

theorem Mix.opp (h : Mix i j t) : Mix i.opp j.opp t.opp := by
  refine ⟨?_, ?_, h.d⟩
  · simpa using h.n
  · rw [k_opp, k_opp, k_opp, ← h.k, neg_add]

theorem opp_eq_self : i.opp = i ↔ i.k = 0 := by
  constructor
  · intro h
    have := congrArg k h; rw [k_opp] at this; omega
  · intro h
    exact ext_tick (tick_opp i) (by rw [k_opp, h, neg_zero])

end Tone

@[simp] theorem Tick.tones_zero : Tick.tones 0 = {0} :=
  Finset.ext fun _ => by simp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
