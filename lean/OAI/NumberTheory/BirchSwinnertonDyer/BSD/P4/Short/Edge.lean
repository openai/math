module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls

/-!
### Two-way moderate scales and "sufficiently small" such scales
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {α β : Type} {u : α → ℝ}

/-- Positive, with moderate inverse. -/
structure UnitScale (u : α → ℝ) (x : α → ℝ) : Prop where
  pos (i : α) : 0 < x i
  inv : ExpLin u (fun i => (x i)⁻¹)

namespace UnitScale
variable {x y : α → ℝ}

theorem comp (h : UnitScale u x) (r : β → α) :
    UnitScale (fun j => u (r j)) (fun j => x (r j)) :=
  ⟨fun _ => h.pos _, h.inv.comp r⟩

theorem const (u : α → ℝ) {a : ℝ} (ha : 0 < a) :
    UnitScale u (fun _ => a) :=
  ⟨fun _ => ha, ExpLin.const ..⟩

theorem one (u : α → ℝ) : UnitScale u (fun _ => 1) := const u zero_lt_one

theorem exp (h : Lin u x) :
    UnitScale u (fun i => Real.exp (x i)) :=
  ⟨fun _ => Real.exp_pos _, h.neg.exp.congr (fun _ => Real.exp_neg _)⟩

theorem mul (hx : UnitScale u x) (hy : UnitScale u y) :
    UnitScale u (fun i => x i * y i) :=
  ⟨fun _ => mul_pos (hx.pos _) (hy.pos _),
   (hx.inv.mul hy.inv).congr (fun _ => (mul_inv ..).symm)⟩

theorem div (hx : UnitScale u x) (hy : ExpLin u y) (hp : ∀ i, 0 < y i) :
    UnitScale u (fun i => x i / y i) := by
  simp only [div_eq_mul_inv]
  exact hx.mul ⟨fun _ => inv_pos.mpr (hp _), hy.congr fun _ => (inv_inv _).symm⟩

theorem of_le (hx : UnitScale u x) (h : ∀ i, x i ≤ y i) : UnitScale u y := by
  have p i := (hx.pos i).trans_le (h i)
  exact ⟨p, hx.inv.of_le' fun i =>
    (abs_of_pos (inv_pos.mpr (p i))).le.trans (inv_anti₀ (hx.pos i) (h i))⟩

end UnitScale

/-- Arbitrarily small positive controlled scales of controlled reciprocal. -/
def tiny (u : α → ℝ) : Filter (Ctrl u ℝ) where
  sets := {S | ∃ C : ℝ, ∀ x : Ctrl u ℝ, UnitScale u x →
    (∀ i, x i ≤ Real.exp (-(C * (1 + |u i|)))) → x ∈ S}
  univ_sets := ⟨0, fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨C, hC⟩ h
    exact ⟨C, fun x h₁ h₂ => h (hC x h₁ h₂)⟩
  inter_sets := by
    rintro _ _ ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨max C D, fun x hx h => ⟨hC x hx fun i => (h i).trans ?_,
      hD x hx fun i => (h i).trans ?_⟩⟩
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _

namespace tiny

theorem unit (u : α → ℝ) : ∀ᶠ x in tiny u, UnitScale u x.val :=
  ⟨0, fun _ hx _ => hx⟩

theorem mul_le_pull (u : α → ℝ) (r : β → α) {a b : β → ℝ}
    (ha : ExpLin (fun j => u (r j)) a) (hb : UnitScale (fun j => u (r j)) b) :
    ∀ᶠ x in tiny u, ∀ j, x (r j) * a j ≤ b j := by
  obtain ⟨C, _, hC⟩ := (ha.mul hb.inv).bound
  refine ⟨C, fun x hx h j => ?_⟩
  rw [← div_le_one (hb.pos j), div_eq_mul_inv, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC j)) (hx.pos _).le).trans
    ((mul_le_mul_of_nonneg_right (h _) (Real.exp_pos _).le).trans (by rw [← Real.exp_add,
      neg_add_cancel, Real.exp_zero]))

theorem mul_le {a b : α → ℝ} (ha : ExpLin u a) (hb : UnitScale u b) :
    ∀ᶠ x in tiny u, ∀ i, x i * a i ≤ b i :=
  mul_le_pull u id ha hb

theorem le {b : α → ℝ} (hb : UnitScale u b) :
    ∀ᶠ x in tiny u, ∀ i, x i ≤ b i := by
  simpa using mul_le (ExpLin.const u 1) hb

theorem le_const (u : α → ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in tiny u, ∀ i, x i ≤ a :=
  le (UnitScale.const u ha)

end tiny

/-- Positive denominator choice data used for a spare axis.
Inverse scale of the width will be controlled when the reference is fixed. -/
structure Shares (u : α → ℝ) where
  n : α → ℕ
  w : Ctrl u ℝ
  unit : UnitScale u w
  pos (i) : 0 < n i
  small : ExpLin u (fun i => (n i : ℝ))

/-- Reindex spare-axis share data. -/
def Shares.comp (s : Shares u) (r : β → α) : Shares (fun j => u (r j)) :=
  ⟨fun j => s.n (r j), Ctrl.reindex r (Lin.refl _) s.w, s.unit.comp r,
    fun _ => s.pos _, s.small.comp r⟩

def Shares.Multiplies (s : Shares u) (b : ℝ) : Prop :=
  ∀ i, (s.n i : ℝ) * s.w i = b

theorem shares {b : ℝ} (hb : 0 < b) {a : α → ℝ} (ha : UnitScale u a) :
    ∃ s : Shares u, s.Multiplies b ∧ ∀ i, s.w i ≤ a i := by
  let n (i : α) : ℕ := ⌈b / a i⌉₊
  have hpos i : 0 < n i := Nat.ceil_pos.mpr (div_pos hb (ha.pos _))
  have hp i : (0:ℝ) < n i := by exact_mod_cast hpos i
  have hn : ExpLin u (fun i => (n i : ℝ)) := by
    refine (((ExpLin.const u b).mul ha.inv).add (ExpLin.const u 1)).of_le' fun i => ?_
    rw [abs_of_pos (hp i), ← div_eq_mul_inv]
    exact (Nat.ceil_lt_add_one (div_pos hb (ha.pos i)).le).le

  have hu := (UnitScale.const u hb).div hn hp
  have hw : ExpLin u (fun i => b / (n i : ℝ)) := by
    refine (ExpLin.const u b).of_le' fun i => ?_
    rw [abs_of_pos (hu.pos i)]
    exact div_le_self hb.le (by exact_mod_cast hpos i)
  refine ⟨⟨n, ⟨_, hw⟩, hu, hpos, hn⟩, fun i => mul_div_cancel₀ _ (hp i).ne', fun i => ?_⟩
  change b / (n i : ℝ) ≤ a i
  rw [div_le_iff₀ (hp i), mul_comm, ← div_le_iff₀ (ha.pos i)]
  exact Nat.le_ceil _

theorem tiny.shares {b : ℝ} (hb : 0 < b) {p : Ctrl u ℝ → Prop}
    (h : ∀ᶠ w in tiny u, p w) :
    ∃ s : Shares u, s.Multiplies b ∧ p s.w := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨s, hs, h⟩ := Short.shares hb (UnitScale.exp
    (((Lin.const u 1).add (Lin.refl u).abs).const_mul C).neg)
  exact ⟨s, hs, hC s.w s.unit h⟩

instance : (tiny u).NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have hp : ∀ᶠ _ in tiny u, False := by rw [h]; simp
  obtain ⟨_, _, h'⟩ := tiny.shares zero_lt_one hp
  exact h'

end BSD.P4.Short


namespace BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {α β : Type} {u : α → ℝ}

lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] (i : α) :
    (ofNat(n) : Ctrl u ℝ) i = ofNat(n) := rfl

def Fare (s : Ctrl u Seam) (x y : Ctrl u ℝ) : Prop :=
  ∃ a b, Allowance s a b ∧ a ≤ x ∧ b ≤ y

/-- A two-ended estimate, imposed from both directions in Edge. -/
structure EndGood (s : Ctrl u Seam) (w ε : Ctrl u ℝ) : Prop where
  radius (i : α) (z : TimeAxis) : s i z ≠ 0 → |z.t| ≤ (ε i)^2
  norm (i : α) : (s i).decayNorm (1/2) 1 ≤ (ε i)^2
  thin : w - (4*ε)*w ≤ mass s
  gap : mass s ≤ w - (2*ε)*w
  fare : Fare s (ε*w) ε

/-- Short edge, with its share count n; we use it when n*w is the
reference width. -/
structure Edge (u : α → ℝ) extends Shares u where
  ε : Ctrl u ℝ
  ε_unit : UnitScale u ε
  ε_small (i : α) : ε i ≤ 1 / 100
  w_small : w ≤ ε
  s : Ctrl u Seam
  nonneg : 0 ≤ s
  left : EndGood s w ε
  right : EndGood (rev s) w ε
  energy (i : α) : (s i).energy ≤ ε i * w i

namespace Edge
variable (E : Edge u)

/-- Orientation for transport on a prescribed sign. -/
def Faces (F : Level) (dual : α → Bool) : Prop :=
  ∀ i z, E.s i z ≠ 0 → F.res z.g = 1 ∧ if dual i then 0 ≤ z.t else z.t ≤ 0

/-- Accompanying short pad. The last property ensures near-null residual packet.
It will be used at the scale wε **of a second edge**. -/
structure Pad (δ : Ctrl u ℝ) where
  z : Ctrl u Seam
  nonneg : 0 ≤ z
  short : Seam.Short u z
  apart : P2.apart E.s z
  left : mass z ≤ E.ε
  right : mass (rev z) ≤ E.ε
  energy (i : α) : (z i).energy ≤ E.ε i * E.w i
  fare : Fare z E.ε E.ε
  residual : Fare (E.s + z) δ δ

end Edge

/-- Main existence property of short edges. For every sufficiently
small (two-way moderate) scale, get an edge and, for **any later choice**
of (two-way moderate) residual tolerance, an applicable pad. -/
def HasEdges (u : α → ℝ) (F : Level) (dual : α → Bool) (b : ℝ) : Prop :=
  ∀ᶠ ε in tiny u, ∃ E : Edge u, E.ε = ε ∧ E.Multiplies b ∧ E.Faces F dual ∧
    ∀ δ : Ctrl u ℝ, UnitScale u δ → Nonempty (E.Pad δ)

namespace EndGood
variable {s : Ctrl u Seam} {w ε : Ctrl u ℝ}

theorem thickness (hs : EndGood s w ε) (i : α) (z : TimeAxis) :
    s i z ≤ (ε i)^2 := by
  have h := (s i).smooth.hasDecay le_rfl
  have h₁ : (s i).decayNorm (1/2) 0 ≤ (ε i)^2 :=
    (h.decay.monotone_norm (Nat.zero_le 1)).trans (hs.norm i)
  have h₂ := (h.bound z).trans h₁
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add] at h₂
  have h₃ : 0 ≤ 1 / 2 * |z.t| + z.t / 2 := by linarith [neg_le_abs z.t]
  exact (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp h₃)).trans h₂)

theorem mass_le (hs : EndGood s w ε) (hw : 0 ≤ w) (he : 0 ≤ ε) :
    mass s ≤ w :=
  hs.gap.trans (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) he) hw))

end EndGood

lemma exp_sq_le {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/100) :
    Real.exp (e^2) ≤ 1 + 2*e^2 := by
  have h₁ : e^2 < 1/2 := by nlinarith
  apply (Real.exp_bound_div_one_sub_of_interval (sq_nonneg _) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h₁.le (sq_nonneg e)]

lemma guard_estimate {e a : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/100)
    (ha : 0 ≤ a) (h : e * a ≤ 1/4) :
    Real.exp (e^2) * (a + 6*e^2) ≤ a + e := by
  have h₁ : e^2 ≤ e/100 := by nlinarith
  have h₂ : Real.exp (e^2) ≤ 2 := (exp_sq_le he he').trans (by linarith)
  rw [mul_add]
  linarith [mul_le_mul_of_nonneg_left h he,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 6 * e^2 by positivity),
    mul_le_mul_of_nonneg_right (exp_sq_le he he') ha]

namespace Edge
variable (E : Edge u)

theorem ε_nonneg : 0 ≤ E.ε := fun _ => (E.ε_unit.pos _).le

theorem w_nonneg : 0 ≤ E.w := fun _ => (E.unit.pos _).le

theorem short : Seam.Short u E.s := by
  refine ⟨_, Lin.const u (1/100), fun i z h => (E.left.radius i z h).trans ?_⟩
  nlinarith [E.ε_unit.pos i, E.ε_small i]

theorem discrepancy (i : α) :
    |mass (E.s i) - mass (rev (E.s i))| ≤ 2 * E.ε i * E.w i := by
  have hx := E.left.thin i
  have hx' := E.left.gap i
  have hy := E.right.thin i
  have hy' := E.right.gap i
  simp only [Ctrl.sub_apply, Ctrl.mul_apply, Ctrl.mass_apply, Ctrl.rev_apply, ofNat_apply] at *
  rw [abs_le]
  constructor <;> linarith

end Edge
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
