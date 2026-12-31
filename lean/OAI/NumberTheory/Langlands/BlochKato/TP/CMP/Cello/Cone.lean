module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Pack
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Free
import Mathlib.Tactic.FieldSimp

/-!
# Cone order for mesh indices

Instead of the edgewise transitive closure of II ("Window increments"),
use an explicit light cone. Two inequalities compare cones: right
front moves right, left front moves left. Free-layer indices have
an artificial left front at T+1/2 so that they form a chain, but still
do not leak arbitrarily far to the right.

Positive layers have mesh inversely quadratic in layer number. This
summable scale lets a drifting bump be touched by others but still
have all of its positive-layer ancestors nearby, even as we increase
the budget without bound. Within a positive layer even and odd
centers have different charges; this prevents long drifts in that layer.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

namespace Deck

variable (D : Deck)

def mesh (s : ℕ) : ℝ := D.σ / (8 * (s+1) * (s+2))

lemma mesh_pos (s : ℕ) : 0 < D.mesh s :=
  div_pos D.σ_pos (by positivity)

lemma mesh_anti : Antitone D.mesh := by
  intro s t h
  unfold mesh
  have := D.σ_pos
  gcongr

lemma mesh_le (s : ℕ) : D.mesh s ≤ D.σ := by
  refine (D.mesh_anti (Nat.zero_le _)).trans ?_
  norm_num [mesh]
  linarith [D.σ_pos]

def drift (s : ℕ) : ℝ := D.σ - D.σ / (s+1)

@[simp] lemma drift_zero : D.drift 0 = 0 := by simp [drift]

lemma drift_step (s : ℕ) : D.drift s + 8 * D.mesh s = D.drift (s+1) := by
  unfold mesh drift
  rw [Nat.cast_add, Nat.cast_one, add_assoc]
  norm_num
  field_simp
  ring

lemma drift_mono : Monotone D.drift :=
  monotone_nat_of_le_succ (fun s => by linarith [D.drift_step s, D.mesh_pos s])

lemma drift_nonneg (s : ℕ) : 0 ≤ D.drift s := by
  simpa using D.drift_mono (Nat.zero_le s)

lemma drift_le (s : ℕ) : D.drift s ≤ D.σ := by
  have := D.σ_pos
  unfold drift
  exact sub_le_self _ (by positivity)

def center (s : ℕ) (z : ℤ) : ℝ := D.mesh s * z

def Valid (s : ℕ) (z : ℤ) : Prop :=
  s = 0 → 1/2 ≤ D.center s z ∧ D.center s z ≤ Free.T + 1/2

end Deck

@[ext]
structure Node (D : Deck) where
  s : ℕ
  z : ℤ
  valid : D.Valid s z

namespace Node

variable {D : Deck} (p q : Node D)

def center : ℝ := D.center p.s p.z

def parity : ℕ := if p.s = 0 then 0 else (p.z % 2).toNat

lemma parity_le : p.parity ≤ 1 := by
  unfold parity
  split <;> omega

def charge : ℕ := 2 * p.s + p.parity

lemma charge_bounds : 2*p.s ≤ p.charge ∧ p.charge ≤ 2*p.s + 1 := by
  unfold charge
  have := p.parity_le
  omega

def radius : ℝ := D.drift p.s + 2 * D.mesh p.s * p.parity

def left : ℝ := if p.s = 0 then Free.T + 1/2 else p.center - p.radius
def right : ℝ := p.center + p.radius

lemma radius_bounds : D.drift p.s ≤ p.radius ∧ p.radius ≤ D.drift p.s + 2 * D.mesh p.s := by
  unfold radius
  have := D.mesh_pos p.s
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (by exact_mod_cast p.parity_le))

lemma radius_nonneg : 0 ≤ p.radius := (D.drift_nonneg p.s).trans p.radius_bounds.1

lemma radius_le : p.radius ≤ D.σ := by
  linarith [p.radius_bounds, D.drift_step p.s, D.drift_le (p.s+1), D.mesh_pos p.s]

variable {p q}

lemma center_free (hp : p.s = 0) :
    1/2 ≤ p.center ∧ p.center ≤ Free.T+1/2 := p.valid hp

lemma radius_free (hp : p.s = 0) : p.radius = 0 := by simp [radius, parity, hp]

lemma charge_eq_zero : p.charge = 0 ↔ p.s = 0 := by
  constructor
  · have := p.charge_bounds
    omega
  · intro hp
    simp [charge, parity, hp]

lemma layer_le (h : p.charge ≤ q.charge) : p.s ≤ q.s := by
  have := p.charge_bounds
  have := q.charge_bounds
  omega

lemma agree (e : p.charge = q.charge) :
    p.s = q.s ∧ p.parity = q.parity ∧ p.radius = q.radius := by
  have es := le_antisymm (layer_le e.le) (layer_le e.ge)
  have ep : p.parity = q.parity := by unfold charge at e; omega
  exact ⟨es, ep, by simp [radius, es, ep]⟩

lemma eq_of_center (es : p.s = q.s) (e : p.center = q.center) : p = q := by
  refine Node.ext es ?_
  unfold center Deck.center at e
  rw [es] at e
  exact_mod_cast mul_left_cancel₀ (D.mesh_pos _).ne' e

lemma radius_gap (h : p.charge < q.charge) :
    D.mesh p.s + D.mesh q.s ≤ q.radius - p.radius := by
  rcases (layer_le h.le).lt_or_eq with hs|es
  · linarith [p.radius_bounds, q.radius_bounds, D.drift_step p.s,
      D.drift_mono (show p.s + 1 ≤ q.s from hs), D.mesh_anti hs.le, D.mesh_pos p.s]
  · have ep : p.parity < q.parity := by unfold charge at h; omega
    have hp : p.parity = 0 := by have := q.parity_le; omega
    have hq : q.parity = 1 := by have := q.parity_le; omega
    unfold radius
    rw [es, hp, hq, Nat.cast_zero, Nat.cast_one]
    linarith

instance : PartialOrder (Node D) where
  le p q := p.charge ≤ q.charge ∧ p.right ≤ q.right ∧ q.left ≤ p.left
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩
  le_antisymm p q h h' := by
    obtain ⟨es, _, er⟩ := agree (le_antisymm h.1 h'.1)
    have e := le_antisymm h.2.1 h'.2.1
    unfold right at e
    exact eq_of_center es (by linarith)

lemma s_mono : Monotone (@s D) := fun _ _ h => layer_le h.1

lemma charge_mono : Monotone (@charge D) := fun _ _ h => h.1

lemma left_anti : Antitone (@left D) := fun _ _ h => h.2.2

lemma right_mono : Monotone (@right D) := fun _ _ h => h.2.1

lemma charge_strict (h : p < q) (hq : q.s ≠ 0) : p.charge < q.charge := by
  apply lt_of_le_of_ne (charge_mono h.le)
  intro e
  obtain ⟨es, _, er⟩ := agree e
  have hp : p.s ≠ 0 := es.symm ▸ hq
  have hl := left_anti h.le
  rw [left, left, ite_eq_right hq, ite_eq_right hp] at hl
  have hr := right_mono h.le
  unfold right at hr
  exact h.ne (eq_of_center es (by linarith))

lemma free_order (hp : p.s = 0) (hq : q.s = 0) :
    p ≤ q ↔ p.center ≤ q.center := by
  change (_ ∧ _ ∧ _) ↔ _
  simp [left, right, hp, hq, radius_free hp, radius_free hq, charge_eq_zero.mpr hp]

lemma free_total (hp : p.s = 0) (hq : q.s = 0) : p ≤ q ∨ q ≤ p := by
  rw [free_order hp hq, free_order hq hp]
  exact le_total ..

lemma left_bound (p : Node D) : p.center - p.radius ≤ p.left := by
  unfold left
  split
  · rename_i h
    linarith [(center_free h).2, p.radius_nonneg]
  · exact le_rfl

lemma le_of_gap (h : p.charge < q.charge)
    (hc : |p.center - q.center| ≤ D.mesh p.s + D.mesh q.s) : p ≤ q := by
  have hq : q.s ≠ 0 := fun e => (Nat.zero_le _).not_gt (show p.charge < 0 from
    (charge_eq_zero.mpr e) ▸ h)
  rw [abs_le] at hc
  refine ⟨h.le, ?_, ?_⟩
  · unfold right
    linarith [radius_gap h]
  · rw [left, ite_eq_right hq]
    linarith [p.left_bound, radius_gap h]

/-- Incomparable indices have disjoint mesh interiors. -/
lemma comparable (hc : |p.center - q.center| < D.mesh p.s + D.mesh q.s) :
    p ≤ q ∨ q ≤ p := by
  rcases lt_trichotomy p.charge q.charge with h|e|h
  · exact .inl (le_of_gap h hc.le)
  · obtain ⟨es, ep, _⟩ := agree e
    by_cases hp : p.s = 0
    · exact free_total hp (by rwa [← es])
    have hq : q.s ≠ 0 := by rwa [← es]
    unfold center Deck.center at hc
    rw [es, ← mul_sub, abs_mul, abs_of_pos (D.mesh_pos _), ← mul_two] at hc
    have hz : |p.z - q.z| < 2 := by exact_mod_cast (mul_lt_mul_iff_right₀ (D.mesh_pos _)).mp hc
    rw [parity, parity, ite_eq_right hp, ite_eq_right hq] at ep
    rw [abs_lt] at hz
    have he : p = q := Node.ext es (by omega)
    exact .inl he.le
  · exact .inr (le_of_gap h (by rw [abs_sub_comm, add_comm]; exact hc.le))

/-- Lag hull of a principal cone. Local near the center; may also include
free lags extending further to the left when the cone reaches that range. -/
def hull (p : Node D) : Set ℝ := {x | x ≤ p.right + D.σ ∧
  (p.left - D.σ ≤ x ∨ (1/4 ≤ x ∧ p.left ≤ Free.T + 1/2))}

lemma hull_mono : Monotone (@hull D) := by
  rintro p q h x ⟨hu,hl⟩
  refine ⟨by linarith [right_mono h], ?_⟩
  rcases hl with hl|⟨hx,hl⟩
  · left
    linarith [left_anti h]
  · exact .inr ⟨hx, (left_anti h).trans hl⟩

variable {x y : ℝ}

lemma mem_hull (h : |x - p.center| ≤ D.σ) : x ∈ p.hull := by
  rw [abs_le] at h
  constructor
  · unfold right
    linarith [p.radius_nonneg]
  · by_cases hp : p.s = 0
    · right
      rw [left, ite_eq_left hp]
      exact ⟨by linarith [center_free hp, D.scales], le_rfl⟩
    · left
      rw [left, ite_eq_right hp]
      linarith [p.radius_nonneg]

lemma center_mem (p : Node D) : p.center ∈ p.hull :=
  mem_hull (by rw [sub_self, abs_zero]; exact D.σ_pos.le)

lemma hull_upper (hx : x ∈ p.hull) : x ≤ p.center + 2 * D.σ := by
  have hr := hx.1
  unfold right at hr
  linarith [p.radius_le]

lemma hull_lower (hx : x ∈ p.hull) :
    p.center - 2 * D.σ ≤ x ∨ 1/4 ≤ x := by
  rcases hx.2 with hl|hl
  · left
    linarith [p.left_bound, p.radius_le]
  · exact .inr hl.1

lemma hull_span (hx : x ∈ p.hull) (hy : y ∈ p.hull) :
    x - y ≤ Free.T + 1 := by
  have hu := hull_upper hx
  rcases hy.2 with hl|⟨hy,hl⟩
  · linarith [p.left_bound, p.radius_le, D.scales, Free.T_ge]
  · linarith [p.left_bound, p.radius_le, D.scales]

lemma hull_free (hp : p.s = 0) (hx : x ∈ p.hull) :
    1/4 ≤ x ∧ x ≤ Free.T + 1 := by
  have hu := hull_upper hx
  rcases hull_lower hx with h|h <;> constructor <;>
    linarith [center_free hp, D.scales]

lemma hull_near (hx : |x - p.center| ≤ D.σ) (hy : y ∈ p.hull) :
    y ≤ x + 3 * D.σ ∧ (x - 3 * D.σ ≤ y ∨ 1/4 ≤ y) := by
  rw [abs_le] at hx
  refine ⟨by linarith [hull_upper hy], ?_⟩
  rcases hull_lower hy with h|h
  · left
    linarith
  · exact .inr h

lemma hull_packed (hx : |x - p.center| ≤ D.σ) (hl : x ≤ 1/5) (hy : y ∈ p.hull) :
    |y - x| ≤ 3 * D.σ := by
  obtain ⟨hu,hb⟩ := hull_near hx hy
  rw [abs_le]
  rcases hb with h|h <;> constructor <;> linarith [D.scales]

end Node

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
