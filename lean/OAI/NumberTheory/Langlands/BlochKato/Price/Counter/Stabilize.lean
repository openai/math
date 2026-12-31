module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Menu

/-!
# Stabilization at retained factors

If g is multiplicative on a monoid of "kept" elements up to supplying a
product in the monoid, the ratios g(xu)/g(u) stabilize g along it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {R : Type} [CommSemiring R] [Preorder R]

structure Retained (g : R → ℝ) (K : R → ℝ → Prop) : Prop where
  one : K 1 1
  join {u a v b} : K u a → K v b → ∃ w, K w (a*b) ∧ w ≤ u*v
  sharp {u a} : K u a → g u = a

def slice (g : R → ℝ) (K : R → ℝ → Prop) (x : R) (r : ℝ) : Prop :=
  ∃ u a, K u a ∧ 0 < a ∧ r = g (x*u) / a

def stabilize (g : R → ℝ) (K : R → ℝ → Prop) : R → ℝ :=
  floor (slice g K)

namespace Retained

variable {g : R → ℝ} {K : R → ℝ → Prop}
  (k : Retained g K) (hg : Tariff g) (cm : Compatible R)
include k

lemma viaUnit (x) : slice g K x (g x) :=
  ⟨1,1,k.one,one_pos,by simp⟩

include hg cm

private lemma tight {u v w : R} (h : w ≤ u*v) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (kv : K v b) (x) :
    g (x*w) / (a*b) ≤ g (x*u) / a := by
  refine (div_le_iff₀ (mul_pos ha hb)).mpr ?_
  refine (hg.mono (cm x h)).trans ?_
  dsimp only
  rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
  simpa [k.sharp kv] using hg.times (x*u) v

lemma menu : Menu (slice g K) where
  cover x := ⟨_, k.viaUnit x⟩
  nn := by
    rintro x _ ⟨u,a,ku,ha,rfl⟩
    exact div_nonneg (hg.nn _) ha.le
  mono := by
    rintro x y _ h ⟨u,a,ku,ha,rfl⟩
    have h' : g (x*u) ≤ g (y*u) := by
      rw [mul_comm x, mul_comm y]
      exact hg.mono (cm u h)
    exact ⟨_, ⟨u,a,ku,ha,rfl⟩, div_le_div_of_nonneg_right h' ha.le⟩
  zero := by simpa [hg.zero] using k.viaUnit 0
  one := by simpa [hg.one] using k.viaUnit 1
  unit := by
    rintro _ ⟨u,a,ku,ha,rfl⟩
    simp [k.sharp ku,ha.ne']
  times := by
    rintro x y _ _ ⟨u,a,ku,ha,rfl⟩ ⟨v,b,kv,hb,rfl⟩
    obtain ⟨w,kw,hw⟩ := k.join ku kv
    refine ⟨_, ⟨w,_,kw,mul_pos ha hb,rfl⟩, ?_⟩
    rw [div_mul_div_comm]
    refine div_le_div_of_nonneg_right ?_ (mul_pos ha hb).le
    refine (hg.mono (cm (x*y) hw)).trans ?_
    dsimp only
    rw [mul_mul_mul_comm]
    exact hg.times _ _
  plus := by
    rintro x y _ _ ⟨u,a,ku,ha,rfl⟩ ⟨v,b,kv,hb,rfl⟩
    obtain ⟨w,kw,hw⟩ := k.join ku kv
    refine ⟨_, ⟨w,_,kw,mul_pos ha hb,rfl⟩, ?_⟩
    rw [add_mul]
    refine (div_le_div_of_nonneg_right (hg.plus ..) (mul_pos ha hb).le).trans ?_
    rw [add_div]
    refine add_le_add (k.tight hg cm hw ha hb kv x) ?_
    rw [mul_comm a b]
    exact k.tight hg cm (by simpa only [mul_comm u] using hw) hb ha ku y

lemma stab_leaner : Leaner (stabilize g K) g := by
  have m := k.menu hg cm
  have le_g (x) := m.floor_le (k.viaUnit x)
  refine ⟨m.tariff, le_g, ?_⟩
  rintro z c hz x
  obtain rfl := hg.value hz
  apply le_antisymm
  · exact (m.tariff.times z x).trans
      (mul_le_mul_of_nonneg_right (le_g z) (m.floor_nn x))
  · apply m.le_floor
    rintro _ ⟨u,a,ku,ha,rfl⟩
    rw [mul_assoc, hz, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (m.floor_le ⟨u,a,ku,ha,rfl⟩) (hg.nn z)

lemma stab_exact {u a} (ku : K u a) : Exact (stabilize g K) u a := by
  have m := k.menu hg cm
  have ua := k.sharp ku
  have ua' := (m.floor_le (k.viaUnit u)).trans ua.le
  intro x
  refine le_antisymm ((m.tariff.times u x).trans
      (mul_le_mul_of_nonneg_right ua' (m.floor_nn x))) ?_
  rcases (ua ▸ hg.nn u : 0 ≤ a).eq_or_lt with h | ha
  · rw [← h, zero_mul]
    exact m.floor_nn _
  apply m.le_floor
  rintro _ ⟨v,b,kv,hb,rfl⟩
  obtain ⟨w,kw,hw⟩ := k.join ku kv
  have h : stabilize g K x * (a*b) ≤ g (x*w) :=
    (le_div_iff₀ (mul_pos ha hb)).mp (m.floor_le ⟨w,_,kw,mul_pos ha hb,rfl⟩)
  rw [mul_comm u, mul_assoc, le_div_iff₀ hb, mul_comm a, mul_assoc]
  exact h.trans (hg.mono (cm x hw))

lemma stab_lower (x : R) (r : ℝ)
    (h : ∀ u a, K u a → r*a ≤ g (x*u)) :
    r ≤ stabilize g K x := by
  apply (k.menu hg cm).le_floor
  rintro _ ⟨u,a,ku,ha,rfl⟩
  exact (le_div_iff₀ ha).mpr (h _ _ ku)

end Retained

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
