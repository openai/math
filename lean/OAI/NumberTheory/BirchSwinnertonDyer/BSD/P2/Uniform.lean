module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Uniform guards

Uniform majorant for pins, and least uniform guard at a level.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Pole

variable {F : Level} {p q : Pole}

private theorem has_max (p : Pole) (v : Place ℚ) :
    ∃ x : AbsPlace, x.base = v ∧ ∀ y : AbsPlace, y.base = v → p (.inl y) ≤ p (.inl x) := by
  obtain ⟨F,h⟩ := p.exists_atLevel
  obtain ⟨x,hx⟩ := AbsPlace.surjective_base v
  obtain ⟨w,hw,b⟩ := Set.exists_max_image _ (p.down F) (F.finite_base v)
    ⟨x.res F, by simpa⟩
  refine ⟨F.above w, by simpa using hw, fun y hy => ?_⟩
  rw [← down_eq, ← h.down_res]
  exact b _ (by simpa)

/-- Max depth above each base place, attained. -/
def baseMax (p : Pole) : Place ℚ →₀ ℝ :=
  Finsupp.ofSupportFinite (fun v => p (.inl (has_max p v).choose)) <|
    p.finite_baseSupport.subset fun v hv =>
      ⟨_,hv,(has_max p v).choose_spec.1⟩

theorem exists_baseMax (p : Pole) (v : Place ℚ) :
    ∃ x : AbsPlace, x.base = v ∧ p.baseMax v = p (.inl x) :=
  ⟨_, (has_max p v).choose_spec.1,rfl⟩

theorem le_baseMax (p : Pole) (x : AbsPlace) :
    p (.inl x) ≤ p.baseMax x.base :=
  (has_max p _).choose_spec.2 x rfl

variable {v : Place ℚ} {c : ℝ}

theorem baseMax_le (h : ∀ x : AbsPlace, x.base = v → p (.inl x) ≤ c) :
    p.baseMax v ≤ c := by
  obtain ⟨x,e,a⟩ := p.exists_baseMax v
  rw [a]
  exact h x e

theorem baseMax_const (h : ∀ x : AbsPlace, x.base = v → p (.inl x) = c) :
    p.baseMax v = c := by
  obtain ⟨x,e,a⟩ := p.exists_baseMax v
  rw [a]
  exact h x e

theorem down_le_baseMax (p : Pole) (w : Place F) :
    p.down F w ≤ p.baseMax (w.below ℚ) := by
  rw [down_eq]
  simpa using p.le_baseMax (F.above w)

theorem AtLevel.exists_baseMax (hp : p.AtLevel F) (v : Place ℚ) :
    ∃ w : Place F, w.below ℚ = v ∧ p.baseMax v = p.down F w := by
  obtain ⟨x,e,a⟩ := p.exists_baseMax v
  exact ⟨x.res F, by simpa, a.trans (hp.down_res x).symm⟩

theorem AtLevel.baseMax_le (hp : p.AtLevel F)
    (h : ∀ w : Place F, w.below ℚ = v → p.down F w ≤ c) :
    p.baseMax v ≤ c := by
  obtain ⟨w,e,a⟩ := hp.exists_baseMax v
  exact a.trans_le (h w e)

theorem baseMax_mono (h : p ≤ q) : ∀ v, p.baseMax v ≤ q.baseMax v :=
  fun _ => baseMax_le fun x hx => (h _).trans (hx ▸ q.le_baseMax x)

@[simp] theorem baseMax_zero : baseMax 0 = 0 :=
  Finsupp.ext fun _ => baseMax_const fun _ _ => rfl

@[simp] theorem baseMax_uniform (g : Place ℚ →₀ ℝ) : (uniform g).baseMax = g :=
  Finsupp.ext fun _ => baseMax_const fun x hx => by simp [hx]

theorem baseMax_nonneg (h : 0 ≤ p) (v : Place ℚ) : 0 ≤ p.baseMax v := by
  simpa using baseMax_mono h v

theorem le_uniform_baseMax (hp : p.IsPin) : p ≤ uniform p.baseMax := by
  rintro (x|z)
  · simpa using p.le_baseMax x
  · simp [hp z]

theorem le_uniform_iff {g : Place ℚ →₀ ℝ} (hp : p.IsPin) :
    p ≤ uniform g ↔ ∀ v, p.baseMax v ≤ g v :=
  ⟨fun h => by simpa using baseMax_mono h,
    fun h => (le_uniform_baseMax hp).trans (uniform_le.mpr h)⟩

end Pole

variable {F : Level} {P Q : Rx} {v : Place ℚ} {c : ℝ}

@[expose] def leastUniformGuard (F : Level) (P Q : Rx) : Place ℚ →₀ ℝ :=
  (leastGuard F P Q).baseMax

theorem leastUniformGuard_nonneg (F : Level) (P Q : Rx) (v : Place ℚ) :
    0 ≤ leastUniformGuard F P Q v :=
  Pole.baseMax_nonneg (leastGuard_nonneg F P Q) _

theorem leastUniformGuard_le (hc : 0 ≤ c)
    (h : ∀ w : Place F, w.below ℚ = v → cost F w P Q ≤ ENNReal.ofReal c) :
    leastUniformGuard F P Q v ≤ c :=
  (leastGuard_level ..).baseMax_le fun w e => leastGuard_le hc (h w e)

theorem leastUniformGuard_zero
    (h : ∀ w : Place F, w.below ℚ = v → cost F w P Q = 0) :
    leastUniformGuard F P Q v = 0 :=
  le_antisymm (leastUniformGuard_le le_rfl fun w e => by simp [h w e])
    (leastUniformGuard_nonneg ..)

theorem FiniteCosts.guardsAt_uniform (h : FiniteCosts F P Q)
    (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    GuardsAt F P Q (Pole.uniform (leastUniformGuard F P Q)) :=
  (h.guardsAt hp hq).mono (Pole.le_uniform_baseMax (leastGuard_pin F P Q))
    (Pole.isPin_uniform _) (Pole.atLevel_uniform ..)

theorem FiniteCosts.guards_uniform (h : FiniteCosts F P Q)
    (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    Guards P Q (Pole.uniform (leastUniformGuard F P Q)) :=
  (h.guardsAt_uniform hp hq).guards

theorem GuardsAt.least_uniform {g : Place ℚ →₀ ℝ} (h : GuardsAt F P Q (Pole.uniform g)) :
    ∀ v, leastUniformGuard F P Q v ≤ g v :=
  (Pole.le_uniform_iff (leastGuard_pin F P Q)).mp h.least

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
