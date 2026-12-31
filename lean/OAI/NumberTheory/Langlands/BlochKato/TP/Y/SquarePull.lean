module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Mark

/-!
# Descent from four corners for a film
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {D : Type} [AddCommGroup D] {p : Film K E X D} {e : Profile K} {τ : ℝ}

theorem pull_X (h : p.Lit R) (g : Gentle e) (d : D) {a : Pole K} (ha : 0 ≤ a) :
    p.w d ⊓ p.z e (d+p.x a) = p.z e d := by
  simpa [cut] using h.pull g (a := fun b => if b then 0 else a) (by
    intro b; cases b; exact ha; exact le_rfl) (d+p.x a)

theorem pull_Y (h : p.Lit R) (g : Gentle e) (d : D) {a : Pole K} (ha : 0 ≤ a) :
    p.w d ⊓ p.z e (d+p.y a) = p.z e d := by
  simpa [cut] using h.pull g (a := fun b => if b then a else 0) (by
    intro b; cases b; exact le_rfl; exact ha) (d+p.y a)

private theorem zip_X (h : p.Lit R) (m : p.Marks R)
    (wx : ∀ d a, 0 ≤ a → p.w d ≤ p.w (d+p.x a))
    (g : Gentle e) (r : R.Rated e τ)
    {d : D} (wide : p.Wide τ d)
    {a b : Pole K} (sep : a ⊓ b = 0) {J : Submodule E.R X}
    (pull : p.w (d+p.x a+p.x b) ⊓ J = p.z e (d+p.x a+p.x b)) :
    (p.w (d+p.x a) ⊔ J) ⊓ (p.w (d+p.x b) ⊔ J) ≤ p.w d ⊔ J := by
  rintro x ⟨ha,hb⟩
  have ha0 : 0 ≤ a := sep ▸ inf_le_left
  have hb0 : 0 ≤ b := sep ▸ inf_le_right
  obtain ⟨y,hy,u,hu,ey⟩ := Submodule.mem_sup.mp ha
  obtain ⟨z,hz,v,hv,ez⟩ := Submodule.mem_sup.mp hb
  have dy := wx _ _ hb0 hy
  have dz : z ∈ p.w (d+p.x a+p.x b) := by
    rw [add_right_comm]
    exact wx _ _ ha0 hz
  have diff : y-z ∈ p.z e (d+p.x a+p.x b) := by
    rw [← pull]
    refine ⟨sub_mem dy dz,?_⟩
    have same : y-z = v-u := by rw [sub_eq_sub_iff_add_eq_add,ey,add_comm v,ez]
    exact same.symm ▸ J.sub_mem hv hu
  obtain ⟨t,ht,hyt,_⟩ := m.divide r sep wide hy hz diff

  rw [← pull_X h g _ hb0, ← pull] at hyt
  exact Submodule.mem_sup.mpr ⟨t,ht,_,J.add_mem hyt.2.2 hu,by rw [←ey]; abel_nf⟩

/-- Descent axiom in `Y.descend`, for four widened corners and top
seam kernel. The widths at d and at d plus either y increment should
be large enough that division in the film applies. -/
theorem square_pull (api : MarkAPI R) (h : p.Lit R)
    (wx : ∀ d a, 0 ≤ a → p.w d ≤ p.w (d+p.x a))
    (wy : ∀ d a, 0 ≤ a → p.w d ≤ p.w (d+p.y a))
    (r : R.Rated e τ)
    {a b : Bool → Pole K} (sx : a false ⊓ a true = 0) (sy : b false ⊓ b true = 0)
    {d : D} (wide : p.Wide τ d) (big : ∀ j, p.Wide τ (d+p.y (b j))) :
    let J := p.z e (d + p.x (a false) + p.x (a true) + p.y (b false) + p.y (b true))
    (⨅ ij : Bool × Bool, p.w (d+p.x (a ij.1)+p.y (b ij.2)) ⊔ J) ≤ p.w d ⊔ J := by
  intro J x hx
  rw [Submodule.mem_iInf] at hx
  have g := r.gentle
  have m := api h
  have nn : ∀ j, 0 ≤ b j := by rintro (_|_); exact sy ▸ inf_le_left; exact sy ▸ inf_le_right
  have X : 0 ≤ a false + a true := add_nonneg (sx ▸ inf_le_left) (sx ▸ inf_le_right)
  have row (j : Bool) : x ∈ p.w (d+p.y (b j)) ⊔ J := by
    refine zip_X h m wx g r (big j) sx ?_ ⟨?_,?_⟩

    · have show_top :
          J = p.z e (d+p.y (b j)+p.x (a false)+p.x (a true)+p.y (b (!j))) := by
        dsimp only [J]
        congr 1
        cases j <;> simp <;> abel_nf
      rw [show_top]
      exact pull_Y h g _ (nn _)
    · rw [add_right_comm]
      exact hx (false,j)
    · rw [add_right_comm]
      exact hx (true,j)
  exact zip_X m.turn (api m.turn) wy g.dual r.dual ⟨wide.2,wide.1⟩ sy (by
    dsimp only [turn]
    rw [Profile.dual_dual,←pull_X h g _ X]
    congr 2
    dsimp only [J]
    rw [map_add]
    abel_nf
  ) ⟨row false,row true⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
