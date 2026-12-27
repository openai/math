module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Stages

/-!
# Raising floors on one face, for arbitrary floors elsewhere
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits Category

universe v

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X)
    {f g : Flooring p} {i : Finset ℝ}

/-- Same stage at the lower floor. -/
@[instance_reducible] def Tableau.atLower (f : Flooring p) {g : Flooring p} (d : @Tableau p g i)
    (h : ∀ j ∈ i, f.level j ≤ g.level j) : @Tableau p f i :=
  have down (s : Scene) (e : s.face = i) {a} (c : Clear g.level s a) :
      Clear f.level s a :=
    ⟨(h _ (e.le s.root_mem)).trans c.le, c.thin,
      fun j hj t ht ↦ (h _ (e.le hj.1)).trans_lt (c.leaf j hj t ht)⟩
  @Tableau.mk p f i d.u d.s d.x d.y d.D d.us d.face d.xy (down _ d.face_u d.mx)
    (down _ d.face d.ty) d.here (fun _ hj ↦ (h _ (d.here.le hj)).trans (d.above _ hj))
    d.hi d.lo d.dr

namespace Valid

lemma GR_lower_pc (d : @Tableau p g i)
    (h : ∀ j ∈ i, f.level j ≤ g.level j) :
    (x.GR (fl := f)).app i ≫ x.pc (fl := f) (d.atLower f h) =
      (x.GR (fl := g)).app i ≫ x.pc (fl := g) d := by
  rw [x.GR_pc (fl := g) d, x.GR_pc (fl := f) (d.atLower f h)]
  unfold gpc lowMap
  dsimp only [Tableau.atLower, Tableau.low, Tableau.mid]

/-- Higher floors here read from lower floors, even ignoring floors elsewhere.
Indeed every new tableau is also an old one. -/
theorem retape (f g : Flooring p) (i : Finset ℝ)
    (h : ∀ j ∈ i, f.level j ≤ g.level j) :
    ∃ q, (x.GR (fl := f)).app i ≫ q = (x.GR (fl := g)).app i := by
  have := x.GR_epi (fl := f) i
  suffices z : kernel.ι ((x.GR (fl := f)).app i) ≫ (x.GR (fl := g)).app i = 0 by
    exact ⟨Abelian.epiDesc _ _ z, Abelian.comp_epiDesc ..⟩
  refine (x.pc_reel (fl := g) i).joint fun d ↦ ?_
  erw [zero_comp, assoc, ← x.GR_lower_pc d h, kernel.condition_assoc, zero_comp]

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
