module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Script.Wake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Flush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Access


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open CategoryTheory Limits SharedCat

variable {P : Config} {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
  {X Y : Sys P C} {l : X.Laws} {m : Y.Laws}
  (F : Expansion l) (G : Expansion m) (φ : X ⟶ Y)

noncomputable def Expansion.sweep : ℕ → (i j : ℤ) → (F.complex.X i ⟶ F.complex.X j) := by
  exact Impl.sweep F

@[reassoc]
theorem Expansion.sweep_naturality (k i j) :
    F.sweep k i j ≫ ((cube ℕ).cochainMap (F.morph G φ.slice)).f j =
      ((cube ℕ).cochainMap (F.morph G φ.slice)).f i ≫ G.sweep k i j := by
  exact Impl.sweep_naturality F G φ k i j

theorem program_wake (he : F.Epic) : (program P).Wake F F.sweep := by
  rw [Impl.program_eq]; exact (Impl.script_win F he).wake F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
