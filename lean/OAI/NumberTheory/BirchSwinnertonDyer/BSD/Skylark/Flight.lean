module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Arise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark.Assembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Angle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Marked.Assembly

/-!
# Realizing all axes; perching
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
open BSDSpec Skylark Patterns SAC
open P3.Spec P4 P4.Spec

attribute [local instance 2000] Preorder.smallCategory
set_option smartUnfolding false

def fly (C : Context) (hb : C.R.b = b₀)
    (g : ℕ ↪ ℝ) (hg : StrictMono g) (hl : ∀ n, g n ∈ C.model.axes) : Basin :=
  let spare : ∃ x ∈ C.model.axes, x ∉ Set.range g := Set.not_subset.mp fun h =>
    C.model.not_countable_axes ((Set.countable_range _).mono h)
  let pool := Pool.exists_disjoint C ((Set.countable_range g).insert spare.choose)
  ⟨C, hb, g, hg, hl, _, spare.choose_spec.1, spare.choose_spec.2,
    pool.choose, pool.choose_spec.mono_left pool.choose.active_subset_supp⟩

variable {A : P2.SensorAtlas} {j : AtlasJets A}
variable (hf : A.J.Full) (hj : Subordinate A.J.W A.J.j j)
variable {d} (hd : A.action.withBot.Best d)

include hf in
lemma worlds : Angle.AllWorld hd.model :=
  fun _ => P2.SensorAtlas.Marked.world _ _ hf

include hf hj

public theorem allAxes : AllAxes (kit A j) A.b (ear (S := WithBot A.S) hd.realDim) :=
  ⟨_, rfl, Angle.delivers hj (worlds hf hd), _, rfl, fun I m hm d x _ =>
    Angle.engine_field hj (worlds hf hd) I (plan A m) hm d x⟩

public theorem perch (hb : A.b = b₀) (r : ℕ ↪ ℝ) :
    ∃ B, Perched (sky B) (kit A j) (ear (S := WithBot A.S) hd.realDim) r ∧
      (sky B).Compatible (output A j) := by
  let g : ℕ ↪ ℝ := ⟨_, Nat.cast_injective⟩
  obtain ⟨p, hp⟩ := Angle.facing (worlds hf hd) g r
  let B := fly p.ctx hb g (fun _ _ h => Nat.cast_lt.mpr h) (fun n => (hp n).2)
  exact ⟨B, ⟨B.model.not_countable_axes, p.label, p.scope hj, rfl, fun n => (hp n).1,
    ⟨_, rfl, fun I m hm d x _ => p.field_at hj I (plan A m) hm d x⟩,
    fun I h => ⟨p.safe hj I h, scopeOn_field _ _ _ h⟩⟩,
    ⟨⟨p.scope hj, rfl, fun I h => ⟨p.safe hj I h, scopeOn_field _ _ _ h⟩⟩,
     fun I h d M => ⟨embed_mono _ _, embed_image _ _⟩,
     fun I h _ _ g => embed_inc (sheet_mono p.ctx h g)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
