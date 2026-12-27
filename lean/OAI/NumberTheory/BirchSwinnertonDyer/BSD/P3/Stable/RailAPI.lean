module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span.SpanExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Guard

/-!
# Single-slot projection off the rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : Sample p}

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι]
variable {j : Join A B} {ℓ : ℝ} {bw : ι → ℝ} {u h η l : ℝ}

lemma DraftInsert.extend {b : Base ι G} {q : Aster ι G → Prop} {X : Subtype p ⥤ C}
    (s : Span b p q ℓ) (E : Extension X s.incl) (epic : EpicShrink E.wide)
    (draft : DraftInsert X ℓ bw) :
    DraftInsert E.wide ℓ bw :=
  draft.along_span s E epic

lemma Tested.edges {X : Subtype p ⥤ C} (t : Tested X ℓ bw)
    (d : Drift ℓ bw u h η l j) (R : j.View X) :
    Edges (R.source (-1)) (bnd A B) :=
  .plain t d R

namespace Depth.Guarded

variable {T : Depth p C} {a : T.Level A} {b : T.Level B} (g : T.Guarded a b j)
variable (R : j.View T.L)

lemma exists_source : ∃ f, f ≫ a.arrow = g.arrow R ≫ R.source (-1) := by
  obtain ⟨f,h,_⟩ := g.to_source R
  exact ⟨f,h⟩

def source : g.jet R ⟶ a.jet := (g.exists_source R).choose

@[reassoc]
lemma source_arrow : g.source R ≫ a.arrow = g.arrow R ≫ R.source (-1) :=
  (g.exists_source R).choose_spec

lemma exists_target : ∃ f, f ≫ b.arrow = g.arrow R ≫ R.target (-1) :=
  g.to_target R

def target : g.jet R ⟶ b.jet := (g.exists_target R).choose

@[reassoc]
lemma target_arrow : g.target R ≫ b.arrow = g.arrow R ≫ R.target (-1) :=
  (g.exists_target R).choose_spec

lemma edges {fee : ℝ → ℝ → ℝ} (m : T.Motion ℓ bw fee)
    (d : Drift ℓ bw u h η l j) :
    Edges (g.source R) (bnd A B) := by
  obtain ⟨f,h,e⟩ := g.to_source R
  rw [show g.source R = f by rw [← cancel_mono a.arrow, source_arrow, h]]
  exact e m d

lemma exists_res {a' b'} {j' : Join A B} (g' : T.Guarded a' b' j')
    (R' : j'.View T.L) (ha : a' ≤ a) (hb : b' ≤ b) (dir : j.Direct j') :
    ∃ f, f ≫ g'.arrow R' = g.arrow R ≫ R.res (-1) R' dir.arrow :=
  g.via_direct R g' R' ha hb dir

lemma kills (roof : T.Guarded ⊤ ⊤ j)
    {Z : Subtype p ⥤ C} (α : T.L ⟶ Z) (zero : ∀ i, (T.J i ⊤).arrow ≫ α.app i = 0)
    (S : j.View Z) :
    roof.arrow R ≫ R.map (-1) S α = 0 :=
  kill_roof R roof α zero S

end Depth.Guarded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
