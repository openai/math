module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Factory
import OAI.NumberTheory.Langlands.DG.Graph.QuiverTight

/-!
# Making cured representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications
set_option backward.isDefEq.lazyProjDelta false

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

lemma cures {e : Diag G.shape B} (s : Seal (base e q)) (h : s.Spec m) :
    Cured m s.price q s.gen.sketch s.test := by
  refine ⟨s.gen, ⟨Iso.refl _⟩,
    ⟨⟨Iso.refl _⟩,h.conservative,h.display,h.complete, ?_, ?_⟩⟩
  · intro _ _ _ _ _ _ _ a
    exact h.lift ⟨a.conservative, ⟨a.echo.up,a.echo.down⟩,a.cuts,a.up,a.down⟩
  · intro _ _ _ _ a b
    exact h.bijective ⟨a.up,a.down⟩ ⟨b.up,b.down⟩

lemma Cured.iso {F : Enh A B} (h : Cured m p q v F)
    {y : G.Rep A.Obj} (e : v ≅ y) : Cured m p q y F :=
  let ⟨g, ⟨f⟩, s⟩ := h
  ⟨g, ⟨f ≪≫ e⟩, s⟩

lemma Cured.rich {F : Enh A B} (h : Cured m p q v F) : Rich m p :=
  let ⟨_, _, s⟩ := h
  s.complete

lemma Cured.speed {F : Enh A B} (h : Cured m p q v F) : Speed p q 1 F :=
  let ⟨_, _, s⟩ := h
  Speed.one.mpr s.display


omit [Stable A] [Stable B] in
def traceIso (K : Diag G.shape A) (F : Enh A B) :
    (F.comp K).sketch ≅ K.sketch.post F.h :=
  Graph.Rep.isoMk (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans ((F.comp_arm _ _).trans (Category.id_comp _).symm))

lemma cure [SealLaw] (v : G.Rep A.Obj) (h : Rich m p) :
    ∃ B : DGCat.{0}, ∃ _ : Stable B, ∃ q, ∃ y : G.Rep B.Obj, ∃ F : Enh B A,
      Cured m q p y F ∧ Nonempty (y.post F.h ≅ v) := by
  obtain ⟨s,h⟩ := SealLaw.exists_spec (base v.diag p) m h
  refine ⟨s.S, inferInstance, s.price,s.gen.sketch,s.test,cures s h, ?_⟩
  exact ⟨(traceIso _ _).symm ≪≫ (sketch_iso.mp h.agreement).some ≪≫ eqToIso v.sketch_diag⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
