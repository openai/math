module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Factory
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Basis.SprigIso
import OAI.NumberTheory.Langlands.Fock.MirrorReady
import OAI.NumberTheory.Langlands.DG.Graph.QuiverTight
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Priced basis from seal specification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

set_option backward.isDefEq.lazyProjDelta false

variable {T : DGCat.{0}} [Stable T] {e : Diag G.shape T} {t : J → Price T.triCat}
  {s : Seal (base e t)}

private lemma shines {F : Enh s.S B} (f : Speed s.price q k F) :
    Fock.Shines s q 0 F := fun i =>
  Fock.Shaft.of_scale (fun a => (f i).high a) (fun a => (f i).low a) (f i).mass

open Fock.Shines

lemma basis [Nonempty J] (a : s.Spec m)
    (n : Bright s.price s.gen.sketch.obj) :
    Basis m s.price s.gen.sketch where
  rich := a.complete
  bright := n
  ext c _ _ _ _ f h _ _ eqn := by
    apply (restriction a c (shines f) (shines h) le_rfl).injective
    refine G.ext_of_neg ?_ (fun u =>
      (atV_pre s.gen _ u).trans ((eqn u).trans (atV_pre s.gen _ u).symm))
    intro i j _
    obtain ⟨x,_,y,z⟩ := n i j 1 one_pos
    exact (shines f x).vanish (shines h x) le_rfl y z
  full {B} _ {_} c {_ _ F H} f h u nat := by
    obtain ⟨x,hx⟩ := G.full (X := F.comp s.gen) (Y := H.comp s.gen) u
      (fun e => by rw [F.comp_arm,H.comp_arm]; exact nat e)
    obtain ⟨y,rfl⟩ := (restriction a c (shines f) (shines h) le_rfl).surjective x
    exact ⟨y, fun i => (atV_pre s.gen y i).symm.trans (hx i)⟩

  lift {B C} _ _ {_ _} b c {D} d {_ H} h {y} w := by
    have k : Nonempty (D.comp y.diag ≅ H.comp s.gen) := sketch_iso.mpr
      ⟨traceIso _ _ ≪≫ (Graph.Rep.isoPost (eqToIso y.sketch_diag) _ ≪≫ w.some) ≪≫ (traceIso _ _).symm⟩
    have dd := Speed.one.mp d
    obtain ⟨F,f,g⟩ := a.lift (ready b c dd
      (dd (Classical.arbitrary J)).reflectsIsomorphisms (shines h)) k
    exact ⟨F,d.reflect (h.iso f.some.symm),⟨(traceIso _ _).symm ≪≫
      (sketch_iso.mp g).some ≪≫ eqToIso y.sketch_diag⟩⟩

lemma Cured.basis {F : Enh A B} [Nonempty J] (a : Cured m p q v F)
    (n : Bright p v.obj) : Basis m p v := by
  obtain ⟨g,⟨e⟩,s⟩ := a
  exact (Laureate.basis s (n.iso (Graph.Rep.isoAt e.symm))).iso e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
