module

public import OAI.NumberTheory.Langlands.LatticeModifications.LampSquare
public import OAI.NumberTheory.Langlands.LatticeModifications.Part

/-!
# Comparing one point of two traces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Probe DG _root_.CategoryTheory
open CategoryTheory.Functor

section
variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
variable {L : Lab ι} {s : Lab.Stencil σ ι}
variable {A : Scene L} {m : Seal.Mode} {G : Graph}
variable {D : DGCat.{0}} [Stable D] {M : Metal}
variable {p : (ι → ℂ) → Price D.triCat} {a b : ℝ}
variable [SealLaw] [PricingAPI] [PrismLaw]

theorem trace_point (h : A.Ready) {f : G.Map A.seed} (w : A.Dense m f)
    (c : s.Covers L) (m' : M.Good)
    {R : Roll G (Line ℚ d) M.C.Obj} (u : (M.portrait d).Positive R)
    {j : Light (A.sec m).C M d} (v : Light.Shines j L s (A.sec m).P.price a)
    {k : Light D M d} (v' : Light.Shines k L s p b)
    {F : Enh (A.sec m).C D} (t : ∃ r, A.Runs m p r (DMap.mk F))
    (x : Light.Frame j R ((A.gen m).pre f))
    (y : Light.Frame k R (((A.gen m).pre f).post F.h))
    (i z) (live : R.live i z) :
    ∃ e : Light.trace j z ≅ F.h ⋙ Light.trace k z,
      e.hom.app _ ≫ (y.iso i z live).hom = (x.iso i z live).hom := by
  obtain ⟨_,t⟩ := t
  obtain ⟨e,H⟩ := w.force h c m' u v x v' y t
    (((A.gen m).pre f).postIso (DMap.hMk F))
  let i' := e ≪≫ isoWhiskerRight (DMap.hMk F) k.h
  exact ⟨isoWhiskerRight i' (M.atLine z),H i z live⟩

end

section
variable {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
variable {l L : A ⥤ C} {r R : B ⥤ C} {F : A ⥤ B}
variable {x : A} {y : B} {a b : C}

theorem paste_trace (v : F.obj x ⟶ y)
    (X : l.obj x ≅ a) (Y : r.obj y ≅ b)
    (p : L ≅ l) (q : R ≅ r) (f : a ⟶ b) (z : R.obj (F.obj x) ≅ a)
    {a' : L.obj x ≅ a} {b' : R.obj y ≅ b}
    (a'' : a' = p.app x ≪≫ X) (b'' : b' = q.app y ≪≫ Y)
    (t : z.hom ≫ f = R.map v ≫ b'.hom)
    (e : L ≅ F ⋙ R)
    (h : e.hom.app x ≫ z.hom = a'.hom) :
    ∃ c : l ≅ F ⋙ r,
      X.inv ≫ c.hom.app x ≫ r.map v ≫ Y.hom = f := by
  subst a'
  subst b'
  simp only [Iso.trans_hom, Iso.app_hom] at t h
  refine ⟨p.symm ≪≫ e ≪≫ isoWhiskerLeft F q,?_⟩
  rw [← cancel_epi X.hom, Iso.hom_inv_id_assoc, ← cancel_epi (p.hom.app x)]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, isoWhiskerLeft_hom, whiskerLeft_app]
  erw [← q.hom.naturality_assoc, ← t, ← Category.assoc, h, Category.assoc]

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
