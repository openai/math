module

public import OAI.NumberTheory.Langlands.Fock.Port
import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.Linear

/-! DG adapters for the boundary step. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock
open _root_.CategoryTheory DG

section

variable {A B : TriCat.{0}} {q : AF A.ac B.ac} {neg : A → Prop}

private lemma square_map {E : TriCat.{0}} (G : B ⥤ E)
    {X Y Z W : B} {f : X ⟶ Y} {g : Z ⟶ W}
    {i : X ≅ Z} {j : Y ≅ W} (h : f ≫ j.hom = i.hom ≫ g) :
    G.map f ≫ (G.mapIso j).hom = (G.mapIso i).hom ≫ G.map g := by
  change G.map f ≫ G.map j.hom = G.map i.hom ≫ G.map g
  rw [← G.map_comp, h, G.map_comp]

lemma tv_fractions (h : Fractions neg q.trio) (t : q.Tri) :
    q.TV where
  ess Y := by
    obtain ⟨X,⟨e⟩⟩ := h.essSurj.mem_essImage (B.unpack Y)
    exact ⟨A.pack X, ⟨isoTrio e⟩⟩
  roof {X Y} f := by
    obtain ⟨Z,s,g,k,e⟩ := h.roof (X := A.unpack X) (Y := A.unpack Y) f.untri
    exact ⟨A.pack Z,A.packMor s,A.packMor g,(isIso_untri_trio _).mp k,e⟩
  cancel {X Y f g} eq := by
    obtain ⟨Z,s,k,e⟩ := h.cancel_src (f := f.untri) (g := g.untri) eq
    exact ⟨A.pack Z,A.packMor s,(isIso_untri_trio _).mp k,e⟩
  tri := t
  descend_tri {E} F hf := by
    intro X Y Z f g w
    obtain ⟨x,y,z,a,b,i,j,k,v,p,r⟩ := h.triangleLift t w
    exact (hf v).of_iso (F.trio.mapIso i) (F.trio.mapIso j) (F.trio.mapIso k)
      (square_map F.trio p) (square_map F.trio r)

end

variable {C : DGCat.{0}} [Stable C]

theorem basin_valid {I : Type} {U : UFrame I}
    {K : BUP U (fun _ => C)} (v : K.Valid) :
    (basin v).Valid := by
  let := v.pre_stable
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices (TriCat.af (C:=K.pre.triCat) (D:=K.cat.triCat) K.q.h).TV from this
    exact tv_fractions v.verdier.toFractions K.q.exact
  · intro X Y f g h
    exact K.pre_hom_ext (X:=X) (Y:=Y) (f:=f) (g:=g) h
  · intro X Y f
    exact K.pre_hom_exists (X:=X) (Y:=Y) f
  · intro X Y Z f g
    exact K.tri_iff (X:=X) (Y:=Y) (Z:=Z) f g

private lemma nsmul_iso {A : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    (X : A) (n : ℕ) (h : 0 < n) : IsIso (n • 𝟙 X) := by
  have z : (n : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  refine ⟨(n : ℚ)⁻¹ • 𝟙 X, ?_, ?_⟩
  · rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_inv_cancel₀ z, one_smul]
  · rw [Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ z, one_smul]

theorem qlinear_heart (P : Price C.triCat) (p : ℝ) : QLinear (P.heart p) where
  isIso_nsmul_aid X n h :=
    (nsmul_iso (X.1 : C.Obj) n h).out

theorem portLaw : PortLaw where
  valid := basin_valid
  linear P := qlinear_heart P middle
  tri := by
    rintro C D _ _ F ⟨G,⟨e⟩⟩
    exact G.exact.of_iso e

end OAI.NumberTheory.Langlands.Fock
