module
public import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
public import OAI.CategoryTheory.Langlands.EpiGenerates.CoverNatural
import OAI.NumberTheory.Langlands.DG.Exact

/-! Enhanced identification on generators. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Db

open CategoryTheory.Langlands
open _root_.CategoryTheory

variable [Law] {A : Ac.{0}} [QLinear A] [Abel A] [Measured A]
  {D : DGCat.{0}} [Stable D] (Q : Cuts D.triCat) (q : ℝ)
  {ι : Type*} {S : ι → A} (s : EpiGenerates S)

abbrev Sent (L : (Db A).Obj ⥤ D.Obj) :=
  ∀ X, Q.Ioc q (q+1) (L.obj ((up A).obj X))

variable {Q q}
include s

theorem pin_iso {F G : Enh (Db A) D} (hf : Sent Q q F.h) (hg : Sent Q q G.h)
    (u : ∀ i, F.h.obj ((up A).obj (S i)) ≅ G.h.obj ((up A).obj (S i)))
    (n : ∀ i j (f : Mor (S i) (S j)), F.h.map ((up A).map f.cat) ≫ (u j).hom =
      (u i).hom ≫ G.h.map ((up A).map f.cat)) :
    ∃ v : F ≅ G, ∀ i, atV v.hom ((up A).obj (S i)) = (u i).hom := by
  let f := tExact F.exact hf
  let g := tExact G.exact hg
  obtain ⟨a, ha⟩ := s.extend_iso ((unit_exact _).seq f.heart_exact).rightExact
    ((unit_exact _).seq g.heart_exact).rightExact (fun i ↦ .heart (u i)) (fun _ _ h ↦ n _ _ h)
  let b : up A ⋙ F.h ≅ up A ⋙ G.h :=
    NatIso.ofComponents (fun X ↦ (a.app X).unheart) (fun h ↦ a.natural h)
  obtain ⟨v, hv⟩ := (Law.control A D).lift_iso
    (fun X Y ↦ Q.noNeg_heart ⟨_, hf X⟩ ⟨_, hg Y⟩) b
  refine ⟨v, fun i ↦ (hv _).trans ?_⟩
  exact congrArg (fun x ↦ x.unheart.hom) (ha i)


theorem pin {F G : Db A ⟶ D} (hf : Sent Q q F.h) (hg : Sent Q q G.h)
    (u : ∀ i, F.h.obj ((up A).obj (S i)) ≅ G.h.obj ((up A).obj (S i)))
    (n : ∀ i j (f : Mor (S i) (S j)), F.h.map ((up A).map f.cat) ≫ (u j).hom =
      (u i).hom ≫ G.h.map ((up A).map f.cat)) :
    F = G ∧ ∃ v : F.h ≅ G.h, ∀ i, v.hom.app ((up A).obj (S i)) = (u i).hom := by
  obtain ⟨v, hv⟩ := pin_iso s (F := F.rep) (G := G.rep) hf hg u n
  refine ⟨?_, (underlying _ _).mapIso v, hv⟩
  rw [← DMap.mk_rep F, ← DMap.mk_rep G]
  exact DMap.mk_eq.mpr ⟨v⟩

end OAI.NumberTheory.Langlands.DG.Db
