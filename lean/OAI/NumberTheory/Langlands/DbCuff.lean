module

public import OAI.NumberTheory.Langlands.CuffHeart
public import OAI.NumberTheory.Langlands.IntegerDb
import OAI.NumberTheory.Langlands.AFExact

/-!
## Cuffed implies liftability from projectives.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open scoped Ac

private lemma transfer_lift {A B : Ac.{0}} [Abel A] [Abel B] {F : AF A B}
    (h : F.IsEquiv)
    {X Y : A} {Z : B}
    (lift : ∀ (W : A) (f : Mor X W) (q : Mor Y W), q.Epic → ∃ g, g ≫ₐ q = f)
    (f : Mor (F X) Z) (q : Mor (F Y) Z) (hq : q.Epic) :
    ∃ g : Mor X Y, F.map g ≫ₐ q = f := by
  obtain ⟨W, ⟨e⟩⟩ := h.essSurj Z
  obtain ⟨f₀,hf⟩ := h.full (f ≫ₐ e.inv)
  obtain ⟨r,hr⟩ := h.full (q ≫ₐ e.inv)
  have k : r.Epic :=
    h.faithful.of_map_epic (by rw [hr]; exact hq.seq e.inv_epic)
  obtain ⟨g,hg⟩ := lift W f₀ r k
  refine ⟨g, e.inv_monic.cancel.mp ?_⟩
  rw [Mor.seq_assoc, ← hr, ← F.map_seq, hg, hf]

namespace DG.Db
open CategoryTheory TriCat

variable [Law] {A : Ac.{0}} [QLinear A] [Abel A] [Measured A]

lemma cuff_lift {X Y : A} {Z : (Db A).Obj}
    (lift : ∀ (W : A) (f : Mor X W) (q : Mor Y W), q.Epic → ∃ g, g ≫ₐ q = f)
    (f : (up A).obj X ⟶ Z) (q : (up A).obj Y ⟶ Z)
    (h : Cuffed (C := (Db A).triCat) q) :
    ∃ g : Mor X Y, (up A).map g.cat ≫ q = f := by
  obtain ⟨p,d,k⟩ := h
  let V : (price A).heart (-1/2) := ⟨Z,k.chain.ioc (lands A Y)⟩
  have m := (Cuts.cuffPair_iff (X := unit A Y) (Y := V)
    (p := .heart p) (q := .heart q) (d := .heart d)).mp k
  obtain ⟨g,e⟩ := transfer_lift (unit_equiv A) lift (.heart f) _ m.epic
  exact ⟨g,congrArg Mor.unheart e⟩

lemma cuff_of_short {X Y Z : A} {q : Mor X Y} {b : Mor Z X}
    {a : Mor X Z} {r : Mor Y X}
    (s : ShortExactA r a) (t : ShortExactA b q) :
    Cuffed (C := (Db A).triCat) ((up A).map q.cat) :=
  ⟨_,_,_,_,_,_,Cuts.shortExact_iff.mp (unit_exact A s),
    Cuts.shortExact_iff.mp (unit_exact A t), rfl, rfl⟩

end DG.Db
end OAI.NumberTheory.Langlands
