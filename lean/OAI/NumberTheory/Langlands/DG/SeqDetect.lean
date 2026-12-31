module

public import OAI.NumberTheory.Langlands.DG.SeqPresentation
import OAI.NumberTheory.Langlands.DG.SeqExhaust

/-!
# Realizes via jointly detecting evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {A : DGCat.{0}}

lemma IsColim.induced {X Y Z : Diag seq A} {a : X ⟶ Y} {b : X ⟶ Z} {k : Y ⟶ Z}
    (ha : IsColim a) (hb : IsColim b) (e : a ≫ k = b) : IsIso k := by
  obtain ⟨i,p⟩ := ha.uniq hb
  rw [(ha.universal _ hb.isConst).1 (e.trans p.symm)]
  infer_instance

variable {I : Type*} {B : I → DGCat.{0}} (F : ∀ i, Enh A (B i))
  (detect : ∀ ⦃X Y : A.Obj⦄ (f : X ⟶ Y), (∀ i, IsIso ((F i).h.map f)) → IsIso f)

include detect

lemma IsColim.via_detect {X Y Z : Diag seq A} {a : X ⟶ Y} {b : X ⟶ Z} (ha : IsColim a)
    (z : IsConst Z)
    (af : ∀ i, IsColim (((F i).post seq).h.map a))
    (bf : ∀ i, IsColim (((F i).post seq).h.map b)) : IsColim b := by
  obtain ⟨k,h⟩ := (ha.universal _ z).2 b
  change a ≫ k = b at h
  have : IsIso k := by
    refine seq.isIso fun n => detect _ fun i => ?_
    have : IsIso (((F i).post seq).h.map k) :=
      (af i).induced (bf i) (by rw [← Functor.map_comp, h])
    rw [← atV_post_enh]
    infer_instance
  exact ha.square (Iso.refl _) (asIso k) (by simpa using h)

lemma Realizes.with_evals {R D : DGCat.{0}}
    {S : Diag seq R → Prop} {j : Enh R D} {G : Enh D A}
    (good : ∀ X, S X → ∃ Y, ∃ u : (G.post seq).h.obj (j.comp X) ⟶ Y, IsColim u ∧
      ∀ i, IsColim (((F i).post seq).h.map u))
    (g : ∀ i, Realizes S j ((F i).comp G)) :
    Realizes S j G := by
  intro X x Z u hu
  obtain ⟨_,_,ha,af⟩ := good X x
  exact ha.via_detect F detect (hu.isConst.comp G) af fun i =>
    (send_comp ..).mp (g i _ x _ u hu)

end OAI.NumberTheory.Langlands.DG.seq
