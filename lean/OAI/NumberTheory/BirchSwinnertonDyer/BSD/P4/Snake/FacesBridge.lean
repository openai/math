module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Faces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bridge

/-!
# Comparison of positive face systems under pull
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C D V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D] [Category* V] [Abelian V]
  {S : Scene ι T} {P : Pull T C V} {Q : Pull T D V}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable [LinearOrder ι]

lemma Pull.Rigid.slot_rays (h : P.Rigid S K) (s : Faces K) : P.Slot S (rays s) := by
  rintro ⟨i,j⟩ he
  obtain ⟨hi,rfl⟩ := mem_rays.mp he
  exact h (fringe_in s hi) (apex_in s) (mem_fringe.mp hi).2

namespace PosSys.Bridge

variable {X X' : PosSys S C K} {Y Y' : PosSys S D K}
  (b : Bridge P Q X Y)

@[reassoc]
lemma hop_sq (p : P.Slot S F) (q : Q.Slot S F)
    (hi : i ∈ K) (hj : j ∈ K) (h : i ≤ j) (e : i < j → S.Covers F [(i,j)]) :
    P.u.map (X.hop hi hj h e) ≫ ((b.v hj).slot p q).hom =
      ((b.v hi).slot p q).hom ≫ Q.u.map (Y.hop hi hj h e) := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  rw [hop_lt (lt := lt), hop_lt (lt := lt)]
  exact Coinc.more_sq _ _ _ _ _ _ (b.edge hi hj lt) p q (e lt)

/-- Face identification from a bridge. -/
def faces : X.faces ⋙ P.u ≅ Y.faces ⋙ Q.u :=
  NatIso.ofComponents
    (fun s => (b.v (apex_in s)).slot (b.left.slot_rays s) (b.right.slot_rays s))
    (fun {s t} f => by
      erw [Functor.comp_map, Functor.comp_map, faces_map, faces_map, P.u.map_comp,
        Q.u.map_comp, Category.assoc, hop_sq,
        Coinc.slot_comm_assoc _ (b.left.slot_rays s) (b.right.slot_rays s)])

lemma faces_hom_app (s : Faces K) :
    b.faces.hom.app s =
      ((b.v (apex_in s)).slot (b.left.slot_rays s) (b.right.slot_rays s)).hom := rfl

lemma faces_sub (u : L ⊆ K) :
    Functor.isoWhiskerLeft (subfan u).functor b.faces = (b.sub u).faces := rfl

@[reassoc]
lemma strand (s : Faces K) :
    P.u.map (X.strand s) ≫ b.faces.hom.app s =
      b.tuple.hom ≫ Q.u.map (Y.strand s) := by
  unfold PosSys.strand
  erw [P.u.map_comp, Q.u.map_comp, Category.assoc, faces_hom_app, Coinc.π_slot,
    leg_assoc]

@[reassoc]
lemma faces_map (b' : Bridge P Q X' Y') (f : Hom [] X X') (g : Hom [] Y Y')
    (sq : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map (f.v hi).hom ≫ (b'.v hi).hom = (b.v hi).hom ≫ Q.u.map (g.v hi).hom) :
    Functor.whiskerRight f.faces P.u ≫ b'.faces.hom =
      b.faces.hom ≫ Functor.whiskerRight g.faces Q.u := by
  apply NatTrans.ext; funext s
  exact Coinc.slot_sq _ _ _ _ _ _ (sq (apex_in s))

end PosSys.Bridge
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
