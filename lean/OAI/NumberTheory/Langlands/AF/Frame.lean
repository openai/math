module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Maps under frames

For a functor F, call an isomorphism `F X ≅ X'` a *frame*.
`F.atMor i j f` is `F.map f` in frames i,j.

This isolates a useful form of strict functoriality: if you use e.g.
`F.bipFrame i j` on a direct sum, the map under frames commutes with all
direct sum operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac} (F : AF C D) (G : AF D E)
  {X Y Z W : C} {X' Y' Z' W' : D} {X'' Y'' : E}
  (i : IsoA (F X) X') (j : IsoA (F Y) Y') (k : IsoA (F Z) Z') (l : IsoA (F W) W')

def atMor (f : Mor X Y) : Mor X' Y' :=
  i.inv ≫ₐ F.map f ≫ₐ j.hom

@[simp] theorem atMor_refl (f : Mor X Y) :
    F.atMor (.refl _) (.refl _) f = F.map f := by simp [atMor]

theorem atMor_eq_iff {f : Mor X Y} {g : Mor X' Y'} :
    F.atMor i j f = g ↔ F.map f ≫ₐ j.hom = i.hom ≫ₐ g :=
  i.symm.hom_seq_eq_iff

@[simp] theorem atMor_aid : F.atMor i i (aid _) = aid _ := by simp [atMor]

theorem atMor_seq (f : Mor X Y) (g : Mor Y Z) :
    F.atMor i k (f ≫ₐ g) = F.atMor i j f ≫ₐ F.atMor j k g := by simp [atMor]

@[simp] theorem atMor_zero : F.atMor i j 0 = 0 := by simp [atMor]

theorem atMor_add (f g : Mor X Y) :
    F.atMor i j (f + g) = F.atMor i j f + F.atMor i j g := by
  simp only [atMor, map_add, Mor.add_seq, Mor.seq_add]

@[simp] theorem atMor_neg (f : Mor X Y) : F.atMor i j (-f) = -F.atMor i j f := by simp [atMor]

theorem atMor_trans (a : IsoA X' Z') (b : IsoA Y' W') (f : Mor X Y) :
    F.atMor (i.trans a) (j.trans b) f = a.inv ≫ₐ F.atMor i j f ≫ₐ b.hom := by
  simp [atMor]

def atIso (e : IsoA X Y) : IsoA X' Y' where
  hom := F.atMor i j e.hom
  inv := F.atMor j i e.inv
  hom_inv := by rw [← F.atMor_seq, e.hom_inv, F.atMor_aid]
  inv_hom := by rw [← F.atMor_seq, e.inv_hom, F.atMor_aid]

@[simp] theorem atIso_hom (e : IsoA X Y) :
    (F.atIso i j e).hom = F.atMor i j e.hom := rfl
@[simp] theorem atIso_inv (e : IsoA X Y) :
    (F.atIso i j e).inv = F.atMor j i e.inv := rfl

def bipFrame : IsoA (F (bip X Y)) (bip X' Y') :=
  (F.bipIso X Y).trans (bip.iso i j)


theorem bipFrame_fst :
    (F.bipFrame i j).hom ≫ₐ bip.fst = F.map bip.fst ≫ₐ i.hom := by
  simp [bipFrame, bip.iso]

theorem bipFrame_snd :
    (F.bipFrame i j).hom ≫ₐ bip.snd = F.map bip.snd ≫ₐ j.hom := by
  simp [bipFrame, bip.iso]

@[simp] theorem atMor_fst : F.atMor (F.bipFrame i j) i bip.fst = bip.fst :=
  (F.atMor_eq_iff ..).2 (F.bipFrame_fst ..).symm

@[simp] theorem atMor_snd : F.atMor (F.bipFrame i j) j bip.snd = bip.snd :=
  (F.atMor_eq_iff ..).2 (F.bipFrame_snd ..).symm

@[simp] theorem atMor_inl : F.atMor i (F.bipFrame i j) bip.inl = bip.inl := by
  rw [atMor_eq_iff]
  simp [bipFrame, bip.iso]

@[simp] theorem atMor_inr : F.atMor j (F.bipFrame i j) bip.inr = bip.inr := by
  rw [atMor_eq_iff]
  simp [bipFrame, bip.iso]

theorem atMor_lift (f : Mor Z X) (g : Mor Z Y) :
    F.atMor k (F.bipFrame i j) (bip.lift f g) = bip.lift (F.atMor k i f) (F.atMor k j g) := by
  apply bip.ext_in
  · rw [bip.lift_fst, ← F.atMor_fst i j, ← F.atMor_seq, bip.lift_fst]
  · rw [bip.lift_snd, ← F.atMor_snd i j, ← F.atMor_seq, bip.lift_snd]

theorem atMor_desc (f : Mor X Z) (g : Mor Y Z) :
    F.atMor (F.bipFrame i j) k (bip.desc f g) = bip.desc (F.atMor i k f) (F.atMor j k g) := by
  apply bip.ext_out
  · rw [bip.inl_desc, ← F.atMor_inl i j, ← F.atMor_seq, bip.inl_desc]
  · rw [bip.inr_desc, ← F.atMor_inr i j, ← F.atMor_seq, bip.inr_desc]

theorem atMor_bip_map (f : Mor X Z) (g : Mor Y W) :
    F.atMor (F.bipFrame i j) (F.bipFrame k l) (bip.map f g) =
      bip.map (F.atMor i k f) (F.atMor j l g) := by
  unfold bip.map
  rw [F.atMor_lift, F.atMor_seq _ i, F.atMor_seq _ j, F.atMor_fst, F.atMor_snd]

def seqFrame (a : IsoA (G X') X'') : IsoA ((F.seq G) X) X'' :=
  (G.iso i).trans a

theorem seq_atMor (a : IsoA (G X') X'') (b : IsoA (G Y') Y'') (f : Mor X Y) :
    (F.seq G).atMor (F.seqFrame G i a) (F.seqFrame G j b) f =
      G.atMor a b (F.atMor i j f) := by
  simp [atMor, seqFrame, iso]


theorem eq_bipFrame (p : IsoA (F (bip X Y)) (bip X' Y'))
    (h₁ : F.atMor p i bip.fst = bip.fst)
    (h₂ : F.atMor p j bip.snd = bip.snd) :
    p = F.bipFrame i j := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [bipFrame_fst, (F.atMor_eq_iff ..).mp h₁]
  · rw [bipFrame_snd, (F.atMor_eq_iff ..).mp h₂]

theorem bipFrame_refl :
    F.bipFrame (.refl (F X)) (.refl (F Y)) = F.bipIso X Y := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [bipFrame_fst]; simp
  · rw [bipFrame_snd]; simp

theorem bipFrame_trans (a : IsoA X' Z') (b : IsoA Y' W') :
    (F.bipFrame i j).trans (bip.iso a b) = F.bipFrame (i.trans a) (j.trans b) := by
  apply F.eq_bipFrame
  · rw [F.atMor_trans, F.atMor_fst]
    simp [bip.iso]
  · rw [F.atMor_trans, F.atMor_snd]
    simp [bip.iso]

theorem seqFrame_bipFrame (a : IsoA (G X') X'') (b : IsoA (G Y') Y'') :
    F.seqFrame G (F.bipFrame i j) (G.bipFrame a b) =
      (F.seq G).bipFrame (F.seqFrame G i a) (F.seqFrame G j b) := by
  apply eq_bipFrame
  · rw [seq_atMor, atMor_fst, atMor_fst]
  · rw [seq_atMor, atMor_snd, atMor_snd]


theorem atMor_ai {F' : AF C D} (e : AI F' F) (f : Mor X Y) :
    F'.atMor ((e.app X).trans i) ((e.app Y).trans j) f = F.atMor i j f := by
  simp only [atMor, IsoA.trans_hom, IsoA.trans_inv, Mor.seq_assoc]
  rw [← Mor.seq_assoc (F'.map f), e.natural, Mor.seq_assoc (e.app X).hom, IsoA.inv_hom_seq]

theorem bipFrame_ai {F' : AF C D} (e : AI F' F) :
    (e.app _).trans (F.bipFrame i j) =
      F'.bipFrame ((e.app X).trans i) ((e.app Y).trans j) := by
  apply eq_bipFrame
  · rw [atMor_ai, atMor_fst]
  · rw [atMor_ai, atMor_snd]

end OAI.NumberTheory.Langlands.AF
