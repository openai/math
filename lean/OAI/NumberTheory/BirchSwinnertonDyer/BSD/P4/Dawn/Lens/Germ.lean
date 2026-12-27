module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Directed limits

Exterior pairings of diagram germs: when both variables preserve
the colimit in suitable cases, the diagonal term at infinity is
the colimit again. We only need preservation in the second variable
when the first is frozen sufficiently far out, and in the first
variable when the second is frozen at infinity (matching Day).

This file also gives a small calculus for passing pairing
compatibilities through such limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Lens

open CategoryTheory Limits Category Filter BSD.SharedCat

variable {I A B C : Type*} [Preorder I] [Category* A] [Category* B] [Category* C]

variable (I) in
structure Germ (X : A) where
  seq : I ⥤ A
  leg (i) : seq.obj i ⟶ X
  fac {i j} (f : i ⟶ j) : seq.map f ≫ leg j = leg i

namespace Germ

attribute [reassoc] fac

variable {X : A} {Y : B} {Z : C}
section
variable (x : Germ I X)

abbrev at' := x.seq.obj
abbrev map {i j} := fun f : i ⟶ j => x.seq.map f

abbrev cone : Cocone x.seq where
  pt := X
  ι :=
    { app := x.leg
      naturality := fun _ _ f => (x.fac f).trans (comp_id _).symm }

abbrev push (F : A ⥤ B) : Germ I (F.obj X) where
  seq := x.seq ⋙ F
  leg i := F.map (x.leg i)
  fac f := (F.map_comp ..).symm.trans (congrArg _ (x.fac f))

def Converges : Prop := Nonempty (IsColimit x.cone)

variable {x}

namespace Converges

variable {W : A} (h : x.Converges)
include h

def witness := h.some

lemma ext {f g : X ⟶ W} (k : ∀ i, x.leg i ≫ f = x.leg i ≫ g) : f=g :=
  h.witness.hom_ext k

lemma push (F : A ⥤ B) [PreservesColimit x.seq F] : (x.push F).Converges :=
  ⟨isColimitOfPreserves F h.witness⟩

variable [IsDirectedOrder I]

lemma ext_ge (l : I) {f g : X ⟶ W} (k : ∀ i, l ≤ i → x.leg i ≫ f = x.leg i ≫ g) : f=g := by
  refine h.ext (fun i => ?_)
  obtain ⟨j,ij,lj⟩ := exists_ge_ge i l
  rw [← x.fac (homOfLE ij), assoc, assoc, k j lj]

lemma desc_ge (l : I) (a : ∀ i, l ≤ i → (x.at' i ⟶ W))
    (w : ∀ ⦃i j⦄ (f : i ⟶ j) (hi : l ≤ i), x.map f ≫ a j (hi.trans f.le) = a i hi) :
    ∃ g, ∀ i hi, x.leg i ≫ g = a i hi := by
  have e (i) : ∃ b, ∀ ⦃j⦄ (f : i ⟶ j) hj, b = x.map f ≫ a j hj := by
    obtain ⟨j,ij,lj⟩ := exists_ge_ge i l
    refine ⟨x.map (homOfLE ij) ≫ a j lj, fun k _ hk => ?_⟩
    obtain ⟨m,jm,km⟩ := exists_ge_ge j k
    rw [← w (homOfLE jm) lj, ← w (homOfLE km) hk, ← x.seq.map_comp_assoc,
      ← x.seq.map_comp_assoc]
    rfl
  choose b hb using e
  let c : Cocone x.seq :=
    { pt := W
      ι :=
        { app := b
          naturality := by
            intro i j f
            obtain ⟨k,jk,lk⟩ := exists_ge_ge j l
            change x.seq.map f ≫ b j = b i ≫ 𝟙 W
            rw [hb j (homOfLE jk) lk, ← x.seq.map_comp_assoc, ← hb]
            exact (comp_id _).symm } }
  refine ⟨h.witness.desc c, fun i hi => (h.witness.fac c i).trans ?_⟩
  exact (hb i (𝟙 _) hi).trans (w _ hi)

end Converges
end

section
variable [Preadditive A] [Preadditive B] [Preadditive C]
  (F : BiAdd A B C) (x : Germ I X) (y : Germ I Y)

abbrev pair : Germ I (F.obj X Y) where
  seq :=
    { obj := fun i => F.obj (x.at' i) (y.at' i)
      map := fun f => F.map (x.map f) (y.map f)
      map_id := by simp [map]
      map_comp := by intros; simp [map,BiAdd.map_comp] }
  leg i := F.map (x.leg i) (y.leg i)
  fac f := by
    dsimp only
    rw [BiAdd.comp_map, fac, fac]

set_option backward.isDefEq.respectTransparency false in
lemma pair_converges [IsDirectedOrder I] [Nonempty I]
    (h : ∀ᶠ i in atTop, (y.push (F.left (x.at' i))).Converges)
    (k : (x.push (F.right Y)).Converges) :
    (pair F x y).Converges := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp h
  have e (s : Cocone (pair F x y).seq) :
      ∃ g : F.obj X Y ⟶ s.pt, ∀ i, F.map (x.leg i) (y.leg i) ≫ g = s.ι.app i := by
    have w {i j} (f : i ⟶ j) :
        F.map (x.map f) (y.map f) ≫ s.ι.app j = s.ι.app i := s.w f
    have r (i) (hi : l ≤ i) :
        ∃ a : F.obj (x.at' i) Y ⟶ s.pt, ∀ j (h : i ≤ j),
          F.map (𝟙 _) (y.leg j) ≫ a =
            F.map (x.map (homOfLE h)) (𝟙 _) ≫ s.ι.app j := by
      refine (hl i hi).desc_ge i _ ?_
      intro j j' f hj
      change F.map (𝟙 _) (y.map f) ≫ _ = _
      rw [BiAdd.comp_map_assoc, id_comp, comp_id, ← w f, BiAdd.comp_map_assoc,
        id_comp, ← x.seq.map_comp]
      rfl
    choose a ha using r
    have wa {i j} (f : i ⟶ j) (hi : l ≤ i) :
        F.map (x.map f) (𝟙 Y) ≫ a j (hi.trans f.le) = a i hi := by
      refine (hl i hi).ext_ge j ?_
      intro j' hj
      change F.map (𝟙 _) (y.leg j') ≫ _ = F.map (𝟙 _) (y.leg j') ≫ _
      rw [BiAdd.comp_map_assoc, id_comp, comp_id, ha i hi j' (f.le.trans hj)]
      rw [← comp_id (x.map f), ← id_comp (y.leg j'), ← BiAdd.comp_map_assoc,
        ha j _ j' hj, BiAdd.comp_map_assoc, id_comp, ← x.seq.map_comp]
      rfl
    obtain ⟨g,hg⟩ := k.desc_ge l a @wa
    change ∀ i hi, F.map (x.leg i) (𝟙 Y) ≫ g = a i hi at hg
    have hj (j) (hi : l ≤ j) : F.map (x.leg j) (y.leg j) ≫ g = s.ι.app j := by
      rw [← id_comp (x.leg j), ← comp_id (y.leg j), ← BiAdd.comp_map_assoc,
        hg j hi, ha j hi j le_rfl]
      simp [map]
    refine ⟨g, fun i => ?_⟩
    obtain ⟨j,ij,lj⟩ := exists_ge_ge i l
    rw [← w (homOfLE ij), ← hj j lj, BiAdd.comp_map_assoc, x.fac, y.fac]
  choose g hg using e
  refine ⟨.mk g hg (fun s m hm => k.ext_ge l (fun i hi => (hl i hi).ext_ge i ?_))⟩
  intro j ij
  change F.map (𝟙 _) (y.leg j) ≫ F.map (x.leg i) (𝟙 _) ≫ _ =
    F.map (𝟙 _) (y.leg j) ≫ F.map (x.leg i) (𝟙 _) ≫ _
  simp only [BiAdd.comp_map_assoc, id_comp, comp_id]
  rw [← x.fac (homOfLE ij), ← id_comp (y.leg j), ← BiAdd.comp_map_assoc,
    ← BiAdd.comp_map_assoc, hg]
  exact _ ≫= hm j

end


variable {X' X'' : A} {Y' : B} {i : I}

def Goes (x : Germ I X) (x' : Germ I X') (i : I)
    (a : x.at' i ⟶ x'.at' i) (f : X ⟶ X') : Prop :=
  x.leg i ≫ f = a ≫ x'.leg i

variable {x : Germ I X} {y : Germ I Y}
  {x' : Germ I X'} {x'' : Germ I X''} {y' : Germ I Y'}
  {a : x.at' i ⟶ x'.at' i} {b : y.at' i ⟶ y'.at' i} {f : X ⟶ X'} {g : Y ⟶ Y'}

lemma goes_id (x : Germ I X) (i) : Goes x x i (𝟙 _) (𝟙 _) :=
  (comp_id _).trans (id_comp _).symm

namespace Goes

@[reassoc]
lemma eq (h : Goes x x' i a f) : x.leg i ≫ f = a ≫ x'.leg i := h

lemma comp (h : Goes x x' i a f) {c d} (k : Goes x' x'' i c d) :
    Goes x x'' i (a ≫ c) (f ≫ d) := by
  rw [Goes, h.eq_assoc, k.eq, assoc]

lemma inv {e : x.at' i ≅ x'.at' i} {r : X ≅ X'} (h : Goes x x' i e.hom r.hom) :
    Goes x' x i e.inv r.inv := by
  rw [Goes, ← cancel_epi e.hom, ← assoc, ← h.eq, assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, comp_id]

lemma push (h : Goes x x' i a f) (F : A ⥤ B) :
    Goes (x.push F) (x'.push F) i (F.map a) (F.map f) := by
  exact (F.map_comp ..).symm.trans ((congrArg F.map h.eq).trans (F.map_comp ..))

lemma pair [Preadditive A] [Preadditive B] [Preadditive C]
    (F : BiAdd A B C) (h : Goes x x' i a f) (k : Goes y y' i b g) :
    Goes (pair F x y) (pair F x' y') i (F.map a b) (F.map f g) := by
  change F.map _ _ ≫ _ = _ ≫ F.map _ _
  rw [BiAdd.comp_map, BiAdd.comp_map, h.eq, k.eq]

end Goes

namespace Converges

variable (h : x.Converges) (k : x'.Converges)

def iso (e : x.seq ≅ x'.seq) : X ≅ X' :=
  h.witness.coconePointsIsoOfNatIso k.witness e

lemma goes (e : x.seq ≅ x'.seq) (i) :
    Goes x x' i (e.hom.app i) (h.iso k e).hom :=
  h.witness.ι_map x'.cone e.hom i

include h

lemma agree {r s : X ⟶ X'}
    (p : ∀ i, ∃ a, Goes x x' i a r ∧ Goes x x' i a s) : r = s :=
  h.ext fun i => by obtain ⟨_,l,r⟩ := p i; rw [l.eq,r.eq]

/-- Compare two iso-producing routes by their agreement at late stages.
Only target convergence needed. -/
lemma agree_inv [IsDirectedOrder I] [Nonempty I] (f g : X' ⟶ X) [IsIso f] [IsIso g]
    (p : ∀ᶠ i in atTop, ∃ a, IsIso a ∧ Goes x' x i a f ∧ Goes x' x i a g) :
    f = g := by
  obtain ⟨j,t⟩ := eventually_atTop.mp p
  have hh : CategoryTheory.inv f = CategoryTheory.inv g := h.ext_ge j (by
    intro i hi
    obtain ⟨a,_,l,r⟩ := t i hi
    exact (Goes.inv (e := asIso a) (r := asIso f) l).eq.trans
      (Goes.inv (e := asIso a) (r := asIso g) r).eq.symm)
  rw [← cancel_mono (inv f), IsIso.hom_inv_id, hh, IsIso.hom_inv_id]

end Converges
end Germ
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Lens
