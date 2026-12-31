module

public import OAI.CategoryTheory.Langlands.TensorTransfer.DraftLift.TransferLift
public import OAI.NumberTheory.Langlands.AF.Lift
public import OAI.NumberTheory.Langlands.BiATBasic
public import OAI.NumberTheory.Langlands.ATBasic

import OAI.NumberTheory.Langlands.BiAF.BiPre
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.NaturalBi

/-!
# Seed transformations for tensor transfer

Given the multiplication upstairs compatible downstairs, to get the
coherence isomorphisms etc. it suffices to extend certain natural isomorphisms
(`...`Seed) of 1- to 3-variable functors from the generators.
This caters for different extension criteria (e.g. also need compatibility
with cylinders).
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.TensorTransfer

open NumberTheory.Langlands

open scoped Ac

section

variable {C D E : Ac} {i : AF C D}

def Ext {S T : AF D E} (e : AI (i.seq S) (i.seq T)) : Prop :=
  ∃ h : AI S T, ∀ x, h.app (i x) = e.app x

def Ext₂ {S T : BiAF D D E} (e : BiAI (S.pre i i) (T.pre i i)) : Prop :=
  ∃ h : BiAI S T, ∀ x y, h.app (i x) (i y) = e.app x y

def Ext₃ {S T : AF.Triple D D D E} (e : S.On T i i i) : Prop :=
  ∃ h : S.On T (.id D) (.id D) (.id D), ∀ x y z, h.app (i x) (i y) (i z) = e.app x y z

@[instance_reducible] def graft (m n : BiAF D D D) : AF.Triple D D D D where
  obj X Y Z := n (m X Y) Z
  map f g h := n.map (m.map f g) h
  map_aid _ _ _ := by simp
  map_seq _ _ _ _ _ _ := by rw [m.map_seq, n.map_seq]
  add1 _ _ _ _ := by rw [m.add_map, n.add_map]
  add2 _ _ _ _ := by rw [m.map_add, n.add_map]
  add3 _ _ _ _ := n.map_add ..

theorem graft_sections {P : AF D D → Prop}
    (seq : ∀ {F G}, P F → P G → P (F.seq G)) {m n : BiAF D D D}
    (ml : ∀ X, P (m.left X)) (mr : ∀ X, P (m.right X))
    (nl : ∀ X, P (n.left X)) (nr : ∀ X, P (n.right X)) :
    (graft m n).Sections P P P := by
  refine ⟨fun y z => seq (mr y) (nr z), fun z x => seq (ml x) (nr z), fun x y => ?_⟩
  have h : (graft m n).rotate.rotate.focus x y = n.left (m x y) := by
    dsimp [graft, AF.Triple.rotate, AF.Triple.focus, BiAF.left]
    congr 1
    funext _ _ f
    rw [m.map_aid]
  rw [h]
  exact nl _

section

variable {m n : BiAF D D D} {s t : BiAF C C C}
  (a : BiAI (m.pre i i) (s.post i)) (b : BiAI (n.pre i i) (t.post i))

def graftIso (x y z : C) :
    IsoA (n (m (i x) (i y)) (i z)) (i (t (s x y) z)) :=
  (n.iso (a.app x y) (.refl _)).trans (b.app _ _)

theorem graft_nat {x x' y y' z z'} (f : Mor x x') (g : Mor y y') (h : Mor z z') :
    n.map (m.map (i.map f) (i.map g)) (i.map h) ≫ₐ (graftIso a b x' y' z').hom =
      (graftIso a b x y z).hom ≫ₐ i.map (t.map (s.map f g) h) := by
  have l : _ ≫ₐ _ = (a.app x y).hom ≫ₐ i.map (s.map f g) := a.natural f g
  have r : _ ≫ₐ _ = (b.app _ _).hom ≫ₐ i.map (t.map (s.map f g) h) :=
    b.natural (s.map f g) h
  dsimp only [graftIso, IsoA.trans, BiAF.iso, IsoA.refl]
  dsimp only [BiAF.pre] at l r
  rw [Mor.seq_assoc, ← r, ← Mor.seq_assoc, ← n.map_seq, l, Mor.seq_aid,
    ← Mor.seq_assoc _ _ (b.app ..).hom, ← n.map_seq, Mor.aid_seq]

def uSeed (unit : C) (l : AI (s.left unit) (.id C)) :
    AI (i.seq (m.left (i unit))) (i.seq (.id D)) :=
  AI.trans (G := (s.left unit).seq i)
    ⟨a.app unit, fun f => by simpa [BiAF.pre] using! a.natural (aid unit) f⟩ (l.post i)

end

variable [Tensor C]

section

variable {m : BiAF D D D} (a : BiAI (m.pre i i) ((tensorBi C).post i))

def braidSeed : BiAI (m.pre i i) (m.flip.pre i i) :=
  let c : BiAI (tensorBi C) (tensorBi C).flip := ⟨tBraid, tBraid_nat⟩
  a.trans ((c.post i).trans a.flip.symm)

def lSeed : AI (i.seq (m.left (i (tUnit C)))) (i.seq (.id D)) :=
  uSeed a (tUnit C) ⟨tLUnit, tLUnit_nat⟩

def rSeed : AI (i.seq (m.right (i (tUnit C)))) (i.seq (.id D)) :=
  uSeed (m := m.flip) (s := (tensorBi C).flip) a.flip (tUnit C) ⟨tRUnit, tRUnit_nat⟩

def assocSeed : (graft m m).On (graft m m.flip).rotate.rotate i i i :=
  let b : BiAI (m.flip.pre i i) ((tensorBi C).flip.post i) := a.flip
  {
    app := fun x y z => (graftIso a a x y z).trans
      ((i.iso (tAssoc x y z)).trans (graftIso a b y z x).symm)
    natural := by
      intro x x' y y' z z' f g h
      apply (graftIso a b y' z' x').hom_isIso.cancel_right.mp
      dsimp only [graft, AF.Triple.rotate, IsoA.trans, IsoA.symm, AF.iso]
      simp only [Mor.seq_assoc, graft_nat a b, IsoA.inv_hom, Mor.seq_aid, IsoA.inv_hom_seq]
      rw [← Mor.seq_assoc, graft_nat, Mor.seq_assoc, ← i.map_seq, ← i.map_seq]
      exact congrArg (fun k => _ ≫ₐ i.map k) (tAssoc_nat f g h)
  }

theorem exists_draft (h₁ : Ext₃ (assocSeed a)) (h₂ : Ext₂ (braidSeed a))
    (h₃ : Ext (lSeed a)) (h₄ : Ext (rSeed a)) : Nonempty (Draft a) := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨c, hc⟩ := h₂
  obtain ⟨l, hl⟩ := h₃
  obtain ⟨r, hr⟩ := h₄
  refine ⟨⟨u.app, u.natural⟩, c, _, .refl _, l, r, ?_, ?_, ?_, ?_⟩
  · intro x y z
    let b : BiAI (m.flip.pre i i) ((tensorBi C).flip.post i) := a.flip
    change _ = (u.app _ _ _).hom ≫ₐ (graftIso a b y z x).hom
    rw [hu]
    dsimp only [assocSeed, IsoA.trans, IsoA.symm]
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, ← Mor.seq_assoc]
    rfl
  · intro x y
    rw [hc]
    change _ = (_ ≫ₐ _ ≫ₐ (a.app y x).inv) ≫ₐ (a.app y x).hom
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rfl
  · intro x
    rw [hl]
    dsimp only [IsoA.refl]
    rw [m.map_aid, Mor.aid_seq]
    rfl
  · intro x
    rw [hr]
    dsimp only [IsoA.refl]
    rw [m.map_aid, Mor.aid_seq]
    rfl

end

variable [Tensor D] [Tensor E] (i : TFun C D) (F : TFun C E)
  {G : AF D E} (e : AI (i.toAF.seq G) F.toAF)

def mulSeed :
    BiAI (((tensorBi E).pre G G).pre i.toAF i.toAF)
      (((tensorBi D).post G).pre i.toAF i.toAF) :=
  (((tensorBi E).preAI e e).trans (mulBi F)).trans
    (((mulBi i).post G).trans ((tensorBi C).postAI e)).symm

theorem exists_draftLift (h : Ext₂ (mulSeed i F e)) : Nonempty (DraftLift i F e) := by
  obtain ⟨m, hm⟩ := h
  let u := (G.iso i.unit).trans (e.app _)
  refine ⟨m, F.unit.trans u.symm, ?_, ?_⟩
  · intro x y
    rw [hm]
    let v := (G.iso (i.mul x y)).trans (e.app _)
    change (_ ≫ₐ v.inv) ≫ₐ v.hom = _
    rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rfl
  · change (_ ≫ₐ u.inv) ≫ₐ u.hom = _
    rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

end

theorem lift₂ {C D E : Ac} {i : AF C D} {P : AF D E → Prop} (h : i.ExtendsNaturals P)
    {S T : BiAF D D E} (e : BiAI (S.pre i i) (T.pre i i))
    (sl : ∀ X, P (S.left X)) (sr : ∀ X, P (S.right X))
    (tl : ∀ X, P (T.left X)) (tr : ∀ X, P (T.right X)) :
    Ext₂ e := by
  obtain ⟨b, hb⟩ := h.lift_bi_iso (F := S.pre (.id D) i) (G := T.pre (.id D) i)
    (fun x => by rw [S.pre_right]; exact sr _) (fun x => by rw [T.pre_right]; exact tr _) e
  obtain ⟨c, hc⟩ := h.lift_bi_iso (F := S.flip) (G := T.flip) sl tl b.flip
  exact ⟨c.flip, fun x y => (hc y _).trans (hb x y)⟩

end OAI.CategoryTheory.Langlands.TensorTransfer
