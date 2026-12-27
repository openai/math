module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ComplexY
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldAdd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Subdivision.SubdivLimit

/-!
# Splitting on an omitted axis

If a sheet splits along an axis, stars, faces and complexes avoiding
this axis split as direct sums.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Box.IsSum

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}
  {f : X ⟶ Z} {g : Y ⟶ Z}

abbrev isSumData (h : IsSum f g) : BinSum X Y where
  pt := Z
  inl := f
  inr := g
  fst := h.fst
  snd := h.choose_spec.choose
  inl_fst := h.left_fst
  inr_fst := h.right_fst
  inl_snd := h.choose_spec.choose_spec.2.1
  inr_snd := h.choose_spec.choose_spec.2.2.2.1
  total := h.choose_spec.choose_spec.2.2.2.2

lemma of_binSum (p : BinSum X Y) : IsSum p.inl p.inr :=
  ⟨p.fst,p.snd,p.inl_fst,p.inl_snd,p.inr_fst,p.inr_snd,p.total⟩

lemma isIso_desc (h : IsSum f g) (p : BinSum X Y) : IsIso (p.desc f g) := by
  let q := h.isSumData
  show IsIso (p.desc q.inl q.inr)
  exact ⟨q.desc p.inl p.inr, p.hom_ext' (by simp) (by simp), q.hom_ext' (by simp) (by simp)⟩

lemma of_isIso_desc (p : BinSum X Y) (h : IsIso (p.desc f g)) : IsSum f g := by
  have : IsSum (p.inl ≫ p.desc f g) (p.inr ≫ p.desc f g) :=
    of_binSum (p.changePt (asIso (p.desc f g)))
  simpa using this

lemma of_retract {X' Y' Z' : C} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (p : Retract X X') (q : Retract Y Y') (r : Retract Z Z')
    (hf : p.Comm r f f') (hg : q.Comm r g g') (h : IsSum f' g') :
    IsSum f g := by
  obtain ⟨u,v,fu,fv,gu,gv,e⟩ := h
  refine ⟨r.i ≫ u ≫ p.r, r.i ≫ v ≫ q.r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf.i_assoc, ← Category.assoc f', fu, Category.id_comp, p.retract]
  · rw [← hf.i_assoc, ← Category.assoc f', fv, zero_comp, comp_zero]
  · rw [← hg.i_assoc, ← Category.assoc g', gu, zero_comp, comp_zero]
  · rw [← hg.i_assoc, ← Category.assoc g', gv, Category.id_comp, q.retract]
  · simp only [Category.assoc]
    rw [← hf.r, ← hg.r, ← Preadditive.comp_add, ← Category.assoc u, ← Category.assoc v,
      ← Preadditive.add_comp, e, Category.id_comp, r.retract]

lemma post_iff {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (p : BinSum X Y) :
    IsSum (F.map f) (F.map g) ↔ IsIso (F.map (p.desc f g)) := by
  rw [BinSum.image_desc]
  exact ⟨fun h => h.isIso_desc _, fun h => of_isIso_desc _ h⟩

end BSD.P2.Box.IsSum

namespace BSD.P2.Box.IsSum

open _root_.CategoryTheory CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian D]
  {X Y Z : C ⥤ D} {f : X ⟶ Z} {g : Y ⟶ Z}

lemma app_iff (p : BinSum X Y) (a : C) :
    IsSum (f.app a) (g.app a) ↔ IsIso ((p.desc f g).app a) :=
  post_iff ((evaluation _ _).obj a) p

lemma of_app (h : ∀ a, IsSum (f.app a) (g.app a)) :
    IsSum f g :=
  of_isIso_desc (BinSum.std X Y)
    ((NatTrans.isIso_iff_isIso_app _).mpr fun a => (app_iff _ a).mp (h a))

end BSD.P2.Box.IsSum

namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits P2.Box SharedCat Stars

namespace Fold

variable {n : Node} {live : Set ℝ}
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasLimitsOfSize.{0,0} D]
variable {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
  {X Y Z : n.Site live ⥤ C}
  (A : Fold F X) (B : Fold F Y) (E : Fold F Z)

lemma isSum (hX : Subdivision X) (hY : Subdivision Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) (s : Finset ℝ)
    (h : ∀ a, a.val.face = s → IsSum (f.app a) (g.app a)) :
    IsSum ((A.map E le_rfl f).app s) ((B.map E le_rfl g).app s) := by
  let p := BinSum.std X Y
  have hs : Subdivision p.pt :=
    (hX.prod hY).transport (biprod.isoProd X Y).symm
  let T := Fold.choose (hs.post F)
  refine (IsSum.app_iff (A.binary B p T) s).mpr ?_
  rw [← go_binaryDesc A B E p T f g]
  exact T.map_isIso E le_rfl _ s fun a e => (IsSum.app_iff p a).mp (h a e)

end Fold

lemma faceCochain_isSum {C : Type*} [Category* C] [Abelian C] [HasFiniteBiproducts C]
    {ι : Type*} [LinearOrder ι]
    {X Y Z : Finset ι ⥤ C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (J : Finset ι) (d : ℤ)
    (h : ∀ s : Faces J, IsSum (f.app s.val) (g.app s.val)) :
    IsSum ((faceCochain d J).map f) ((faceCochain d J).map g) :=
  (IsSum.post_iff (faceCochain d J) (BinSum.std X Y)).mpr
    (faceCochain.isIso_map _ _ _ fun s => (IsSum.app_iff _ _).mp (h s))

namespace Sheet.Split

variable {C : P4.Context} {D E F : Sheet C} {i : ℝ}

section
variable {n : Node} (h : Sheet.Split i D E F) (X : Station n)

lemma system (a : Wheel C n) (hi : i ∉ a.val.face) :
    IsSum ((X.systemInc h.left).app a) ((X.systemInc h.right).app a) :=
  .of_retract _ _ _
    (X.transport.flow_comm (Sheet.flow h.left le_rfl) a)
    (X.transport.flow_comm (Sheet.flow h.right le_rfl) a)
    (h.V a hi X.A)

lemma faces (s : Finset ℝ) (hi : i ∉ s) :
    IsSum ((X.faceInc h.left).app s) ((X.faceInc h.right).app s) :=
  (X.fold E).isSum (X.fold F) (X.fold D)
    (X.subdivision E) (X.subdivision F)
    (X.systemInc h.left) (X.systemInc h.right) s
    fun a e => h.system X a (e.symm ▸ hi)

lemma complex (J : Finset ℝ) (hi : i ∉ J) :
    IsSum (X.complexInc h.left J) (X.complexInc h.right J) :=
  faceCochain_isSum (X.faceInc h.left) (X.faceInc h.right) J (-1)
    fun s => h.faces X s.val (fun e => hi (s.property.1 e))

end

section
variable {S : Finset Nat.Primes} (h : Sheet.Split i D E F) (X : Station (Node.glob S))

lemma systemY (a : Wheel C (Node.glob S)) (hi : i ∉ a.val.face) :
    IsSum ((X.systemIncY h.left).app a) ((X.systemIncY h.right).app a) :=
  .of_retract _ _ _
    (X.transport.flow_comm (Sheet.flowY h.left S) a)
    (X.transport.flow_comm (Sheet.flowY h.right S) a)
    (h.Y a hi X.A)

lemma facesY (s : Finset ℝ) (hi : i ∉ s) :
    IsSum ((X.faceIncY h.left).app s) ((X.faceIncY h.right).app s) :=
  (X.foldY E).isSum (X.foldY F) (X.foldY D)
    (X.subdivisionY E) (X.subdivisionY F)
    (X.systemIncY h.left) (X.systemIncY h.right) s
    fun a e => h.systemY X a (e.symm ▸ hi)

lemma complexY (J : Finset ℝ) (hi : i ∉ J) :
    IsSum (X.complexIncY h.left J) (X.complexIncY h.right J) :=
  faceCochain_isSum (X.faceIncY h.left) (X.faceIncY h.right) J (-1)
    fun s => h.facesY X s.val (fun e => hi (s.property.1 e))

end

end Sheet.Split
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
