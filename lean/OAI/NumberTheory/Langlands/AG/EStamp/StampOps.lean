module

public import OAI.NumberTheory.Langlands.AG.EStamp
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
public import OAI.NumberTheory.Langlands.AG.QIdeal.Zeros
public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.FlatDefs

/-! # Products of equivariant stamps and their cuts -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EStamp
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} (m : GD.Map H G f)
  (s t : EStamp G)

abbrev ideal : QIdeal X := s.stamp.ideal

def supp : Set X.Pt := s.ideal.goodᶜ

def mul : EStamp G where
  L := s.L.mul t.L
  e := EQC.tensorHom s.e t.e ≫ (EQC.tensorLid _).hom

@[simp] lemma mul_stamp : (s.mul t).stamp = s.stamp.mul t.stamp := rfl

@[simp] lemma mul_L : (s.mul t).L = s.L.mul t.L := rfl

@[simp] lemma mul_ideal : (s.mul t).ideal = s.ideal * t.ideal :=
  s.stamp.ideal_mul t.stamp

@[simp] lemma mul_supp : (s.mul t).supp = s.supp ∪ t.supp := by
  simp [supp,Set.compl_inter]

@[simp] lemma pull_mul : (s.mul t).pull m = (s.pull m).mul (t.pull m) := rfl

@[simp] lemma pull_ideal : (s.pull m).ideal = s.ideal.pull f := rfl

@[simp] lemma pull_supp : (s.pull m).supp = ptMap f ⁻¹' s.supp := by
  simp [supp]

lemma closed_supp : IsClosed s.supp := s.ideal.isOpen_good.isClosed_compl


/-- Cut by the stamp; with scheme-theoretic structure, possibly nonreduced. -/
abbrev cut : Space k := s.ideal.zeros.space

abbrev inc : s.cut ⟶ X := s.ideal.zeros.ι

abbrev cutGD : GD s.cut := G.restrict s.inc

abbrev incGD : GD.Map s.cutGD G s.inc := G.restrictMap s.inc

def cutBase : (s.pull m).cut ⟶ s.cut := s.ideal.zeros.preimageMap f

lemma pb : IsPullback (s.cutBase m) (s.pull m).inc s.inc f :=
  (s.ideal.zeros.isPullback_preimage f).flip

def cutBaseGD : GD.Map (s.pull m).cutGD s.cutGD (s.cutBase m) :=
  ((s.pull m).incGD.trans m).lift _ rfl

variable {s t}

def cutSlice (h : t.ideal ≤ s.ideal) : s.cut ⟶ t.cut :=
  s.ideal.zeros.restrict _ (𝟙 _) (fun e => QIdeal.zeros_anti h e)

lemma cutSlice_inc (h : t.ideal ≤ s.ideal) : cutSlice h ≫ t.inc = s.inc := rfl

def cutSliceGD (h : t.ideal ≤ s.ideal) : GD.Map s.cutGD t.cutGD (cutSlice h) :=
  s.incGD.lift _ rfl

variable (s t)

lemma mul_le_left : (s.mul t).ideal ≤ s.ideal := by
  rw [mul_ideal]; intro _ x; rw [QIdeal.val_mul]; exact Ideal.mul_le_left

lemma mul_le_right : (s.mul t).ideal ≤ t.ideal := by
  rw [mul_ideal,mul_comm, ← mul_ideal]; exact t.mul_le_left s


/-- Isomorphic as stamps. -/
def Same : Prop := ∃ i : s.L.sheaf ≅ t.L.sheaf, i.hom ≫ t.e = s.e

lemma Same.refl : s.Same s := ⟨.refl _,rfl⟩

variable {s t}

lemma Same.symm : s.Same t → t.Same s
  | ⟨i,e⟩ => ⟨i.symm,by simp [← e]⟩

lemma Same.trans {u} : s.Same t → t.Same u → s.Same u
  | ⟨i,e⟩, ⟨j,r⟩ => ⟨i.trans j,by simp [e,r]⟩

lemma Same.pull : s.Same t → (s.pull m).Same (t.pull m)
  | ⟨i,e⟩ => ⟨(EQC.pull m).mapIso i, congrArg (EQC.pull m).map e⟩

lemma Same.ideal_le : s.Same t → s.ideal ≤ t.ideal := by
  rintro ⟨i,e⟩ _ x _ ⟨v,rfl⟩
  exact ⟨_,congrArg (fun u => (EQC.Hom.hom u).app x v) e⟩

lemma Same.ideal (h : s.Same t) : s.ideal = t.ideal :=
  h.ideal_le.antisymm h.symm.ideal_le

lemma Same.supp (h : s.Same t) : s.supp = t.supp := by simp [EStamp.supp,h.ideal]


variable (s) {A : CommAlgCat.{0} k} (x : X A)

/-- The stamp stays Cartier at a point (the line embeds into `A`). -/
def SharpAt := Function.Injective (s.e.hom.app x)

/-- Cartier test by flat points. -/
def Sharp := ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) → s.SharpAt x

end OAI.NumberTheory.Langlands.AG.EStamp
