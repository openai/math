module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Adaptor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Strand
public import OAI.NumberTheory.Langlands.AF.SubVia
public import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-! An integral identification of a product inside a total object. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

structure Socket (A D X : R.Bundle) extends Adaptor (A.tensor D) X

namespace Socket

open CategoryTheory.Langlands

variable {A B D X Y : R.Bundle}
  (i : Socket A D X) (j : Socket B D Y)

def plain (A D : R.Bundle) : Socket A D (A.tensor D) := ⟨Adaptor.id _⟩

def pref (C : R.Bundle) : Socket (C.tensor A) D (C.tensor X) :=
  ⟨(Adaptor.assoc ..).trans ((Adaptor.id C).tensor i.toAdaptor)⟩

def rect (x : A.Cut) (y : D.Cut) : X.Cut := i.hom.push (Sb.tensor x y)

lemma pref_rect (C : R.Bundle) (c : C.Cut) (x y) :
    (i.pref C).rect (c.tensor x) y = c.tensor (i.rect x y) := by
  change ((tAssoc ..).hom ≫ₐ aid C.gen ⊗ₐ i.hom).push _ = _
  rw [Mor.seq_push,Sb.assoc_push_tensor,Sb.push_tensor,Mor.aid_push]
  rfl

abbrev Across (f : Mor A.gen B.gen) (g : Mor X.gen Y.gen) : Prop :=
  (tRight D.gen).Carries i.toIsoA j.toIsoA f g

lemma pref_across (f : Mor B.gen Y.gen) :
    (i.pref B).Across (i.pref Y) (f ⊗ₐ aid _) (f ⊗ₐ aid _) := by
  unfold Across AF.Carries
  change (f ⊗ₐ aid _) ⊗ₐ aid _ ≫ₐ (tAssoc ..).hom ≫ₐ aid _ ⊗ₐ i.hom =
    ((tAssoc ..).hom ≫ₐ aid _ ⊗ₐ i.hom) ≫ₐ _
  rw [← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc, Mor.seq_assoc]
  simp [tMap_seq_tMap]

variable [Coherent R]

def L : RankHom A.Cut X.Cut := i.rankHom.comp (ambL ..)
def Rr : RankHom D.Cut X.Cut := i.rankHom.comp (ambR ..)

lemma L_eq (x) : i.L x = i.rect x ⊤ :=
  congrArg i.hom.push (ambL_eq A D x)
lemma R_eq (y) : i.Rr y = i.rect ⊤ y :=
  congrArg i.hom.push (ambR_eq A D y)
lemma inf_L (x y) : i.L x ⊓ i.Rr y = i.rect x y := by
  change i.rankHom (ambL A D x) ⊓ i.rankHom (ambR A D y) = _
  rw [←map_inf,amb_inf]
  rfl

lemma pref_L (C : R.Bundle) (c : C.Cut) (x) :
    (i.pref C).L (c.tensor x) = c.tensor (i.L x) := by
  rw [L_eq,L_eq,pref_rect]

lemma rk_L (x) : rk (i.L x) = rk x * D.rank :=
  ((len _).sb_push_monic i.hom_monic _).trans (ext_rk ..)

variable {i j}

lemma Across.push {f g} (h : i.Across j f g) (x) :
    j.L (f.push x) = g.push (i.L x) := h.subVia_push (tRight_exact _) x

lemma Across.pull {f g} (h : i.Across j f g) (x) :
    i.L (f.pull x) = g.pull (j.L x) := h.subVia_pull (tRight_exact _) x

variable (i) (v : R.Place) (a b : ℝ)

def locL (x) := ((v.reduce a b).map i.lift.hom).push (v.lft a b A D x)

omit [Coherent R] in
lemma locL_mono : Monotone (i.locL v a b) :=
  fun _ _ h => Mor.push_mono _ (v.lft_mono _ _ _ _ h)

lemma spL (s : Specialization v) [s.Good] (x) :
    s.sp a b X (i.L x) = i.locL v a b (s.sp a b A x) := by
  rw [L_eq,rect,i.sp,s.sp_lft]
  rfl

variable {i}

omit [Coherent R] in
lemma Across.loc_push {f : Mor A.obj B.obj} {g : Mor X.obj Y.obj}
    (h : i.Across j (A.map B f) (X.map Y g)) (x) :
    j.locL v a b (((v.reduce a b).map f).push x) =
      ((v.reduce a b).map g).push (i.locL v a b x) := by
  have k : f ⊗ₐ aid D.obj ≫ₐ j.lift.hom = i.lift.hom ≫ₐ g := by
    apply (A.tensor D).map_injective Y
    rw [Bundle.map_seq,Bundle.map_seq _ (B.tensor D),Bundle.map_tensor, Bundle.map_aid,i.lifts,j.lifts]
    exact h
  unfold locL
  rw [←v.map_lft a b A D B D f (.refl _), ← Mor.seq_push, ← Mor.seq_push]
  erw [← (v.reduce a b).map_seq, k, AF.map_seq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Socket
