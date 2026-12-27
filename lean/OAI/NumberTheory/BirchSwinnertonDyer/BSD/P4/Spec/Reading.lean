module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex

/-! # Equivalence of paired-complex data and their realizations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open P3

section
variable {A : Type 1} [LargeCategory A] [Preadditive A]

/-- Repackage an internal pair for the specification. -/
@[instance_reducible]
def promoteB (Q : Paired.Pair A ℤ) : BPair A where
  R := Q.R
  a := Q.blocks.a
  b := Q.blocks.b
  c := Q.blocks.c
  p := Q.blocks.p
  aa := Q.isDiff.aa
  ab := Q.isDiff.ab
  pa := Q.isDiff.pa
  pb := Q.isDiff.pb

/-- Inverse operation; the two round trips are definitional identities. -/
@[instance_reducible]
def recoverB (Q : BPair A) : Paired.Pair A ℤ where
  R := Q.R
  blocks := ⟨Q.a,Q.b,Q.c,Q.p⟩
  isDiff := ⟨Q.aa,Q.ab,Q.pa,Q.pb⟩

variable {C : Type 1} [LargeCategory C] [Abelian C]

private lemma chartFormula (q : Paired.Pair C ℤ) (i m n : ℤ)
    (hm : m = i) (hn : n = i+1) :
    eqToHom (congrArg (fun j => q.R j ⊞ q.R (i+1)) hm.symm) ≫
      q.blocks.block' (congrArg (· + 1) hm) hn.symm rfl (BinSum.std ..) (BinSum.std ..) ≫
      eqToHom (congrArg (fun j => q.R j ⊞ q.R (i+1+1)) hn) =
      biprod.desc
        (biprod.lift (q.blocks.a i) (q.blocks.b i))
        (biprod.lift (q.blocks.p (i+1)) (q.blocks.c (i+1))) := by
  subst m n
  rw [eqToHom_refl,Category.id_comp,eqToHom_refl,Category.comp_id,Paired.Blocks.block'_rfl]
  rw [Paired.Blocks.block,BinSum.mat',BinSum.std_desc,BinSum.std_lift,BinSum.std_lift]

variable {H : A ⥤ C} [H.Additive]

@[instance_reducible]
def readingB (Q : BPair A) (H : A ⥤ C) [H.Additive] : Q.Reading H where
  chain := ((recoverB Q).map H).complex
  chart i := eqToIso (congrArg (fun j => H.obj (Q.R j) ⊞ H.obj (Q.R (i+1))) (add_sub_cancel_right i 1))
  block i := by
    rw [Paired.Pair.complex_d]
    exact chartFormula ((recoverB Q).map H) i _ _ (add_sub_cancel_right ..)
      (add_sub_cancel_right ..)

private lemma shift_exists {α : ℤ → Type*} (f : ∀ i, α (i+1)) :
    ∃ g : ∀ i, α i, ∀ i, g (i+1) = f i := by
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  refine ⟨fun j => cast (congrArg α (e.apply_symm_apply j)) (f (e.symm j)), ?_⟩
  intro i
  have aux : ∀ j, j = i → ∀ h : α (j+1) = α (i+1), cast h (f j) = f i := by
    rintro _ rfl _
    rfl
  exact aux _ (e.symm_apply_apply i) _

/-- Any two readings are isomorphic. -/
lemma readingB_iso {Q : BPair A} (r s : Q.Reading H) : Nonempty (r.chain ≅ s.chain) := by
  obtain ⟨f,hf⟩ := shift_exists (α := fun i => r.chain.X i ≅ s.chain.X i) fun i =>
    r.chart i ≪≫ (s.chart i).symm
  refine ⟨HomologicalComplex.Hom.isoOfComponents f ?_⟩
  rintro j _ rfl
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  rw [hf,hf]
  rw [← cancel_epi (r.chart i).inv, ← cancel_mono (s.chart (i+1)).hom]
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id,r.block,s.block]

end

variable {P : BSDSpec.Laurent.Plaza} {L : BSDSpec.Laurent.Alphabet P} {B : Board L ℂ}

@[instance_reducible]
def promote (D : Dock B) (Q : Paired.Pair D.Obj ℤ) : Pair D := ⟨promoteB Q⟩

variable {D : Dock B}

@[instance_reducible]
def recover (Q : Pair D) : Paired.Pair D.Obj ℤ :=
  recoverB Q.toBPair

variable {C : Type 1} [LargeCategory C] [Abelian C] {H : D.Obj ⥤ C} [H.Additive]

@[instance_reducible]
def reading (Q : Pair D) (H : D.Obj ⥤ C) [H.Additive] : Q.Reading H :=
  readingB Q.toBPair H

lemma reading_iso {Q : Pair D} (r s : Q.Reading H) : Nonempty (r.chain ≅ s.chain) :=
  readingB_iso r s

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
