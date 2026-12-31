module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam

/-!
# Permanence properties of DK acyclicity
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam

open CategoryTheory Riemann

variable {Ω : Type} [Field Ω] {R : Subring Ω} {A B C : Beam R}

lemma transfer (f : A.Hom B) (root : (f.app (root R)).QI) (tot : f.lim.total.QI)
    (a : A.dk.QI) : B.dk.QI := by
  apply root.of_comp'
  have e : B.dk.comp (f.app _) = f.lim.total.comp A.dk := by
    ext i x; exact (f.lim_dk ..).symm
  rw [e]
  exact tot.comp a

variable (f : A.Hom B) (g : B.Hom C)
  (h : ∀ D, Cx.SES (f.app D) (g.app D))
include h

lemma lim_ses (n) : Cx.SES (f.lim.hom n) (g.lim.hom n) := by
  intro j
  have p (s) : Cx.SES ((f.simplex s).hom n) ((g.simplex s).hom n) :=
    Cx.Pi.ses (fun _ ↦ h _)
  have a := A.stream.colim n j
  have b := B.stream.colim n j
  have c := C.stream.colim n j
  exact ⟨a.injective b _ _ (fun _ _ _ _ ↦ funext (fun _ ↦ f.comm ..))
      (fun s ↦ f.lim_ι s n j) (fun s ↦ (p s j).inj),
    a.exact b c _ _ _ _ (fun _ _ _ _ ↦ funext (fun _ ↦ g.comm ..))
      (fun s ↦ f.lim_ι s n j) (fun s ↦ g.lim_ι s n j) (fun s ↦ (p s j).exact),
    c.surjective _ _ (fun s ↦ g.lim_ι s n j) (fun s ↦ (p s j).surj)⟩

lemma extension (a : A.dk.QI) (c : C.dk.QI) : B.dk.QI := by
  have l : Cx.SES f.lim.total g.lim.total :=
    Bix.total_ses (fun _ ↦ lim_ses f g h _)
  rw [Cx.Hom.qi_iff] at *
  exact fun n ↦ (h _).gap l f.lim_dk g.lim_dk (a n) (c n)

omit h

lemma of_simplex (A : Beam R) (h : ∀ s, (A.simplex s).aug.QI) : A.dk.QI := by
  refine Cx.Hom.QI.comp ?_ (Cx.Hom.qi_of_bijective _ A.first_bijective)
  exact (A.stream.colim 0).qi A.stream.colim_tot _ (fun s ↦ (A.simplex s).aug)
    (fun _ _ g ↦ (A.stream.r g).total_aug)
    (fun s _ _ ↦ ((A.stream.ι s).total_aug ..).symm) h

variable (R) (X : Cx)

@[instance_reducible]
def constant : Beam R where
  c _ := X
  r _ := X.id
  r_id _ _ _ := rfl
  r_r _ _ _ _ := rfl

def extra (s) (a : Sign s) (j) :
    (((constant R X).simplex s).row j).Extra where
  h _ := .mk' (fun x w => x (w.cons a)) (fun _ _ => rfl)
  left n x := by
    funext w
    let y : Word s n → X.X j := x
    exact congrArg y (W.ext fun i => W.cons_succ a w i)
  natural {m} _ f x := by
    funext w
    let y : Word s (m+1) → X.X j := x
    change y ((w.cons a).take f.take) = y ((w.take f).cons a)
    apply congrArg y
    ext i
    cases i using Fin.cases
    · rfl
    · simp [W.take]

lemma constant_qi : (constant R X).dk.QI :=
  of_simplex _ fun s ↦ CoCx.aug_qi _ (fun j ↦ (extra R X s (fun _ ↦ false) j).qi)

variable {R X}

lemma of_constant (g : (constant R X).Hom A) (h : ∀ D, (g.app D).QI) :
    A.dk.QI :=
  transfer g (h _) (g.total_qi h) (constant_qi R X)

lemma of_rigid (A : Beam R) (h : ∀ D, (A.r (D := root R) (E := D) D.property).QI) :
    A.dk.QI :=
  of_constant { app := fun D ↦ A.r (D := root R) D.property
                comm := fun d ↦ A.r_r _ d } h

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam

