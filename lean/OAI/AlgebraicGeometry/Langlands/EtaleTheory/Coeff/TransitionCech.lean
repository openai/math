module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step.Transition
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech

/-! # Transitions on Čech complexes -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory

variable {X Y : Spc} {A : Coeff X} {B : Coeff Y} (t : A.Step B)
variable {P : Family X} {Q : Family Y} (g : Q.Hom P t.f)

/-- Word components of the vertical cohomology of a Čech column. -/
def wordPart (A : Coeff X) (P : Family X) (p q : ℕ) :
    ((A.cech P).bix.col p).H q →+ (∀ w : P.Word (p+1), (A.val (P.base w)).H q) :=
  Cx.Pi.H q

lemma wordPart_bijective (A : Coeff X) (P : Family X) (p q : ℕ) :
    Function.Bijective (A.wordPart P p q) :=
  Cx.Pi.H_bijective _

namespace Step

def cech : (A.cech P).Hom (B.cech Q) where
  hom n := ((t.τ.cech Q).hom n).comp ((A.refine g).hom n)
  comm α i x := by
    rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, (t.τ.cech Q).comm, (A.refine g).comm]
    rfl

lemma cech_pre (n i x) :
    ((t.cech g).hom n).f i ((A.pre P n).f i x) = (B.pre Q n).f i (t.run.f i x) := by
  change ((t.τ.cech Q).hom n).f i (((A.refine g).hom n).f i _) = _
  rw [refine_pre, Hom.cech_pre]
  rfl

lemma cech_aug (i x) :
    (t.cech g).total.H i ((A.aug P).H i x) = (B.aug Q).H i (t.run.H i x) := by
  apply Cx.comm_H
  intro j y
  simp only [aug, Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  rw [CoCx.Hom.total_aug, cech_pre]

lemma wordPart_cech (p q : ℕ) (w : Q.Word (p+1)) (x) :
    B.wordPart Q p q (((t.cech g).bix.col p).H q x) w =
      (t.cross (g.meet w) (g.meet_base w)).H q
        (A.wordPart P p q x (fun i => g.index (w i))) := by
  change (Cx.Pi.eval (A := fun w => B.val (Q.base w)) w).H q (((t.cech g).bix.col p).H q x) =
    (t.cross _ (g.meet_base w)).H q ((Cx.Pi.eval (A := fun w => A.val (P.base w)) _).H q x)
  apply Cx.comm_H
  intros; rfl

end Step

lemma wordPart_proj (n) (w : P.Word 1) (x : A.Ob.H n) :
    A.wordPart P 0 n ((A.cech P).bix.proj.H n ((A.aug P).H n x)) w =
      (A.ρ (P.base w)).H n x := by
  let f : ((A.cech P).bix.col 0).Hom (A.val (P.base w)) :=
    Cx.Pi.eval (A := fun w => A.val (P.base w)) w
  change f.H n
    ((A.cech P).bix.proj.H n ((A.aug P).H n x)) = _
  induction x using Cx.induction with
  | cls x hx =>
    simp only [Cx.Hom.H_cls]
    apply Cx.cls_congr
    rw [proj_aug]
    rfl

lemma proj_aug_zero {n} {x : A.Ob.H n} (hx : ∀ k, (A.ρ (P.u k)).H n x = 0) :
    (A.cech P).bix.proj.H n ((A.aug P).H n x) = 0 := by
  apply (A.wordPart_bijective P 0 n).1
  rw [map_zero]
  funext w
  rw [wordPart_proj]
  change (A.H n).ρ (P.base w) x = 0
  rw [← (A.H n).res_ρ _ (P.over w 0)]
  exact (congrArg _ (hx _)).trans (map_zero _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
