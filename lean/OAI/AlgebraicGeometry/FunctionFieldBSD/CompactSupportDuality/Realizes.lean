module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Full
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Torsion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel

/-!
Realization of maps out of the torsion étale sheaf as maps of
algebraic groups (when the torsion is étale).
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

variable {S : Scheme} [IsLocallyNoetherian S] {A B C : AGp S} {n : ℕ}

abbrev ker (A : AGp S) (n : ℕ) := kernel (n • 𝟙 A)
abbrev inc (A : AGp S) (n : ℕ) := kernel.ι (n • 𝟙 A)


def kerEt (A : AGp S) (n : ℕ) :
    ((ker A n).et (𝟙 S)).Hom ((A.et (𝟙 S)).torsion n) :=
  ((inc A n).et (𝟙 S)).liftSub _ (fun _ x => congr_pt (kernel.condition _) x)

lemma kerEt_surjective (x) : Function.Surjective ((kerEt A n).app x) := by
  rintro ⟨y,hy⟩
  obtain ⟨z,hz⟩ := ((isKernel_ι (n • 𝟙 A)).exact _ y).mp hy
  exact ⟨z,Subtype.ext hz⟩

def Realizes (c : ker A n ⟶ B) (f : ((A.et (𝟙 S)).torsion n).Hom (B.et (𝟙 S))) : Prop :=
  c.et (𝟙 S) = f.comp (kerEt A n)

namespace Realizes

variable {c d : ker A n ⟶ B} {f g : ((A.et (𝟙 S)).torsion n).Hom (B.et (𝟙 S))}

lemma post (h : Realizes c f) (u : B ⟶ C) :
    Realizes (c ≫ u) ((u.et (𝟙 S)).comp f) := by
  unfold Realizes
  rw [comp_et,h,AbSh.Hom.comp_assoc]

lemma unique (h : Realizes c f) (k : Realizes d g) (e : c = d) : f = g := by
  cases e
  refine AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext fun y => ?_)
  obtain ⟨y,rfl⟩ := kerEt_surjective x y
  exact congrArg (fun v => v.app x y) (h.symm.trans k)

lemma ι (A : AGp S) (n : ℕ) : Realizes (inc A n) ((A.et (𝟙 S)).torsionι n) := rfl

lemma zero : Realizes (0 : ker A n ⟶ B) 0 := rfl


variable [Etale (ker A n).alg.π]

lemma exists_realization (f : ((A.et (𝟙 S)).torsion n).Hom (B.et (𝟙 S))) :
    ∃ c, Realizes c f := et_full _

lemma ext (h : Realizes c f) (k : Realizes d g) (e : f = g) : c = d := by
  cases e
  exact et_faithful (h.trans k.symm)

end Realizes
end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
