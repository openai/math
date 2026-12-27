module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext
variable {R : Type} [CommRing R] {G H : GS R} {ι : Type} [Finite ι]
  (P : Biext G H) (q : ι → H.pts R) (n : ℕ)

/-- Multiplying the tuple of extension points: pushout along the n-th
power map on the torus. -/
def blochPower : P.bloch q ⟶ P.bloch (n • q) where
  app f := AddMonoidHom.mk'
    (fun x => ⟨x.base, fun i => (P.obj f).v.mul n (x.frame i), by simp, by
      simp
      exact fun i => (map_nsmul (H.map f _) n (q i)).symm⟩)
    (fun _ _ => bloch_ext _ _ rfl (fun i => (P.obj f).vmul_hadd _ (by simp)))
  naturality i h _ := bloch_ext _ _ rfl (fun _ => (P.map_v_mul i h _ _).symm)

variable {S : Type} [CommRing S] (f : R →+* S)

@[simp] theorem blochPower_base (x) :
    ((P.blochPower q n).app f x).base = x.base := rfl
@[simp] theorem blochPower_frame (x i) :
    ((P.blochPower q n).app f x).frame i = (P.obj f).v.mul n (x.frame i) := rfl

theorem blochPower_proj :
    P.blochPower q n ≫ P.blochProj _ = P.blochProj q := rfl

theorem blochPower_incl :
    P.blochIncl q ≫ P.blochPower q n = (n • 𝟙 _) ≫ P.blochIncl _ := by
  refine GS.hom_ext (fun a x => ?_)
  simp only [GS.comp_app, GS.nsmul_app, GS.id_app]
  apply bloch_ext
  · simp
  intro i
  rw [blochPower_frame,blochIncl_frame,blochIncl_frame,(P.obj a).v_mul_smul,FrameGrid.vmul_hzero]
  congr 1
  simp
  exact congrArg (P.obj a).h.zero (map_nsmul (H.map a _) n (q i)).symm

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
