module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Morphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

namespace FrameGrid

variable {A B A' B' : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup A'] [AddCommGroup B']

lemma Hom.weil {P : FrameGrid R A B} {Q : FrameGrid S A' B'}
    {φ : Rˣ →* Sˣ} {u : A →+ A'} {v : B →+ B'} (F : P.Hom Q φ u v)
    {x : P.E} (h : n • P.fst x = 0) (k : n • P.snd x = 0) :
    Q.weil n (F.app x) = φ (P.weil n x) := by
  unfold FrameGrid.weil
  rw [map_div,F.ratio (by simp [h]) (by simp),F.ratio (by simp) (by simp [k])]
  simp

end FrameGrid

namespace Biext

variable [IsLocalRing S]

lemma Morphism.weil {G H G' H' : GS R} {P : Biext G H} {Q : Biext G' H'}
    {u : G ⟶ G'} {v : H ⟶ H'} (F : P.Morphism Q u v)
    {f : R →+* S} {a : G.pt f} {b : H.pt f} (ha : n • a = 0) (hb : n • b = 0) :
    Q.weil f n (u.app f a) (v.app f b) = P.weil f n a b :=
  (Q.weil_eq (x := F.app f (P.pick a b)) (by simp) (by simp)
      (by rw [← map_nsmul,ha,map_zero]) (by rw [← map_nsmul,hb,map_zero])).trans
    ((F.grid f).weil (by simp [ha]) (by simp [hb]))

lemma weil_self {K : Type} [Field K] {A : GS K} [A.IsAV] (P : Biext A A)
    (h : P.IsAdjoint P.flip (𝟙 A) (𝟙 A))
    {f : K →+* S} {a : A.pt f} (ha : n • a = 0) :
    P.weil f n a a = 1 := by
  obtain ⟨F⟩ := morphism_id_iff.mpr h
  obtain ⟨x,k,l⟩ := P.exists_pair a a
  rw [P.weil_eq k l ha ha]
  obtain ⟨r,e⟩ := (P.obj f).h_mul_unit (x := x) (n := n) (by rw [k,ha])
  refine ((P.obj f).weil_eq e ?_).trans (div_self' r)
  have t := congrArg (F.app f) e
  rw [F.app_h_mul,F.app_smul,F.app_h_zero,F.diag f (k.trans l.symm),l] at t
  rw [k]
  exact t

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
