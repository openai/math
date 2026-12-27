module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

variable {K S T : Type} [Field K] [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T]
  (A : AV K) {f : K →+* S} {g : K →+* T} {n : ℕ}

theorem weil_add_left {x x' y} (hx : n • x = 0) (hx' : n • x' = 0) (hy : n • y = 0) :
    A.weil f n (x+x') y = A.weil f n x y * A.weil f n x' y :=
  A.poincare.weil_add_left hx hx' hy

theorem weil_add_right {x y y'} (hx : n • x = 0) (hy : n • y = 0) (hy' : n • y' = 0) :
    A.weil f n x (y+y') = A.weil f n x y * A.weil f n x y' :=
  A.poincare.weil_add_right hx hy hy'

theorem weil_pow {x y} (hx : n • x = 0) (hy : n • y = 0) :
    A.weil f n x y ^ n = 1 := A.poincare.weil_pow hx hy

theorem weil_level_left (m : ℕ) {x y} (hx : (n*m) • x = 0) (hy : n • y = 0) :
    A.weil f n (m • x) y = A.weil f (n*m) x y :=
  A.poincare.weil_level_left m hx hy

theorem weil_level_right (m : ℕ) {x y} (hx : n • x = 0) (hy : (n*m) • y = 0) :
    A.weil f n x (m • y) = A.weil f (n*m) x y :=
  A.poincare.weil_level_right m hx hy

theorem weil_level (m : ℕ) {x y} (hx : (n*m) • x = 0) (hy : (n*m) • y = 0) :
    A.weil f n (m • x) (m • y) = A.weil f (n*m) x y ^ m :=
  A.poincare.weil_level m hx hy

theorem weil_map (i : S →+* T) (e : i.comp f = g)
    {x y} (hx : n • x = 0) (hy : n • y = 0) :
    A.weil g n (A.map i e x) (A.dual.map i e y) =
      Units.map i.toMonoidHom (A.weil f n x y) :=
  A.poincare.weil_map i e hx hy

theorem weil_bidual {x y} (hx : n • x = 0) (hy : n • y = 0) :
    A.dual.weil f n y (A.bidual.hom.app f x) = (A.weil f n x y)⁻¹ :=
  (A.bidual_isAdjoint.weil hy hx).symm.trans (A.poincare.weil_flip hx hy)

theorem weil_bc {L : Type} [Field L] (i : K →+* L) (j : L →+* S)
    {x y} (hx : n • x = 0) (hy : n • y = 0) :
    (A.bc i).weil j n x ((A.dualBC i).hom.app j y) = A.weil (j.comp i) n x y :=
  ((A.dualBC_isAdjoint i).weil hx hy).symm

variable {A} {B : AV K}

theorem weil_adj (u : A.Hom B)
    {x y} (hx : n • x = 0) (hy : n • y = 0) :
    B.weil f n (u.app f x) y = A.weil f n x ((dualHom u).app f y) :=
  (dualHom_isAdjoint u).weil hx hy

namespace IsPolarization

variable {u : A.Hom A.dual}

theorem weil_skew (h : IsPolarization u)
    {x y} (hx : n • x = 0) (hy : n • y = 0) :
    A.weil f n x (u.app f y) = (A.weil f n y (u.app f x))⁻¹ :=
  (h.symmetric.weil hx hy).symm.trans
    (A.poincare.weil_flip hy (by rw [← map_nsmul,hx,map_zero]))

theorem weil_two (h : IsPolarization u)
    {x} (hx : n • x = 0) : A.weil f n x (u.app f x) ^ 2 = 1 :=
  (sq _).trans (by nth_rw 2 [h.weil_skew hx hx]; rw [mul_inv_cancel])

theorem weil_alt_of_half (h : IsPolarization u)
    {x} (hx : n • x = 0) (he : ∃ y, (2 : ℕ) • y = x) :
    A.weil f n x (u.app f x) = 1 := by
  obtain ⟨y,rfl⟩ := he
  have hy : (n*2) • y = 0 := by rwa [mul_smul]
  rw [map_nsmul, A.weil_level 2 hy (by rw [← map_nsmul,hy,map_zero])]
  exact h.weil_two hy

end IsPolarization
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
