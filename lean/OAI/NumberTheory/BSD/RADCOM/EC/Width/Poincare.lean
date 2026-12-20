module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Gauss

/-!
# The Poincaré line and cube identities

Over an arbitrary smooth base. We use Picard classes for identities;
rigidifying gives coherent identifications (see `Width.Canon`).
Sign convention: θ(x+y) = θ(x) + θ(y) + P(x,y).

* `OAI.NumberTheory.BSD.RADCOM.CubeLaw`: additivity in Pic of P(x,-), service by #23.
* `E.pic_poincare_*`: bilinearity.
* `E.pic_theta_*`: quadraticity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

variable (E : Curve) {A B : Type} [CommRing A] [CommRing B] [E.Smooth A]
variable {Y Z : Space A}

namespace Curve

variable (x y : Y ⟶ E.X A)

/-- Poincaré line on a test space. -/
def poincare : Line Y :=
  (E.theta A).pull (x + y) - ((E.theta A).pull x + (E.theta A).pull y)

theorem poincare_comm : E.poincare x y = E.poincare y x := by
  rw [poincare,poincare, add_comm x, add_comm ((E.theta A).pull x)]

@[simp] theorem poincare_zero_left : E.poincare 0 y = 0 := by simp [poincare]

@[simp] theorem poincare_zero_right : E.poincare x 0 = 0 := by simp [poincare]

theorem pull_theta_add :
    (E.theta A).pull (x + y) =
      (E.theta A).pull x + (E.theta A).pull y + E.poincare x y :=
  (add_sub_cancel ..).symm

theorem pic_poincare :
    (E.poincare x y).pic =
      (x + y).pic (E.theta A).pic - (x.pic (E.theta A).pic + y.pic (E.theta A).pic) := by
  rw [poincare, map_sub, map_add, Line.pic_pull, Line.pic_pull, Line.pic_pull]

theorem pull_poincare (f : Z ⟶ Y) :
    (E.poincare x y).pull f = E.poincare (f ≫ x) (f ≫ y) := by
  rw [poincare, Line.pull_sub, Line.pull_add, ← Line.pull_comp, ← Line.pull_comp,
      ← Line.pull_comp, Hom.comp_add, poincare]

theorem pic_pull_poincare (f : Z ⟶ Y) :
    f.pic (E.poincare x y).pic = (E.poincare (f ≫ x) (f ≫ y)).pic := by
  rw [← Line.pic_pull, pull_poincare]

theorem base_poincare [E.Smooth B] (φ : A →+* B) :
    (E.poincare x y).base φ = E.poincare (A := B) (x.base φ) (y.base φ) := by
  rw [poincare, Line.base_sub, Line.base_add, Line.base_pull, Line.base_pull,
      Line.base_pull, Hom.base_add, poincare]
  rfl

@[simp] theorem pic_theta_zero :
    (0 : Y ⟶ E.X A).pic (E.theta A).pic = 0 := by
  rw [← Line.pic_pull, pull_zero_theta, map_zero]

theorem pic_theta_add :
    (x + y).pic (E.theta A).pic =
      x.pic (E.theta A).pic + y.pic (E.theta A).pic + (E.poincare x y).pic := by
  rw [pic_poincare, add_sub_cancel]

@[simp] theorem pic_theta_neg :
    (-x).pic (E.theta A).pic = x.pic (E.theta A).pic := by
  have hn : -x = x ≫ (-1 : Rot E A).hom :=
    Hom.ext _ _ fun _ => (Rot.neg_one_hom_apply _).symm
  rw [hn, comp_pic, Rot.pic_theta]

end Curve

/-- The theorem of the cube, in bilinearity form. -/
class CubeLaw : Prop where
  pic_add_right (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    {Y : Space A} (x y z : Y ⟶ E.X A) :
    (E.poincare x (y + z)).pic = (E.poincare x y).pic + (E.poincare x z).pic

namespace Curve

variable [CubeLaw]
variable (x y z : Y ⟶ E.X A)

theorem pic_poincare_add_right :
    (E.poincare x (y + z)).pic = (E.poincare x y).pic + (E.poincare x z).pic :=
  CubeLaw.pic_add_right ..

theorem pic_poincare_add_left :
    (E.poincare (x + y) z).pic = (E.poincare x z).pic + (E.poincare y z).pic := by
  rw [poincare_comm, pic_poincare_add_right, poincare_comm, E.poincare_comm z y]

private def poincareRight : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun y => (E.poincare x y).pic) (E.pic_poincare_add_right x)

private def poincareLeft : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun x => (E.poincare x y).pic) (fun x x' => E.pic_poincare_add_left x x' y)

theorem pic_poincare_neg_right :
    (E.poincare x (-y)).pic = -(E.poincare x y).pic :=
  map_neg (poincareRight E x) y

theorem pic_poincare_nsmul_right (n : ℕ) :
    (E.poincare x (n • y)).pic = n • (E.poincare x y).pic :=
  map_nsmul (poincareRight E x) n y

theorem pic_poincare_zsmul_right (n : ℤ) :
    (E.poincare x (n • y)).pic = n • (E.poincare x y).pic :=
  map_zsmul (poincareRight E x) n y

theorem pic_poincare_sum_right {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ E.X A)) :
    (E.poincare x (∑ i ∈ s, f i)).pic = ∑ i ∈ s, (E.poincare x (f i)).pic :=
  map_sum (poincareRight E x) f s

theorem pic_poincare_neg_left :
    (E.poincare (-x) y).pic = -(E.poincare x y).pic :=
  map_neg (poincareLeft E y) x

theorem pic_poincare_nsmul_left (n : ℕ) :
    (E.poincare (n • x) y).pic = n • (E.poincare x y).pic :=
  map_nsmul (poincareLeft E y) n x

theorem pic_poincare_zsmul_left (n : ℤ) :
    (E.poincare (n • x) y).pic = n • (E.poincare x y).pic :=
  map_zsmul (poincareLeft E y) n x

theorem pic_poincare_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ E.X A)) :
    (E.poincare (∑ i ∈ s, f i) y).pic = ∑ i ∈ s, (E.poincare (f i) y).pic :=
  map_sum (poincareLeft E y) f s

theorem pic_poincare_sub_left :
    (E.poincare (x - y) z).pic = (E.poincare x z).pic - (E.poincare y z).pic :=
  map_sub (poincareLeft E z) x y

theorem pic_poincare_sub_right :
    (E.poincare x (y - z)).pic = (E.poincare x y).pic - (E.poincare x z).pic :=
  map_sub (poincareRight E x) y z

theorem pic_theta_sub :
    (x - y).pic (E.theta A).pic =
      x.pic (E.theta A).pic + y.pic (E.theta A).pic - (E.poincare x y).pic := by
  rw [sub_eq_add_neg, pic_theta_add, pic_theta_neg, pic_poincare_neg_right,
      sub_eq_add_neg]

theorem pic_poincare_self :
    (E.poincare x x).pic = 2 • x.pic (E.theta A).pic := by
  have h := E.pic_theta_sub x x
  rw [sub_self, pic_theta_zero, eq_comm, sub_eq_zero] at h
  rw [two_smul,h]

theorem parallelogram :
    (x + y).pic (E.theta A).pic + (x - y).pic (E.theta A).pic =
      2 • (x.pic (E.theta A).pic + y.pic (E.theta A).pic) := by
  rw [pic_theta_add, pic_theta_sub, add_assoc, add_sub_cancel, two_smul]

theorem pic_theta_nsmul (n : ℕ) :
    (n • x).pic (E.theta A).pic = (n ^ 2) • x.pic (E.theta A).pic := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pic_theta_add, ih, pic_poincare_nsmul_left,
        pic_poincare_self, ← mul_smul,
        show n.succ ^ 2 = n^2 + 1 + n * 2 by rw [Nat.succ_eq_add_one]; ring,
        add_smul, add_smul, one_smul]

theorem pic_theta_zsmul (n : ℤ) :
    (n • x).pic (E.theta A).pic = (n ^ 2) • x.pic (E.theta A).pic := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, ← Int.natCast_pow, natCast_zsmul,
        pic_theta_nsmul]
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, neg_smul, pic_theta_neg,
        neg_sq, natCast_zsmul, ← Int.natCast_pow, natCast_zsmul, pic_theta_nsmul]

variable (A)

theorem ready_theta_nsmul (n : ℕ) :
    ((n ^ 2) • E.theta A - (E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub]
  simp [← Line.pull_comp, pic_theta_nsmul]

theorem ready_theta_zsmul (n : ℤ) :
    ((n ^ 2) • E.theta A - (E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub]
  simp [← Line.pull_comp, pic_theta_zsmul]

end Curve

namespace RootI

open Curve

variable [aux.Smooth A] (i : RootI A) (x y : Y ⟶ aux.X A)

theorem pic_poincare_hom_hom :
    (aux.poincare (x ≫ i.hom) (y ≫ i.hom)).pic = (aux.poincare x y).pic := by
  rw [pic_poincare, ← i.additive.add_comp, comp_pic, comp_pic, comp_pic,
      i.pic_theta, pic_poincare]

theorem pic_poincare_adjoint :
    (aux.poincare (x ≫ i.hom) y).pic =
      (aux.poincare x (-(y ≫ i.hom))).pic := by
  rw [← i.pic_poincare_hom_hom x, i.additive.neg_comp, hom_comp_hom, neg_neg]

end RootI
end OAI.NumberTheory.BSD.RADCOM
