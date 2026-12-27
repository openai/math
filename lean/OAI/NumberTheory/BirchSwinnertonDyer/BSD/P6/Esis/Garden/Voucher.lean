module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf.LeafVoucher

/-!
# Cubic presentation of Garden

We make available the presentation as a short Weierstrass cubic,
and the double-cover coordinates including the map to the projective line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

open CategoryTheory BSD.Common BSD.Plate Edge Polar Y

variable (D t : ℕ) [Tall D]

lemma has_voucher : Nonempty (Voucher (seed D) (pr D t)) := by
  have h : ∃ q : vine D (t+1) ⟶ vine D t,
      (∀ r M z w, q.hom.app r (ch r M z w) = ch r M z (Fin.init w)) ∧
      Nonempty (Voucher (seed D) q) := by
    unfold vine ch; rw [seed_eq]; exact Leaf.exists_voucher ..
  obtain ⟨q,e,k⟩ := h
  have eq : pr D t = q := ext_ch here fun _ _ hz _ => by rw [e,pr_ch _ _ hz]
  exact eq.symm ▸ k

def voucher : Voucher (seed D) (pr D t) :=
  (has_voucher D t).some

def ribbon : Ribbon (pr D t) :=
  (voucher D t).ribbon

/-- Abscissa of last coordinate, in projective line. -/
def line : vine D (t+1) ⟶ QP.ps ℚ Bool :=
  (ribbon D t).line

variable {D t}

lemma ribbon_zero (r M) {z : ℂ} (hz : 0 < z.im) (w) (hw : w (Fin.last t) = 0) :
    (ribbon D t).At (ch r M z w) true 0 0 :=
  (voucher D t).zero r M z hz w hw

lemma ribbon_affine (r M) {z : ℂ} (hz : 0 < z.im) (w) (hw : w (Fin.last t) ≠ 0) :
    (ribbon D t).At (ch r M z w) false
      ((voucher D t).x M z (w (Fin.last t))) ((voucher D t).y M z (w (Fin.last t))) :=
  (voucher D t).affine r M z hz w hw

lemma W_eq (t : ℕ) (h : Tile D) (M z a) :
    W h M z a = (voucher D t).x M z a - (voucher D t).x M z (spot M h) :=
  (voucher D t).diff ..

lemma ribbon_mirror (r : ℚ →+* ℂ) (p) :
    ∃ i u e, (ribbon D t).At p i u e ∧
      (ribbon D t).At ((mirror D t).hom.app r p) i u (-e) := by
  obtain ⟨M,z,w,hz,rfl⟩ := onto_ch r p
  rw [mirror_ch _ _ hz]
  let w' : Fin (t+1) → Tor := Fin.snoc (Fin.init w) (-w (Fin.last t))
  have g : w' (Fin.last t) = -w (Fin.last t) := Fin.snoc_last ..
  by_cases hw : w (Fin.last t) = 0
  · refine ⟨_,_,_,ribbon_zero _ _ hz _ hw,?_⟩
    rw [neg_zero]
    exact ribbon_zero _ _ hz w' (by rw [g,hw,neg_zero])
  · refine ⟨_,_,_,ribbon_affine _ _ hz _ hw,?_⟩
    have h := ribbon_affine r M hz w' (by rw [g]; exact neg_ne_zero.mpr hw)
    obtain ⟨a,b⟩ := (voucher D t).parity M z hz _ hw
    rw [g,a,b] at h
    exact h

lemma mirror_line (D t) [Tall D] : mirror D t ≫ line D t = line D t :=
  ext_pt here fun p => by
    obtain ⟨_,_,_,h,k⟩ := ribbon_mirror here p
    exact k.coords.unique h.coords

/-- The last torus coordinate detects the chart at finite abscissas. -/
lemma ribbon_infinity (r M) {z : ℂ} (hz : 0 < z.im) (w) :
    PS.Point.InChart ((line D t).hom.app r (ch r M z w)) false ↔ w (Fin.last t) ≠ 0 := by
  by_cases hw : w (Fin.last t) = 0
  · have h := (ribbon_zero (D := D) r M hz w hw).coords
    refine iff_of_false ?_ (not_not.mpr hw)
    exact fun k => not_isUnit_zero ((h.inChart_iff false).mp k)
  exact iff_of_true (ribbon_affine _ _ hz _ hw).inChart hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
