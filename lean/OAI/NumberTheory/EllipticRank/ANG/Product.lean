module

public import OAI.NumberTheory.EllipticRank.ANG.Algebra
public import OAI.NumberTheory.EllipticRank.ANG.Balance

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

variable {m : ℕ} [NeZero m]
variable {k l j : Sector ι}
variable {x y z : E.Ω → ZMod m}

lemma Realm.Holds.product {a b c : Temp ι} {R : Realm E}
    (h : R.Holds x a) (s : R.Holds y b) (tx : Typed k x) (ty : Typed l y)
    (eq : ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ j.cone → (p+q) none = 1 →
      ∀ t, c t (p+q) ≤ a t p + b t q) :
    R.Holds (proj j (x*y)) c := by
  choose f left right high using fun t =>
    balance (fun p hp q hq r e => eq p hp q hq r e t)
  have m := tx.color.mul ty.color
  exact (proj_holds j m ((h.move tx left).mul (s.move ty right))).move (proj_typed j m) high

lemma Realm.Holds.product_vert {a b c : ℝ} {R : Realm E}
    (h : R.Held x a) (s : R.Held y b) (tx : Typed k x) (ty : Typed l y)
    (eq : ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ j.cone → (p+q) none = 1 →
      c ≤ a * p none + b * q none) :
    R.Held (proj j (x*y)) c :=
  h.product s tx ty fun p hp q hq r e t => by
    simpa only [vert, smul_apply, coord_apply, e, smul_eq_mul,mul_one]
      using eq p hp q hq r e

lemma Black.product (h : Black x) (tx : Colorful x) (ty : Typed l y)
    (dis : Disjoint (l : Set (Slope ι)) (j : Set (Slope ι))) :
    Black (proj j (x*y)) := by
  intro R c
  choose f low high using fun t => across dis (vert t t) (c t)
  have m := tx.mul ty.color
  exact (proj_holds j m ((h R f).mul ((R.ground y).move ty low))).move (proj_typed j m) high

lemma Agree.product (h : Agree x z) (tx : Colorful x) (tz : Colorful z) (ty : Typed l y)
    (dis : Disjoint (l : Set (Slope ι)) (j : Set (Slope ι))) :
    Agree (proj j (x*y)) (proj j (z*y)) := by
  apply (proj_sub j (tx.mul ty.color) (tz.mul ty.color)).black
  rw [← sub_mul]
  exact Black.product h (tx.sub tz) ty dis

lemma product_missing (tx : Typed k x) (ty : Typed l y)
    (h : ∀ p ∈ interior k.cone, ∀ q ∈ interior l.cone,
      p+q ∈ interior j.cone → (p+q) none = 1 → False) :
    Black (proj j (x*y)) := by
  apply proj_orthogonal
    ((tx.mono (hull_left ..)).mul (ty.mono (hull_right ..)))
  rw [Set.disjoint_left]
  intro r m n
  obtain ⟨p,hp,q,hq,e⟩ := hull_interior ((Sector.dir_mem_interior_cone r).mpr m)
  exact h p hp q hq (e.symm ▸ (Sector.dir_mem_interior_cone r).mpr n) (by rw [e,dir_none])

end OAI.NumberTheory.EllipticRank.ANG
