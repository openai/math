module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CrossPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slopes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Shears
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Passenger

/-!
# Scalar cube and subdivision theorems
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Common P4 Stars SharedCat

variable {C : Context}
variable {D E F : Sheet C}

namespace Paths

variable {t : Spokes → Prop} {p : Panel}

lemma shrink (h : Paths D p t) (M) : AcyclicShrink (h.system M) := by
  exact h.shrinking M

lemma plump (h : Paths D p t) (M) : PlumpTest (h.system M) D.width := by
  exact h.plump_cut M

end Paths

namespace Sheet

variable (D : Sheet C)

lemma insertions_exact {J} (p : Panel) (e : Insertion (Valid C) J)
    (h : Plump D.width e) (M : FAb) (n : ℤ) (hn : n < J.card) :
    ((cubeFr J).cochain (D.insertions p e M)).ExactAt n :=
  (Paths.fixed D p e.base.root).plump M
    { e with good := fun s hs => ⟨e.good s hs,rfl⟩ }
    h n hn

/-- Depth reflection on inserting a supercritical leaf. -/
lemma depth_planted {a b : Spokes} {i}
    (h : Planted D.width i a b) (ha : Valid C a) (hb : Valid C b)
    (M : FAb) (v : Place ℚ) (d : ℝ) :
    (((D.wide b M).band v).depth d).pull ((D.shift D a b M).localMap v).mapL =
    ((D.wide a M).band v).depth d := by
  exact h.depth_cut ha hb M v d

lemma subdivisionV (n M) : Subdivision (D.systemV n M) := by
  exact D.subV n M

lemma subdivisionY (S M) : Subdivision (D.systemY S M) := by
  exact D.subY S M

lemma testsV (n M ℓ) : Tests12 (D.systemV n M) ℓ D.width :=
  ⟨D.subdivisionV .., Paths.shrink .., (Paths.plump ..).insert ℓ⟩

lemma testsY (S M ℓ) : Tests12 (D.systemY S M) ℓ D.width :=
  ⟨D.subdivisionY .., Paths.shrink .., (Paths.plump ..).insert ℓ⟩

/-! Coefficient exactness -/

lemma view_isSES (p : Panel) (a : Spokes) (_ha : Valid C a)
    {M N K : FAb} {f : M ⟶ N} {g : N ⟶ K}
    (h : IsSES f.hom g.hom) :
    IsSES ((D.view p a).map f) ((D.view p a).map g) := by
  exact D.coeff_isSES p a h

end Sheet

namespace Sheet.Split

/-! Passive splitting -/

open P2.Box

variable {i : ℝ}

lemma view (h : Sheet.Split i D E F)
    (p : Panel) {a : Spokes} (ha : Valid C a) (hi : i ∉ a.face) (M) :
    IsSum ((widen p h.left ha).app M) ((widen p h.right ha).app M) := by
  exact h.passive p ha hi M

lemma V (h : Sheet.Split i D E F) {n} (a : Wheel C n)
    (hi : i ∉ a.val.face) (M) :
    IsSum ((move h.left (le_refl n) (le_refl a.val)).app M)
      ((move h.right (le_refl n) (le_refl a.val)).app M) := by
  rw [move_change,move_change]
  exact h.view _ a.valid hi M

lemma Y (h : Sheet.Split i D E F) {S} (a : Wheel C (.glob S))
    (hi : i ∉ a.val.face) (M) :
    IsSum ((moveY h.left (le_refl a.val)).app M)
      ((moveY h.right (le_refl a.val)).app M) :=
  h.view _ a.valid hi M

end Sheet.Split
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
