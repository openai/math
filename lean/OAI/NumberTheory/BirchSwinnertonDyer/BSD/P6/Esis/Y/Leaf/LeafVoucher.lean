module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.LeafSeed

/-! Producing the cubic presentation from a uniformized family. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf

open CategoryTheory BSD.Common BSD.Plate Edge Polar Garden Cubic

variable {A : Type} [CommRing A] [Algebra ℚ A] {W : WeierstrassCurve A} [W.IsElliptic]
  {D : ℕ} [Tall D] (L : Leaf D W)

private def proj (t) : L.vine (t+1) ⟶ L.vine t :=
  ⟨(Sch.piLift (fun i : Fin t => Sch.piπ _ i.castSucc)).restrict _⟩

variable [W.IsShortNF]

private def ribbon (t) : Ribbon (L.proj t) where
  W z := W.map z.1.val
  W_short z := Pew.short ..
  W_map _ _ _ := rfl
  pt x := x.2 (Fin.last t)
  pt_map _ _ _ := rfl
  inj := by
    intro R _ a x y eq h
    obtain ⟨p,x⟩ := x
    obtain ⟨q,y⟩ := y
    obtain rfl : p=q := congrArg Sigma.fst eq
    have e : Fin.init x = Fin.init y := (Sigma.mk.inj_iff.mp eq).2.eq
    exact congrArg (Sigma.mk _) (funext (Fin.lastCases (Point.ext h) (congrFun e)))
  onto := by
    rintro R _ a ⟨b,x⟩ p
    exact ⟨⟨b, Fin.snoc x p⟩,
      congrArg (Sigma.mk _) (Fin.init_snoc (α := fun _ => (space W).pt b.val) p x),
      congrArg Point.proj (Fin.snoc_last (α := fun _ => (space W).pt b.val) p x)⟩

open WeierstrassCurve

private lemma parity (M z) (hz : 0 < z.im) (a) (ha : a ≠ 0) :
    L.x M z (-a) = L.x M z a ∧ L.y M z (-a) = - L.y M z a := by
  have := Pew.short W (L.pt M z).val
  obtain ⟨_,h⟩ := L.fib_aff M hz ha
  obtain ⟨_,k⟩ := L.fib_aff M hz (neg_ne_zero.mpr ha)
  rw [map_neg,h,← ofPt_mk,← map_neg,Affine.Point.mk,Affine.Point.neg_some,ofPt_some] at k
  simpa [Affine.negY] using (aff_eq_aff W).mp k.symm

public theorem exists_voucher [IsDedekindDomain A]
    (u : ∀ g : Label D, L.Turn L (g * ·)) (t) :
    ∃ q : (L.seed u).vine (t+1) ⟶ (L.seed u).vine t,
      (∀ r M z w, q.hom.app r ((L.seed u).ch r M z w) =
        (L.seed u).ch r M z (Fin.init w)) ∧
      Nonempty (Voucher (L.seed u) q) :=
  ⟨L.proj t, fun _ _ _ _ => rfl, ⟨{
    ribbon := L.ribbon t
    x := L.x
    y := L.y
    diff _ _ _ _ := rfl
    parity := L.parity
    zero := by
      intro _ M z hz w hw
      apply Ribbon.origin
      change L.fib M z (w (Fin.last t)) = _
      rw [hw,map_zero]
      exact Point.zero_eq_origin
    affine := fun _ M _ hz _ hw => L.fib_aff M hz hw
  }⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf
