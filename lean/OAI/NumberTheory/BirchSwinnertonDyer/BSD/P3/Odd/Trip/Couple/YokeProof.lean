module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Sight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.OddBreeze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# Yoking the y operator

For Square cancellation, the y operator on wire pairs extends
to a saturated operator in the pair sensor, compatibly at rectangular
twists of nonnegative x width.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log

section Stack

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [HasVectors C] [HasVectors D] [HasVectors E]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E} {μ : BiAdd C D E}
    [Vec.Prod μ] {τ : TMap₂ T U V} (S : Stack μ τ X Y Z)
variable {d : U} {e : V} {f : Sat Y Y d} {g : Sat Z Z e}

private lemma spectatorPt (x : Pt X) (y : Pt Y) (cx : Concentrated X x.deg)
    (h : (S.left cx).Rel (S.left cx) f g) :
    g.pt (S.pt x y) ≤ S.pt x (f.pt y) := by
  rw [g.pt_le_iff]
  refine ⟨h.fee le_rfl, ?_⟩
  have eq : μ.map (𝟙 _) (f.Γ.app y.deg (y.deg+d) le_rfl) ≫ (S.app x.deg _).hom =
      (S.app x.deg y.deg).hom ≫
        g.Γ.app (τ x.deg y.deg) (τ x.deg (y.deg+d)) (h.fee le_rfl) :=
    h.comm _ _ le_rfl
  simp only [Stack.pt, Stack.vec, Sat.pt]
  rw [← Vec.ap_comp, ← eq, Vec.ap_comp, Vec.prod_ap, Vec.ap_id]

private lemma spectatorSquare
    [VectorSpan C] [VectorSpan D] [VectorSpan E] [Vec.SpanProd μ]
    (a : T) (b b' : U) (i : b+d ≤ b') (j : τ a b + e ≤ τ a b')
    (ax : Vec.Spanned ((Γ X).obj a)) (by₁ : Vec.Spanned ((Γ Y).obj b))
    (by₂ : Vec.Spanned ((Γ Y).obj b'))
    (pt : ∀ x y, x.deg = a → y.deg = b → g.pt (S.pt x y) ≤ S.pt x (f.pt y)) :
    μ.map (𝟙 _) (f.Γ.app b b' i) ≫ (S.app a _).hom =
      (S.app a b).hom ≫ g.Γ.app _ _ j := by
  refine (ax.prod by₁ μ).ext ((ax.prod by₂ μ).iso (S.app a b')).spanned ?_
  rintro _ ⟨x, _, y, _, rfl⟩
  rw [Vec.ap_comp, Vec.prod_ap, Vec.ap_id, Vec.ap_comp]
  have up : f.pt ⟨b,y⟩ ≤ ⟨b', y.ap (f.Γ.app b b' i)⟩ := f.pt_le_iff.mpr ⟨i,rfl⟩
  obtain ⟨_,eq⟩ := g.pt_le_iff.mp
    ((pt ⟨a,x⟩ ⟨b,y⟩ rfl rfl).trans (S.pt_mono le_rfl up))
  exact eq.symm

end Stack

namespace Sight

variable {R : Realization} [R.World] {p : Nat.Primes}

section Unary
variable (S : Sense R p Unit)

private lemma spans (a : Pole) : Vec.Spanned ((Γ (S.X 1)).obj (STw.path p a)) :=
  Vec.Spanned.of_iso ((Obj.spanned_iff _).mpr ⟨_,⟨Iso.refl _⟩⟩) (S.breeze.app a)

private abbrev charge (p : Nat.Primes) := Sense.windFee p ()

private lemma conc (a : Pole) (ha : 0 ≤ mass a) :
    Concentrated S.mat (charge p a) := by
  apply S.fplus.conc S.B
  unfold charge
  rw [Sense.windFee_apply, ← Twist.spotMap_unit S.ref]
  exact Twist.spotMap_wide _ _ (Refinement.refine_ref_nonneg R p) (mass_ord_nonneg _ ha)

attribute [local instance] Vec.pushId

private lemma preimage (x : Pt (S.X 1)) (a : Pole) (e : x.deg = STw.path p a) :
    ∃ u : Pt S.mat, u.deg = charge p a ∧ S.basePt u = x := by
  obtain ⟨d,x⟩ := x
  change d = _ at e
  subst d
  refine ⟨⟨_, x.ap (S.baseTxn.app (charge p a)).inv⟩, rfl, ?_⟩
  apply Pt.mk_eq_mk.mpr
  simp [Txn.vec, Vec.push_id]

private lemma fp (z : Pt S.mat) {d} (f : R.OSat S.dir d) :
    S.basePt ((S.gust () f).pt z) = (S.wind 1 f).pt (S.basePt z) := by
  refine (Pt.eq_of_le ((S.wind_base f).pt z) ?_).symm
  exact (map_add LegTwist.plain z.deg (charge p d)).symm

end Unary

variable {q : Couple} (t : q.Sight R p)
    {d : Pole} (f : R.OSat (realAxis q.y) d)

/-- Stack on underlying refined scalar matrix. -/
private abbrev baseSquare :
    Stack t.tensor.day (Twist.joinMap t.S.ref xE yE) t.SX.mat t.SY.mat t.S.mat :=
  t.SX.fplus.stack xE yE t.xSub t.ySub t.sep

private lemma base_square (x : Pt t.SX.mat) (y : Pt t.SY.mat) :
    t.square.pt (t.SX.basePt x) (t.SY.basePt y) = t.S.basePt (t.baseSquare.pt x y) :=
  t.SX.square_base t.xSub t.ySub t.sep x y

private lemma gustComm {d₀} (c : Concentrated t.SX.mat d₀) :
    (t.baseSquare.left c).Rel (t.baseSquare.left c) (t.SY.gust () f) (t.S.gust true f) := by
  rw [t.SY.gust_apply () f, t.S.gust_apply true f]
  refine ((R.refine p).fan_stack_left f t.n xE yE t.xSub t.ySub t.sep (j := ()) rfl c).relax
    _ _ ?_
  rw [Sense.windFee_apply, Sense.windFee_apply]
  exact ((R.refine p).fan_stack_left f t.n xE yE t.xSub t.ySub t.sep (j := ()) rfl c).fee

attribute [local instance] Vec.pushId

private lemma liftPt
    {F : Sat (t.S.X 1) (t.S.X 1) (STw.ofTT p (.unary true d))}
    (r : t.S.baseTxn.Rel t.S.baseTxn (t.S.gust true f) F)
    {a b : Pole} (ha : 0 ≤ mass a)
    (x : Pt (t.SX.X 1)) (y : Pt (t.SY.X 1))
    (ex : x.deg = STw.path p a) (ey : y.deg = STw.path p b) :
    F.pt (t.square.pt x y) ≤ t.square.pt x ((t.SY.wind 1 f).pt y) := by
  obtain ⟨u,du,rfl⟩ := preimage t.SX x a ex
  obtain ⟨v,_,rfl⟩ := preimage t.SY y b ey
  rw [← fp t.SY v f, base_square, base_square]
  have c : Concentrated t.SX.mat u.deg := du.symm ▸ conc t.SX a ha
  exact (r.pt _).trans (t.S.baseTxn.pt_mono
    (spectatorPt _ u v c (t.gustComm f c)))


public theorem yokeCore :
    ∃ F : Sat (t.S.X 1) (t.S.X 1) (STw.ofTT p (.unary true d)),
      ∀ {a b b' D D'} (h : D = shape p a b) (h' : D' = shape p a b'),
        0 ≤ mass a → ∀ (i : b+d ≤ b') (j : D+STw.ofTT p (.unary true d) ≤ D'),
        t.δ.map ((q.K R).map (𝟙 _) (f.app b b' i)) ≫ (t.tube h').hom =
          (t.tube h).hom ≫ F.Γ.app D D' j := by
  obtain ⟨F,hF⟩ := t.S.exists_lifts 1 (t.S.gust_respects_all true f)
  refine ⟨F, fun {a b b' D D'} h h' ha i j => ?_⟩
  cases t.join_eq h
  cases t.join_eq h'
  rw [tube_join, tube_join]
  have wind := t.SY.wind_breeze f
  have z := spectatorSquare t.square _ _ _ (wind.fee i) j
    (spans t.SX a) (spans t.SY b) (spans t.SY b') (t.liftPt f hF.base ha)
  refine t.touch_transfer ?_ (wind.comm b b' i) z
  simp

end Sight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
