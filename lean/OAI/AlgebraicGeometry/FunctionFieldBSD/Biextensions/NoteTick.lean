module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.TickForm
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomFrob

/-!
# Bend derivatives and compatibility formulas for Frobenius
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y X' Y' : AGp (Sp k)}
  {s t : k →+* R} {s' t' : k →+* S}

namespace PulseAux

lemma spu {φ : R →+* S} (h : φ.comp s = s') :
    (Sp.pt s).map φ = Sp.pt s' := by rw [Sp.pt_map,h]

lemma move_lift (φ : R →+* S) (h : φ.comp s = s') (x : X.atPt s) :
    X.map _ (thick_map φ (spu h)) (X.liftDual _ x) = X.liftDual _ (X.mapPt φ h x) := by
  simp [liftDual, mapPt, map_map, mapCoeff_comp_algebraMap]

lemma move_tan (φ : R →+* S) (h : φ.comp s = s') (v : X.TanAt s) :
    X.map _ (thick_map φ (spu h)) v.pt = (X.tanMapPt φ h v).pt := rfl

end PulseAux

namespace SBend

open PulseAux

variable [IsLocalRing R] [IsLocalRing S]
  {B : Biext X Y} {C : Biext X' Y'} {f : X ⟶ X'} {g : Y' ⟶ Y}
  (σ : SBend B C f g)

@[no_expose] def tick (x : X.atPt s) : Y'.TanAt s →ₗ[R] R :=
  (TickForm.linear_bend σ x).choose

lemma tick_apply (x : X.atPt s) (v : Y'.TanAt s) :
    σ.tick x v = Ink.tick (σ.val (X.liftDual _ x) v.pt) :=
  (TickForm.linear_bend σ x).choose_spec v

@[simp] lemma tick_zero : σ.tick (s := s) 0 = 0 :=
  LinearMap.ext fun _ => by simp [tick_apply]

lemma move_tick (φ : R →+* S) (h : φ.comp s = s') (x : X.atPt s) (v : Y'.TanAt s) :
    σ.tick (X.mapPt φ h x) (Y'.tanMapPt φ h v) =
      Ink.tick (gap C.L (mapCoeff φ) (X'.liftDual _ (f.pt _ x)) v.pt) -
      Ink.tick (gap B.L (mapCoeff φ) (X.liftDual _ x) (g.tanPt _ v).pt) +
      φ (σ.tick x v) := by
  rw [tick_apply, tick_apply, ← move_lift, ← move_tan, σ.move,
      pt_liftDual, Hom.pt_tan, map_add, map_sub, Ink.tick_map]

end SBend

namespace PulseAux

variable {p : ℕ} [Fact p.Prime] {q : (p : Γ(Sp k, ⊤)) = 0}
  {h : (p : R) = 0} (f : (fro p h).comp s = t)
  {h' : (p : S) = 0} (f' : (fro p h').comp s' = t')
  (c : Cart ((Sp k).iterateFrobenius p q 1) X' X)
  (d : Cart ((Sp k).iterateFrobenius p q 1) Y' Y)

lemma gix (q : (p : Γ(Sp k, ⊤)) = 0) (f : (fro p h).comp s = t) :
    ((Sp k).iterateFrobenius p q 1).pt (Sp.pt s) = Sp.pt t :=
  ((Sp k).iterateFrobenius_pt' p q 1 h (Sp.pt s)).trans (HomOver.fro_sp f)

omit [Fact p.Prime] in
lemma char_at (q : (p : Γ(Sp k, ⊤)) = 0) (s : k →+* R) : (p : R) = 0 :=
  (Sp.pt s).natCast_zero p q

lemma over_tanPt (v : X'.TanAt s) :
    (c.tanPt (gix q f) v).over =
      c.pt (gix q (fro_over p (algebraMap R R[ε]) f)) v.over := by
  apply pt.ext
  rw [Tan.val_over, Cart.pt_tan, Cart.pt_val, Cart.pt_val, Tan.val_over]

lemma cart_versch_tan (v : X'.TanAt s) :
    c.versch.tanPt _ v = (HomOver.versch X p h f).tanPt (c.tanPt (gix q f) v) := by
  apply Tan.ext_over
  rw [Hom.over_tan, HomOver.over_tan, over_tanPt f]
  exact c.versch_pt (gix q (fro_over p _ f)) _

lemma cart_fr_tan (v : X.TanAt s) :
    c.fr.tanPt _ v = 0 := by
  let h := char_at q s
  have f : (fro p h).comp s = _ := rfl
  apply (c.tanPt (gix q f)).injective
  rw [map_zero]
  refine Eq.trans (b := (HomOver.fr X p h f).tanPt v) ?_ (by simp)
  apply Tan.ext_over
  rw [over_tanPt f, Hom.over_tan, HomOver.over_tan]
  exact c.fr_pt (gix q (fro_over p _ f)) _

include f f' in
lemma tmap {φ : R →+* S} (hs : φ.comp s = s') :
    φ.comp t = t' := by
  rw [← f, ← f', ← hs]
  exact (fro_over p φ (t := (fro p h).comp s) rfl).symm

end PulseAux

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
