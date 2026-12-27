module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Woven.TreadDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne

/-!
# Tread for singleton diagram
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Woven

open Ad.Door Filter _root_.Topology Topology Sing CategoryTheory

variable {R : Type} [CommRing R] {a b c : R →+* ℂ}
  {X Y : QP R} (h : X.Woven) (hr : WebBase R)

include h in
lemma singleton : (Dia.of X).Woven := .of h

/-- Arithmetic transport on cohomology. -/
abbrev tread (A : Type) [CommRing A] [GalTag A] (p : Trail a b) :
    (X.B a A).Hom (X.B b A) := h.singleton.tread hr A p

theorem tread_fin (A : Type) [CommRing A] [Finite A] (p : Trail a b) (x) :
    h.tread hr A p x = p.act _ (h.singleton.rep hr A) x := rfl

theorem bCoeff_tread {A C : Type} [CommRing A] [CommRing C] [GalTag A] [GalTag C]
    (p : Trail a b) (u : A →+* C) (x) :
    bCoeff _ u.toAddMonoidHom (h.tread hr A p x) =
      h.tread hr C p (bCoeff _ u.toAddMonoidHom x) :=
  h.singleton.extB_tread hr p u x

theorem eventually_tread (p : Trail a b) (A : Type) [CommRing A] [Finite A] :
    ∀ᶠ q in 𝓝 p, h.tread hr A q = h.tread hr A p :=
  h.singleton.eventually_tread hr p A

theorem continuous_tread (ℓ : ℕ) [Fact ℓ.Prime]
    (w : X.B b ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (x) :
    Continuous (fun p : Trail a b ↦ w (h.tread hr ℚ_[ℓ] p x)) :=
  h.singleton.continuous_tread (a := a) (b := b) hr ℓ w x

variable (A : Type) [CommRing A] [GalTag A]

theorem tread_linear (p : Trail a b) : (h.tread hr A p).Linear A :=
  h.singleton.tread_linear hr A p

theorem tread_refl (x) : h.tread hr A (.refl a) x = x :=
  h.singleton.tread_refl (a := a) hr A x

theorem tread_trans (p : Trail a b) (q : Trail b c) (x) :
    h.tread hr A (p.trans q) x = h.tread hr A q (h.tread hr A p x) :=
  h.singleton.tread_trans hr p q A x

theorem tread_naturality (k : Y.Woven) (f : X ⟶ Y) (p : Trail a b) (x) :
    h.tread hr A p (f.B a A x) = f.B b A (k.tread hr A p x) :=
  h.singleton.tread_naturality hr k.singleton (Dia.ofHom f) p A x

theorem tread_path (p : Path a b) (x) :
    h.tread hr A (.path p) x = X.motion (.universal R) A p x :=
  h.singleton.tread_path hr p A x

theorem tread_gal {K : Type} [Field K] [IsAlgClosed K]
    (r : R →+* K) (σ τ : K →+* ℂ) (x) :
    h.tread hr A (.gal r σ τ) x = X.gal A r σ τ x :=
  h.singleton.tread_gal hr r σ τ A x

theorem tread_ofEq (e : a = b) (x) :
    h.tread hr A (.ofEq e) x =
      bPull ((ptTransport e).inv.app X).hom.continuous A x :=
  h.singleton.tread_ofEq hr e A x

private theorem tread_bCup_aux (p : Trail a b) :
    ∀ (C : Type) [CommRing C] [GalTag C] x y,
      h.singleton.tread hr C p ((Theory.PairRule.vertex X).ptPair a C x y) =
        (Theory.PairRule.vertex X).ptPair b C
          (h.singleton.tread hr C p x) (h.singleton.tread hr C p y) := by
  refine Dia.adic_eq₂ (Et.ft _ _) (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intro C _ _ x y
    have e := h.singleton.rep hr C
    exact (p.binary hr.ardy e e e (fun s x y ↦ bCup (X.pt s) C x y)
      (fun r x y ↦ (h.universal.motionQ_bCup (.mk r) x y).symm)
      (fun r σ τ x y ↦ (X.gal_bCup r σ τ C x y).symm) x y).symm
  · simp only [Dia.Woven.extB_tread, Theory.PairRule.extB_ptPair, implies_true]
  · simp only [map_nsmul, AddMonoidHom.smul_apply, implies_true]

theorem tread_bCup (p : Trail a b) (x y) :
    h.tread hr A p (bCup _ A x y) =
      bCup _ A (h.tread hr A p x) (h.tread hr A p y) :=
  h.tread_bCup_aux hr p A x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Woven
