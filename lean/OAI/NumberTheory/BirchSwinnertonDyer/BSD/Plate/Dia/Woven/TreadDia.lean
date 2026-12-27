module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WebBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.WebRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail.TrailInduction

/-!
# Tread: arithmetic transport on cohomology

For smooth arithmetic bases (`WebBase`), any woven diagram, and
any `GalTag` (finite or adic coefficients). For finite coefficients
the web on cohomology is representable, so any trail acts directly;
for adic we then extend.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Woven

open Ad.Door Filter _root_.Topology Topology

variable {R : Type} [CommRing R] {a b c : R →+* ℂ}
  {D E : Dia (QP R)} (h : D.Woven) (hr : WebBase R)

section fin

variable (A : Type) [CommRing A] [Finite A]

include hr in
theorem rep : (D.web h A).Representable := by
  obtain ⟨_,ha⟩ := hr
  exact D.web_rep h A _ ha

def treadAdd (p : Trail a b) : (D.pt a).B A →+ (D.pt b).B A :=
  AddMonoidHom.mk' (p.act _ (h.rep hr A)) fun x y ↦
    (p.binary hr.ardy (h.rep hr A) (h.rep hr A) (h.rep hr A)
      (fun b (x y : (D.pt b).B A) ↦ x + y)
      (fun r x y ↦ (D.webAdd h A).tr r (x,y))
      (fun r σ τ x y ↦ (D.webAdd h A).gal r σ τ (x,y)) x y).symm

end fin

def treadSeed (p : Trail a b) : (D.pt a).AdicSeed (D.pt b) where
  app A _ _ := .mkZero (h.treadAdd hr A p)
    (by
      intro i x hx
      let f := h.treadAdd hr A p
      exact (p.naturality (D.webPart h A i) (h.rep hr A) (h.rep hr A) x).trans
        (congrArg f hx.eq))
    (by simp)
  coeff {A B} _ _ _ _ u :=
    p.unary (h.rep hr A) (h.rep hr B)
      (fun b ↦ (D.pt b).coeff u)
      (fun r x ↦ (h.universal.motionQ_coeff u (.mk r) x).symm)
      (fun r σ τ ↦ D.coeff_gal r σ τ u)

/-- Arithmetic transport on cohomology via trail. Extends ordinary
path and Galois transports. -/
def tread (A : Type) [CommRing A] [GalTag A] (p : Trail a b) :
    ((D.pt a).B A).Hom ((D.pt b).B A) := (h.treadSeed hr p).extend A

theorem tread_fin (A : Type) [CommRing A] [Finite A] (p : Trail a b) (x) :
    h.tread hr A p x = p.act _ (h.rep hr A) x := rfl

theorem tread_linear (A : Type) [CommRing A] [GalTag A] (p : Trail a b) :
    (h.tread hr A p).Linear A := (h.treadSeed hr p).linear_extend _

theorem extB_tread {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (p : Trail a b) (u : A →+* B) (x) :
    (D.pt b).extB u (h.tread hr A p x) =
      h.tread hr B p ((D.pt a).extB u x) :=
  (h.treadSeed hr p).extB_extend (Et.ft _ _) (Et.ft _ _) u x

theorem tread_refl :
    ∀ (A : Type) [CommRing A] [GalTag A] x, h.tread hr A (.refl a) x = x := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intros; rfl
  · simp only [extB_tread, implies_true]
  · simp only [map_nsmul, implies_true]

theorem tread_trans (p : Trail a b) (q : Trail b c) :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      h.tread hr A (p.trans q) x = h.tread hr A q (h.tread hr A p x) := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intros; rfl
  · simp only [extB_tread, implies_true]
  · simp only [map_nsmul, implies_true]

theorem tread_naturality (k : E.Woven) {n : ℤ} (f : D.Hom E n) (p : Trail a b) :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      h.tread hr A p ((f.pt a).B A x) = (f.pt b).B A (k.tread hr A p x) := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intro A _ _ x
    exact (p.naturality (f.web h k A) (k.rep hr A) (h.rep hr A) x).symm
  · simp only [extB_tread, extB_B, implies_true]
  · simp only [map_nsmul, implies_true]

theorem tread_path (p : Path a b) :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      h.tread hr A (.path p) x = D.motion (.universal R) A p x := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intros; rfl
  · intros _ _ _ _ _ u x
    rw [h.extB_tread]
    refine iff_of_eq (congrArg (Eq _) ?_)
    exact (h.universal.motionQ_extB u (.mk p) x).symm
  · simp only [map_nsmul, implies_true]

theorem tread_gal {K : Type} [Field K] [IsAlgClosed K]
    (r : R →+* K) (σ τ : K →+* ℂ) :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      h.tread hr A (.gal r σ τ) x = D.gal A r σ τ x := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intros; rfl
  · simp only [extB_tread, extB_gal, implies_true]
  · simp only [map_nsmul, implies_true]

theorem tread_ofEq (e : a = b) :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      h.tread hr A (.ofEq e) x = (D.ptTransport e).inv.B A x := by
  intro A _ _ x
  subst b
  change h.tread hr A (.refl a) x = _
  rw [h.tread_refl]
  simp [Hom.B]

theorem eventually_tread (p : Trail a b) (A : Type) [CommRing A] [Finite A] :
    ∀ᶠ q in 𝓝 p, h.tread hr A q = h.tread hr A p := by
  filter_upwards [p.eventually_act (h.rep hr A)] with q eq
  ext x
  rw [tread_fin, tread_fin, eq]

theorem continuous_tread (ℓ : ℕ) [Fact ℓ.Prime]
    (w : (D.pt b).B ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (x) :
    Continuous (fun p : Trail a b ↦ w (h.tread hr ℚ_[ℓ] p x)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tendsto_galTag (Et.ft _ _) (Et.ft _ _)
    (fun p A _ _ ↦ h.tread hr A p) p ℓ
    (fun p _ _ _ ↦ h.extB_tread hr p)
    (fun A _ _ x ↦ (h.eventually_tread hr p A).mono fun _ e ↦ DFunLike.congr_fun e x) w x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Woven
