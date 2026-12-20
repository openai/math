module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.FrameDerivative
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Bend


@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

namespace TickForm

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S]
    {X Y : AGp (Sp k)} {s : (Sp k).pt R} {t : (Sp k).pt S}

private def spot (x : X.pt s) (v : Y.Tan s) :=
  (pairPt (X.liftDual s x) v.pt).val

private lemma spot_jet (x : X.pt s) (v : Y.Lie s) :
    spot x (Y.lieTan s v) =
      (translate ((inl X Y).pt s x) ((inr X Y).d s v)).dualPt := by
  rw [dualPt_translate, ← pairPt_fst_snd (_ + _)]
  simp [spot]

private def shade (x : X.pt s) (v : Y.Tan s) (u : (X.prod Y).alg.X.Rawˣ) :=
  Ink.fromU ((spot x v).evalU u)

private lemma der (x : X.pt s) (u : X.alg.X.Rawˣ) :
    ∃ l : X.Lie s →ₗ[R] R, ∀ v,
      Ink.tick (Ink.fromU ((translate x v).dualPt.evalU u)) = l v := by
  refine ⟨x.val.eval (u⁻¹).val • derivRaw x u, fun v => ?_⟩
  apply Ink.tick_ext
  change ((translate x v).dualPt.eval u).fst * _ = ((translate x v).dualPt.eval u).snd
  rw [Scheme.Hom.Tangent.eval_dualPt]
  change x.val.eval u * _ = _
  rw [LinearMap.smul_apply, smul_eq_mul, derivRaw_apply, ← mul_assoc,
    ← map_mul, Units.mul_inv, map_one, one_mul]
  rfl

private lemma shade_linear (x : X.pt s) (u : (X.prod Y).alg.X.Rawˣ) :
    ∃ l : Y.Tan s →ₗ[R] R, ∀ v, Ink.tick (shade x v u) = l v := by
  obtain ⟨l,h⟩ := der ((inl X Y).pt s x) u
  refine ⟨l ∘ₗ ((inr X Y).d s ∘ₗ (Y.lieTan s).symm.toLinearMap), fun v => ?_⟩
  obtain ⟨v,rfl⟩ := (Y.lieTan s).surjective v
  rw [shade, spot_jet, h, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private lemma exists_raw
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}, X.pt s → Ink R)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S) [IsLocalHom φ]
      (h : s.map φ = t) (x : X.pt s), f (X.map φ h x) = Ink.map φ (f x)) :
    ∃ a : X.alg.X.Rawˣ, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s), Ink.fromU (x.val.evalU a) = f x := by
  let b : (GmGroup k).Cochain X.alg :=
    ⟨fun x => (Ink.toric _).symm (f ((X.rawEquiv _).symm x))⟩
  have l : b.Local := by
    constructor
    intro R S _ _ _ _ s t φ _ h x
    obtain ⟨x,rfl⟩ := (X.rawEquiv _).surjective x
    simp [b,m,transferPt_rawEquiv]
  exact ⟨b.unit, fun x => (Ink.un.injective (l.unit_eval (X.rawEquiv _ x)) :
      Ink.fromU (x.val.evalU b.unit) = Ink.toric _ _).trans (by simp [b])⟩

private lemma right_linear
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → Y.pt s → Ink R)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S) [IsLocalHom φ]
      (h : s.map φ = t) (x : X.pt s) (y : Y.pt s),
      f (X.map φ h x) (Y.map φ h y) = Ink.map φ (f x y))
    (x : X.pt s) :
    ∃ b : Y.Tan s →ₗ[R] R, ∀ v, b v = Ink.tick (f (X.liftDual s x) v.pt) := by
  obtain ⟨a,ha⟩ := exists_raw (fun z => f ((fst X Y).pt _ z) ((snd X Y).pt _ z))
    (by intros; simp [m])
  obtain ⟨l,hl⟩ := shade_linear x a
  refine ⟨l, fun v => ?_⟩
  rw [← hl, shade, spot, ha]; simp

variable (B : Biext X Y)

lemma linear_l (x x' : X.pt s) :
    ∃ l : Y.Tan s →ₗ[R] R, ∀ v,
      l v = Ink.tick (B.l (X.liftDual s x) (X.liftDual s x') v.pt) := by
  simpa using right_linear (fun z => B.l ((fst X X).pt _ z) ((snd X X).pt _ z))
    (by intros; simp [B.local_l]) (pairPt x x')

lemma tick_r (x : X.pt s) (v w : Y.Tan s) :
    Ink.tick (B.r (X.liftDual s x) v.pt w.pt) = 0 := by
  obtain ⟨l,h⟩ := right_linear
    (fun a z => B.r a ((fst Y Y).pt _ z) ((snd Y Y).pt _ z))
    (by intros; simp [B.local_r]) x
  simpa [h] using map_add l ((inl Y Y).tanPt s v) ((inr Y Y).tanPt s w)

variable {X' Y' : AGp (Sp k)} {C : Biext X' Y'} {f : X ⟶ X'} {g : Y' ⟶ Y}

variable {B} in
lemma linear_bend (σ : SBend B C f g) (x : X.pt s) :
    ∃ l : Y'.Tan s →ₗ[R] R, ∀ v, l v = Ink.tick (σ.val (X.liftDual s x) v.pt) :=
  right_linear σ.val σ.at_local x

lemma linear_gap (φ : R →+* S) (x : X.pt s) :
    ∃ l : Y.Tan s →ₛₗ[φ] S, ∀ v, l v =
      Ink.tick (gap B.L (mapCoeff φ) (X.liftDual s x) v.pt) := by
  obtain ⟨u,hu⟩ := B.L.exists_frame' (((inl X Y).pt s x).val.support)
  obtain ⟨l,hl⟩ := shade_linear x u
  obtain ⟨m,hm⟩ := shade_linear (X.map φ rfl x) u
  refine ⟨m.comp (Y.tanMap φ rfl) - φ.toSemilinearMap.comp l, fun v => ?_⟩
  have hv : B.L.RegAt (spot x v).support u.val := by
    obtain ⟨v,rfl⟩ := (Y.lieTan s).surjective v
    rwa [spot_jet, Scheme.Hom.Tangent.support_dualPt]
  have hz : (spot x v).map (mapCoeff φ) =
      spot (X.map φ rfl x) (Y.tanMap φ rfl v) := by
    rw [spot, ← val_map _ (thick_map φ (s := s) rfl), map_pairPt, spot, pt_tanMap]
    simp [liftDual, map_map, mapCoeff_comp_algebraMap]
  change m (Y.tanMap φ rfl v) - φ (l v) = _
  rw [sub_eq_iff_eq_add, ← hm, ← hl, ← Ink.tick_map, shade, ← hz,
      LineBundle.evalU_travel _ _ hv, Ink.fromU_mul, map_add]
  rfl

end TickForm

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
