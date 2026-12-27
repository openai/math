module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalHom

/-!
# Field-natural is enough

The chart convention uses just points on fields. Full faithfulness via
the generic point and translations; then Galois descent.

Auxiliary result for relating the elliptic-curve and abelian-variety
statements without adding any notion of scheme of the cubic to the
statement layer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [Field K]

/-- An additive transformation on points over fields. -/
structure FieldNat (G H : GS K) where
  app {F : Type} [Field F] (a : K →+* F) : G.pt a →+ H.pt a
  map {F L : Type} [Field F] [Field L] {a : K →+* F} {b : K →+* L}
    (i : F →+* L) (h : i.comp a = b) (x : G.pt a) :
    H.map i h (app a x) = app b (G.map i h x)

namespace FieldNat

variable {G H : GS K} {F : Type} [Field F] (t : FieldNat G H)

def bc (a : K →+* F) : FieldNat (G.bc a) (H.bc a) where
  app b := t.app (b.comp a)
  map i _ x := t.map i _ x

local instance (G : GS K) [G.IsAV] : AlgebraicGeometry.IsIntegral G.space.scheme.left :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.scheme.hom

variable [G.IsAV]

private def rational : H.space.pts G.space.ff :=
  t.app _ G.space.eta

private lemma translate_rational (x : G.pts K) :
    H.space.mapPts (G.translate x).ffMap t.rational =
    (H.translate (t.app _ x)).onPts _ t.rational := by
  let a := algebraMap K G.space.ff
  let z : G.pt a := G.space.eta
  calc
    _ = t.app a (G.space.mapPts _ G.space.eta) := t.map _ _ _
    _ = t.app a (z + G.map (g := a) a rfl x) := by
      rw [Sch.NatHom.map_ffMap]
      exact congrArg (t.app a) (G.translate_app x a _)
    _ = _ := by
      rw [map_add, ← t.map]
      exact (H.translate_app _ _ _).symm

open Sch.Rat

private lemma regular_translate (x : G.pts K) (p : G.space.scheme.left)
    (h : RegularAt t.rational ((G.translate x).scheme.left p)) : RegularAt t.rational p := by
  obtain ⟨z, hz, _⟩ := Sch.ExtendsAt.pull (G.translate x) p (regularAt_iff.mp h)
  let f := H.translate (t.app _ x)
  refine ⟨(inv f).onPts _ z, ?_⟩
  rw [← Sch.NatHom.onPts_mapPts, hz, translate_rational]
  change (f ≫ inv f).onPts _ t.rational = _
  rw [IsIso.hom_inv_id]
  rfl

variable [H.IsAV]

private lemma regular [IsAlgClosed K] (p : G.space.scheme.left) : RegularAt t.rational p := by
  let U := {q | RegularAt t.rational q}
  have hu : IsOpen U := isOpen_regularAt
  obtain ⟨_, hz, z, rfl⟩ := Sch.dense_support.inter_open_nonempty U hu
    ⟨_, regularAt_iff.mpr (Sch.ExtendsAt.generic rfl)⟩
  obtain ⟨w, hw⟩ := G.space.exists_support_specializes p
  change G.pts K at z w
  refine hw.mem_open hu (t.regular_translate (z - w) _ ?_)
  have eq : (G.translate (z - w)).app _ w = z :=
    (translate_onPts_id ..).trans (add_sub_cancel (G := G.pts K) ..)
  rw [← Sch.support_app, eq]
  exact hz

omit [H.IsAV] in
private lemma agrees_generic (f : G.space ⟶ H.space) (hf : f.onPts _ G.space.eta = t.rational)
    (a : K →+* F) (x : G.pt a) (hx : G.space.Generic x) : f.app a x = t.app a x := by
  obtain ⟨i, hi, rfl⟩ := hx.exists_map_eta
  rw [f.naturality]
  exact (congrArg (H.map i hi) hf).trans (t.map _ _ _)

omit [H.IsAV] in
private lemma agrees_bc (f : G.space ⟶ H.space) (hf : f.onPts _ G.space.eta = t.rational)
    (a : K →+* F) : (f.bc a).onPts _ (G.bc a).space.eta = (t.bc a).rational := by
  let X := (G.bc a).space
  let b := algebraMap F X.ff
  apply t.agrees_generic f hf (b.comp a) X.eta
  intro p
  rw [← Sch.probe_bc]
  change G.space.bcProj a (X.probe X.eta p) = _
  rw [X.generic_eta]
  have : Surjective (G.space.bcProj a) := (G.space.fpqc_bcProj (ff_field a)).1.1
  have : IrreducibleSpace (G.space.bc a).scheme.left :=
    inferInstanceAs (IrreducibleSpace X.scheme.left)
  exact (dominant_iff_generic _).mp inferInstance

private lemma increment (f : G.space ⟶ H.space) (hf : f.onPts _ G.space.eta = t.rational)
    (x : G.pts K) : spaceApp f _ x = spaceApp f _ 0 + t.app _ x := by
  let b := algebraMap K K
  have e : G.translate x ≫ f = f ≫ H.translate (t.app _ x) := by
    apply Sch.hom_ext_eta
    change f.onPts _ ((G.translate x).onPts _ _) = (H.translate _).onPts _ (f.onPts _ _)
    rw [← Sch.NatHom.map_ffMap, f.onPts_mapPts, hf, translate_rational]
  have e₀ : f.onPts K ((G.translate x).onPts _ (0 : G.pts K)) =
      (H.translate (t.app b x)).onPts _ (f.onPts K (0 : G.pts K)) :=
    congrArg (fun g => g.onPts K (0 : G.pts K)) e
  rw [translate_onPts_id, zero_add, translate_onPts_id] at e₀
  exact e₀

/-- Agreement on all field points. -/
def Represents (u : G ⟶ H) : Prop :=
  ∀ {L : Type} [Field L] (a : K →+* L) (x : G.pt a), u.app a x = t.app a x

private theorem exists_ac [IsAlgClosed K] : ∃ u, t.Represents u := by
  obtain ⟨f, hf⟩ := exists_hom t.regular
  let z := spaceApp f (algebraMap K K) 0
  let g := f ≫ H.translate (-z)
  have app {L : Type} [Field L] (a : K →+* L) (x : G.pt a) : spaceApp g a x = t.app a x := by
    have e₁ : spaceApp f a x = spaceApp f a 0 + t.app a x :=
      (t.bc a).increment _ (t.agrees_bc _ hf a) x
    have e₂ : H.map (g := a) a rfl z = spaceApp f a 0 :=
      (f.naturality a rfl _).symm.trans (congrArg (spaceApp f a) (map_zero (G.map a rfl)))
    calc
      _ = spaceApp f a x + H.map (g := a) a rfl (-z) := H.translate_app ..
      _ = _ := by rw [map_neg, e₁, e₂, add_right_comm, add_neg_cancel, zero_add]
  obtain ⟨u, hu⟩ := of_add_pts g (fun x y => by rw [app, app, app, map_add])
  refine ⟨u, fun a x => ?_⟩
  change spaceApp u.space a x = _
  rw [hu, app]

private lemma galois (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [IsGalois K L] :
    ∃ u : G ⟶ H, (t.bc (algebraMap K L)).Represents (u.baseChange L) := by
  obtain ⟨v, hv⟩ := (t.bc (algebraMap K L)).exists_ac
  have onPts (x : G.pts L) : v.onBase x = t.app _ x := hv (.id _) x
  have hσ (σ : Gal(L/K)) : v.gal σ = v := by
    apply ext_onPts
    intro x
    change G.pts L at x
    change (v.gal σ).onBase x = v.onBase x
    rw [v.gal_onBase, onPts, onPts]
    have natural (y : G.pts L) : σ • t.app _ y = t.app _ (σ • y) :=
      t.map _ _ y
    rw [natural, smul_inv_smul]
  obtain ⟨u, hu⟩ := hom_descent v hσ
  exact ⟨u, hu.symm ▸ hv⟩

theorem representation [CharZero K] : ∃ u, t.Represents u := by
  obtain ⟨u, hu⟩ := t.galois (AlgebraicClosure K)
  refine ⟨u, ?_⟩
  intro L _ a x
  let b := algebraMap L (AlgebraicClosure L)
  let := (b.comp a).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  have e : b.comp a = i.toRingHom.comp (algebraMap K (AlgebraicClosure K)) :=
    i.comp_algebraMap.symm
  apply H.map_injective_ff (ff_field b) e
  rw [← u.naturality, t.map]
  exact hu i.toRingHom _

end FieldNat

lemma ext_field {G H : GS K} [G.IsAV] [H.IsAV] {u v : G ⟶ H}
    (e : ∀ {L : Type} [Field L] (a : K →+* L) (x : G.pt a), u.app a x = v.app a x) :
    u = v := by
  apply baseChange_injective (L := AlgebraicClosure K)
  exact ext_onPts fun x => e _ x

lemma ext_field' {G H : GS K} [G.IsAV] [H.IsAV] {u v : G ⟶ H}
    (e : ∀ (L : Type) [Field L] [Algebra K L] (x : G.pts L), u.onPts L x = v.onPts L x) :
    u = v :=
  ext_field fun {L} _ a => @e L _ a.toAlgebra

/-- Full faithfulness on fields, in typeclass notation. -/
theorem of_field_pts {G H : GS K} [G.IsAV] [H.IsAV] [CharZero K]
    (t : ∀ (L : Type) [Field L] [Algebra K L], G.pts L →+ H.pts L)
    (natural : ∀ {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
      (i : F →ₐ[K] L) (x : G.pts F), H.mapPts i (t F x) = t L (G.mapPts i x)) :
    ∃! u : G ⟶ H, ∀ (L : Type) [Field L] [Algebra K L], u.onPts L = t L := by
  let s : FieldNat G H := {
    app := fun {L} _ a => @t L _ a.toAlgebra
    map := by
      intro F L _ _ a b i e x
      let := a.toAlgebra
      let := b.toAlgebra
      exact natural ⟨i, RingHom.congr_fun e⟩ x }
  obtain ⟨u, hu⟩ := s.representation
  have h (L : Type) [Field L] [a : Algebra K L] : u.onPts L = t L := by
    rw [show a = (algebraMap K L).toAlgebra from Algebra.algebra_ext _ _ (fun _ => rfl)]
    exact AddMonoidHom.ext (hu _)
  exact ⟨u, h, fun _ e => ext_field' fun L _ _ _ => by rw [h, e]⟩

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
