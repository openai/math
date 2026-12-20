module

public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.BSD.AG.Curve.Point
import OAI.NumberTheory.ShaFiniteness.Green.Defined
import OAI.NumberTheory.RankCircuits.EC.Standard

/-!
## Proof of the point bridge

Construct the point isomorphism over ℂ using the Weierstrass
group law in both models, then compare coordinates to track Galois
action and restrict to fields of definition.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits RankCircuits.EC ShaFiniteness

variable [CoordAPI] [PointAPI] (E : Geo)

private def RightCoords (f : Pt →+ Curve E (.of ℂ)) : Prop :=
  ∀ P, P ≠ 0 → Z E (f P) = 1 ∧ X E (f P) = E.T.x P ∧ Y E (f P) = E.T.y P

private lemma exists_right :
    ∃ f, RightCoords E f ∧ Function.Bijective f := by
  classical
  let D := standard.curve (F := ℂ) (smooth_char_zero E.disc)
  let e : Pt →+ (E.over ℂ).toAffine.Point := E.curve.map D (RingHom.id ℂ)
  have he : Function.Bijective e :=
    ⟨E.curve.map_injective .., fun Q =>
      (E.curve.mem_range D (RingHom.id ℂ) Q).mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩⟩
  refine ⟨(point E ℂ).comp e, ?_, (point_bijective E ℂ).comp he⟩
  intro P hp
  have hx : D.x (e P) = E.T.x P := E.curve.x_map ..
  have hy : D.y (e P) = E.T.y P := E.curve.y_map ..
  have hn : e P ≠ 0 := mt (map_eq_zero_iff e he.1).mp hp
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  cases h : e P with
  | zero => exact (hn h).elim
  | some x y hh =>
    rw [h] at hx hy
    rw [Z_point_some, X_point_some, Y_point_some]
    exact ⟨rfl,hx,hy⟩

private lemma right : RightCoords E (ofPt E) := by
  unfold ofPt
  obtain ⟨f,hf,-⟩ := exists_right E
  exact Classical.epsilon_spec (p := RightCoords E) ⟨f,hf⟩

private lemma bij : Function.Bijective (ofPt E) := by
  obtain ⟨f,hf,hb⟩ := exists_right E
  suffices he : ofPt E = f by rwa [he]
  ext P
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  obtain ⟨hz,hx,hy⟩ := right E P hp
  obtain ⟨hz',hx',hy'⟩ := hf P hp
  exact Curve.ext (hz.trans hz'.symm) (hx.trans hx'.symm) (hy.trans hy'.symm)

private lemma left : ∀ P, toPt E (ofPt E P) = P := by
  unfold toPt
  refine Classical.epsilon_spec (p := fun g : Curve E (.of ℂ) →+ Pt => ∀ P, g (ofPt E P) = P) ?_
  let e := AddEquiv.ofBijective _ (bij E)
  exact ⟨e.symm.toAddMonoidHom, e.symm_apply_apply⟩

private lemma auto (g : AutC) (P : Pt) :
    test (ofPt E P) g.toRingHom = ofPt E (E.auto g P) := by
  change (Curve E).map (S := .of ℂ) g.toRingHom (ofPt E P) = _
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  obtain ⟨z,x,y⟩ := coords_map (S := .of ℂ) (ofPt E P) g.toRingHom
  obtain ⟨hz,hx,hy⟩ := right E P hp
  obtain ⟨hz',hx',hy'⟩ := right E (E.auto g P) (by simp [hp])
  exact Curve.ext (by rw [z,hz,hz',map_one])
    (by rw [x,hx,hx',Model.auto_x]; rfl)
    (by rw [y,hy,hy',Model.auto_y]; rfl)

variable (F : Amb)

private lemma defined_range (P : Pt) :
    P ∈ Defined E F ↔
    ∃ Q : Curve E (.of F), (Curve E).map F.val.toRingHom Q = ofPt E P := by
  let i := F.val.toRingHom
  rcases eq_or_ne P 0 with rfl|hp
  · exact iff_of_true (Defined E F).zero_mem ⟨0, by simp⟩
  obtain ⟨hz,hx,hy⟩ := right E P hp
  rw [mem_defined]
  constructor
  · rintro ⟨fx,fy⟩
    let x : F := ⟨_,fx⟩
    let y : F := ⟨_,fy⟩
    have hc : IsCoord E (1:F) x y := by
      apply IsCoord.affine
      apply i.injective
      rw [map_pow, map_add, map_add, map_pow, map_mul, map_intCast, map_intCast]
      exact E.curve.on hp
    obtain ⟨Q, qz,qx,qy⟩ := Curve.surj (R := .of F) hc
    refine ⟨Q, ?_⟩
    obtain ⟨z,x',y'⟩ := coords_map (S := .of ℂ) Q F.val.toRingHom
    exact Curve.ext (by rw [z,qz,hz,map_one]) (by rw [x',qx,hx]; rfl) (by rw [y',qy,hy]; rfl)
  · rintro ⟨Q,hQ⟩
    obtain ⟨-,x,y⟩ := coords_map (S := .of ℂ) Q F.val.toRingHom
    rw [← hx, ← hy, ← hQ, x, y]
    exact ⟨(X E Q : F).prop, (Y E Q : F).prop⟩

private lemma field_spec :
    ∀ P : Defined E F, (Curve E).map F.val.toRingHom (ofDefined E F P) = ofPt E P := by
  choose f hf using fun P : Defined E F => (defined_range E F P).mp P.prop
  have hi := Curve.map_injective (R := .of F) (S := .of ℂ) E F.val.toRingHom.injective
  let g : Defined E F →+ Curve E (.of F) :=
    { toFun := f
      map_zero' := hi (by rw [hf]; simp)
      map_add' := fun a b => hi (by rw [hf, Space.map_add, hf, hf]; simp) }
  unfold ofDefined
  exact Classical.epsilon_spec (p := fun i : Defined E F →+ Curve E (.of F) =>
    ∀ P, (Curve E).map F.val.toRingHom (i P) = ofPt E P) ⟨g,hf⟩

private lemma field_bij : Function.Bijective (ofDefined E F) := by
  constructor
  · intro P Q h
    refine Subtype.ext ((bij E).1 ?_)
    rw [← field_spec, h, field_spec]
  · intro Q
    obtain ⟨P,hP⟩ := (bij E).2 ((Curve E).map F.val.toRingHom Q)
    refine ⟨⟨P, (defined_range E F P).mpr ⟨Q,hP.symm⟩⟩, ?_⟩
    apply Curve.map_injective (S := .of ℂ) E F.val.toRingHom.injective
    exact (field_spec E F _).trans hP

public theorem ptAPI_proof : PtAPI where
  coords_ofPt E _ := right E _
  toPt_ofPt := left
  ofPt_toPt E P := by
    obtain ⟨Q,rfl⟩ := (bij E).2 P
    rw [left]
  test_auto_ofPt := auto
  ofDefined_bijective := field_bij
  test_ofDefined := field_spec

end OAI.NumberTheory.BSD.AG.Curve
