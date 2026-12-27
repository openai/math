module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Scale

/-!
# Double patches: input geometry

A family of double covers presented with two explicit charts
above the projective line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

abbrev Plane := QP.ps ℚ Bool

def psVal (i : Bool) (x : Plane.space.All) : ℂ :=
  (PS.Point.exists_inChart (x.pt)).choose_spec.normed i

theorem coords (x : Plane.space.All) :
    PS.Point.Coords x.pt (fun i ↦ psVal i x) :=
  (PS.Point.exists_inChart x.pt).choose_spec.coords

theorem psVal_cover (x : Plane.space.All) : ∃ i, psVal i x ≠ 0 := by
  obtain ⟨i,h⟩ := PS.Point.exists_inChart x.pt
  exact ⟨i, isUnit_iff_ne_zero.mp (((coords x).inChart_iff i).mp h)⟩

private theorem region (x : Plane.space.All) (i) :
    x ∈ (PS.aff ℚ i).region ↔ psVal i x ≠ 0 :=
  (PS.aff_contains ℚ i x.pt).trans (((coords x).inChart_iff i).trans isUnit_iff_ne_zero)

private theorem ev_ne {x : Plane.space.All} {i} (hx : psVal i x ≠ 0) :
    ∀ᶠ y in 𝓝 x, psVal i y ≠ 0 :=
  ((PS.aff ℚ i).region_mem ((region x i).mpr hx)).mono fun _ ↦ (region _ i).mp

private theorem ps_ratio {x : Plane.space.All} {i} (hx : psVal i x ≠ 0) (j) :
    AlgAt ((psVal i)⁻¹ * psVal j) x := by
  let c : Plane.space.AffChart := PS.aff ℚ i
  let a : Bool → c.S := (PS.taut ℚ i).z
  have ai : a i = 1 := (PS.taut ℚ i).z_self
  have ca : PS.Point.Coords c.pt a := (PS.taut ℚ i).coords
  refine ⟨c,a j,(region x i).mpr hx,?_⟩
  filter_upwards [ev_ne hx] with y hy
  have hy' := (region y i).mpr hy
  let f := c.lift hy'
  have e : PS.Point.Coords y.pt (fun j ↦ f (a j)) := by
    rw [←c.map_lift hy']
    exact ca.map f
  rw [Pi.mul_apply, Pi.inv_apply, c.value_eq hy', inv_mul_eq_iff_eq_mul₀ hy]
  simpa [ai] using ((coords y).cross e j i)

open Classical in
private def frame (x : Plane.space.All) : (Plane.space.All → ℂ)ˣ :=
  let r := psVal (psVal_cover x).choose
  let f y := if r y = 0 then 1 else r y
  have h y : f y ≠ 0 := by unfold f; split <;> simp_all
  ⟨f, f⁻¹, funext fun y ↦ mul_inv_cancel₀ (h y), funext fun y ↦ inv_mul_cancel₀ (h y)⟩

private theorem frame_eq (x) :
    (frame x).val =ᶠ[𝓝 x] psVal (psVal_cover x).choose := by
  filter_upwards [ev_ne (psVal_cover x).choose_spec] with y hy
  exact _root_.ite_eq_right hy

@[no_expose] def hyper : Scale Plane :=
  ⟨frame, by
    intro x
    filter_upwards [(frame_eq x).eventually_nhds] with y hy
    refine AlgAt.congr (ps_ratio (psVal_cover y).choose_spec (psVal_cover x).choose) ?_
    filter_upwards [hy, frame_eq y] with z hz hz'
    simp [hz,hz']⟩

theorem hyper_reg (i) (x) : hyper.Reg (psVal i) x := by
  refine AlgAt.congr (ps_ratio (psVal_cover x).choose_spec i) ?_
  change ((frame x)⁻¹).val * psVal i =ᶠ[𝓝 x] _
  filter_upwards [frame_eq x] with y hy
  simp [hy]

variable {X Z : QP ℚ}

abbrev u (ℓ : X ⟶ Plane) (i : Bool) : X.space.All → ℂ := psVal i ∘ ℓ.hom.allApp
abbrev twistLine (ℓ : X ⟶ Plane) : Scale X := Scale.pull ℓ hyper

theorem u_reg (ℓ : X ⟶ Plane) (i x) : (twistLine ℓ).Reg (u ℓ i) x :=
  AlgAt.comp ℓ.hom (hyper_reg i _)

def pairing {A B : Type} [CommRing A] [CommRing B]
    (h : A →+* B) (t e : B) (p : Polynomial A × Polynomial A) : B :=
  Polynomial.eval₂ h t p.1 + e * Polynomial.eval₂ h t p.2

/-- Chart over one standard projective patch and a base affine.
Ring of this chart free of rank two over its one-variable polynomial
ring, with basis `1` and `e`. -/
structure View (q : X ⟶ Z) (ℓ : X ⟶ Plane) (eta : X.space.All → ℂ)
    (c : Z.space.AffChart) (i : Bool) where
  d : X.space.AffChart
  region (x) : x ∈ d.region ↔ q.hom.allApp x ∈ c.region ∧ u ℓ i x ≠ 0
  maps : d.MapsTo q.hom c
  t : d.S
  e : d.S
  value_t (x) : x ∈ d.region → d.value t x = u ℓ (!i) x / u ℓ i x
  value_e (x) : x ∈ d.region → d.value e x = eta x / (u ℓ i x)^2
  basis : Function.Bijective (pairing maps.map t e)

/-- Double family data. Here `eta` is in coordinates compatible
with the squared `psVal` normalization. Only required to satisfy
the indicated formulas in both charts and deck anti-invariance. -/
structure DoublePatch (q : X ⟶ Z) (ℓ : X ⟶ Plane) (j : X ⟶ X) where
  eta : X.space.All → ℂ
  flip : j ≫ j = 𝟙 X
  flip_q : j ≫ q = q
  flip_ℓ : j ≫ ℓ = ℓ
  flip_eta (x) : eta (j.hom.allApp x) = -eta x
  view (c : Z.space.AffChart) (i : Bool) : View q ℓ eta c i

/-- Tower of double families. -/
inductive Tower : {X Y : QP ℚ} → (X ⟶ Y) → Prop where
  | root (Y : QP ℚ) : Tower (𝟙 Y)
  | graft {X Z Y : QP ℚ} {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X} {p : Z ⟶ Y}
    (d : DoublePatch q ℓ j) (h : Tower p) : Tower (q ≫ p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
