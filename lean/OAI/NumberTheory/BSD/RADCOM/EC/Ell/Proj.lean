module
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

/-- Raw coordinates, weights (2,3,1). -/
@[ext]
structure Raw (R : Type) where
  x : R
  y : R
  z : R

section Raw

variable {R S T : Type}

/-- Apply a function to each component. -/
@[simps!]
def Raw.map (f : R → S) (p : Raw R) : Raw S := ⟨f p.x, f p.y, f p.z⟩

variable {ι : Type} {A : ι → Type}

@[simps!]
def Raw.pi (p : ∀ i, Raw (A i)) : Raw (∀ i, A i) :=
  ⟨fun i => (p i).x, fun i => (p i).y, fun i => (p i).z⟩

variable [CommRing R] [CommRing S]

namespace Raw

@[simps!]
def scale (p : Raw R) (u : R) : Raw R :=
  ⟨p.x * u ^ 2, p.y * u ^ 3, p.z * u⟩

@[simp] theorem scale_one (p : Raw R) : p.scale 1 = p := by simp [scale]

theorem scale_scale (p : Raw R) (u v : R) :
    (p.scale u).scale v = p.scale (u * v) := by
  simp [scale, mul_assoc, mul_pow]

theorem map_scale (f : R →+* S) (p : Raw R) (u : R) :
    (p.scale u).map f = (p.map f).scale (f u) := by
  simp [scale, Raw.map]

variable {E : Curve}

/-- Primitive solution, not necessarily normalized. -/
structure Good (p : Raw R) (E : Curve) : Prop where
  eqn : p.y ^ 2 = p.x ^ 3 + E.a * p.x * p.z ^ 4 + E.b * p.z ^ 6
  prim : IsCoprime p.x p.z

theorem Good.map {p : Raw R} (hp : p.Good E) (f : R →+* S) : (p.map f).Good E where
  eqn := by simpa using congrArg f hp.eqn
  prim := hp.prim.map f

variable [∀ i, CommRing (A i)]

theorem pi_good (p : ∀ i, Raw (A i)) (h : ∀ i, (p i).Good E) : (pi p).Good E where
  eqn := by
    funext i
    simpa using (h i).eqn
  prim := by
    choose r s hrs using fun i => (h i).prim
    exact ⟨r, s, funext hrs⟩

theorem Good.eqn_scale {p : Raw R} (hp : p.Good E) (u : R) :
    let q := p.scale u
    q.y ^ 2 = q.x ^ 3 + E.a * q.x * q.z ^ 4 + E.b * q.z ^ 6 := by
  simp only [scale_y, scale_x, scale_z]
  rw [mul_pow, hp.eqn]
  ring

end Raw

theorem coprime_left {x y : R} (hx : IsUnit x) : IsCoprime x y :=
  ⟨↑hx.unit⁻¹, 0, by rw [zero_mul, add_zero]; exact hx.val_inv_mul⟩

theorem unit_or [IsLocalRing R] {x y : R} (h : IsCoprime x y) : IsUnit x ∨ IsUnit y := by
  obtain ⟨_, _, e⟩ := h
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one e).imp
    isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right

end Raw

/-- Points over a local ring in normalized coordinates.
If `z` is a unit we make `z=1`. Otherwise we make `x=y` a unit. -/
structure Proj (E : Curve) (R : Type) [CommRing R] extends Raw R where
  eqn : y ^ 2 = x ^ 3 + E.a * x * z ^ 4 + E.b * z ^ 6
  normal : z = 1 ∨ (¬ IsUnit z ∧ IsUnit x ∧ y = x)

variable {E : Curve} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Proj

theorem toRaw_injective : Function.Injective (toRaw : E.Proj R → Raw R) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

@[ext]
theorem ext {P Q : E.Proj R} (hx : P.x = Q.x) (hy : P.y = Q.y) (hz : P.z = Q.z) :
    P = Q := toRaw_injective (Raw.ext hx hy hz)

theorem z_eq_one (P : E.Proj R) (h : IsUnit P.z) : P.z = 1 :=
  P.normal.resolve_right fun hh => hh.1 h

theorem near (P : E.Proj R) (h : ¬ IsUnit P.z) : IsUnit P.x ∧ P.y = P.x :=
  (P.normal.resolve_left fun hz => h (hz ▸ isUnit_one)).2
theorem x_or_z (P : E.Proj R) : IsUnit P.x ∨ IsUnit P.z := by
  by_cases h : IsUnit P.z
  · exact .inr h
  · exact .inl (P.near h).1

theorem good (P : E.Proj R) : P.toRaw.Good E :=
  ⟨P.eqn, P.x_or_z.elim coprime_left (fun h => (coprime_left h).symm)⟩

/-- Uniqueness of normalization. -/
theorem scale_unique {P Q : E.Proj R} {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (h : P.scale a = Q.scale b) : P = Q ∧ a = b := by
  obtain ⟨hx, hy, hz⟩ := Raw.ext_iff.mp h
  simp only [Raw.scale_x, Raw.scale_y, Raw.scale_z] at hx hy hz
  have iff_z : IsUnit P.z ↔ IsUnit Q.z :=
    ⟨fun hp => isUnit_of_mul_isUnit_left (hz ▸ hp.mul ha : IsUnit (Q.z * b)),
     fun hq => isUnit_of_mul_isUnit_left (hz ▸ hq.mul hb : IsUnit (P.z * a))⟩
  have e : a = b := by
    by_cases hp : IsUnit P.z
    · rwa [P.z_eq_one hp, Q.z_eq_one (iff_z.mp hp), one_mul, one_mul] at hz
    obtain ⟨hu, he⟩ := P.near hp
    rw [he, (Q.near (iff_z.not.mp hp)).2, pow_succ, pow_succ b, ← mul_assoc,
      ← mul_assoc, ← hx] at hy
    exact (hu.mul (ha.pow 2)).mul_left_cancel hy
  subst b
  exact ⟨ext ((ha.pow 2).mul_right_cancel hx) ((ha.pow 3).mul_right_cancel hy)
    (ha.mul_right_cancel hz), rfl⟩

variable [IsLocalRing R]

instance : Zero (E.Proj R) :=
  ⟨⟨⟨1,1,0⟩, by simp, Or.inr ⟨not_isUnit_zero, isUnit_one, rfl⟩⟩⟩

@[simp] theorem x_zero : (0 : E.Proj R).x = 1 := rfl
@[simp] theorem y_zero : (0 : E.Proj R).y = 1 := rfl
@[simp] theorem z_zero : (0 : E.Proj R).z = 0 := rfl

@[simp] theorem z_eq_zero (P : E.Proj R) : P.z = 0 ↔ P = 0 := by
  refine ⟨fun hz => ?_, fun h => h ▸ z_zero⟩
  obtain ⟨hu, he⟩ := P.near (hz ▸ not_isUnit_zero)
  have e : P.x ^ 2 = P.x ^ 3 := by simpa [he, hz] using P.eqn
  have hx : P.x = 1 := (hu.pow 2).mul_left_cancel (by rw [mul_one, ← pow_succ]; exact e.symm)
  exact ext hx (he.trans hx) hz

end Proj

namespace Raw

open IsLocalRing

variable [IsLocalRing R] {p : Raw R}

theorem Good.near (hp : p.Good E) (h : ¬ IsUnit p.z) : IsUnit p.x ∧ IsUnit p.y := by
  have hx := (unit_or hp.prim).resolve_right h
  refine ⟨hx, ?_⟩
  rw [← residue_ne_zero_iff_isUnit] at hx h ⊢
  rw [not_ne_iff] at h
  intro hy
  have e := congrArg (residue R) hp.eqn
  simp [h, hy] at e
  exact pow_ne_zero _ hx e.symm

theorem Good.exists_scale (hp : p.Good E) : ∃ t : E.Proj R × Rˣ, p = t.1.scale t.2 := by
  by_cases hz : IsUnit p.z
  · let u := hz.unit
    let P : E.Proj R := ⟨p.scale ↑u⁻¹, hp.eqn_scale _, .inl hz.mul_val_inv⟩
    refine ⟨(P,u), ?_⟩
    change p = (p.scale ↑u⁻¹).scale u
    rw [scale_scale, Units.inv_mul, scale_one]
  obtain ⟨hx, hy⟩ := hp.near hz
  let u := hy.unit⁻¹ * hx.unit
  have e : p.y * ↑u = p.x := by
    dsimp only [u]
    rw [Units.val_mul, ← mul_assoc, hy.mul_val_inv, one_mul]
    exact hx.unit_spec
  have he : (p.scale u).y = (p.scale u).x := by
    rw [scale_y, scale_x, pow_succ', ← mul_assoc, e]
  let P : E.Proj R := ⟨p.scale u, hp.eqn_scale _,
    .inr ⟨fun h => hz (isUnit_of_mul_isUnit_left h), hx.mul (u.isUnit.pow 2), he⟩⟩
  refine ⟨(P,u⁻¹), ?_⟩
  change p = (p.scale u).scale ↑u⁻¹
  rw [scale_scale, Units.mul_inv, scale_one]

/-- Normalize a primitive raw solution. -/
def normalize (p : Raw R) (hp : p.Good E) : E.Proj R :=
  hp.exists_scale.choose.1

/-- Factor by which normalized coordinates are scaled to recover input. -/
def factor (p : Raw R) (hp : p.Good E) : Rˣ :=
  hp.exists_scale.choose.2

theorem normalize_spec (hp : p.Good E) :
    p = (p.normalize hp).scale (p.factor hp) :=
  hp.exists_scale.choose_spec

theorem normalize_eq (hp : p.Good E) {P : E.Proj R} {a : R} (ha : IsUnit a)
    (h : p = P.scale a) : p.normalize hp = P ∧ (p.factor hp : R) = a :=
  Proj.scale_unique (p.factor hp).isUnit ha ((normalize_spec hp).symm.trans h)

theorem normalize_eq' (hp : p.Good E) {P : E.Proj R}
    (h : p = P.toRaw) : p.normalize hp = P ∧ (p.factor hp : R) = 1 :=
  normalize_eq hp isUnit_one (by rw [scale_one]; exact h)

end Raw

namespace Proj

variable [IsLocalRing S]

/-- Map coordinates and normalize. -/
def map (f : R →+* S) (P : E.Proj R) : E.Proj S :=
  (P.toRaw.map f).normalize (P.good.map f)

def factor (f : R →+* S) (P : E.Proj R) : Sˣ :=
  (P.toRaw.map f).factor (P.good.map f)

theorem map_spec (f : R →+* S) (P : E.Proj R) :
    P.toRaw.map f = (P.map f).scale (P.factor f) :=
  Raw.normalize_spec _

theorem map_eq (f : R →+* S) (P : E.Proj R) {Q : E.Proj S} {a : S} (ha : IsUnit a)
    (h : P.toRaw.map f = Q.scale a) : P.map f = Q ∧ (P.factor f : S) = a :=
  Raw.normalize_eq _ ha h

theorem map_eq' (f : R →+* S) (P : E.Proj R) {Q : E.Proj S}
    (h : P.toRaw.map f = Q.toRaw) : P.map f = Q ∧ (P.factor f : S) = 1 :=
  Raw.normalize_eq' _ h

theorem map_x (f : R →+* S) (P : E.Proj R) :
    f P.x = (P.map f).x * (P.factor f : S)^2 :=
  congrArg Raw.x (P.map_spec f)

theorem map_y (f : R →+* S) (P : E.Proj R) :
    f P.y = (P.map f).y * (P.factor f : S)^3 :=
  congrArg Raw.y (P.map_spec f)

theorem map_z (f : R →+* S) (P : E.Proj R) :
    f P.z = (P.map f).z * (P.factor f : S) :=
  congrArg Raw.z (P.map_spec f)

@[simp] theorem map_id (P : E.Proj S) : P.map (RingHom.id S) = P :=
  (P.map_eq' _ rfl).1

@[simp] theorem factor_id (P : E.Proj S) : P.factor (RingHom.id S) = 1 :=
  Units.ext (P.map_eq' _ rfl).2

theorem map_comp_spec [IsLocalRing T] (f : R →+* S) (g : S →+* T) (P : E.Proj R) :
    P.map (g.comp f) = (P.map f).map g ∧
      (P.factor (g.comp f) : T) = ↑((P.map f).factor g) * g (P.factor f) := by
  apply P.map_eq _ ((Units.isUnit _).mul ((P.factor f).isUnit.map g))
  change (P.toRaw.map f).map g = _
  rw [P.map_spec f, Raw.map_scale, (P.map f).map_spec g, Raw.scale_scale]

theorem map_map [IsLocalRing T] (f : R →+* S) (g : S →+* T) (P : E.Proj R) :
    (P.map f).map g = P.map (g.comp f) :=
  (P.map_comp_spec f g).1.symm

theorem factor_eq_one_of_local (f : R →+* S) [IsLocalHom f] (P : E.Proj R) :
    P.factor f = 1 := by
  let Q : E.Proj S :=
    ⟨P.toRaw.map f, (P.good.map f).eqn, by
      rcases P.normal with h | ⟨hn, hu, he⟩
      · exact .inl (by simp [h])
      · exact .inr ⟨(isUnit_map_iff f _).not.mpr hn, hu.map f, congrArg f he⟩⟩
  exact Units.ext (P.map_eq' f (Q := Q) rfl).2

theorem toRaw_map_of_local (f : R →+* S) [IsLocalHom f] (P : E.Proj R) :
    (P.map f).toRaw = P.toRaw.map f := by
  simpa [P.factor_eq_one_of_local f] using (P.map_spec f).symm

private theorem raw_map_zero [IsLocalRing R] (f : R →+* S) :
    (0 : E.Proj R).toRaw.map f = (0 : E.Proj S).toRaw := by
  ext <;> simp

@[simp] theorem map_zero [IsLocalRing R] (f : R →+* S) :
    map f (0 : E.Proj R) = 0 :=
  (map_eq' _ _ (raw_map_zero f)).1

@[simp] theorem factor_zero [IsLocalRing R] (f : R →+* S) :
    factor f (0 : E.Proj R) = 1 :=
  Units.ext (map_eq' _ _ (raw_map_zero f)).2

def affine (x y : R) (h : E.On x y) : E.Proj R :=
  ⟨⟨x,y,1⟩, by simpa [On] using h, .inl rfl⟩

@[simp] theorem x_affine (x y : R) (h : E.On x y) : (affine x y h).x = x := rfl
@[simp] theorem y_affine (x y : R) (h : E.On x y) : (affine x y h).y = y := rfl
@[simp] theorem z_affine (x y : R) (h : E.On x y) : (affine x y h).z = 1 := rfl

theorem on (P : E.Proj R) (hz : IsUnit P.z) : E.On P.x P.y := by
  simpa [On, P.z_eq_one hz] using P.eqn

theorem affine_xy (P : E.Proj R) (hz : IsUnit P.z) : affine P.x P.y (P.on hz) = P :=
  ext rfl rfl (P.z_eq_one hz).symm

@[simp] theorem affine_ne_zero [IsLocalRing R] (x y : R) (h : E.On x y) :
    affine x y h ≠ 0 := by
  rw [Ne, ← z_eq_zero]
  exact one_ne_zero

omit [IsLocalRing S] in
theorem on_map (f : R →+* S) (x y : R) (h : E.On x y) :
    E.On (f x) (f y) := by
  unfold On at h ⊢
  simpa using congrArg f h

omit [IsLocalRing S] in
private theorem raw_map_affine (f : R →+* S) (x y : R) (h : E.On x y) :
    (affine x y h).toRaw.map f = (affine (f x) (f y) (on_map f x y h)).toRaw := by
  ext <;> simp

@[simp] theorem map_affine (f : R →+* S) (x y : R) (h : E.On x y) :
    (affine x y h).map f = affine (f x) (f y) (on_map f x y h) :=
  (map_eq' _ _ (raw_map_affine f x y h)).1

@[simp] theorem factor_affine (f : R →+* S) (x y : R) (h : E.On x y) :
    (affine x y h).factor f = 1 :=
  Units.ext (map_eq' _ _ (raw_map_affine f x y h)).2

variable {F : Type} [Field F]

@[elab_as_elim]
theorem cases {motive : E.Proj F → Prop} (zero : motive 0)
    (affine : ∀ x y h, motive (affine x y h))
    (P : E.Proj F) : motive P := by
  by_cases hz : P.z = 0
  · rw [(P.z_eq_zero).mp hz]; exact zero
  · rw [← P.affine_xy (isUnit_iff_ne_zero.mpr hz)]
    apply affine

end Proj

variable {F L : Type} [Field F] [Field L]

def Point.toProj : E.Point F → E.Proj F
  | .zero => 0
  | .some x y h => Proj.affine x y ((E.equation_iff x y).mp h.1)

@[simp] theorem Point.toProj_zero : (0 : E.Point F).toProj = 0 := rfl

@[simp] theorem Point.toProj_affine [E.Smooth F] (x y : F) (h : E.On x y) :
    (E.affine x y h).toProj = Proj.affine x y h := rfl

theorem Point.toProj_bijective [E.Smooth F] :
    Function.Bijective (Point.toProj : E.Point F → E.Proj F) := by
  constructor
  · intro P Q
    induction P using E.cases (F := F) <;> induction Q using E.cases (F := F)
    · simp
    · simp only [toProj_zero, toProj_affine]
      rw [eq_comm]
      simp
    · simp
    · intro h
      simp only [Point.toProj_affine, Proj.ext_iff, Proj.x_affine, Proj.y_affine] at h
      obtain ⟨rfl,rfl,_⟩ := h
      rfl
  · intro P
    induction P using Proj.cases with
    | zero => exact ⟨0,rfl⟩
    | affine x y h => exact ⟨E.affine x y h,rfl⟩

@[simp] theorem Point.toProj_map (f : F →+* L) (P : E.Point F) :
    (E.map f P).toProj = P.toProj.map f := by
  cases P with
  | zero => exact (Proj.map_zero _).symm
  | some x y h => exact (Proj.map_affine f x y ((E.equation_iff x y).mp h.1)).symm

namespace Proj

def neg (P : E.Proj R) : E.Proj R := by
  classical
  exact if h : IsUnit P.z then
    ⟨⟨P.x, -P.y, P.z⟩, by simpa using P.eqn, .inl (P.z_eq_one h)⟩
  else
    ⟨⟨P.x, P.y, -P.z⟩, by dsimp; rw [P.eqn]; ring,
      .inr ⟨by simpa using h, P.near h⟩⟩

instance : Neg (E.Proj R) := ⟨neg⟩

theorem toRaw_neg_of_isUnit (P : E.Proj R) (h : IsUnit P.z) :
    (-P).toRaw = ⟨P.x, -P.y, P.z⟩ := by
  change P.neg.toRaw = _
  simp [neg, h]

theorem toRaw_neg_of_nonunit (P : E.Proj R) (h : ¬ IsUnit P.z) :
    (-P).toRaw = ⟨P.x, P.y, -P.z⟩ := by
  change P.neg.toRaw = _
  simp [neg, h]

@[simp] theorem x_neg (P : E.Proj R) : (-P).x = P.x := by
  change P.neg.x = _
  unfold neg; split <;> rfl

theorem z_neg_sq (P : E.Proj R) : (-P).z ^ 2 = P.z ^ 2 := by
  change P.neg.z ^ 2 = _
  unfold neg; split <;> simp

theorem yz_neg (P : E.Proj R) : (-P).y * (-P).z = -(P.y * P.z) := by
  change P.neg.y * P.neg.z = _
  unfold neg; split <;> simp

end Proj

theorem neg_affine_eq [E.Smooth F] (x y : F) (h : E.On x y) :
    -(E.affine x y h) = E.affine x (-y) (by simpa [On] using h) := by
  ext <;> simp

theorem Point.toProj_neg [E.Smooth F] (P : E.Point F) :
    (-P).toProj = -P.toProj := by
  apply Proj.toRaw_injective
  induction P using E.cases (F := F) with
  | zero =>
    rw [neg_zero, toProj_zero, Proj.toRaw_neg_of_nonunit _ (by simp)]
    rw [Proj.z_zero, neg_zero]
    rfl
  | affine =>
    rw [neg_affine_eq, toProj_affine, toProj_affine, Proj.toRaw_neg_of_isUnit _ (by simp)]
    rfl

end OAI.NumberTheory.BSD.RADCOM.Curve
