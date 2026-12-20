module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Proj
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Around

/-! The LR space represented by the elliptic curve; the coordinate line. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

section Grid
namespace Proj

variable {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}

def rawPi (P : ∀ i, E.Proj (R i)) : Raw (∀ i, R i) :=
  Raw.pi fun i => (P i).toRaw

def gridRaw (g : Grid R T) (P : ∀ i, E.Proj (R i)) : Raw T :=
  (rawPi P).map g

theorem gridRaw_good (g : Grid R T) (P : ∀ i, E.Proj (R i)) :
    (gridRaw g P).Good E :=
  (Raw.pi_good _ (fun i => (P i).good)).map g.toRingHom

def grid (g : Grid R T) (P : ∀ i, E.Proj (R i)) : E.Proj T :=
  (gridRaw g P).normalize (gridRaw_good g P)

def gridFactor (g : Grid R T) (P : ∀ i, E.Proj (R i)) : Tˣ :=
  (gridRaw g P).factor (gridRaw_good g P)

theorem grid_spec (g : Grid R T) (P : ∀ i, E.Proj (R i)) :
    (rawPi P).map g = (grid g P).scale (gridFactor g P) :=
  Raw.normalize_spec _

theorem grid_eq (g : Grid R T) (P : ∀ i, E.Proj (R i)) {Q : E.Proj T} {a : T} (ha : IsUnit a)
    (h : (rawPi P).map g = Q.scale a) :
    grid g P = Q ∧ (gridFactor g P : T) = a :=
  Raw.normalize_eq _ ha h

theorem grid_eq' (g : Grid R T) (P : ∀ i, E.Proj (R i)) {Q : E.Proj T}
    (h : (rawPi P).map g = Q.toRaw) :
    grid g P = Q ∧ (gridFactor g P : T) = 1 :=
  Raw.normalize_eq' _ h

theorem grid_proj (P : ∀ i, E.Proj (R i)) (i : ι) :
    grid (.proj R i) P = P i ∧ (gridFactor (.proj R i) P : R i) = 1 :=
  grid_eq' _ _ rfl

theorem grid_thenMap (P : ∀ i, E.Proj (R i)) (f : ∀ j, Grid R (S j)) (g : Grid S T) :
    let Q := fun j => grid (f j) P
    grid (.thenMap f g) P = grid g Q ∧
    (gridFactor (.thenMap f g) P : T) =
      (gridFactor g Q : T) * g (fun j => (gridFactor (f j) P : S j)) := by
  intro Q
  let u : ∀ j, S j := fun j => gridFactor (f j) P
  have hu : IsUnit u :=
    IsUnit.of_mul_eq_one (fun j => ↑((gridFactor (f j) P)⁻¹))
      (funext fun j => Units.mul_inv (gridFactor (f j) P))
  have e : (rawPi P).map (AlgHom.pi f) = (rawPi Q).scale u := by
    refine Raw.ext (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Raw.x (grid_spec (f j) P)
    · exact congrArg Raw.y (grid_spec (f j) P)
    · exact congrArg Raw.z (grid_spec (f j) P)
  apply grid_eq _ _ ((gridFactor g Q).isUnit.mul (hu.map g))
  change ((rawPi P).map (AlgHom.pi f)).map g.toRingHom = _
  rw [e, Raw.map_scale, show (rawPi Q).map g.toRingHom = _ from grid_spec g Q,
    Raw.scale_scale]
  rfl

end Proj
end Grid

variable (E A)

/-- The curve as an LR space. -/
abbrev X : Space A where
  pts R := E.Proj R
  map := Proj.grid
  map_proj _ i P := (Proj.grid_proj P i).1
  map_thenMap f g P := (Proj.grid_thenMap P f g).1

/-- Theta, the line inverse to the normalization-factor cocycle. -/
def theta : Line (E.X A) :=
  -{ act := fun t => Proj.gridFactor t.grid t.x
     proj := fun _ i P => (Proj.grid_proj P i).2
     comp := fun f g P => (Proj.grid_thenMap P f g).2 }

def sx : (E.X A).Fn := fun _ P => P.x
def sy : (E.X A).Fn := fun _ P => P.y
def sz : (E.X A).Fn := fun _ P => P.z

variable {A}

theorem base_X (φ : A →+* B) : (E.X A).base φ = E.X B := rfl

theorem base_theta (φ : A →+* B) : (E.theta A).base φ = E.theta B := rfl

theorem extend_sx (φ : A →+* B) : (E.X A).extend φ (E.sx A) = E.sx B := rfl
theorem extend_sy (φ : A →+* B) : (E.X A).extend φ (E.sy A) = E.sy B := rfl
theorem extend_sz (φ : A →+* B) : (E.X A).extend φ (E.sz A) = E.sz B := rfl

variable {R S : LR A}

@[simp] theorem sx_apply (P : E.X A R) : E.sx A P = P.x := rfl
@[simp] theorem sy_apply (P : E.X A R) : E.sy A P = P.y := rfl
@[simp] theorem sz_apply (P : E.X A R) : E.sz A P = P.z := rfl

theorem mapOne_X (f : R →ₐ[A] S) (P : E.X A R) :
    (E.X A).mapOne f P = Proj.map f.toRingHom P := rfl

theorem theta_act (t : (E.X A).Test S) :
    (E.theta A).act t = (Proj.gridFactor t.grid t.x)⁻¹ := rfl

theorem theta_act_one (f : R →ₐ[A] S) (P : E.X A R) :
    (E.theta A).act ⟨.one f, fun _ => P⟩ = (Proj.factor f.toRingHom P)⁻¹ := rfl

private theorem mem_pow_theta (n : ℕ) (s : (E.X A).Fn)
    (h : ∀ {S} (t : (E.X A).Test S),
      t.src s = t.tgt s * (Proj.gridFactor t.grid t.x : S) ^ n) :
    s ∈ (n • E.theta A).sects := by
  intro S t
  rw [h, Line.nsmul_act, theta_act, inv_pow, mul_left_comm,
    ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]

variable (A)

theorem sx_mem : E.sx A ∈ (2 • E.theta A).sects :=
  E.mem_pow_theta _ _ fun t => congrArg Raw.x (Proj.grid_spec t.grid t.x)

theorem sy_mem : E.sy A ∈ (3 • E.theta A).sects :=
  E.mem_pow_theta _ _ fun t => congrArg Raw.y (Proj.grid_spec t.grid t.x)

theorem sz_mem : E.sz A ∈ (E.theta A).sects := by
  intro S t
  have h : t.src (E.sz A) = t.tgt (E.sz A) * (Proj.gridFactor t.grid t.x : S) :=
    congrArg Raw.z (Proj.grid_spec t.grid t.x)
  rw [h, theta_act, mul_left_comm, Units.inv_mul, mul_one]

theorem grid_zero {ι : Type} {R : ι → LR A} {S : LR A}
    (g : Grid R S) :
    Proj.grid g (fun _ => 0) = (0 : E.Proj S) ∧
      (Proj.gridFactor (E := E) g (fun _ => 0) : S) = 1 :=
  Proj.grid_eq' _ _ (Raw.ext (map_one g) (map_one g) (map_zero g))

/-- The origin (without smoothness assumptions). -/
def origin : pt A ⟶ E.X A where
  app {R} _ := (0 : E.Proj R)
  natural g _ := (grid_zero E A g).1.symm

@[simp] theorem origin_apply {R : LR A} (o : pt A R) :
    E.origin A o = (0 : E.Proj R) := rfl

@[simp] theorem theta_origin : (E.theta A).pull (E.origin A) = 0 := by
  apply Line.ext
  intro S t
  have h : Proj.gridFactor (E := E) t.grid (fun _ => 0) = 1 :=
    Units.ext (grid_zero E A t.grid).2
  change (Proj.gridFactor (E := E) t.grid (fun _ => 0))⁻¹ = 1
  rw [h, inv_one]

variable {E A} {Y : Space A}

/-- The theta line restricts strictly to zero on the finite chart. -/
theorem theta_of_affine (f : Y ⟶ E.X A)
    (h : ∀ {R} (y : Y R), IsUnit (f y).z) :
    (E.theta A).pull f = 0 := by
  have e : f.comap (E.sz A) = 1 :=
    Fn.ext _ _ fun y => (f y).z_eq_one (h y)
  have hm := (E.theta A).comap_mem f (E.sz_mem A)
  rw [e] at hm
  apply Line.ext
  intro S t
  apply Units.ext
  simpa using (hm t).symm

theorem theta_pt {F : Type} [Field F] (x : pt F ⟶ E.X F) :
    (E.theta F).pull x = 0 := by
  let P : E.Proj F := value x
  by_cases h : P = 0
  · have e : x = E.origin F := value_injective h
    rw [e, theta_origin]
  have hu : IsUnit P.z := isUnit_iff_ne_zero.mpr (P.z_eq_zero.not.mpr h)
  apply theta_of_affine
  intro R o
  have hmap := hu.map (algebraMap F R)
  rw [P.map_z] at hmap
  rw [← ofValue_value x, ofValue_apply, mapOne_X]
  exact isUnit_of_mul_isUnit_left hmap

end OAI.NumberTheory.BSD.RADCOM.Curve
