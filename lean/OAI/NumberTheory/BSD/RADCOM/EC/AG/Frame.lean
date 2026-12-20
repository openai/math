module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Spec
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Frames over products of local rings -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n : Type} [Fintype m] [DecidableEq m]

namespace Mat

section
variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S]
  {f : Matrix m m R}

lemma unit_det (u : IsUnit f) : IsUnit f.det := (Matrix.isUnit_iff_isUnit_det _).mp u

lemma inv_mul (u : IsUnit f) : f⁻¹ * f = 1 := Matrix.nonsing_inv_mul _ (unit_det u)
lemma mul_inv (u : IsUnit f) : f * f⁻¹ = 1 := Matrix.mul_nonsing_inv _ (unit_det u)

lemma cancel_left (u : IsUnit f) {g h : Matrix m n R} (e : f*g = f*h) : g = h := by
  simpa only [← Matrix.mul_assoc, inv_mul u, Matrix.one_mul] using congrArg (f⁻¹ * ·) e

lemma cancel_right (u : IsUnit f) {g h : Matrix n m R} (e : g*f = h*f) : g = h := by
  simpa only [Matrix.mul_assoc, mul_inv u, Matrix.mul_one] using congrArg (· * f⁻¹) e

lemma map_unit (φ : F) (u : IsUnit f) : IsUnit (f.map φ) :=
  u.map ((φ : R →+* S).mapMatrix)

lemma map_inv (φ : F) (u : IsUnit f) : f⁻¹.map φ = (f.map φ)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, inv_mul u, map_one]

end

lemma isUnit_fn {f : Matrix m m X.Fn} :
    IsUnit f ↔ ∀ ⦃R⦄ (x : X R), IsUnit (f.map (Fn.eval x)) := by
  refine ⟨fun u _ _ => map_unit _ u, fun h => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Fn.isUnit_iff]
  intro R x
  change IsUnit (Fn.eval x f.det)
  rw [AlgHom.map_det]
  exact unit_det (h x)

end Mat

namespace Bundle

/-- A global frame written in pointwise coordinates. -/
structure Frame (V : Bundle X m) (e : Matrix m m X.Fn) : Prop where
  mem : e ∈ (free X m).hom V
  unit : IsUnit e

namespace Frame

variable {V : Bundle X m} {e : Matrix m m X.Fn}

lemma one : (free X m).Frame 1 := ⟨one_mem _, isUnit_one⟩

lemma inv_mul (h : V.Frame e) : e⁻¹ * e = 1 := Mat.inv_mul h.unit
lemma mul_inv (h : V.Frame e) : e * e⁻¹ = 1 := Mat.mul_inv h.unit

lemma inv_mem (h : V.Frame e) : e⁻¹ ∈ V.hom (free X m) :=
  Bundle.inv_mem h.mem h.inv_mul h.mul_inv

lemma pull (h : V.Frame e) (u : Y ⟶ X) : (V.pull u).Frame (e.map u.comap) :=
  ⟨(comap_mem u h.mem : _), Mat.map_unit _ h.unit⟩

lemma base (h : V.Frame e) (φ : A →+* B) :
    (V.base φ).Frame (e.map (X.extend φ)) :=
  ⟨(extend_mem φ h.mem : _), Mat.map_unit _ h.unit⟩

variable [Fintype n] [DecidableEq n] {W : Bundle X n} {d : Matrix n n X.Fn}

lemma mem_iff (he : V.Frame e) (hd : W.Frame d) (f : Matrix n m X.Fn) :
    f ∈ V.hom W ↔ ∀ i j, (d⁻¹ * f * e) i j ∈ X.Reg := by
  rw [← mem_free_free]
  refine ⟨fun h => mul_mem (mul_mem hd.inv_mem h) he.mem, fun h => ?_⟩
  have k := mul_mem (mul_mem hd.mem h) he.inv_mem
  rwa [← Matrix.mul_assoc d, ← Matrix.mul_assoc d, hd.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, he.mul_inv, Matrix.mul_one] at k

end Frame

end Bundle

namespace Line

structure Frame (L : Line X) (s : X.Fn) : Prop where
  mem : s ∈ L.sects
  unit : IsUnit s

namespace Frame

variable {L M : Line X} {s t : X.Fn}

lemma one : (0 : Line X).Frame 1 := ⟨one_mem, isUnit_one⟩

lemma mul (h : L.Frame s) (k : M.Frame t) : (L+M).Frame (s*t) :=
  ⟨mul_mem h.mem k.mem, h.unit.mul k.unit⟩

open scoped Ring

lemma inv (h : L.Frame s) : (-L).Frame s⁻¹ʳ :=
  ⟨inv_mem_of_mul h.mem (Ring.mul_inverse_cancel _ h.unit), h.unit.ringInverse⟩

lemma pull (h : L.Frame s) (u : Y ⟶ X) : (L.pull u).Frame (u.comap s) :=
  ⟨L.comap_mem u h.mem, h.unit.map u.comap⟩

lemma base (h : L.Frame s) (φ : A →+* B) :
    (L.base φ).Frame (X.extend φ s) :=
  ⟨L.extend_mem φ h.mem, h.unit.map (X.extend φ)⟩

lemma bundle_iff {e : Matrix Unit Unit X.Fn} :
    L.bundle.Frame e ↔ L.Frame (e () ()) := by
  constructor
  · intro h
    exact ⟨(L.mem_bundle_sects).mp h.mem, by simpa using Mat.unit_det h.unit⟩
  · intro h
    exact ⟨(L.mem_bundle_sects).mpr h.mem, (Matrix.isUnit_iff_isUnit_det _).mpr
      (by simpa using h.unit)⟩

lemma bundle (h : L.Frame s) : L.bundle.Frame (Matrix.of fun _ _ => s) :=
  bundle_iff.mpr h

end Frame

end Line

lemma Bundle.Frame.twist {L : Line X} {s : X.Fn} {V : Bundle X m} {e : Matrix m m X.Fn}
    (h : V.Frame e) (k : L.Frame s) : (V.twist L).Frame (s • e) := by
  refine ⟨Bundle.smul_mem k.mem h.mem, ?_⟩
  rw [Algebra.smul_def]
  exact (k.unit.map (algebraMap X.Fn _)).mul h.unit

namespace Space

/-- Every bundle admits a frame. -/
def FF (X : Space A) : Prop :=
  ∀ ⦃m : Type⦄ [Fintype m] [DecidableEq m] (V : Bundle X m), ∃ e, V.Frame e

lemma FF.line (h : X.FF) (L : Line X) : ∃ s, L.Frame s := by
  obtain ⟨e,he⟩ := h L.bundle
  exact ⟨_, Line.Frame.bundle_iff.mp he⟩

lemma FF.iso (h : X.FF) (d : X ≅ Y) : Y.FF := by
  intro m _ _ V
  obtain ⟨e,he⟩ := h (V.pull d.hom)
  have eq : (V.pull d.hom).pull d.inv = V := congrArg V.pull d.inv_hom_id
  exact ⟨_, eq ▸ he.pull d.inv⟩

end Space

namespace Bundle

section product

variable {ι : Type} (R : ι → LR A) (V : Bundle (Spec A (∀ i, R i)) m)

/-- Canonical frame, identity on the given tuple of local rings. -/
def piFrame : Matrix m m (Spec A (∀ i, R i)).Fn :=
  Mat.fn fun g => V.act ⟨g, Grid.proj R⟩

lemma piFrame_eval {S} (g : Grid R S) :
    (piFrame R V).map (Fn.eval g) = V.act ⟨g, Grid.proj R⟩ := rfl

lemma piFrame_proj (i : ι) :
    (piFrame R V).map (Fn.eval (Grid.proj R i)) = 1 := V.proj ..

lemma frame_piFrame : V.Frame (piFrame R V) where
  mem := mem_from_free.mpr fun _ t => V.comp t.x t.grid (Grid.proj R)
  unit := Mat.isUnit_fn.mpr fun _ _ => V.unit _

lemma piFrame_unique {e : Matrix m m (Spec A (∀ i, R i)).Fn}
    (he : e ∈ (free _ m).hom V) (h : ∀ i, e.map (Fn.eval (Grid.proj R i)) = 1) :
    e = piFrame R V := by
  apply Mat.fn_ext
  intro S g
  have k := mem_hom_grid.mp he g (Grid.proj R)
  simp only [free_act, Matrix.mul_one, h, Grid.mat_one] at k
  exact k

end product

section helpers

variable {V : Bundle X m} {s : Matrix m Unit X.Fn}

lemma comap_sect_mem (u : Y ⟶ X) (hs : s ∈ V.sects) :
    s.map u.comap ∈ (V.pull u).sects := (comap_mem u hs : _)

lemma extend_sect_mem (φ : A →+* B) (hs : s ∈ V.sects) :
    s.map (X.extend φ) ∈ (V.base φ).sects := (extend_mem φ hs : _)

end helpers

end Bundle

lemma Space.FF.spec_pi {ι : Type} (R : ι → LR A) : (Spec A (∀ i, R i)).FF :=
  fun _ _ _ V => ⟨_, V.frame_piFrame R⟩

section initial

variable {D : LR A} {x : X D}

/-- X represented by a local ring with universal point x. -/
def Space.Universal (x : X D) : Prop :=
  ∀ S, Function.Bijective (fun g : D →ₐ[A] (S : LR A) => X.mapOne g x)

lemma Space.Universal.spec (D : LR A) :
    Universal (X := Spec A D) (D := D) (AlgHom.id A D) :=
  fun _ => Function.bijective_id

lemma Space.Universal.pt (A : Type) [CommRing A] [IsLocalRing A] :
    Universal (X := pt A) (D := LR.of A A) () :=
  fun _ => ⟨fun _ _ _ => AlgHom.ext fun a =>
    (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm, fun _ => ⟨Algebra.ofId A _, rfl⟩⟩

namespace Bundle

variable (V : Bundle X m)

def Γeval (x : X D) : V.sects →ₗ[A] Matrix m Unit D where
  toFun s := s.val.map (Fn.eval x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma Γeval_apply (x : X D) (s : V.sects) :
    V.Γeval x s = s.val.map (Fn.eval x) := rfl

lemma free_eval_bijective [Fintype n] [DecidableEq n] (h : Universal x) :
    Function.Bijective (fun s : (free X n).hom V => s.val.map (Fn.eval x)) := by
  constructor
  · intro s t e
    apply Subtype.ext
    apply Mat.fn_ext
    intro S y
    obtain ⟨g,rfl⟩ := (h S).2 y
    have eq (s : (free X n).hom V) :
        s.val.map (Fn.eval (X.mapOne g x)) =
          V.act (.one g x) * (s.val.map (Fn.eval x)).map g :=
      mem_from_free.mp s.property (.one g x)
    change s.val.map (Fn.eval x) = t.val.map (Fn.eval x) at e
    rw [eq, eq, e]
  · intro M
    choose φ hφ using fun S => (h S).2
    let f : Matrix m n X.Fn := Mat.fn fun {S} y =>
      V.act (.one (φ S y) x) * M.map (φ S y)
    have ef {S : LR A} (g : D →ₐ[A] S) : f.map (Fn.eval (X.mapOne g x)) =
        V.act (.one g x) * M.map g := by
      dsimp only [f]
      rw [Mat.fn_eval, show φ S (X.mapOne g x) = g from (h S).1 (hφ S _)]
    refine ⟨⟨f, ?_⟩, ?_⟩
    · rw [mem_hom_grid]
      intro ι R S g y
      rw [free_act, Matrix.mul_one]
      choose k hk using fun i => (h (R i)).2 (y i)
      rw [← funext hk]
      let u := g.comp (AlgHom.pi k)
      have em : X.mapOne u x = X.map g (fun i => X.mapOne (k i) x) :=
        X.map_thenMap (fun i => Grid.one (k i)) g (fun _ => x)
      have ea : V.act (.one u x) = V.act ⟨g,fun i => X.mapOne (k i) x⟩ *
          g.mat (fun i => V.act (.one (k i) x)) :=
        V.comp (fun i => Grid.one (k i)) g (fun _ => x)
      rw [← em, ef, ea, Matrix.mul_assoc]
      simp_rw [ef]
      rw [Grid.mat_mul]
      rfl
    · simpa using ef (AlgHom.id A D)

lemma Γeval_bijective (h : Universal x) :
    Function.Bijective (V.Γeval x) :=
  V.free_eval_bijective h

end Bundle

lemma Space.Universal.ff (h : Universal x) : X.FF := by
  intro I _ _ V
  obtain ⟨s,e⟩ := (V.free_eval_bijective (n := I) h).2 1
  change s.val.map (Fn.eval x) = 1 at e
  refine ⟨_, s.property, Mat.isUnit_fn.mpr ?_⟩
  intro S y
  obtain ⟨g,rfl⟩ := (h S).2 y
  have eq : s.val.map (Fn.eval (X.mapOne g x)) =
      V.act (.one g x) * (s.val.map (Fn.eval x)).map g :=
    Bundle.mem_from_free.mp s.property (.one g x)
  rw [eq, e, Mat.map_one, Matrix.mul_one]
  exact V.unit _

lemma Line.eval_bijective (L : Line X) (h : Universal x) :
    Function.Bijective (fun s : L.sects => s.val x) := by
  constructor
  · intro s t e
    apply L.sectsEquiv.injective
    apply (L.bundle.Γeval_bijective h).1
    exact Matrix.ext (fun _ _ => e)
  · intro a
    obtain ⟨f,e⟩ := (L.bundle.Γeval_bijective h).2 (Matrix.of fun _ _ => a)
    exact ⟨L.sectsEquiv.symm f, Matrix.ext_iff.mpr e () ()⟩

end initial

/-- Total coefficient readback for scalar functions. Inverse to `coord`
on regular functions (proved with the affine calculation). -/
def Spec.coeff [Algebra A B] : (Spec A B).Fn → B :=
  Function.invFun (Spec.coord A B)

end OAI.NumberTheory.BSD.RADCOM.AG
