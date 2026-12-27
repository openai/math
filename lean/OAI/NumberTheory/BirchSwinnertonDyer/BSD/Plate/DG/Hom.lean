module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGBasic
public import Mathlib.Algebra.Module.Pi

/-!
# Homogeneous chain maps

`DG.Hom A B i`: homogeneous chain maps of any degree; degree 0 by default.
Four composition operations differing in output degree; equalities of
heterogeneous morphisms usually best stated pointwise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

/-- Degree-`i` chain maps. -/
structure Hom (A B : DG) (i : ℤ := 0) extends A →+ B where
  map_deg : OfDeg A B i toAddMonoidHom
  d_map (x : A) : B.d (toAddMonoidHom x) = tw i (toAddMonoidHom (A.d x))

variable {A B C D : DG} {i j k : ℤ}

namespace Hom

instance : FunLike (A.Hom B i) A B where
  coe f := f.toAddMonoidHom
  coe_injective := by
    rintro ⟨f,_,_⟩ ⟨g,_,_⟩ h
    obtain rfl : f = g := DFunLike.coe_injective h
    rfl

instance : AddMonoidHomClass (A.Hom B i) A B where
  map_zero f := f.map_zero'
  map_add f := f.map_add'

@[ext] theorem ext {f g : A.Hom B i} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : A →+ B) (h k) : ⇑(mk (i:=i) f h k) = ⇑f := rfl

section

variable (f : A.Hom B i)

@[simp] theorem coe_toAddMonoidHom : ⇑f.toAddMonoidHom = ⇑f := rfl
@[simp] theorem toFun_eq : f.toFun = ⇑f := rfl

theorem ofDeg : OfDeg A B i f := f.map_deg

theorem deg {x} (hx : A.Deg j x) : B.Deg (j+i) (f x) := f.ofDeg hx

@[simp] theorem part_apply (j) (x) :
    B.part j (f x) = f (A.part (j-i) x) :=
  f.ofDeg.part j x

theorem map_part (j) (x) : f (A.part j x) = B.part (j+i) (f x) := by simp

@[simp] theorem odd_apply (x) : B.odd (f x) = tw i (f (A.odd x)) := f.ofDeg.odd x

@[simp] theorem par_apply (j) (x) :
    B.par j (f x) = tw (j*i) (f (A.par j x)) :=
  f.ofDeg.par j x

@[simp] theorem d_apply (x) : B.d (f x) = tw i (f (A.d x)) := f.d_map x

theorem map_d (x) : f (A.d x) = tw i (B.d (f x)) := by simp

theorem cycle {x} (hx : A.Cycle x) : B.Cycle (f x) := by simp [Cycle, hx.eq]

theorem boundary {x} (hx : A.Boundary x) : B.Boundary (f x) := by
  rcases hx with ⟨x,rfl⟩
  rw [f.map_d]
  exact (boundary_d ..).tw i

theorem deg_of (inj : Function.Injective f) {x} (hx : B.Deg j (f x)) :
    A.Deg (j-i) x :=
  inj ((f.part_apply j x).symm.trans hx.eq)

theorem cycle_of (inj : Function.Injective f) {x} (hx : B.Cycle (f x)) :
    A.Cycle x :=
  inj (by rw [map_d, hx.eq, map_zero, tw_zero])

theorem lift_deg {y} (dy : B.Deg j y) (h : ∃ x, f x = y) :
    ∃ x, A.Deg (j-i) x ∧ f x = y := by
  rcases h with ⟨x,rfl⟩
  exact ⟨_,deg_part ..,(f.part_apply j x).symm.trans dy.eq⟩

/-- Change the stated degree without a cast on data. -/
def cast (e : i = j) : A.Hom B j :=
  ⟨f, by subst j; exact f.ofDeg, by subst j; exact f.d_apply⟩

@[simp] theorem cast_apply (e : i = j) (x) : f.cast e x = f x := rfl

@[simp] theorem cast_rfl : f.cast rfl = f := rfl

def sliceMap (j k : ℤ) (h : j+i = k) : A.slice j →+ B.slice k :=
  (f.toAddMonoidHom.comp (A.slice j).subtype).codRestrict _
    fun x => (f.deg (mem_slice.mp x.property)).cast h

@[simp] theorem coe_sliceMap (j k h) (x) :
    (f.sliceMap j k h x : B) = f x := rfl

end

section

def mkZero (f : A →+ B) (g : Graded A B f) (d : ∀ x, B.d (f x) = f (A.d x)) :
    A.Hom B :=
  ⟨f,ofDeg_zero.mpr g,d⟩

@[simp] theorem mkZero_apply (f : A →+ B) (g d) (x) : mkZero f g d x = f x := rfl

variable (f : A.Hom B)

theorem graded : Graded A B f := ofDeg_zero.mp f.ofDeg
theorem deg₀ {x} (h : A.Deg i x) : B.Deg i (f x) := f.graded h

theorem part_apply₀ (i x) : B.part i (f x) = f (A.part i x) := by simp
theorem odd_apply₀ (x) : B.odd (f x) = f (A.odd x) := by simp
theorem d_apply₀ (x) : B.d (f x) = f (A.d x) := f.d_apply x

theorem deg_of₀ (inj : Function.Injective f) {x} (hx : B.Deg i (f x)) : A.Deg i x := by
  simpa using f.deg_of inj hx

theorem lift_deg₀ {y} (dy : B.Deg i y) (h : ∃ x, f x = y) :
    ∃ x, A.Deg i x ∧ f x = y := by
  simpa using f.lift_deg dy h

def slice (i : ℤ) : A.slice i →+ B.slice i := f.sliceMap i i (add_zero _)

@[simp] theorem coe_slice (i) (x) : (f.slice i x : B) = f x := rfl

end
end Hom

def id (A : DG) : A.Hom A := .mkZero (.id _) (fun _ _ h => h) (fun _ => rfl)

@[simp] theorem id_apply (A : DG) (x) : A.id x = x := rfl

def differential (A : DG) : A.Hom A 1 :=
  ⟨A.d, fun _ _ => Deg.d, by simp⟩

@[simp] theorem differential_apply (A : DG) (x) : A.differential x = A.d x := rfl

namespace Hom

def compose (f : B.Hom C j) (g : A.Hom B i) : A.Hom C (i+j) where
  toAddMonoidHom := f.toAddMonoidHom.comp g.toAddMonoidHom
  map_deg _ _ hx := (f.deg (g.deg hx)).cast (add_assoc ..)
  d_map x := by simp [tw_add_apply, tw_comm j i]

def composeLeft (f : B.Hom C) (g : A.Hom B i) : A.Hom C i :=
  (f.compose g).cast (add_zero _)

def composeRight (f : B.Hom C i) (g : A.Hom B) : A.Hom C i :=
  (f.compose g).cast (zero_add _)

def comp (f : B.Hom C) (g : A.Hom B) : A.Hom C := f.compose g

@[simp] theorem compose_apply (f : B.Hom C j) (g : A.Hom B i) (x) :
    f.compose g x = f (g x) := rfl

@[simp] theorem composeLeft_apply (f : B.Hom C) (g : A.Hom B i) (x) :
    f.composeLeft g x = f (g x) := rfl

@[simp] theorem composeRight_apply (f : B.Hom C i) (g : A.Hom B) (x) :
    f.composeRight g x = f (g x) := rfl

@[simp] theorem comp_apply (f : B.Hom C) (g : A.Hom B) (x) :
    f.comp g x = f (g x) := rfl

@[simp] theorem id_comp (f : A.Hom B) : B.id.comp f = f := rfl
@[simp] theorem comp_id (f : A.Hom B) : f.comp A.id = f := rfl

theorem comp_assoc (f : C.Hom D) (g : B.Hom C) (h : A.Hom B) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

section Inversion

variable (f : A.Hom B i) (h : Function.Bijective f)

/-- Inverse of a bijection, of degree minus that of the original map. -/
def inverse : B.Hom A (-i) where
  toAddMonoidHom := (AddEquiv.ofBijective f h).symm
  map_deg j x hx := by
    rw [← sub_eq_add_neg]
    apply f.deg_of h.1
    exact ((AddEquiv.ofBijective f h).apply_symm_apply x).symm ▸ hx
  d_map x := by
    apply h.1
    rw [map_tw, f.map_d]
    let g := ((AddEquiv.ofBijective f h).symm : B →+ A)
    have e (x) : f (g x) = x := (AddEquiv.ofBijective f h).apply_symm_apply x
    change tw i (B.d (f (g x))) = tw (-i) (f (g (B.d x)))
    rw [e,e,tw_neg_apply]

@[simp] theorem apply_inverse (x) : f (f.inverse h x) = x :=
  (AddEquiv.ofBijective f h).apply_symm_apply x
@[simp] theorem inverse_apply (x) : f.inverse h (f x) = x :=
  (AddEquiv.ofBijective f h).symm_apply_apply x

theorem bijective_inverse : Function.Bijective (f.inverse h) :=
  (AddEquiv.ofBijective f h).symm.bijective

end Inversion

def inverse₀ (f : A.Hom B) (h : Function.Bijective f) : B.Hom A := f.inverse h

@[simp] theorem apply_inverse₀ (f : A.Hom B) (h : Function.Bijective f) (x) :
    f (f.inverse₀ h x) = x := f.apply_inverse h x
@[simp] theorem inverse₀_apply (f : A.Hom B) (h : Function.Bijective f) (x) :
    f.inverse₀ h (f x) = x := f.inverse_apply h x

section Add

instance : Zero (A.Hom B i) := ⟨⟨0,fun _ _ _ => deg_zero .., by simp⟩⟩
instance : Add (A.Hom B i) :=
  ⟨fun f g => ⟨f.toAddMonoidHom + g.toAddMonoidHom,
    fun _ _ h => (f.deg h).add (g.deg h), by simp⟩⟩
instance : Neg (A.Hom B i) :=
  ⟨fun f => ⟨-f.toAddMonoidHom,fun _ _ h => (f.deg h).neg, by simp⟩⟩
instance : _root_.Sub (A.Hom B i) :=
  ⟨fun f g => ⟨f.toAddMonoidHom - g.toAddMonoidHom,
    fun _ _ h => (f.deg h).sub (g.deg h), by simp⟩⟩

@[simp] theorem zero_apply (x) : (0 : A.Hom B i) x = 0 := rfl
@[simp] theorem add_apply (f g : A.Hom B i) (x) : (f+g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : A.Hom B i) (x) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : A.Hom B i) (x) : (f-g) x = f x - g x := rfl
end Add
end Hom

/-- Scalar multiplication on a complex as chain map. -/
def scale (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] (r : R) : A.Hom A :=
  .mkZero (DistribSMul.toAddMonoidHom A r) (fun _ _ h => h.smul r) (A.d_smul r)

@[simp] theorem scale_apply (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] (r : R) (x) :
    A.scale R r x = r • x := rfl

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Hom

section
variable [Module R B] [B.Linear R]

instance : SMul R (A.Hom B i) := ⟨fun r => (B.scale R r).composeLeft⟩

@[simp] theorem smul_apply (r : R) (f : A.Hom B i) (x) : (r • f) x = r • f x := rfl

end

instance : SMul ℕ (A.Hom B i) :=
  ⟨fun n f => ⟨n • f.toAddMonoidHom,
    fun j x h => by
      change B.Deg _ (n • f x)
      simp [Deg,(f.deg h).eq],
    fun x => by
      change B.d (n • f x) = tw _ (n • f _)
      simp [smul_tw]⟩⟩

@[simp] theorem nsmul_apply (n : ℕ) (f : A.Hom B i) (x) : (n • f) x = n • f x := rfl

instance : AddCommGroup (A.Hom B i) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [Module R B] [B.Linear R] : Module R (A.Hom B i) :=
  Function.Injective.module R
    (⟨⟨DFunLike.coe,rfl⟩, fun _ _ => rfl⟩ : A.Hom B i →+ (A → B))
    DFunLike.coe_injective (fun _ _ => rfl)

/-- Evaluation. -/
def eval (x : A) : A.Hom B i →+ B where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem eval_apply (x : A) (f : A.Hom B i) : eval x f = f x := rfl

@[simp] theorem tw_apply (j) (f : A.Hom B i) (x) : tw j f x = tw j (f x) :=
  map_tw (eval x) ..

@[simp] theorem sum_apply {I : Type*} (s : Finset I) (f : I → A.Hom B i) (x) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x :=
  map_sum (eval x) ..

section Semilinearity

/-- Semilinear along `σ`. No chain-level compatibility of the scalars
is presumed here (it belongs in `DG.Linear` instances). -/
def Semilinear (f : A.Hom B i) [Module R A] [Module S B] (σ : R →+* S) : Prop :=
  ∀ r x, f (r • x) = σ r • f x

abbrev Linear (f : A.Hom B i) (R : Type) [CommRing R] [Module R A] [Module R B] : Prop :=
  f.Semilinear (.id R)

theorem Linear.map_smul [Module R A] [Module R B] {f : A.Hom B i} (hf : f.Linear R)
    (r : R) (x) : f (r • x) = r • f x :=
  hf r x

theorem linear_int (f : A.Hom B i) : f.Linear ℤ := fun _ _ => map_zsmul ..

namespace Semilinear

variable [Module R A] [Module S B] {σ : R →+* S} {f g : A.Hom B i}

theorem map_smul (hf : f.Semilinear σ) (r x) : f (r • x) = σ r • f x := hf r x

def map (hf : f.Semilinear σ) : A →ₛₗ[σ] B where
  __ := f
  map_smul' := hf

@[simp] theorem map_apply (hf : f.Semilinear σ) (x) : hf.map x = f x := rfl

theorem cast (hf : f.Semilinear σ) (e : i = j) : (f.cast e).Semilinear σ := hf

theorem zero : (0 : A.Hom B i).Semilinear σ := by intro; simp

theorem add (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (f+g).Semilinear σ := by intro; simp [hf.map_smul, hg.map_smul, smul_add]

theorem neg (hf : f.Semilinear σ) : (-f).Semilinear σ := by intro; simp [hf.map_smul]

theorem sub (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (f-g).Semilinear σ := by intro; simp [hf.map_smul, hg.map_smul, smul_sub]

theorem smul [B.Linear S] (hf : f.Semilinear σ) (s : S) :
    (s • f).Semilinear σ := by
  intro r x
  rw [smul_apply, smul_apply, hf.map_smul, smul_comm]

theorem sum {I : Type*} {s : Finset I} {u : I → A.Hom B i} (hu : ∀ i ∈ s, (u i).Semilinear σ) :
    (∑ i ∈ s, u i).Semilinear σ :=
  Finset.sum_induction u (fun f => f.Semilinear σ) (fun _ _ => add) zero hu

theorem sliceMap [A.Linear R] [B.Linear S] (hf : f.Semilinear σ) (j k e)
    (r : R) (x) :
    f.sliceMap j k e (r • x) = σ r • f.sliceMap j k e x :=
  Subtype.ext (hf r _)

def slice [A.Linear R] [B.Linear S] {f : A.Hom B} (hf : f.Semilinear σ) (i) :
    A.slice i →ₛₗ[σ] B.slice i where
  __ := f.slice i
  map_smul' := hf.sliceMap i i (add_zero _)

@[simp] theorem slice_apply [A.Linear R] [B.Linear S] {f : A.Hom B}
    (hf : f.Semilinear σ) (i) (x) :
    hf.slice i x = f.slice i x := rfl

variable [Module T C] {τ : S →+* T}

theorem compose {g : B.Hom C j} (hg : g.Semilinear τ) (hf : f.Semilinear σ) :
    (g.compose f).Semilinear (τ.comp σ) := by
  intro; simp [hf.map_smul, hg.map_smul]

theorem composeLeft {g : B.Hom C} (hg : g.Semilinear τ) (hf : f.Semilinear σ) :
    (g.composeLeft f).Semilinear (τ.comp σ) := hg.compose hf

theorem composeRight {f : A.Hom B} {g : B.Hom C j} (hg : g.Semilinear τ) (hf : f.Semilinear σ) :
    (g.composeRight f).Semilinear (τ.comp σ) := hg.compose hf

theorem comp {f : A.Hom B} {g : B.Hom C} (hg : g.Semilinear τ) (hf : f.Semilinear σ) :
    (g.comp f).Semilinear (τ.comp σ) := hg.compose hf

theorem inverse {τ : S →+* R} (hf : f.Semilinear σ) (h : Function.Bijective f)
    (e : Function.RightInverse τ σ) : (f.inverse h).Semilinear τ := by
  intro s x
  apply h.1
  rw [hf.map_smul, apply_inverse, apply_inverse, e]

end Semilinear

theorem Linear.inverse [Module R A] [Module R B] {f : A.Hom B i} (hf : f.Linear R)
    (h : Function.Bijective f) : (f.inverse h).Linear R :=
  Semilinear.inverse hf h (fun _ => rfl)

end Semilinearity
end Hom

theorem id_linear (A : DG) (R : Type) [CommRing R] [Module R A] : A.id.Linear R :=
  fun _ _ => rfl

theorem differential_linear (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] :
    A.differential.Linear R :=
  A.d_smul

theorem scale_linear (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] (r) :
    (A.scale R r).Linear R :=
  fun _ _ => smul_comm ..

namespace Hom

section Graph

/-- Criteria realizing `P` as graph of a degree-`i` chain map. -/
structure Graph (A B : DG) (i : ℤ) (P : A → B → Prop) : Prop where
  total (x) : ∃ y, P x y
  unique {x y z} : P x y → P x z → y = z
  add {x x' y y'} : P x y → P x' y' → P (x+x') (y+y')
  part {x y} : P x y → ∀ j, P (A.part j x) (B.part (j+i) y)
  d {x y} : P x y → P (A.d x) (tw i (B.d y))

variable {P : A → B → Prop}

namespace Graph

def hom (h : Graph A B i P) : A.Hom B i where
  toFun x := (h.total x).choose
  map_add' x y := h.unique (h.total _).choose_spec (h.add (h.total _).choose_spec (h.total _).choose_spec)
  map_zero' := by
    have z := (h.total 0).choose_spec
    exact add_eq_left.mp (h.unique (h.add z z) (by simpa using z))
  map_deg j x hx := h.unique (by simpa [hx.eq] using h.part (h.total x).choose_spec j)
    (h.total _).choose_spec
  d_map x := by
    rw [eq_comm, tw_eq_comm]
    exact h.unique (h.total _).choose_spec (h.d (h.total x).choose_spec)

theorem spec (h : Graph A B i P) (x : A) : P x (h.hom x) := (h.total x).choose_spec

theorem eq (h : Graph A B i P) {x : A} {y : B} (hxy : P x y) : h.hom x = y :=
  h.unique (h.spec x) hxy

theorem semilinear [Module R A] [Module S B] {σ : R →+* S} (h : Graph A B i P)
    (hs : ∀ {x y}, P x y → ∀ r, P (r • x) (σ r • y)) :
    h.hom.Semilinear σ :=
  fun r x => h.eq (hs (h.spec x) r)

end Graph
end Graph

section Lift

variable (g : B.Hom C) (f : A.Hom C i) (inj : Function.Injective g)
  (h : ∀ x, ∃ y, g y = f x)

include inj h in
theorem graph_lift : Graph A B i (fun x y => g y = f x) where
  total := h
  unique h₁ h₂ := inj (h₁.trans h₂.symm)
  add h₁ h₂ := by simp [h₁, h₂]
  part e j := by rw [← g.part_apply₀, e, f.map_part]
  d e := by rw [map_tw, ← g.d_apply₀, e]; simp

/-- Lift through an injective degree-zero chain map. -/
def lift : A.Hom B i := (graph_lift g f inj h).hom

@[simp] theorem apply_lift (x) : g (g.lift f inj h x) = f x :=
  (graph_lift g f inj h).spec x

end Lift

section Desc

variable (f : A.Hom B) (g : A.Hom C i) (surj : Function.Surjective f)
  (h : ∀ x, f x = 0 → g x = 0)

include surj h in
theorem graph_desc : Graph B C i (fun y z => ∃ x, f x = y ∧ g x = z) where
  total y := by obtain ⟨x,rfl⟩ := surj y; exact ⟨_,x,rfl,rfl⟩
  unique := by
    rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,e,rfl⟩
    rw [← sub_eq_zero, ← map_sub]
    apply h
    simp [e]
  add := by
    rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨x+y,map_add ..,map_add ..⟩
  part := by
    rintro _ _ ⟨x,rfl,rfl⟩ j
    exact ⟨A.part j x,(f.part_apply₀ j x).symm,g.map_part j x⟩
  d := by
    rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨A.d x,(f.d_apply₀ x).symm,g.map_d x⟩

/-- Descend along a surjective degree-zero chain map. -/
def desc : B.Hom C i := (graph_desc f g surj h).hom

@[simp] theorem desc_apply (x) : f.desc g surj h (f x) = g x :=
  (graph_desc f g surj h).eq ⟨x,rfl,rfl⟩

end Desc

section Criteria

theorem Semilinear.of_injective [Module R A] [Module S B] [Module S C] {σ : R →+* S}
    {f : A.Hom B i} (g : B.Hom C j) (inj : Function.Injective g) (hg : g.Linear S)
    (h : ∀ r x, g (f (r • x)) = σ r • g (f x)) : f.Semilinear σ := by
  intro r x
  apply inj
  rw [h, hg.map_smul]

theorem Semilinear.of_surjective [Module R A] [Module R B] [Module S C] {σ : R →+* S}
    {g : B.Hom C j} (f : A.Hom B i) (surj : Function.Surjective f) (hf : f.Linear R)
    (h : ∀ r x, g (f (r • x)) = σ r • g (f x)) : g.Semilinear σ := by
  intro r y
  obtain ⟨x,rfl⟩ := surj y
  rw [← hf.map_smul, h]

theorem injective_of_deg (f : A.Hom B i)
    (h : ∀ j x, A.Deg j x → f x = 0 → x = 0) : Function.Injective f := by
  rw [injective_iff_map_eq_zero f]
  intro x hx
  apply part_ext
  intro j
  rw [map_zero]
  apply h j _ (deg_part ..)
  rw [map_part, hx, map_zero]

theorem surjective_of_deg (f : A.Hom B i)
    (h : ∀ j y, B.Deg j y → ∃ x, f x = y) : Function.Surjective f := by
  intro y
  induction y using DG.induction with
  | deg => exact h _ _ ‹_›
  | add _ _ h₁ h₂ =>
    obtain ⟨x,rfl⟩ := h₁
    obtain ⟨y,rfl⟩ := h₂
    exact ⟨_,map_add _ x y⟩

theorem injective_sliceMap (f : A.Hom B i) (inj : Function.Injective f) (j k h) :
    Function.Injective (f.sliceMap j k h) :=
  fun _ _ he => Subtype.ext (inj (congrArg Subtype.val he))

theorem surjective_sliceMap (f : A.Hom B i) (surj : Function.Surjective f) (j k h) :
    Function.Surjective (f.sliceMap j k h) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,hx,e⟩ := f.lift_deg (mem_slice.mp hy) (surj y)
  exact ⟨⟨x,hx.cast (by omega)⟩,Subtype.ext e⟩

theorem injective_iff_slice (f : A.Hom B) :
    Function.Injective f ↔ ∀ i, Function.Injective (f.slice i) := by
  refine ⟨fun h _ => f.injective_sliceMap h .., fun h => f.injective_of_deg ?_⟩
  intro i x hx e
  exact congrArg Subtype.val (show (⟨x,hx⟩ : A.slice i) = 0 from h i (by rw [map_zero]; exact Subtype.ext e))

theorem surjective_iff_slice (f : A.Hom B) :
    Function.Surjective f ↔ ∀ i, Function.Surjective (f.slice i) := by
  refine ⟨fun h _ => f.surjective_sliceMap h _ _ (add_zero _), fun h => f.surjective_of_deg ?_⟩
  intro i y hy
  obtain ⟨x,e⟩ := h i ⟨y,hy⟩
  exact ⟨x,congrArg Subtype.val e⟩

theorem bijective_iff_slice (f : A.Hom B) :
    Function.Bijective f ↔ ∀ i, Function.Bijective (f.slice i) := by
  simp only [Function.Bijective, f.injective_iff_slice, f.surjective_iff_slice, forall_and]

end Criteria
end Hom

theorem Vanishes.of_injective (h : B.Vanishes i) (f : A.Hom B) (inj : Function.Injective f) :
    A.Vanishes i :=
  fun _ hx => inj ((h (f.deg₀ hx)).trans (map_zero f).symm)

theorem Vanishes.of_surjective (h : A.Vanishes i) (f : A.Hom B) (surj : Function.Surjective f) :
    B.Vanishes i := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := f.lift_deg₀ hy (surj y)
  rw [h hx, map_zero]


theorem GE.of_injective (h : B.GE i) (f : A.Hom B) (inj : Function.Injective f) :
    A.GE i :=
  fun _ hj => (h hj).of_injective f inj

theorem GE.of_surjective (h : A.GE i) (f : A.Hom B) (surj : Function.Surjective f) :
    B.GE i :=
  fun _ hj => (h hj).of_surjective f surj

theorem LE.of_injective (h : B.LE i) (f : A.Hom B) (inj : Function.Injective f) :
    A.LE i :=
  fun _ hj => (h hj).of_injective f inj

theorem LE.of_surjective (h : A.LE i) (f : A.Hom B) (surj : Function.Surjective f) :
    B.LE i :=
  fun _ hj => (h hj).of_surjective f surj

theorem Single.of_injective (h : B.Single i) (f : A.Hom B) (inj : Function.Injective f) :
    A.Single i :=
  fun _ => f.deg_of₀ inj (h _)

theorem Single.of_surjective (h : A.Single i) (f : A.Hom B) (surj : Function.Surjective f) :
    B.Single i := by
  intro y
  obtain ⟨x,rfl⟩ := surj y
  exact f.deg₀ (h x)

theorem Linear.of_injective [Module R A] [Module R B] [B.Linear R]
    (f : A.Hom B i) (inj : Function.Injective f) (hf : f.Linear R) :
    A.Linear R where
  part_smul j r x := inj (by rw [hf.map_smul, f.map_part, f.map_part, hf.map_smul, part_smul])
  d_smul r x := inj (by rw [hf.map_smul, f.map_d, f.map_d, hf.map_smul, d_smul, smul_tw])

theorem Linear.of_surjective [Module R A] [Module R B] [A.Linear R]
    (f : A.Hom B i) (surj : Function.Surjective f) (hf : f.Linear R) :
    B.Linear R where
  part_smul j r y := by
    obtain ⟨x,rfl⟩ := surj y
    rw [← hf.map_smul, f.part_apply, f.part_apply, part_smul, hf.map_smul]
  d_smul r y := by
    obtain ⟨x,rfl⟩ := surj y
    rw [← hf.map_smul, f.d_apply, f.d_apply, d_smul, hf.map_smul, smul_tw]

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
