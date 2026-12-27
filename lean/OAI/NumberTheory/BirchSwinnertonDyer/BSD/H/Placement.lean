module
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

/-!
# Placement geometry

A Euclidean base and finitely many tripods. Independent of the tensor code.
Concrete `Point`, `Plane` etc use dimension 4, seven tripods.
-/

@[ext]
structure Tripod where
  leg : Fin 3
  rad : ℝ
  nonneg : 0 ≤ rad
  canon : rad = 0 → leg = 0

namespace Tripod

instance : Zero Tripod := ⟨⟨0,0,le_rfl,fun _ => rfl⟩⟩

def ray (i : Fin 3) (r : ℝ) : Tripod :=
  if h : 0 < r then ⟨i,r,h.le,fun e => (h.ne' e).elim⟩ else 0

@[simp] theorem rad_zero : rad 0 = 0 := rfl
@[simp] theorem ray_zero (i) : ray i 0 = 0 := by simp [ray]

@[simp] theorem ray_leg_rad (x : Tripod) : ray x.leg x.rad = x := by
  rcases x.nonneg.eq_or_lt with h | h
  · rw [← h, ray_zero]
    exact Tripod.ext (x.canon h.symm).symm h
  · rw [ray,_root_.dite_eq_left h]

theorem rad_ray (i) {r} (hr : 0 ≤ r) : (ray i r).rad = r := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  · rw [ray,_root_.dite_eq_left h]

instance : MetricSpace Tripod where
  dist x y := if x.leg = y.leg then |x.rad - y.rad| else x.rad + y.rad
  dist_self _ := by simp
  dist_comm x y := by rw [abs_sub_comm,add_comm]; simp [eq_comm]
  dist_triangle x y z := by
    split_ifs <;> grind [Tripod.nonneg, abs_eq_max_neg]
  eq_of_dist_eq_zero {x y} h := by
    have hx := x.nonneg
    have hy := y.nonneg
    split at h
    · exact Tripod.ext ‹_› (sub_eq_zero.mp (abs_eq_zero.mp h))
    · exact Tripod.ext ((x.canon (by linarith)).trans (y.canon (by linarith)).symm)
        (by linarith)

theorem dist_def (x y : Tripod) :
    dist x y = if x.leg = y.leg then |x.rad-y.rad| else x.rad+y.rad := rfl

@[simp] theorem dist_zero (x : Tripod) : dist x 0 = x.rad := by
  simp [dist_def,abs_of_nonneg x.nonneg]

theorem dist_ray (i j) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (ray i a) (ray j b) = if i = j then |a-b| else a+b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [ray_zero, dist_comm]
    simp [rad_ray j hb, abs_of_nonneg hb]
  rcases hb.eq_or_lt with rfl | hb
  · simp [rad_ray i ha.le,abs_of_pos ha]
  rw [ray, ray, _root_.dite_eq_left ha, _root_.dite_eq_left hb]; rfl

/-- Scaling (used for nonnegative factors) -/
def dilate (t : ℝ) (x : Tripod) : Tripod := ray x.leg (t*x.rad)

@[simp] theorem dilate_zero (t) : dilate t 0 = 0 := by simp [dilate]

theorem dilate_ray (t i) {r} (hr : 0 ≤ r) : dilate t (ray i r) = ray i (t*r) := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  · rw [ray,_root_.dite_eq_left h]; rfl
end Tripod

/-- Oriented line in a tripod -/
@[ext]
structure TLine where
  pos : Fin 3
  neg : Fin 3
  ne : pos ≠ neg

namespace TLine

instance : Inhabited TLine := ⟨⟨0,1,by decide⟩⟩

def place (L : TLine) (x : ℝ) : Tripod :=
  if 0 ≤ x then .ray L.pos x else .ray L.neg (-x)

theorem place_pos (L : TLine) {x} (hx : 0 ≤ x) :
    L.place x = .ray L.pos x := _root_.ite_eq_left hx

@[simp] theorem place_zero (L : TLine) : L.place 0 = 0 := by simp [place]

theorem place_neg (L : TLine) {x} (hx : x ≤ 0) :
    L.place x = .ray L.neg (-x) := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · exact _root_.ite_eq_right h.not_ge

def rev (L : TLine) : TLine := ⟨L.neg,L.pos,L.ne.symm⟩

@[simp] theorem rev_place (L : TLine) (x : ℝ) : L.rev.place x = L.place (-x) := by
  rcases le_total 0 x with h | h
  · rw [place_pos _ h, place_neg _ (neg_nonpos.mpr h), neg_neg]; rfl
  · rw [place_neg _ h, place_pos _ (neg_nonneg.mpr h)]; rfl

@[simp] theorem dist_place (L : TLine) (x y : ℝ) :
    dist (L.place x) (L.place y) = dist x y := by
  rw [Real.dist_eq]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [place_pos _ hx, place_pos _ hy, Tripod.dist_ray _ _ hx hy]; simp
  · rw [place_pos _ hx, place_neg _ hy, Tripod.dist_ray _ _ hx (neg_nonneg.mpr hy),
      _root_.ite_eq_right L.ne, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    rfl
  · rw [place_neg _ hx, place_pos _ hy, Tripod.dist_ray _ _ (neg_nonneg.mpr hx) hy,
      _root_.ite_eq_right L.ne.symm, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    ring
  · rw [place_neg _ hx, place_neg _ hy,
      Tripod.dist_ray _ _ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy), _root_.ite_eq_left rfl,
      show -x - -y = -(x-y) by ring, abs_neg]

theorem dilate_place (L : TLine) {t} (ht : 0 ≤ t) (x : ℝ) :
    Tripod.dilate t (L.place x) = L.place (t*x) := by
  rcases le_total 0 x with h | h
  · rw [place_pos _ h, place_pos _ (mul_nonneg ht h), Tripod.dilate_ray _ _ h]
  · rw [place_neg _ h, place_neg _ (mul_nonpos_of_nonneg_of_nonpos ht h),
      Tripod.dilate_ray _ _ (neg_nonneg.mpr h),mul_neg]

theorem two (x y : Tripod) :
    ∃ L : TLine, x ∈ Set.range L.place ∧ y ∈ Set.range L.place := by
  by_cases h : x.leg = y.leg
  · obtain ⟨i,hi⟩ := exists_ne x.leg
    refine ⟨⟨_,_,hi.symm⟩,⟨x.rad,?_⟩,⟨y.rad,?_⟩⟩
    · rw [place_pos _ x.nonneg]; simp
    · rw [place_pos _ y.nonneg]; simp [h]
  · refine ⟨⟨_,_,h⟩,⟨x.rad,?_⟩,⟨-y.rad,?_⟩⟩
    · rw [place_pos _ x.nonneg]; simp
    · rw [place_neg _ (neg_nonpos.mpr y.nonneg)]; simp

end TLine

/-- Point in the placement space -/
abbrev Space (B d : Type*) := WithLp 2 (B × PiLp 2 (fun _ : d => Tripod))

/-- Vector in the Euclidean apartment -/
abbrev Span (B d : Type*) := WithLp 2 (B × EuclideanSpace ℝ d)

/-- Apartment choice -/
def Pages (d : Type*) := d → TLine
  deriving Inhabited

variable {B d : Type*}

instance : CoeFun (Pages d) (fun _ => d → TLine) := ⟨id⟩

open WithLp

def Pages.place (P : Pages d) (x : Span B d) : Space B d :=
  toLp 2 (x.fst, toLp 2 fun i => (P i).place (x.snd i))

def Space.dilate [SMul ℝ B] (t : ℝ) (x : Space B d) : Space B d :=
  toLp 2 (t • x.fst, toLp 2 fun i => Tripod.dilate t (x.snd i))


instance : Zero (PiLp 2 (fun _ : d => Tripod)) := ⟨toLp 2 fun _ => 0⟩

instance [Zero B] : Zero (Space B d) := ⟨toLp 2 (0,0)⟩

@[simp] theorem Space.zero_fst [Zero B] : (0 : Space B d).fst = 0 := rfl
@[simp] theorem Space.zero_snd [Zero B] : (0 : Space B d).snd = 0 := rfl
@[simp] theorem Space.zero_snd_apply (i : d) :
    (0 : PiLp 2 (fun _ : d => Tripod)) i = 0 := rfl

@[ext] theorem Space.ext {x y : Space B d} (h : x.fst = y.fst) (g : x.snd = y.snd) :
    x = y := ofLp_injective _ (Prod.ext h g)

@[ext] theorem Span.ext {x y : Span B d} (h : x.fst = y.fst) (g : x.snd = y.snd) :
    x = y := ofLp_injective _ (Prod.ext h g)

namespace Pages

@[simp]
theorem place_fst (P : Pages d) (x : Span B d) : (P.place x).fst = x.fst := rfl

@[simp]
theorem place_snd (P : Pages d) (x : Span B d) (i : d) :
    (P.place x).snd i = (P i).place (x.snd i) := rfl

@[simp]
theorem place_zero [AddCommGroup B] (P : Pages d) :
    P.place (0 : Span B d) = 0 := by ext <;> simp

theorem dilate_place [AddCommGroup B] [Module ℝ B] (P : Pages d) {t} (ht : 0 ≤ t) (x : Span B d) :
    Space.dilate t (P.place x) = P.place (t • x) := by
  ext <;> simp [Space.dilate, TLine.dilate_place _ ht]

@[simp]
theorem dist_place [Fintype d] [PseudoMetricSpace B] (P : Pages d) (x y : Span B d) :
    dist (P.place x) (P.place y) = dist x y := by
  simp only [WithLp.prod_dist_eq_add (p := 2) (by norm_num),PiLp.dist_eq_sum (p := 2) (by norm_num),
    place_fst, place_snd, TLine.dist_place]

theorem isometry [Fintype d] [PseudoMetricSpace B] (P : Pages d) :
    Isometry (P.place (B := B)) := Isometry.of_dist_eq P.dist_place

theorem two (x y : Space B d) :
    ∃ P : Pages d, x ∈ Set.range P.place ∧ y ∈ Set.range P.place := by
  choose L a b ha hb using show
    ∀ i, ∃ L : TLine, ∃ a b, L.place a = x.snd i ∧ L.place b = y.snd i from by
      intro i
      obtain ⟨L,⟨a,ha⟩,⟨b,hb⟩⟩ := TLine.two (x.snd i) (y.snd i)
      exact ⟨L,a,b,ha,hb⟩
  let P : Pages d := L
  refine ⟨P,⟨toLp 2 (x.fst, toLp 2 a), ?_⟩,⟨toLp 2 (y.fst, toLp 2 b), ?_⟩⟩
  · change ∀ i, (P i).place _ = _ at ha
    ext <;> simp [ha]
  · change ∀ i, (P i).place _ = _ at hb
    ext <;> simp [hb]

/-- Change of single ray useful for tokens -/
def set (P : Pages d) (i : d) (L : TLine) : Pages d :=
  open scoped Classical in fun j => if j = i then L else P j

end Pages

namespace Space

def ofBase (d : Type*) (x : B) : Space B d := toLp 2 (x,0)

@[simp] theorem ofBase_fst (x : B) : (ofBase d x).fst = x := rfl
@[simp] theorem ofBase_snd (x : B) : (ofBase d x).snd = 0 := rfl
@[simp] theorem ofBase_zero [Zero B] : ofBase d (0 : B) = 0 := rfl

def map {B' : Type*} (f : B → B') (x : Space B d) : Space B' d :=
  toLp 2 (f x.fst, x.snd)

section
variable {B' : Type*}
@[simp] theorem map_fst (f : B → B') (x : Space B d) :
    (map f x).fst = f x.fst := rfl
@[simp] theorem map_snd (f : B → B') (x : Space B d) :
    (map f x).snd = x.snd := rfl
@[simp] theorem map_ofBase (f : B → B') (x : B) :
    map f (ofBase d x) = ofBase d (f x) := rfl
@[simp] theorem map_id (x : Space B d) : map id x = x := rfl

theorem isometry_map [Fintype d] [PseudoMetricSpace B] [PseudoMetricSpace B']
    {f : B → B'} (hf : Isometry f) :
    Isometry (map (d := d) f) := by
  apply Isometry.of_dist_eq
  simp only [prod_dist_eq_add (p := 2) (by norm_num), map_fst,map_snd,hf.dist_eq]
  intros; trivial

end

@[simp] theorem dilate_fst [SMul ℝ B] (t) (x : Space B d) :
    (dilate t x).fst = t • x.fst := rfl

@[simp] theorem dilate_snd [SMul ℝ B] (t) (x : Space B d) (i : d) :
    (dilate t x).snd i = Tripod.dilate t (x.snd i) := rfl

@[simp] theorem dilate_ofBase [SMul ℝ B] (t) (x : B) :
    dilate t (ofBase d x) = ofBase d (t • x) := by ext <;> simp

end Space

section Base
variable [Fintype d] [NormedAddCommGroup B] [NormedSpace ℝ B]

def Span.ofBase (d : Type*) [Fintype d] : B →ₗᵢ[ℝ] Span B d where
  toFun x := toLp 2 (x,0)
  map_add' x y := by ext <;> simp
  map_smul' t x := by ext <;> simp
  norm_map' x := by
    rw [prod_norm_eq_of_L2]
    simp

@[simp] theorem Span.ofBase_fst (x : B) : (ofBase d x).fst = x := rfl

@[simp] theorem Span.ofBase_snd (x : B) : (ofBase d x).snd = 0 := rfl

@[simp]
theorem Pages.place_ofBase (P : Pages d) (x : B) :
    P.place (Span.ofBase d x) = Space.ofBase d x := by
  ext <;> simp

theorem Pages.place_add_ofBase (P : Pages d) (x : B) (y) :
    P.place (y + Span.ofBase d x) = Space.map (·+x) (P.place y) := by
  ext <;> simp

theorem Space.isometry_ofBase : Isometry (Space.ofBase (B := B) d) := by
  simpa [Function.comp_def] using
    (Pages.isometry default).comp (Span.ofBase d (B := B)).isometry

variable {B' : Type*} [NormedAddCommGroup B'] [NormedSpace ℝ B']

def Span.map (f : B →ₗᵢ[ℝ] B') : Span B d →ₗᵢ[ℝ] Span B' d where
  toFun x := toLp 2 (f x.fst,x.snd)
  map_add' x y := by ext <;> simp
  map_smul' t x := by ext <;> simp
  norm_map' x := by
    simp only [prod_norm_eq_of_L2]
    simp

@[simp] theorem Span.map_fst (f : B →ₗᵢ[ℝ] B') (x : Span B d) :
    (map f x).fst = f x.fst := rfl
@[simp] theorem Span.map_snd (f : B →ₗᵢ[ℝ] B') (x : Span B d) :
    (map f x).snd = x.snd := rfl

theorem Pages.place_map (P : Pages d) (f : B →ₗᵢ[ℝ] B') (x : Span B d) :
    P.place (Span.map f x) = Space.map f (P.place x) := rfl

end Base

abbrev Base := EuclideanSpace ℝ (Fin 4)
abbrev Point := Space Base (Fin 7)
abbrev Plane := Span Base (Fin 7)
abbrev Page := Pages (Fin 7)

/-- Include a point of the base. -/
abbrev Base.place (x : Base) : Point := Space.ofBase _ x
abbrev Base.plane : Base →ₗᵢ[ℝ] Plane := Span.ofBase _

abbrev Axis := {e : Base // ‖e‖ = 1}

def horizontal (e : Axis) : Plane →L[ℝ] ℝ :=
  innerSL ℝ (Base.plane e)

open scoped RealInnerProductSpace

theorem horizontal_apply (e : Axis) (x) : horizontal e x = ⟪Base.plane e,x⟫ := rfl

theorem horizontal_fst (e : Axis) (x) : horizontal e x = ⟪(e:Base),x.fst⟫ := by
  rw [horizontal_apply, prod_inner_apply]
  simp

/-- Point and intercept. For vector spaces this has the usual vector
space structure. Coordinates are `.1`, `.2`. -/
abbrev Pair (P : Type*) := P × ℝ

namespace Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Profile -/
def eval (A : Pair E) (x : E) : ℝ := ⟪A.1,x⟫ + A.2

@[simp] theorem eval_zero (A : Pair E) : A.eval 0 = A.2 := by simp [eval]

@[simp] theorem zero_eval (x : E) : (0 : Pair E).eval x = 0 := by simp [eval]

@[simp] theorem add_eval (A B : Pair E) (x : E) :
    eval (A+B) x = eval A x + eval B x := by
  simp only [eval, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

@[simp] theorem neg_eval (A : Pair E) (x : E) :
    eval (-A) x = -eval A x := by
  simp only [eval, Prod.fst_neg, Prod.snd_neg, inner_neg_left]
  ring

@[simp] theorem sub_eval (A B : Pair E) (x : E) :
    eval (A-B) x = eval A x - eval B x := by simp [sub_eq_add_neg]

@[simp] theorem smul_eval (t : ℝ) (A : Pair E) (x : E) :
    eval (t • A) x = t * eval A x := by
  simp [eval, real_inner_smul_left, mul_add]

@[fun_prop] theorem continuous_eval (A : Pair E) : Continuous A.eval := by unfold eval; fun_prop

/-- Map point coordinate. -/
def mapX {P Q : Type*} (f : P → Q) (a : Pair P) : Pair Q := (f a.1,a.2)

@[simp] theorem mapX_fst {P Q : Type*} (f : P → Q) (a : Pair P) :
    (a.mapX f).1 = f a.1 := rfl
@[simp] theorem mapX_snd {P Q : Type*} (f : P → Q) (a : Pair P) :
    (a.mapX f).2 = a.2 := rfl

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
