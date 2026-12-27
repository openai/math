module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.BoxCore


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3
open TopologicalSpace Vol Germ Germ.Impl

/-- The analytic-arrow category over an open set. -/
structure ArcCat (U : Opens ℂ) (S : Probe) where
  of ::
  base : Ban ℂ S

namespace ArcCat

/-- Families of formal expansions, unsubstituted. -/
abbrev Raw (U : Opens ℂ) {S : Probe} (X Y : Ban ℂ S) := U → Series X Y

variable {S : Probe} {U : Opens ℂ} {X Y Z : Ban ℂ S}

theorem mem_disk (D : Disk) {z : ℂ} (h : ‖z‖ ≤ 1) :
    D.c + D.r * z ∈ D.set := by
  rw [Disk.mem, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg D.nonneg]
  exact mul_le_of_le_one_right D.nonneg h

/-- Rescale in closed-disk coordinates. -/
def scale (t : Raw U X Y) (D : Disk) (h : D.set ⊆ U) : Series X Y :=
  fun k => (D.r : ℂ)^k • t ⟨D.c,h D.center_mem⟩ k

variable [S.Saturated]


/-- Columnar family: coefficients assemble in the polynomial completion.
`agrees` specified on the open disk; the closed-disk statement follows by
working on a larger disk. -/
structure Fits (t : Raw U X Y) : Prop where
  column (D : Disk) (h : D.set ⊆ U) : ∃ c, seq c = scale t D h
  agrees (D : Disk) (h : D.set ⊆ U) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => z^k • scale t D h k)
      (t ⟨_,h (mem_disk D hz.le)⟩ 0)

lemma fits_const (f : X ⟶ Y) : Fits (U := U) (fun _ => Formal.const f) := by
  constructor
  · intro D h
    refine ⟨f ≫ unit Y 0, Formal.ext fun k => ?_⟩
    rw [seq, Category.assoc, unit_coeff]
    cases k <;> simp [scale]
  · intro D h z hz
    rw [Formal.const_apply_zero]
    convert hasSum_ite_eq' (0 : ℕ) f using 1
    funext k; cases k <;> simp [scale]

inductive Generated : {X Y : Ban ℂ S} → Raw U X Y → Prop
  | column {X Y : Ban ℂ S} {t : Raw U X Y} (h : Fits t) : Generated t
  | add {X Y : Ban ℂ S} {t u : Raw U X Y} (ht : Generated t) (hu : Generated u) :
      Generated (t+u)
  | comp {X Y Z : Ban ℂ S} {t : Raw U X Y} {u : Raw U Y Z} (ht : Generated t) (hu : Generated u) :
      Generated (fun z => t z ≫ u z)

lemma Generated.id (X : Ban ℂ S) : Generated (fun _ : U => 𝟙 (Formal.of X)) :=
  .column (fits_const (𝟙 X))

lemma Generated.zero : Generated (0 : Raw U X Y) := by
  simpa using! column (fits_const (U := U) (0 : X ⟶ Y))

lemma Generated.neg {t : Raw U X Y} (h : Generated t) : Generated (-t) := by
  convert (column (fits_const (-𝟙 X))).comp h using 1
  funext z
  ext k : 1
  simp

structure Hom (A B : ArcCat U S) where
  raw : Raw U A.base B.base
  generated : Generated raw

variable {A B C : ArcCat U S}

lemma Hom.ext {f g : Hom A B} (h : f.raw = g.raw) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (ArcCat U S) where
  Hom := Hom
  id _ := ⟨_,.id _⟩
  comp f g := ⟨_,.comp f.generated g.generated⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc ..)

@[ext] lemma ext {f g : A ⟶ B} (h : f.raw = g.raw) : f = g := Hom.ext h

section

local instance : Add (A ⟶ B) := ⟨fun f g => ⟨_,.add f.generated g.generated⟩⟩
local instance : Zero (A ⟶ B) := ⟨⟨_,.zero⟩⟩
local instance : Neg (A ⟶ B) := ⟨fun f => ⟨_,.neg f.generated⟩⟩

local instance : AddCommGroup (A ⟶ B) where
  sub f g := ⟨f.raw - g.raw, by rw [sub_eq_add_neg]; exact f.generated.add g.generated.neg⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext (add_assoc ..)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm ..)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg ..)

instance : Preadditive (ArcCat U S) where
  add_comp _ _ _ _ _ _ := ext (funext fun _ => Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := ext (funext fun _ => Preadditive.comp_add ..)

end

@[simp] lemma id_raw (A : ArcCat U S) :
    Hom.raw (𝟙 A) = fun _ => 𝟙 (Formal.of A.base) := rfl
@[simp] lemma comp_raw (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).raw = fun z => f.raw z ≫ g.raw z := rfl
@[simp] lemma zero_raw : (0 : A ⟶ B).raw = 0 := rfl
@[simp] lemma add_raw (f g : A ⟶ B) : (f+g).raw = f.raw+g.raw := rfl
@[simp] lemma neg_raw (f : A ⟶ B) : (-f).raw = -f.raw := rfl
@[simp] lemma sub_raw (f g : A ⟶ B) : (f-g).raw = f.raw-g.raw := rfl

/-- Column property of an analytic arrow. -/
def Column (f : A ⟶ B) : Prop := Fits f.raw

def Fits.hom {t : Raw U X Y} (h : Fits t) : of (U := U) X ⟶ of Y :=
  ⟨t,.column h⟩

@[simp] lemma Fits.hom_raw {t : Raw U X Y} (h : Fits t) : h.hom.raw = t := rfl

@[elab_as_elim] theorem induction
    {motive : (A B : ArcCat U S) → (A ⟶ B) → Prop}
    (column : ∀ A B f, Column f → motive A B f)
    (add : ∀ A B f g, motive A B f → motive A B g → motive A B (f+g))
    (comp : ∀ A B C f g, motive A B f → motive B C g → motive A C (f ≫ g))
    (A B) (f : A ⟶ B) : motive A B f := by
  rcases A with ⟨X⟩
  rcases B with ⟨Y⟩
  rcases f with ⟨t,h⟩
  change Generated (X := X) (Y := Y) t at h
  induction h with
  | column h => exact column _ _ _ h
  | add _ _ t u => exact add _ _ _ _ t u
  | comp _ _ t u => exact comp _ _ _ _ _ t u

variable (U) in
@[instance_reducible]
def const : Ban ℂ S ⥤ ArcCat U S where
  obj := of
  map f := (fits_const f).hom
  map_id _ := rfl
  map_comp _ _ := ext (funext fun _ => Formal.const_comp ..)

instance : (const (S := S) U).Additive where
  map_add := ext (funext fun _ => Formal.const_add ..)

@[simp] lemma const_raw (f : X ⟶ Y) :
    ((const U).map f).raw = fun _ => Formal.const f := rfl

lemma column_const (f : X ⟶ Y) : Column ((const U).map f) := fits_const f

/-- Evaluation at any point of the domain. -/
@[instance_reducible]
def eval (z : ℂ) (hz : z ∈ U) : ArcCat U S ⥤ Ban ℂ S where
  obj := base
  map f := f.raw ⟨z,hz⟩ 0
  map_id A := (Formal.head _).map_id (Formal.of A.base)
  map_comp _ _ := (Formal.head _).map_comp _ _

instance (z : ℂ) (hz : z ∈ U) : (eval (S := S) z hz).Additive where map_add := rfl

lemma eval_map (z : ℂ) (hz : z ∈ U) (f : A ⟶ B) :
    (eval z hz).map f = f.raw ⟨z,hz⟩ 0 := rfl

@[simp] lemma eval_const (z : ℂ) (hz : z ∈ U) (f : X ⟶ Y) :
    (eval z hz).map ((const U).map f) = f := rfl

variable (D : Disk) (h : D.set ⊆ U)

/-- Expand in closed-disk coordinates. -/
@[instance_reducible]
def expands : ArcCat U S ⥤ Formal (Ban ℂ S) where
  obj A := Formal.of A.base
  map f := scale f.raw D h
  map_id A := Formal.ext fun n => by cases n <;> simp [scale, Formal.id_apply]
  map_comp f g := Formal.ext fun n => by
    rw [scale,comp_raw]; beta_reduce; rw [Formal.comp_apply,Formal.comp_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [scale,scale, Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add,
      Finset.mem_antidiagonal.mp hp]

instance : (expands (S := S) D h).Additive where
  map_add := Formal.ext fun _ => smul_add ..

lemma expands_map (f : A ⟶ B) :
    (expands D h).map f = scale f.raw D h := rfl

lemma expands_apply (f : A ⟶ B) (n : ℕ) :
    (expands D h).map f n = (D.r : ℂ)^n • f.raw ⟨D.c,h D.center_mem⟩ n := rfl

lemma expands_head (f : A ⟶ B) :
    (expands D h).map f 0 = (eval D.c (h D.center_mem)).map f := by
  rw [expands_apply,pow_zero,one_smul,eval_map]

@[simp] lemma expands_const (f : X ⟶ Y) :
    (expands D h).map ((const U).map f) = Formal.const f :=
  Formal.ext fun n => by cases n <;> simp [expands_apply]

variable {f : A ⟶ B}

lemma Column.fits (hf : Column f) : Fits f.raw := hf

/-- The single coefficient-vector arrow. -/
def Column.col (hf : Column f) (D : Disk) (h : D.set ⊆ U) :
    A.base ⟶ box B.base :=
  (hf.fits.column D h).choose

lemma Column.seq_col (hf : Column f) :
    seq (hf.col D h) = (expands D h).map f :=
  (hf.fits.column D h).choose_spec

end ArcCat
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
