module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Natural
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Tensor on a rank ultraproduct

The input tensors need regularity (subobjects), rectangles and product
length. Sufficient even without assuming biexactness.

The tensor of arrows descends separately in the two arguments: the
denominator criterion holds by product length applied to arrow images.
Interchange extends as a naturality equation in each argument. The
remaining axioms can be checked simultaneously on tuples by clearing
denominators in all slots.
-/

noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

open Arr
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

private theorem rank_one {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] :
    (1 : D.Ob).rk = 1 := by
  rw [Ob.rk, Ob.full_one, ProductLength.len_one]

private theorem rank_prod {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength]
    (x y : D.Ob) : (x * y).rk = x.rk * y.rk := by
  unfold Ob.rk
  rw [Ob.full_mul]
  exact ProductLength.len_mul le_rfl le_rfl

public theorem fits_one : Fits U (C := C) (fun _ => 1) :=
  ⟨1, .of_forall fun _ => rank_one.le⟩


public theorem Fits.mul (hx : Fits U X) (hy : Fits U Y) : Fits U (fun i => X i * Y i) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x*y, (hx.and hy).mono fun i h => ?_⟩
  rw [rank_prod]
  exact mul_le_mul h.1 h.2 (Ob.rk_nonneg _) ((Ob.rk_nonneg _).trans h.1)

public theorem FitsArr.one : FitsArr U (C := C) (fun _ => 1) :=
  .of_on fits_one fits_one (.of_forall fun _ => Arr.one_on)

public theorem FitsArr.mul (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => f i * g i) :=
  .of_on (hf.src.mul hg.src) (hf.tgt.mul hg.tgt)
    (.of_forall fun _ => ⟨Arr.src_mul .., Arr.tgt_mul ..⟩)

public theorem Fits.swap (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).swap (Y i)) :=
  .of_on (hx.mul hy) (hy.mul hx) (.of_forall fun _ => Ob.swap_on ..)

namespace Put
set_option linter.unusedSectionVars false

variable [Small.{1} ι] [UPTheory]

variable {x y z : (UP U C).Ob}
variable {a b : (UP U C).Arr}

local instance : One (UP U C).Ob := ⟨ob U (fun _ => 1)⟩

local instance : Mul (UP U C).Ob :=
  ⟨fun x y => ob U (fun i => rep x i * rep y i)⟩

theorem unit : ob U (C := C) (fun _ => 1) = 1 := rfl

theorem prod (hx : Fits U X) (hy : Fits U Y) :
    ob U (fun i => X i * Y i) = ob U X * ob U Y :=
  (ob_congr ((rep_ob hx).and (rep_ob hy) |>.mono fun _ h => congrArg₂ _ h.1 h.2)).symm

local instance : Monoid (UP U C).Ob where
  one_mul x := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← unit, ← prod fits_one hx]
    exact ob_congr (.of_forall fun _ => one_mul _)
  mul_one x := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← unit, ← prod hx fits_one]
    exact ob_congr (.of_forall fun _ => mul_one _)
  mul_assoc x y z := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    obtain ⟨Z, hz, rfl⟩ := ob_lift z
    rw [← prod hx hy, ← prod hy hz, ← prod (hx.mul hy) hz, ← prod hx (hy.mul hz)]
    exact ob_congr (.of_forall fun _ => mul_assoc ..)

theorem arr_prod_on (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i * g i) :ₒ (arr U f).src * (arr U g).src ⟶
      (arr U f).tgt * (arr U g).tgt := by
  rw [src_arr, src_arr, tgt_arr, tgt_arr, ← prod hf.src hg.src, ← prod hf.tgt hg.tgt]
  exact arr_on (.of_forall fun _ => ⟨Arr.src_mul .., Arr.tgt_mul ..⟩)

theorem prod_rank (x y : (UP U C).Ob) : (x*y).rk = x.rk*y.rk := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [← prod hx hy]
  refine tendsto_nhds_unique (ob_rk (hx.mul hy)) ?_
  exact ((ob_rk hx).mul (ob_rk hy)).congr (fun _ => (rank_prod ..).symm)

theorem arr_prod_len (hf : FitsArr U f) (hg : FitsArr U g) :
    len (arr U (fun i => f i * g i)) = len (arr U f) * len (arr U g) := by
  refine tendsto_nhds_unique (arr_len (hf.mul hg)) (((arr_len hf).mul (arr_len hg)).congr ?_)
  intro i
  symm
  change len (f i * g i).im = len (f i).im * len (g i).im
  rw [Arr.im_mul]
  exact ProductLength.len_mul (Arr.im_le_full _) (Arr.im_le_full _)

theorem arr_prod_iso (hf : FitsArr U f) (hg : FitsArr U g)
    (hi : (arr U f).Iso) (hj : (arr U g).Iso) :
    (arr U (fun i => f i * g i)).Iso := by
  rw [Arr.Iso, mono_iff_len, epi_iff_len, (arr_prod_on hf hg).src, (arr_prod_on hf hg).tgt,
    prod_rank, prod_rank, arr_prod_len hf hg]
  exact ⟨congrArg₂ _ hi.1.len_eq hj.1.len_eq, congrArg₂ _ hi.2.len_eq hj.2.len_eq⟩

def preR (x : (UP U C).Ob) : PreFun U C (UP U C) where
  ob X := ob U X * x
  arr f := arr U (fun i => f i * (rep x i).id)
  ob_congr _ he := by rw [UP.ob_congr he]
  arr_congr _ he := by
    apply UP.arr_congr
    exact he.mono fun i hi => by rw [hi]
  arr_on hf := by
    have t := arr_prod_on hf (fits_rep x).id
    rw [UP.arr_id (fits_rep x), ob_rep, src_arr, tgt_arr] at t
    exact t
  arr_id {X} hx := by
    simp only [← Ob.id_mul]
    rw [UP.arr_id (hx.mul (fits_rep x)), prod hx (fits_rep x), ob_rep]
  arr_add hf hg hp := by
    rw [← UP.arr_add (hf.mul (fits_rep x).id) (hg.mul (fits_rep x).id)]
    exact UP.arr_congr (hp.mono fun _ hi => add_mul_arr hi _)
  arr_comp hg hf hm := by
    rw [← UP.arr_comp (hg.mul (fits_rep x).id) (hf.mul (fits_rep x).id)]
    exact UP.arr_congr (hm.mono fun _ hi => comp_mul_id hi _)

local instance (x : (UP U C).Ob) : (preR x).Inverts where
  iso h := by
    have e : (arr U (fun i => (rep x i).id)).Iso := by
      rw [arr_id (fits_rep x)]
      exact Ob.iso_id _
    exact arr_prod_iso h.fits (fits_rep x).id h.iso e

def preL (x : (UP U C).Ob) : PreFun U C (UP U C) where
  ob X := x * ob U X
  arr f := arr U (fun i => (rep x i).id * f i)
  ob_congr _ he := by rw [UP.ob_congr he]
  arr_congr _ he := by
    apply UP.arr_congr
    exact he.mono fun i hi => by rw [hi]
  arr_on hf := by
    have t := arr_prod_on (fits_rep x).id hf
    rw [UP.arr_id (fits_rep x), ob_rep, src_arr, tgt_arr] at t
    exact t
  arr_id {X} hx := by
    simp only [← Ob.id_mul]
    rw [UP.arr_id ((fits_rep x).mul hx), prod (fits_rep x) hx, ob_rep]
  arr_add hf hg hp := by
    rw [← UP.arr_add ((fits_rep x).id.mul hf) ((fits_rep x).id.mul hg)]
    exact UP.arr_congr (hp.mono fun _ hi => mul_add_arr _ hi)
  arr_comp hg hf hm := by
    rw [← UP.arr_comp ((fits_rep x).id.mul hg) ((fits_rep x).id.mul hf)]
    exact UP.arr_congr (hm.mono fun _ hi => id_mul_comp _ hi)

local instance (x : (UP U C).Ob) : (preL x).Inverts where
  iso h := by
    have e : (arr U (fun i => (rep x i).id)).Iso := by
      rw [arr_id (fits_rep x)]
      exact Ob.iso_id _
    exact arr_prod_iso (fits_rep x).id h.fits e h.iso

variable [∀ i, (C i).Reg]

abbrev R (x : (UP U C).Ob) := (preR x).desc

@[local wt] theorem R_ob (x y : (UP U C).Ob) : (R x).ob y = y * x := by
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  exact (preR x).desc_ob hy

theorem R_arr (hx : Fits U X) (hf : FitsArr U f) :
    (R (ob U X)).arr (arr U f) = arr U (fun i => f i * (X i).id) := by
  refine ((preR (ob U X)).desc_arr hf).trans ?_
  apply arr_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]

abbrev L (x : (UP U C).Ob) := (preL x).desc

@[local wt] theorem L_ob (x y : (UP U C).Ob) : (L x).ob y = x * y := by
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  exact (preL x).desc_ob hy

theorem L_arr (hx : Fits U X) (hf : FitsArr U f) :
    (L (ob U X)).arr (arr U f) = arr U (fun i => (X i).id * f i) := by
  refine ((preL (ob U X)).desc_arr hf).trans ?_
  apply arr_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]

attribute [local wt] Map.src_arr Map.tgt_arr Map.dom_all Map.iso_arr

local instance : Mul (UP U C).Arr :=
  ⟨fun a b => (R b.tgt).arr a ⊚ (L a.src).arr b⟩

theorem formula (a b : (UP U C).Arr) :
    a * b = (R b.tgt).arr a ⊚ (L a.src).arr b := rfl

theorem arr_prod (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i * g i) = arr U f * arr U g := by
  rw [formula, src_arr, tgt_arr, R_arr hg.tgt hf, L_arr hf.src hg,
    ← arr_comp (hf.mul hg.tgt.id) (hf.src.id.mul hg)]
  exact arr_congr (.of_forall fun _ => Arr.mul_eq_comp ..)

theorem interchange (a b : (UP U C).Arr) :
    (R b.tgt).arr a ⊚ (L a.src).arr b =
      (L a.tgt).arr b ⊚ (R b.src).arr a := by
  refine natural_extend (R b.src) (R b.tgt) (fun x => (L x).arr b)
    (fun _ => by wt) ?_ a
  intro f hf
  symm
  refine natural_extend (L (arr U f).src) (L (arr U f).tgt)
    (fun y => (R y).arr (arr U f)) (fun _ => by wt) ?_ b
  intro g hg
  rw [← formula, ← arr_prod hf hg, src_arr, tgt_arr, R_arr hg.src hf, L_arr hf.tgt hg,
    ← arr_comp (hf.tgt.id.mul hg) (hf.mul hg.src.id)]
  exact arr_congr (.of_forall fun _ => (Arr.mul_eq_comp' ..).symm)

@[local wt] theorem src_prod (a b : (UP U C).Arr) :
    (a * b).src = a.src * b.src := by rw [formula]; wt
@[local wt] theorem tgt_prod (a b : (UP U C).Arr) :
    (a * b).tgt = a.tgt * b.tgt := by rw [formula]; wt

@[local wt] theorem iso_prod (ha : a.Iso) (hb : b.Iso) :
    (a * b).Iso := by rw [formula]; wt

theorem prod_comp {c d : (UP U C).Arr} (h : a.tgt = c.src) (k : b.tgt = d.src) :
    c * d ⊚ a * b = (c ⊚ a) * (d ⊚ b) := by
  rwₒ [formula, formula, formula, src_comp, tgt_comp, Map.arr_comp, Map.arr_comp]
  rw [← h, k, comp_assoc, ← comp_assoc ((L _).arr d), ← interchange]
  rfl

theorem prod_add (h : a.Par b) (c : (UP U C).Arr) :
    (a + b)*c = a*c + b*c := by
  rwₒ [formula, formula, formula, src_add, Map.arr_add]
  rw [Arr.add_comp ((R _).arr_par h), h.src]

theorem prod_id (x y : (UP U C).Ob) :
    (x*y).id = x.id * y.id := by
  rwₒ [formula, Ob.src_id, Ob.tgt_id, Map.arr_id, Map.arr_id, R_ob, L_ob, comp_id]

theorem prod_assoc (a b c : (UP U C).Arr) :
    a*b*c = a*(b*c) := by
  have base {f g h : ∀ i, (C i).Arr}
      (hf : FitsArr U f) (hg : FitsArr U g) (hh : FitsArr U h) :
      arr U f * arr U g * arr U h = arr U f * (arr U g * arr U h) := by
    rw [← arr_prod hf hg, ← arr_prod hg hh, ← arr_prod (hf.mul hg) hh,
      ← arr_prod hf (hg.mul hh)]
    exact arr_congr (.of_forall fun _ => mul_assoc ..)
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  obtain ⟨u, h, hu, hh, mu, eu⟩ := exists_fraction c
  apply (iso_prod (iso_prod hs.iso ht.iso) hu.iso).epi.cancel
  · wt
  · rw [base hs.fits ht.fits hu.fits]
    wt
  rwₒ [prod_comp, prod_comp, base hs.fits ht.fits hu.fits, prod_comp, prod_comp, es, et, eu]
  exact base hf hg hh

local instance : One (UP U C).Arr := ⟨(1 : (UP U C).Ob).id⟩

theorem one_id : (1 : (UP U C).Arr) = (1 : (UP U C).Ob).id := rfl

theorem arr_unit : arr U (C := C) (fun _ => 1) = 1 := by
  rw [one_id, ← unit, ← arr_id fits_one]
  exact arr_congr (.of_forall fun _ => Ob.id_one.symm)

theorem unit_comp : (1 : (UP U C).Arr) ⊚ 1 = 1 :=
  Arr.comp_id (f := (1 : (UP U C).Ob).id) rfl


theorem prod_unit (a : (UP U C).Arr) : a * 1 = a := by
  induction a using arr_induction with
  | base f hf =>
    rw [← arr_unit, ← arr_prod hf .one]
    exact arr_congr (.of_forall fun _ => mul_one _)
  | step a s i m hs has =>
    apply i.epi.cancel
    · rw [src_prod, one_id, Ob.src_id, mul_one]
      exact m
    · exact m
    calc
      _ = a * 1 ⊚ s * 1 := by rw [hs]
      _ = a ⊚ s := by rw [prod_comp, unit_comp, has] <;> first | exact m | rfl

theorem unit_prod (a : (UP U C).Arr) : 1 * a = a := by
  induction a using arr_induction with
  | base f hf =>
    rw [← arr_unit, ← arr_prod .one hf]
    exact arr_congr (.of_forall fun _ => one_mul _)
  | step a s i m hs has =>
    apply i.epi.cancel
    · rw [src_prod, one_id, Ob.src_id, one_mul]
      exact m
    · exact m
    calc
      _ = 1 * a ⊚ 1 * s := by rw [hs]
      _ = a ⊚ s := by rw [prod_comp, unit_comp, has] <;> first | exact m | rfl

local instance : Monoid (UP U C).Arr where
  mul_assoc := prod_assoc
  one_mul := unit_prod
  mul_one := prod_unit

def braid (x y : (UP U C).Ob) : (UP U C).Arr :=
  arr U (fun i => (rep x i).swap (rep y i))

theorem arr_braid (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).swap (Y i)) = braid (ob U X) (ob U Y) :=
  (arr_congr (((rep_ob hx).and (rep_ob hy)).mono fun _ h => congrArg₂ Ob.swap h.1 h.2)).symm

theorem braid_on (x y : (UP U C).Ob) : braid x y :ₒ x*y ⟶ y*x := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [← arr_braid hx hy, ← prod hx hy, ← prod hy hx]
  exact arr_on (.of_forall fun _ => Ob.swap_on ..)

theorem braid_braid (x y : (UP U C).Ob) :
    braid x y ⊚ braid y x = (y*x).id := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [← arr_braid hx hy, ← arr_braid hy hx, ← prod hy hx,
    ← arr_comp (hx.swap hy) (hy.swap hx), ← arr_id (hy.mul hx)]
  exact arr_congr (.of_forall fun _ => Tensor.braid_braid ..)

theorem braid_prod (x y z : (UP U C).Ob) :
    braid (x*y) z = braid x z * y.id ⊚ x.id * braid y z := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  obtain ⟨Z, hz, rfl⟩ := ob_lift z
  rw [← prod hx hy, ← arr_braid (hx.mul hy) hz, ← arr_braid hx hz,
    ← arr_braid hy hz, ← arr_id hx, ← arr_id hy,
    ← arr_prod (hx.swap hz) hy.id, ← arr_prod hx.id (hy.swap hz),
    ← arr_comp ((hx.swap hz).mul hy.id) (hx.id.mul (hy.swap hz))]
  exact arr_congr (.of_forall fun _ => Tensor.braid_mul ..)

theorem braid_nat (a b : (UP U C).Arr) :
    braid a.tgt b.tgt ⊚ a*b = b*a ⊚ braid a.src b.src := by
  let P (a b : (UP U C).Arr) :=
    braid a.tgt b.tgt ⊚ a*b = b*a ⊚ braid a.src b.src
  have base {f g} (hf : FitsArr U f) (hg : FitsArr U g) : P (arr U f) (arr U g) := by
    unfold P
    rw [tgt_arr, tgt_arr, src_arr, src_arr, ← arr_braid hf.tgt hg.tgt, ← arr_braid hf.src hg.src,
      ← arr_prod hf hg, ← arr_prod hg hf,
      ← arr_comp (hf.tgt.swap hg.tgt) (hf.mul hg), ← arr_comp (hg.mul hf) (hf.src.swap hg.src)]
    exact arr_congr (.of_forall fun _ => Tensor.braid_nat ..)
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have hst := base hs.fits ht.fits
  unfold P at hst
  rw [ms, mt] at hst
  apply (iso_prod hs.iso ht.iso).epi.cancel
  · wt
  · rw [src_comp, (braid_on ..).src, tgt_prod, ms, mt]
  rwₒ [comp_assoc, prod_comp, comp_assoc, hst, ← comp_assoc (b*a), prod_comp]
  change P (a ⊚ arr U s) (b ⊚ arr U t)
  rw [es, et]
  exact base hf hg

@[instance_reducible] def tensor : (UP U C).Tensor where
  braid := braid
  src_mul := src_prod
  tgt_mul := tgt_prod
  id_one := one_id.symm
  id_mul := prod_id
  comp_mul_comp h k := (prod_comp h k).symm
  add_mul := prod_add
  braid_on := braid_on
  braid_braid := braid_braid
  braid_nat := braid_nat
  braid_mul := braid_prod

end Put

public section
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg]

@[instance_reducible, instance] def instTensor : (UP U C).Tensor := Put.tensor

variable (U C) in
@[simp] theorem ob_one : ob U (C := C) (fun _ => 1) = 1 := Put.unit

variable (U C) in
@[simp] theorem arr_one : arr U (C := C) (fun _ => 1) = 1 := Put.arr_unit

theorem ob_mul (hx : Fits U X) (hy : Fits U Y) :
    ob U (fun i => X i * Y i) = ob U X * ob U Y :=
  Put.prod hx hy

theorem arr_mul (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i * g i) = arr U f * arr U g :=
  Put.arr_prod hf hg

theorem arr_swap (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).swap (Y i)) = (ob U X).swap (ob U Y) :=
  Put.arr_braid hx hy

theorem ob_apart (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), (X i).Apart (Y i)) :
    (ob U X).Apart (ob U Y) := by
  rw [Ob.Apart, ← arr_swap hx hy, ← ob_mul hx hy, ← arr_id (hx.mul hy)]
  exact arr_congr h

theorem tensor_unit_rank : (1 : (UP U C).Ob).rk = 1 := by
  rw [← ob_one]
  refine tendsto_nhds_unique (ob_rk fits_one) ?_
  exact tendsto_const_nhds.congr fun _ => rank_one.symm

theorem tensor_length (a b : (UP U C).Arr) :
    len (a*b) = len a * len b := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have h : (arr U s * arr U t).tgt = (a*b).src := by rw [src_mul, tgt_mul, ms, mt]
  have e : (arr U s * arr U t).Epi := (Put.iso_prod hs.iso ht.iso).epi
  rw [← e.len_comp h, ← hs.iso.epi.len_comp ms, ← ht.iso.epi.len_comp mt,
    ← comp_mul_comp ms mt, es, et, ← arr_mul hf hg]
  exact Put.arr_prod_len hf hg

end
end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
