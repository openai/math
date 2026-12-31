module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-! # Oriented variations

Symmetry and complex multilinearity of the complexified first, second
and third directional derivatives. We use these on Cartesian spaces
and also on constrained spaces of profiles where regularity of a
response map may hold only along admissible variations.

* The real expressions are `difZ`, `difZ2`, `difZ3`; `var1`, `var2`, `var3`
  are the corresponding oriented derivatives.
* Algebraic package `Triadic`: `d1`, `d2`, `d3` on a real subspace;
  `v1`, `v2`, `v3` on the complexification.
* Cartesian API: `HolAt.var2_symm`, `HolAt.var3_middle`,
  `Hol.price_var3_disc`, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section
namespace Ext.G

open ZoomCalc
open Tint (re im pack bar wash)
open scoped FastAdd

/-! ## Algebra on a subspace -/

variable {A B Z W : Type} [AddCommGroup A] [AddCommGroup B]

section
variable {R : Type} [Field R] [Module R A] [Module R B]

/-- Linear on a subspace. -/
structure LinOn (M : Submodule R A) (f : A → B) : Prop where
  add {v w : A} : v ∈ M → w ∈ M → f (v + w) = f v + f w
  smul {v : A} (r : R) : v ∈ M → f (r • v) = r • f v

variable {M : Submodule R A} {f g : A → B} {u v w : A}

namespace LinOn
variable (h : LinOn M f)
include h

theorem zero : f 0 = 0 := by
  simpa using h.smul 0 M.zero_mem

theorem neg (hv : v ∈ M) : f (-v) = - f v := by
  simpa using h.smul (-1) hv

theorem sub (hv : v ∈ M) (hw : w ∈ M) : f (v - w) = f v - f w := by
  rw [sub_eq_add_neg, h.add hv (M.neg_mem hw), h.neg hw, ← sub_eq_add_neg]

theorem sum {ι : Type*} {s : Finset ι} {x : ι → A} (hx : ∀ i ∈ s, x i ∈ M) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    have hi' := hx i (Finset.mem_insert_self ..)
    have hx' : ∀ j ∈ s, x j ∈ M := fun _ hj => hx _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, h.add hi' (M.sum_mem hx'), Finset.sum_insert hi, ih hx']

def linear : M →ₗ[R] B where
  toFun v := f v
  map_add' v w := h.add v.property w.property
  map_smul' r v := h.smul r v.property

theorem isLinearMap (hm : ∀ v : A, v ∈ M) : IsLinearMap R f :=
  ⟨fun v w => h.add (hm v) (hm w), fun r v => h.smul r (hm v)⟩

theorem congr (e : ∀ ⦃v⦄, v ∈ M → f v = g v) : LinOn M g where
  add hv hw := by rw [← e (M.add_mem hv hw), ← e hv, ← e hw, h.add hv hw]
  smul r hv := by rw [← e (M.smul_mem r hv), ← e hv, h.smul _ hv]

theorem plus (h' : LinOn M g) : LinOn M (fun v => f v + g v) where
  add hv hw := by rw [h.add hv hw, h'.add hv hw, add_add_add_comm]
  smul r hv := by rw [h.smul r hv, h'.smul r hv, smul_add]

theorem scale (r : R) : LinOn M (fun v => r • f v) where
  add hv hw := by rw [h.add hv hw, smul_add]
  smul s hv := by rw [h.smul s hv, smul_comm]

end LinOn

/-- Symmetric bilinear on a subspace. -/
structure Sym2On (M : Submodule R A) (f : A → A → B) : Prop where
  left {w : A} : w ∈ M → LinOn M (fun v => f v w)
  swap {v w : A} : v ∈ M → w ∈ M → f v w = f w v

/-- Symmetric trilinear on a subspace. -/
structure Sym3On (M : Submodule R A) (f : A → A → A → B) : Prop where
  left {v w : A} : v ∈ M → w ∈ M → LinOn M (fun u => f u v w)
  swap12 {u v w : A} : u ∈ M → v ∈ M → w ∈ M → f u v w = f v u w
  swap23 {u v w : A} : u ∈ M → v ∈ M → w ∈ M → f u v w = f u w v

theorem Sym2On.right {b : A → A → B} (h : Sym2On M b) (hv : v ∈ M) : LinOn M (b v) :=
  (h.left hv).congr fun _ hw => h.swap hw hv

namespace Sym3On
variable {b : A → A → A → B} (h : Sym3On M b)
include h

theorem pair (hw : w ∈ M) : Sym2On M (fun u v => b u v w) :=
  ⟨fun hv => h.left hv hw, fun hu hv => h.swap12 hu hv hw⟩

theorem middle (hu : u ∈ M) (hw : w ∈ M) : LinOn M (fun v => b u v w) :=
  (h.pair hw).right hu

theorem right (hu : u ∈ M) (hv : v ∈ M) : LinOn M (b u v) :=
  (h.middle hu hv).congr fun _ hw => h.swap23 hu hw hv

end Sym3On

end

/-! ## Complexification -/

variable [Zoom] [Module K A] [Module K B]

section
variable [Tint Z A] [AddCommGroup Z] [Module KC Z] [Tint.Plus Z A] [Tint.Turns Z A]

/-- Complexification of an admissible space of directions. -/
def pigment [Hue A Z] (M : Submodule K A) : Submodule KC Z where
  carrier := {z | re z ∈ M ∧ im z ∈ M}
  zero_mem' := ⟨by rw [Tint.re_zero]; exact M.zero_mem, by rw [Tint.im_zero]; exact M.zero_mem⟩
  add_mem' := fun hu hv => ⟨by rw [Tint.re_add]; exact M.add_mem hu.1 hv.1,
    by rw [Tint.im_add]; exact M.add_mem hu.2 hv.2⟩
  smul_mem' := fun _ _ hu =>
    ⟨by rw [Tint.re_cmul]; exact M.sub_mem (M.smul_mem _ hu.1) (M.smul_mem _ hu.2),
     by rw [Tint.im_cmul]; exact M.add_mem (M.smul_mem _ hu.2) (M.smul_mem _ hu.1)⟩

variable [Hue A Z] {M : Submodule K A} {u v w : Z}

theorem bar_mem_pigment (hv : v ∈ pigment M) : bar v ∈ pigment M :=
  ⟨by rw [Tint.re_bar]; exact hv.1, by rw [Tint.im_bar]; exact M.neg_mem hv.2⟩

theorem wash_mem_pigment {a : A} (ha : a ∈ M) : wash a ∈ pigment M :=
  ⟨by rw [Tint.re_wash]; exact ha, by rw [Tint.im_wash]; exact M.zero_mem⟩

theorem pigment_any (v : Z) : v ∈ pigment (⊤ : Submodule K A) :=
  ⟨trivial, trivial⟩

variable [Hue B W] [Tint W B]

theorem LinOn.tint_bar {f : A → B} (h : LinOn M f) (hv : v ∈ pigment M) :
    tint f (bar v) = bar (tint f v) := by
  apply Tint.ext <;> simp [tint, h.neg hv.2]

theorem Sym2On.tint2_bar {f : A → A → B} (h : Sym2On M f)
    (hv : v ∈ pigment M) (hw : w ∈ pigment M) :
    tint2 f (bar v) (bar w) = bar (tint2 f v w) := by
  apply Tint.ext <;>
    simp only [tint2, Tint.re_bar, Tint.im_bar, Tint.re_pack, Tint.im_pack]
  · rw [(h.left (M.neg_mem hw.2)).neg hv.2, (h.right hv.2).neg hw.2, neg_neg]
  · rw [(h.left hw.1).neg hv.2, (h.right hv.1).neg hw.2, neg_add]

theorem Sym3On.tint3_bar {f : A → A → A → B} (h : Sym3On M f)
    (hu : u ∈ pigment M) (hv : v ∈ pigment M) (hw : w ∈ pigment M) :
    tint3 f (bar u) (bar v) (bar w) = bar (tint3 f u v w) := by
  have nv := M.neg_mem hv.2
  have nw := M.neg_mem hw.2
  apply Tint.ext <;>
    simp only [tint3, Tint.re_bar, Tint.im_bar, Tint.re_pack, Tint.im_pack]
  · rw [(h.left nv hw.1).neg hu.2, (h.middle hu.2 hw.1).neg hv.2, neg_neg,
        (h.left hv.1 nw).neg hu.2, (h.right hu.2 hv.1).neg hw.2, neg_neg,
        (h.middle hu.1 nw).neg hv.2, (h.right hu.1 hv.2).neg hw.2, neg_neg]
  · rw [(h.left hv.1 hw.1).neg hu.2, (h.middle hu.1 hw.1).neg hv.2,
        (h.right hu.1 hv.1).neg hw.2, (h.left nv nw).neg hu.2,
        (h.middle hu.2 nw).neg hv.2, (h.right hu.2 hv.2).neg hw.2]
    abel

variable [AddCommGroup W] [Module KC W] [Tint.Plus W B] [Tint.Turns W B]

theorem LinOn.tinted {f : A → B} (h : LinOn M f) : LinOn (pigment M) (tint f) where
  add hv hw := by
    apply Tint.ext <;> simp [tint, h.add hv.1 hw.1, h.add hv.2 hw.2]
  smul c hv := by
    apply Tint.ext
    · simp only [tint, Tint.re_pack, Tint.im_pack, Tint.re_cmul]
      rw [h.sub (M.smul_mem _ hv.1) (M.smul_mem _ hv.2), h.smul _ hv.1, h.smul _ hv.2]
    · simp only [tint, Tint.re_pack, Tint.im_pack, Tint.im_cmul]
      rw [h.add (M.smul_mem _ hv.2) (M.smul_mem _ hv.1), h.smul _ hv.1, h.smul _ hv.2]

theorem Sym2On.tinted {f : A → A → B} (h : Sym2On M f) :
    Sym2On (pigment M) (tint2 f) where
  left hw := by
    refine ((h.left hw.1).tinted.plus ((h.left hw.2).tinted.scale KC.I)).congr ?_
    intro v _
    apply Tint.ext <;> simp [tint, tint2, Tint.re_cmul, Tint.im_cmul, sub_eq_add_neg]
  swap hv hw := by
    apply Tint.ext <;> simp only [tint2, Tint.re_pack, Tint.im_pack]
    · rw [h.swap hv.1 hw.1, h.swap hv.2 hw.2]
    · rw [h.swap hv.2 hw.1, h.swap hv.1 hw.2, add_comm]

theorem Sym3On.tinted {f : A → A → A → B} (h : Sym3On M f) :
    Sym3On (pigment M) (tint3 f) where
  left hv hw := by
    refine (((h.pair hw.1).tinted.left hv).plus
      (((h.pair hw.2).tinted.left hv).scale KC.I)).congr ?_
    intro u _
    apply Tint.ext <;> simp [tint2, tint3, Tint.re_cmul, Tint.im_cmul] <;> abel
  swap12 hu hv hw := by
    apply Tint.ext <;> simp only [tint3, Tint.re_pack, Tint.im_pack]
    · rw [h.swap12 hu.1 hv.1 hw.1, h.swap12 hu.2 hv.2 hw.1,
          h.swap12 hu.2 hv.1 hw.2, h.swap12 hu.1 hv.2 hw.2, sub_right_comm]
    · rw [h.swap12 hu.2 hv.1 hw.1, h.swap12 hu.1 hv.2 hw.1,
          h.swap12 hu.1 hv.1 hw.2, h.swap12 hu.2 hv.2 hw.2, add_comm (f ..)]
  swap23 hu hv hw := by
    apply Tint.ext <;> simp only [tint3, Tint.re_pack, Tint.im_pack]
    · rw [h.swap23 hu.1 hv.1 hw.1, h.swap23 hu.2 hv.2 hw.1,
          h.swap23 hu.2 hv.1 hw.2, h.swap23 hu.1 hv.2 hw.2, sub_right_comm (f ..)]
    · rw [h.swap23 hu.2 hv.1 hw.1, h.swap23 hu.1 hv.2 hw.1,
          h.swap23 hu.1 hv.1 hw.2, h.swap23 hu.2 hv.2 hw.2, add_right_comm]

end

section
variable [Hue A Z] [Tint Z A] [Hue B W] [Tint W B] {M : Submodule K A} {u v w : A}

theorem LinOn.tint_wash {f : A → B} (h : LinOn M f) (v : A) :
    tint f (wash v) = wash (f v) := by
  apply Tint.ext <;> simp [tint, h.zero]

theorem Sym2On.tint2_wash {f : A → A → B} (h : Sym2On M f)
    (hv : v ∈ M) (hw : w ∈ M) :
    tint2 f (wash v) (wash w) = wash (f v w) := by
  apply Tint.ext <;> simp [tint2, (h.left M.zero_mem).zero, (h.left hw).zero, (h.right hv).zero]

theorem Sym3On.tint3_wash {f : A → A → A → B} (h : Sym3On M f)
    (hu : u ∈ M) (hv : v ∈ M) (hw : w ∈ M) :
    tint3 f (wash u) (wash v) (wash w) = wash (f u v w) := by
  have z := M.zero_mem
  apply Tint.ext <;> simp [tint3,
    (h.left z hw).zero, (h.left hv z).zero, (h.middle hu z).zero,
    (h.left hv hw).zero, (h.middle hu hw).zero, (h.right hu hv).zero, (h.left z z).zero]

end

/-! ## The package -/

variable [Prices B]

def difZ2 (f : A → B) (x v w : A) : B :=
  difZ (fun y => difZ f y w) x v

def difZ3 (f : A → B) (x u v w : A) : B :=
  difZ (fun y => difZ2 f y v w) x u

theorem iterZ_two_apply (f : A → B) (x) (v) :
    iterZ 2 f x v = difZ2 f x (v 0) (v 1) := rfl

theorem iterZ_three_apply (f : A → B) (x) (v) :
    iterZ 3 f x v = difZ3 f x (v 0) (v 1) (v 2) := rfl

/-- Symmetry and multilinearity of successive variations up to order
three, on an admissible subspace of directions. -/
structure Triadic (f : A → B) (x : A) (M : Submodule K A) : Prop where
  d1 : LinOn M (difZ f x)
  d2 : Sym2On M (difZ2 f x)
  d3 : Sym3On M (difZ3 f x)

namespace Triadic
variable [Hue A Z] [Tint Z A] [Hue B W] [Tint W B]
  {M : Submodule K A} {f : A → B} {x u v w : A} (h : Triadic f x M)
include h

theorem var1_wash (v : A) : var1 f x (wash v) = wash (difZ f x v) :=
  h.d1.tint_wash v

theorem var2_wash (hv : v ∈ M) (hw : w ∈ M) :
    var2 f x (wash v) (wash w) = wash (difZ2 f x v w) :=
  h.d2.tint2_wash hv hw

theorem var3_wash (hu : u ∈ M) (hv : v ∈ M) (hw : w ∈ M) :
    var3 f x (wash u) (wash v) (wash w) = wash (difZ3 f x u v w) :=
  h.d3.tint3_wash hu hv hw

variable [AddCommGroup Z] [Module KC Z] [Tint.Plus Z A] [Tint.Turns Z A]

theorem var1_bar {w : Z} (hw : w ∈ pigment M) :
    var1 f x (bar w) = bar (var1 f x w) :=
  h.d1.tint_bar hw

theorem var2_bar {v w : Z} (hv : v ∈ pigment M) (hw : w ∈ pigment M) :
    var2 f x (bar v) (bar w) = bar (var2 f x v w) :=
  h.d2.tint2_bar hv hw

theorem var3_bar {u v w : Z} (hu : u ∈ pigment M) (hv : v ∈ pigment M) (hw : w ∈ pigment M) :
    var3 f x (bar u) (bar v) (bar w) = bar (var3 f x u v w) :=
  h.d3.tint3_bar hu hv hw

theorem re_var2_bar {v : Z} (hv : v ∈ pigment M) :
    re (var2 f x v (bar v)) = difZ2 f x (re v) (re v) + difZ2 f x (im v) (im v) := by
  change re (tint2 (difZ2 f x) v (bar v)) = _
  simp [tint2, (h.d2.right hv.2).neg hv.2]

variable [AddCommGroup W] [Module KC W] [Tint.Plus W B] [Tint.Turns W B]

theorem v1 : LinOn (pigment M) (var1 f x) := h.d1.tinted
theorem v2 : Sym2On (pigment M) (var2 f x) := h.d2.tinted
theorem v3 : Sym3On (pigment M) (var3 f x) := h.d3.tinted

end Triadic

end Ext.G
end

namespace ZoomCalc

open Ext.G Ext.G.Tint
open scoped FastAdd

/-! ## Cartesian variations -/

variable [Zoom] [ArcTheory] {A B Z W : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f : A → B} {x : A}

namespace HolAt
variable (h : HolAt f x)
include h

private theorem linOn_top : LinOn (⊤ : Submodule K A) (difZ f x) where
  add _ _ := h.difZ_dir_add ..
  smul _ _ := h.difZ_dir_smul ..

theorem triadic : Triadic f x ⊤ where
  d1 := h.linOn_top
  d2 := {
    left := fun _ => (h.holAt_difZ_const _).linOn_top
    swap := fun _ _ => h.difZ_comm .. }
  d3 := {
    left := fun _ _ => ((h.holAt_difZ_const _).holAt_difZ_const _).linOn_top
    swap12 := fun _ _ _ => (h.holAt_difZ_const _).difZ_comm ..
    swap23 := fun _ _ _ => difZ_congr (h.eventually.mono fun _ hy => hy.difZ_comm ..) _ }

variable [Hue A Z] [Tint Z A] [Hue B W] [Tint W B]

theorem var1_wash (w : A) :
    var1 f x (wash w) = wash (difZ f x w) :=
  h.triadic.var1_wash w

theorem var2_wash (v w : A) :
    var2 f x (wash v) (wash w) = wash (difZ2 f x v w) :=
  h.triadic.var2_wash Submodule.mem_top Submodule.mem_top

theorem var3_wash (u v w : A) :
    var3 f x (wash u) (wash v) (wash w) = wash (difZ3 f x u v w) :=
  h.triadic.var3_wash Submodule.mem_top Submodule.mem_top Submodule.mem_top

variable [AddCommGroup Z] [Module KC Z] [Tint.Plus Z A] [Tint.Turns Z A]

theorem var1_bar (w : Z) :
    var1 f x (bar w) = bar (var1 f x w) :=
  h.triadic.var1_bar (pigment_any w)

theorem var2_bar (v w : Z) :
    var2 f x (bar v) (bar w) = bar (var2 f x v w) :=
  h.triadic.var2_bar (pigment_any v) (pigment_any w)

theorem var3_bar (u v w : Z) :
    var3 f x (bar u) (bar v) (bar w) = bar (var3 f x u v w) :=
  h.triadic.var3_bar (pigment_any u) (pigment_any v) (pigment_any w)

theorem re_var2_bar (v : Z) :
    re (var2 f x v (bar v)) = difZ2 f x (re v) (re v) + difZ2 f x (im v) (im v) :=
  h.triadic.re_var2_bar (pigment_any v)

variable [AddCommGroup W] [Module KC W] [Tint.Plus W B] [Tint.Turns W B]

theorem var2_symm (v w : Z) : var2 f x v w = var2 f x w v :=
  h.triadic.v2.swap (pigment_any v) (pigment_any w)

theorem var3_swap12 (u v w : Z) : var3 f x u v w = var3 f x v u w :=
  h.triadic.v3.swap12 (pigment_any u) (pigment_any v) (pigment_any w)

theorem var3_swap23 (u v w : Z) : var3 f x u v w = var3 f x u w v :=
  h.triadic.v3.swap23 (pigment_any u) (pigment_any v) (pigment_any w)

theorem var1_linear : IsLinearMap KC (var1 f x) :=
  h.triadic.v1.isLinearMap pigment_any

theorem var2_left (w : Z) : IsLinearMap KC (fun v => var2 f x v w) :=
  (h.triadic.v2.left (pigment_any w)).isLinearMap pigment_any

theorem var2_right (v : Z) : IsLinearMap KC (fun w => var2 f x v w) :=
  (h.triadic.v2.right (pigment_any v)).isLinearMap pigment_any

theorem var3_left (v w : Z) : IsLinearMap KC (fun u => var3 f x u v w) :=
  (h.triadic.v3.left (pigment_any v) (pigment_any w)).isLinearMap pigment_any

theorem var3_middle (u w : Z) : IsLinearMap KC (fun v => var3 f x u v w) :=
  (h.triadic.v3.middle (pigment_any u) (pigment_any w)).isLinearMap pigment_any

theorem var3_right (u v : Z) : IsLinearMap KC (fun w => var3 f x u v w) :=
  (h.triadic.v3.right (pigment_any u) (pigment_any v)).isLinearMap pigment_any

end HolAt

namespace Hol

variable {r p a b c : ℝ} (h : Hol f (disc r x)) (hp : ∀ y ∈ disc r x, Price p (f y))
  {y : A} (hy : y ∈ disc r x)
include h hp hy

theorem price_difZ2_disc {v w : A} (hv : Price a v) (hw : Price b w) :
    Price (p + (a - r) + (b - r)) (difZ2 f y v w) := by
  rw [add_right_comm, ← add_sub_assoc, ← add_sub_assoc]
  exact (h.hol_difZ_const (.disc ..) w).price_difZ_disc (fun _ hy => h.price_difZ_disc hp hy hw) hy hv

theorem price_difZ3_disc {u v w : A} (hu : Price a u) (hv : Price b v) (hw : Price c w) :
    Price (p + (a - r) + (b - r) + (c - r)) (difZ3 f y u v w) := by
  rw [add_right_comm, add_right_comm p, ← add_sub_assoc p c]
  exact (h.hol_difZ_const (.disc ..) w).price_difZ2_disc
    (fun _ hy => h.price_difZ_disc hp hy hw) hy hu hv

variable [Hue A Z] [Tint Z A] [Prices Z] [Tint.Priced Z A]
  [Hue B W] [Tint W B] [Prices W] [Tint.Priced W B] {u v w : Z}

theorem price_var1_disc (hv : Price a v) : Price (p + a - r) (var1 f y v) := by
  have V := (price_iff (A := A)).mp hv
  rw [price_iff (A := B), var1, tint, re_pack, im_pack]
  exact ⟨h.price_difZ_disc hp hy V.1, h.price_difZ_disc hp hy V.2⟩

theorem price_var2_disc (hv : Price a v) (hw : Price b w) :
    Price (p + (a - r) + (b - r)) (var2 f y v w) := by
  rw [price_iff (A := A)] at hv hw
  change Price _ (tint2 (difZ2 f y) v w)
  rw [price_iff (A := B), tint2, re_pack, im_pack]
  exact ⟨(h.price_difZ2_disc hp hy hv.1 hw.1).sub (h.price_difZ2_disc hp hy hv.2 hw.2),
    (h.price_difZ2_disc hp hy hv.2 hw.1).add (h.price_difZ2_disc hp hy hv.1 hw.2)⟩

theorem price_var3_disc (hu : Price a u) (hv : Price b v) (hw : Price c w) :
    Price (p + (a - r) + (b - r) + (c - r)) (var3 f y u v w) := by
  rw [price_iff (A := A)] at hu hv hw
  change Price _ (tint3 (difZ3 f y) u v w)
  rw [price_iff (A := B), tint3, re_pack, im_pack]
  have d : ∀ {U V W : A}, Price a U → Price b V → Price c W →
      Price _ (difZ3 f y U V W) := h.price_difZ3_disc hp hy
  exact ⟨(((d hu.1 hv.1 hw.1).sub (d hu.2 hv.2 hw.1)).sub (d hu.2 hv.1 hw.2)).sub (d hu.1 hv.2 hw.2),
    (((d hu.2 hv.1 hw.1).add (d hu.1 hv.2 hw.1)).add (d hu.1 hv.1 hw.2)).sub (d hu.2 hv.2 hw.2)⟩

end Hol

end ZoomCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
