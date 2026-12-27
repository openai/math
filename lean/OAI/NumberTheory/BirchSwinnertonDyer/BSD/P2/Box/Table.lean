module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Slices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectQuick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reassemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost

/-!
# Rectangular tables

A Boolean operation diagonal for arbitrary meshes on two axes.
Its cost is controlled by volume uniformly in the sizes of the meshes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box
open _root_.CategoryTheory CategoryTheory Limits P3.Vol Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace Tablet

variable {R : Realization} {K : Type} [Fintype K]

/-- Decomposition into split pieces. -/
structure Grid (D : R.Rect) (E : K → R.Rect) (p : ∀ k, R.V D ⟶ R.V (E k))
    (i : ∀ k, R.V (E k) ⟶ R.V D) : Prop where
  piece (k : K) : ∃ (j : ℝ) (F : R.Rect) (h : Split j D (E k) F),
    p k = h.proj R.VDiagram ∧ i k = inc R.VDiagram h.left
  apart : ∀ a b, a ≠ b → i a ≫ p b = 0
  sum : ∑ k, p k ≫ i k = 𝟙 _
  vol : ∑ k, (E k).volume = D.volume


section
variable {D : R.Rect} {E : K → R.Rect}
  {p : ∀ k, R.V D ⟶ R.V (E k)} {i : ∀ k, R.V (E k) ⟶ R.V D}

def Grid.iso (g : Grid D E p i) :
    Lat.pi (fun k => R.V (E k)) ≅ R.V D where
  hom := Lat.descPi i
  inv := Lat.liftPi p
  hom_inv_id := Lat.pi_ext' (fun a => Lat.pi_ext fun b => by
    by_cases e : a = b
    · subst b
      obtain ⟨_,_,h,l,r⟩ := g.piece a
      simpa [l,r] using! h.left_proj R.VDiagram
    · simp [g.apart a b e,e])
  inv_hom_id := by simp [Lat.descPi_eq_sum, Preadditive.comp_sum,g.sum]

def soft (s : ℝ) := log (1+exp (-s))

lemma soft_nn (s) : 0 ≤ soft s := log_nonneg (le_add_of_nonneg_right (exp_pos _).le)

lemma Grid.read (g : Grid D E p i) (s) :
    ocost (Lat.liftPi p).arch s ≤ ENNReal.ofReal (D.volume * soft s) := by
  rw [← g.vol, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg (volume_nonneg _) (soft_nn _)),Lat.liftPi_arch]
  refine (Ban.ocost_liftPi_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
  obtain ⟨_,_,h,l,_⟩ := g.piece k
  rw [l]; exact R.proj_cost h _

lemma Grid.write (g : Grid D E p i) (s) :
    ocost (Lat.descPi i).arch (2*s) ≤ ENNReal.ofReal (D.volume * (2*soft s)) := by
  have x : g.iso.hom.Integral := by
    refine (Lat.integral_descPi i).mpr fun k => ?_
    obtain ⟨_,_,_,_,r⟩ := g.piece k
    rw [r]; exact R.VDiagram_integral _
  have y : g.iso.inv.Integral := by
    refine (Lat.integral_liftPi p).mpr fun k => ?_
    obtain ⟨_,_,h,l,_⟩ := g.piece k
    rw [l]; exact ⟨_,R.disc_proj h⟩
  have z := R.reassemble D E _ x y g.read (2*s)
  rw [show -(2*s)/2 = -s by ring, mul_comm 2 D.volume,mul_assoc] at z
  exact z

def Rate (C : ℝ) (f : R.V D ⟶ R.V D) : Prop :=
  ∀ s, ocost f.arch (C*s) ≤ ENNReal.ofReal (D.volume * (C*soft s))

lemma Rate.zero (D : R.Rect) : Rate 0 (0 : R.V D ⟶ R.V D) :=
  fun s => by simp

lemma Rate.id (D : R.Rect) : Rate 0 (𝟙 (R.V D)) :=
  fun s => by simp [ocost_id _ le_rfl]

/-- Batch across a unary grid. We exploit the fact that
the volume factors on the inputs sum to exactly
the desired volume factor on the output. -/
lemma Grid.diag (g : Grid D E p i) {C : ℝ} (hc : 0 ≤ C)
    {f : ∀ k, R.V (E k) ⟶ R.V (E k)}
    (h : ∀ k, Rate C (f k)) :
    Rate (C+3) (∑ k, p k ≫ f k ≫ i k) := by
  intro s
  have v := volume_nonneg D
  have w := soft_nn s
  have q : ocost (Lat.mapPi f).arch (C*s) ≤ ENNReal.ofReal (D.volume * (C*soft s)) := by
    rw [Lat.mapPi_arch,Ban.ocost_mapPi,
      ← g.vol,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        mul_nonneg (volume_nonneg _) (mul_nonneg hc w))]
    exact Finset.sum_le_sum fun k _ => h k s
  rw [show (∑ k, p k ≫ f k ≫ i k) = Lat.liftPi p ≫ Lat.mapPi f ≫ Lat.descPi i by
    simp [Lat.descPi_eq_sum,Preadditive.comp_sum],
    Lat.comp_arch,Lat.comp_arch,
    show (C+3)*s = s + (C*s + 2*s) by ring]
  refine (ocost_comp ..).trans ((add_le_add (g.read s)
    ((ocost_comp ..).trans (add_le_add q (g.write s)))).trans ?_)

  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end
end Tablet

open Tablet

variable {R : Realization} {D : R.Rect}
variable {C : Type*} [Category C] [Preadditive C]

namespace Mesh

variable {w : ℝ} (M : Mesh w) {x : ℝ} (hw : (D x).width = w)

def bundle (V : R.Rect ⥤ C) [Binary V]
    (f : ∀ j, V.obj (M.area D x j) ⟶ V.obj (M.area D x j)) :
    V.obj D ⟶ V.obj D :=
  ∑ j, (M.slice hw j).split.proj V ≫ f j ≫ inc V (M.rise D x j).le

lemma wire (V : R.Rect ⥤ C) [Binary V] (f) (j) :
    inc V (M.rise D x j).le ≫ M.bundle hw V f =
      f j ≫ inc V (M.rise D x j).le := by
  rw [bundle, Preadditive.comp_sum, Finset.sum_eq_single j,
    (M.slice hw j).split.left_proj_assoc V]
  · intro k _ h; rw [← Category.assoc, M.orth hw V (Ne.symm h), zero_comp]
  · simp

lemma rate {c : ℝ} (hc : 0 ≤ c) {f}
    (h : ∀ j, Rate c (f j)) :
    Rate (c+3) (M.bundle hw R.VDiagram f) :=
  Grid.diag {
    piece := fun j => ⟨_,_,(M.slice hw j).split,rfl,rfl⟩
    apart := fun _ _ => M.orth hw _
    sum := M.recovery hw _
    vol := M.volumes hw
  } hc h

end Mesh

structure Table (D : R.Rect) where
  x : ℝ
  y : ℝ
  distinct : y ≠ x
  width : ℝ
  height : ℝ
  hx : (D x).width = width
  hy : (D y).width = height
  a : Mesh width
  b : Mesh height
  onCell : a.α → b.α → Prop

namespace Table

variable (t : Table D)
open scoped Classical

abbrev row (j) := t.a.area D t.x j
abbrev col (k) := t.b.area D t.y k
abbrev cell (j k) := t.b.area (t.row j) t.y k

lemma south (j k) : t.cell j k ≤ t.row j :=
  (t.b.rise _ _ k).le

lemma west (j k) : t.cell j k ≤ t.col k := by
  intro z
  have u := t.b.rise (t.row j) t.y k
  have v := t.b.rise D t.y k
  obtain rfl|n := eq_or_ne z t.y
  · rw [u.less,v.less,(t.a.rise D t.x j).off' _ t.distinct]
  · rw [u.off' _ n,v.off' _ n]
    exact (t.a.rise _ _ j).le z

lemma le (j k) : t.cell j k ≤ D :=
  (t.south j k).trans (t.a.rise _ _ j).le

lemma width_row (j) : (t.row j t.y).width = t.height := by
  rw [(t.a.rise _ _ j).off' _ t.distinct,t.hy]

section
variable (V : R.Rect ⥤ C) [Binary V]

def op : V.obj D ⟶ V.obj D :=
  t.a.bundle t.hx V fun j =>
    t.b.bundle (t.width_row j) V fun k => if t.onCell j k then 𝟙 _ else 0

lemma detect {X} {f g : V.obj D ⟶ X}
    (h : ∀ j k, inc V (t.le j k) ≫ f = inc V (t.le j k) ≫ g) :
    f = g :=
  t.a.detect t.hx V fun j => t.b.detect (t.width_row j) V fun k => by
    rw [inc_trans_assoc,inc_trans_assoc,h j k]

lemma wire (j k) :
    inc V (t.le j k) ≫ t.op V = if t.onCell j k then inc V (t.le j k) else 0 := by
  rw [op, ← inc_trans_assoc V (t.south j k) (t.a.rise _ _ j).le,
    Mesh.wire, ← Category.assoc,Mesh.wire]
  split
  · rw [Category.id_comp,inc_trans]
  · simp

end

lemma read : R.readV (t.op R.rectW) = t.op R.VDiagram := by
  apply t.detect R.VDiagram
  intro j k
  rw [wire, ← R.rep.native.read_inc,Realization.readV,
    ← Rep.Action.read_comp,t.wire R.rectW]
  split
  · rfl
  · exact R.rep.native.read_zero

lemma rate : Rate 6 (t.op R.VDiagram) := by
  rw [show (6:ℝ) = 0 + 3 + 3 by norm_num]
  refine t.a.rate t.hx (by norm_num) (fun j =>
    t.b.rate (t.width_row j) le_rfl (fun k => ?_))
  split
  · exact Rate.id _
  · exact Rate.zero _

open Log P3

/-- Simultaneous efficiency regardless of the fineness of the subdivisions
or complexity of the selections. -/
lemma good {I : Type} {b : Budget I} {D : I → R.Rect} (hD : Fast b D)
    (t : ∀ i, Table (D i)) :
    R.plot.Good b (fun i => ((t i).op R.rectW).matrix) := by
  rw [R.good_iff_readV _ hD hD]
  refine .of_integral ?_ (fun i => R.integral_readV _)
  refine ScaledWeight.of_exp_tail (a := fun _ => 0) (by simpa using Poly.const b.v 0)
    (.const b.v 6) ((R.moderate_vol hD).mul (.const _ _ 6)) fun i s _ => ?_
  rw [zero_add, zero_add, read, R.vol_volume, mul_assoc]
  refine ((t i).rate s).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (volume_nonneg _)))
  exact (log_le_sub_one_of_pos (by positivity)).trans (by simp)

end Table
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box
