module

public import OAI.Analysis.AsymptoticField.GaugeSpace.GradedEstimates
public import OAI.Analysis.AsymptoticField.GaugeSpace.DualNumberCell
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Single-layer estimates without grading

In particular, Lipschitz and quadratic linearization estimates on
the frozen equations. We get both in one more application of the
size bounds — in a "kite" gauge on the product of the algebra itself
and its tangent, measuring also first- and second-order differences.
-/

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace GaugeSpace
open LayerSplice DifferentialLayer FirstVariation

@[expose] public section

namespace Gauge

variable {A : Type} [AddCommGroup A]

abbrev ins (g : Gauge A) : Gauge (Inputs A) :=
  g.defo.prod (g.mat3.prod (g.vec.prod g.state))

abbrev outs (g : Gauge A) : Gauge (Outputs A) :=
  g.defo.prod (g.mat3.prod g.state)

end Gauge

theorem DifferentialLayer.Cell.hom_base {A} [NormedCommRing A] (c : Cell A) :
    c.dual.Hom c baseHom := by
  refine ⟨continuous_base, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

namespace LayerSplice

variable {A : Type} [CommRing A] [Algebra ℚ A] (c : Cell A)

theorem lin_add (F v x y) :
    lin c F v (x + y) = lin c F v x + lin c F v y :=
  Prod.ext (c.linChild_add ..) <| Prod.ext (c.linStress_add ..) (c.lin_add ..)

theorem var_frozen {x : Inputs A} (hx : x.2.1 = 0) (y : Inputs A) :
    var (frozen c.dual (both x y)) = lin c x.1 x.2.2.2.1 y := by
  simp [frozen, lin, Cell.var_fRes, Cell.var_fChild, Cell.var_fStress, hx]

end LayerSplice
end

namespace DifferentialLayer

section
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
  [CompleteSpace A] {c : Cell A} {g : Gauge A}
  {F : Defo A} {S : Mat3 A} {v : Vec A} {p gap : ℝ} (E : c.HasEstimates g p gap)

omit [IsUltrametricDist A] [Algebra ℚ A] [CompleteSpace A] in
theorem unveil {y r} (h : ((Stock.flat g).outs c).B y r) : g.outs.B y r :=
  ⟨h.1, h.2.1, Stock.res_flat h.2.2⟩

namespace Cell.HasEstimates
include E
public section

theorem child_bound (hF : g.defo.B F p) (hv : g.vec.B v p) :
    g.defo.B (c.child F v) (100 * p) :=
  (E.bill.result_bound (F, 0, 0, v, 0) ⟨hF, g.mat3.zero, g.vec.zero, hv, g.zero⟩).1

theorem stress_bound (hF : g.defo.B F p) (hS : g.mat3.B S p) (hv : g.vec.B v p) :
    g.mat3.B (c.stress F S v) (100 * p) :=
  (E.bill.result_bound (F, S, 0, v, 0) ⟨hF, hS, g.vec.zero, hv, g.zero⟩).2.1

theorem displ_bound (hF : g.defo.B F p) (hv : g.vec.B v p) :
    (g.vec.prod g.vec).B (c.displ F v) (100 * p) :=
  E.bill.displ hF hv

theorem readout_gap {x} (hx : g.ins.B x p) :
    g.outs.B (result c x - LayerSplice.frozen c x) (-gap + 100 * p) :=
  (unveil (E.bill.error x hx)).mono (by tiny_linarith only)

theorem still_bound {x} (hx : g.ins.B x p) :
    g.outs.B (LayerSplice.frozen c x) (100 * p) :=
  unveil (E.bill.frozen_bound x hx)

end
end Cell.HasEstimates
end

/-!
## Kite bounds

Run on a "diamond": an ordinary point and a point with tangent.
The kite gauge accounts also for first- and second-order differences.
Since it's another ring gauge with the *same* operation costs,
we can run any of the preceding estimates in that gauge.

For example take ordinary point x₀ + δx together with tangent point
x₀ + εδx. Here ε² = 0, and δx is small (r + s on log scale, with s a price
and r a very negative exponent). Computing frozen outputs then yields

* the output difference is again small (r + s', with new price s');
* the difference minus the ε-component is smaller still (2r + s').

This gives Lipschitz and linearization estimates.
-/

abbrev Diamond (A : Type) := A × Tgt A

end DifferentialLayer

namespace Gauge

section
variable {A : Type} [AddCommGroup A]

structure Kite (g : Gauge A) (r : ℝ) (x x₀ dx : A) (s : ℝ) : Prop where
  left : g.B x s
  right : g.B x₀ s
  diff : g.B (x - x₀) (r + s)
  error : g.B (x - x₀ - dx) (r + r + s)

variable {g : Gauge A} {r s t : ℝ} {x x₀ dx : A}

theorem Kite.diag (hx : g.B x s) : g.Kite r x x 0 s :=
  ⟨hx, hx, g.refl, g.refl.sub g.zero⟩

def kite (g : Gauge A) (r : ℝ) : Gauge (Diamond A) where
  B x := g.Kite r x.1 (base x.2) (var x.2)
  zero := Kite.diag g.zero
  mono k h := ⟨k.left.mono h, k.right.mono h,
    k.diff.mono (by gcongr), k.error.mono (by gcongr)⟩
  neg k := by
    simp only [Prod.fst_neg, Prod.snd_neg, base_neg, var_neg]
    refine ⟨k.left.neg, k.right.neg, ?_, ?_⟩ <;> simp only [← neg_sub']
    · exact k.diff.neg
    · exact k.error.neg
  add k l := by
    simp only [Prod.fst_add, Prod.snd_add, base_add, var_add]
    refine ⟨k.left.add l.left, k.right.add l.right, ?_, ?_⟩
    · rw [add_sub_add_comm]
      exact k.diff.add l.diff
    · rw [add_sub_add_comm, add_sub_add_comm]
      exact k.error.add l.error

theorem Kite.map {F : Type*} [FunLike F A A] [AddMonoidHomClass F A A] {f : F}
    (k : g.Kite r x x₀ dx s) (hf : g.Cost g f t) :
    g.Kite r (f x) (f x₀) (f dx) (s + t) where
  left := hf k.left
  right := hf k.right
  diff := by rw [← map_sub, ← add_assoc]; exact hf k.diff
  error := by rw [← map_sub, ← map_sub, ← add_assoc]; exact hf k.error

theorem kite_prod {B} [AddCommGroup B] {h : Gauge B} {x y z} :
    (g.prod h).Kite r x y z s ↔
      g.Kite r x.1 y.1 z.1 s ∧ h.Kite r x.2 y.2 z.2 s :=
  ⟨fun k => ⟨⟨k.left.1, k.right.1, k.diff.1, k.error.1⟩, k.left.2, k.right.2, k.diff.2, k.error.2⟩,
   fun ⟨k, l⟩ => ⟨⟨k.left, l.left⟩, ⟨k.right, l.right⟩, ⟨k.diff, l.diff⟩, k.error, l.error⟩⟩

theorem kite_vec {x y z} :
    g.vec.Kite r x y z s ↔ ∀ i, g.Kite r (x i) (y i) (z i) s :=
  ⟨fun k i => ⟨k.left i, k.right i, k.diff i, k.error i⟩,
   fun k => ⟨fun i => (k i).left, fun i => (k i).right,
     fun i => (k i).diff, fun i => (k i).error⟩⟩

theorem kite_mat {x y z} :
    g.mat3.Kite r x y z s ↔ ∀ i j, g.Kite r (x i j) (y i j) (z i j) s :=
  kite_vec.trans (forall_congr' fun _ => kite_vec)

end

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] {g : Gauge A} {r s t : ℝ}

theorem diamond_norm {x : Diamond A} :
    (norm (Diamond A)).B x s ↔
      (norm A).B x.1 s ∧ (norm A).B (base x.2) s ∧ (norm A).B (var x.2) s :=
  max_le_iff.trans (and_congr_right' max_le_iff)

theorem NormLike.kite (hg : g.NormLike) : (g.kite r).NormLike := by
  obtain ⟨C, lo, hi⟩ := hg
  have h := abs_nonneg r
  refine ⟨C + 2 * |r|, ?_, ?_⟩
  · intro x s hx
    obtain ⟨a, b, d⟩ := diamond_norm.mp hx
    have e : s + C ≤ s + (C + 2 * |r|) := by tiny_linarith
    have := neg_le_abs r
    exact ⟨(lo a).mono e, (lo b).mono e, (lo (a.sub b)).mono (by tiny_linarith),
      (lo ((a.sub b).sub d)).mono (by tiny_linarith)⟩
  · intro x s k
    change g.Kite .. at k
    have e : s + C ≤ s + (C + 2 * |r|) := by tiny_linarith
    refine diamond_norm.mpr ⟨(hi k.left).mono e, (hi k.right).mono e, ?_⟩
    exact ((hi k.error).mono (by tiny_linarith [le_abs_self r])).symm.of_sub
      ((hi (k.left.sub k.right)).mono e)

theorem Kite.mul [Algebra ℚ A] {x x₀ dx y y₀ dy : A}
    (k : g.Kite r x x₀ dx s) (l : g.Kite r y y₀ dy t) (h : RingGauge g) :
    g.Kite r (x * y) (x₀ * y₀) (x₀ * dy + dx * y₀) (s + t) where
  left := h.mul k.left l.left
  right := h.mul k.right l.right
  diff := by
    rw [← sub_add_sub_cancel _ (x₀ * y), ← sub_mul, ← mul_sub]
    exact g.add ((h.mul k.diff l.left).mono (add_assoc ..).le)
      ((h.mul k.right l.diff).mono (add_left_comm ..).le)
  error := by
    rw [show x * y - x₀ * y₀ - (x₀ * dy + dx * y₀) =
      (x - x₀) * (y - y₀) + (x₀ * (y - y₀ - dy) + (x - x₀ - dx) * y₀) by ring]
    exact g.add ((h.mul k.diff l.diff).mono (add_add_add_comm ..).le) (g.add
      ((h.mul k.right l.error).mono (add_left_comm ..).le)
      ((h.mul k.error l.right).mono (add_assoc ..).le))

end Gauge

namespace DifferentialLayer.Cell

section Pairing

variable {A B : Type} [CommRing A] [CommRing B]

def pairDer (d : Der A) (e : Der B) : Der (A × B) where
  toLinearMap := d.toLinearMap.prodMap e.toLinearMap
  map_one_eq_zero' := Prod.ext d.map_one_eq_zero e.map_one_eq_zero
  leibniz' x y := Prod.ext (d.leibniz x.1 y.1) (e.leibniz x.2 y.2)

def pairing (c : Cell A) (e : Cell B) : Cell (A × B) where
  d i := pairDer (c.d i) (e.d i)
  b i := pairDer (c.b i) (e.b i)
  dt := pairDer c.dt e.dt
  avg := c.avg.prodMap e.avg
  prim := c.prim.prodMap e.prim
  init := c.init.prodMap e.init

theorem Laws.pairing {c : Cell A} {e : Cell B} (hc : c.Laws) (he : e.Laws) :
    (c.pairing e).Laws where
  avg_one := Prod.ext hc.avg_one he.avg_one
  avg_mul_avg x y := Prod.ext (hc.avg_mul_avg x.1 y.1) (he.avg_mul_avg x.2 y.2)
  dd i j x := Prod.ext (hc.dd i j x.1) (he.dd i j x.2)
  bb i j x := Prod.ext (hc.bb i j x.1) (he.bb i j x.2)
  d_avg i x := Prod.ext (hc.d_avg i x.1) (he.d_avg i x.2)
  b_avg i x := Prod.ext (hc.b_avg i x.1) (he.b_avg i x.2)
  avg_b i x := Prod.ext (hc.avg_b i x.1) (he.avg_b i x.2)
  dt_prim x := Prod.ext (hc.dt_prim x.1) (he.dt_prim x.2)
  prim_dt x := Prod.ext (hc.prim_dt x.1) (he.prim_dt x.2)
  dt_d i x := Prod.ext (hc.dt_d i x.1) (he.dt_d i x.2)
  dt_b i x := Prod.ext (hc.dt_b i x.1) (he.dt_b i x.2)
  dt_avg x := Prod.ext (hc.dt_avg x.1) (he.dt_avg x.2)
  prim_d i x := Prod.ext (hc.prim_d i x.1) (he.prim_d i x.2)
  prim_b i x := Prod.ext (hc.prim_b i x.1) (he.prim_b i x.2)
  prim_avg x := Prod.ext (hc.prim_avg x.1) (he.prim_avg x.2)

def diamond (c : Cell A) : Cell (Diamond A) :=
  c.pairing c.dual

end Pairing

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
  {c : Cell A} {g : Gauge A} {p gap : ℝ}

theorem HasEstimates.diamond (h : c.HasEstimates g p gap) (r) :
    c.diamond.HasEstimates (g.kite r) p gap where
  toLaws := h.toLaws.pairing h.toLaws.dual
  mul _ _ _ _ k l := Gauge.Kite.mul k l h.toRingGauge
  rat q := Gauge.Kite.diag (h.rat q)
  equiv := h.equiv.kite
  nn := h.nn
  pos := h.pos
  bound_avg _ _ k := Gauge.Kite.map k h.bound_avg
  bound_prim _ _ k := Gauge.Kite.map k h.bound_prim
  bound_init _ _ k := Gauge.Kite.map k h.bound_init
  bound_d i _ _ k := Gauge.Kite.map k (h.bound_d i)
  small i _ _ k := Gauge.Kite.map (f := c.d i - c.b i) k (h.small i)
  cont_dt := (h.cont_dt.comp continuous_fst).prodMk
    ((h.toGood.dual h.toGood.moduleGood).cont_dt.comp continuous_snd)
  wide := h.wide

end DifferentialLayer.Cell

namespace LayerSplice

section
variable {A B : Type}

def mapIn (f : A → B) : Inputs A → Inputs B :=
  Prod.map (mapD f) (Prod.map (mapM f) (Prod.map (mapV f) (mapS f)))

def mapOut (f : A → B) : Outputs A → Outputs B :=
  Prod.map (mapD f) (Prod.map (mapM f) (mapS f))

def zip (x : Inputs A) (y : Inputs B) : Inputs (A × B) :=
  let vec (v : Vec A) (w : Vec B) := fun i => (v i, w i)
  let mat (M : Mat3 A) (N : Mat3 B) : Mat3 (A × B) := Matrix.of fun i => vec (M i) (N i)
  let (F, S, m, v, a) := x
  let (G, T, n, w, b) := y
  ((mat F.1 G.1, mat F.2 G.2), mat S T, vec m n, vec v w, a, b)

theorem map_frozen [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] [T2Space B] [Algebra ℚ A] [Algebra ℚ B]
    {c : Cell A} {d : Cell B} {f} (h : c.Hom d f) (x) :
    mapOut f (frozen c x) = frozen d (mapIn f x) :=
  Prod.ext (h.fChild ..) (Prod.ext (h.fStress ..) (h.fRes ..))

end

open Gauge in
theorem pack_kite {A} [AddCommGroup A] {g : Gauge A} {x : Inputs A} {y : Inputs (Tgt A)}
    {r s} (k : g.ins.Kite r x (base y) (var y) s) :
    (g.kite r).ins.B (zip x y) s := by
  simp only [ins, defo, kite_mat, state, kite_prod, kite_vec] at k
  exact k

open Gauge in
theorem unpack_kite {A} [AddCommGroup A] {g : Gauge A} {z : Outputs (Diamond A)}
    {r s} (k : (g.kite r).outs.B z s) :
    g.outs.Kite r (mapOut Prod.fst z) (base (mapOut Prod.snd z)) (var (mapOut Prod.snd z)) s := by
  simp only [outs, defo, kite_mat, state, kite_prod, kite_vec]
  exact k

variable {A : Type} [NormedCommRing A] (c : Cell A)

theorem left : c.diamond.Hom c (RingHom.fst ..) := by
  refine ⟨continuous_fst, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

theorem right : c.diamond.Hom c.dual (RingHom.snd ..) := by
  refine ⟨continuous_snd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

variable [Algebra ℚ A]

theorem base_frozen (y) : base (frozen c.dual y) = frozen c (base y) :=
  map_frozen c.hom_base y

variable [IsUltrametricDist A] [CompleteSpace A] {g : Gauge A} {p gap r : ℝ}

/-- Run the equations on the product, still at price p on the kite gauge.
Under the coordinate projections this is one ordinary layer at x and one
tangent layer at y. -/
theorem preserve (E : c.HasEstimates g p gap) {x : Inputs A} {y : Inputs (Tgt A)}
    (k : g.ins.Kite r x (base y) (var y) p) :
    g.outs.Kite r (frozen c x) (frozen c (base y)) (var (frozen c.dual y)) (100 * p) := by
  have k' := unpack_kite ((E.diamond r).still_bound (pack_kite k))
  have l : mapOut Prod.fst (frozen c.diamond (zip x y)) = frozen c x :=
    map_frozen (left c) _
  have u : mapOut Prod.snd (frozen c.diamond (zip x y)) = frozen c.dual y :=
    map_frozen (right c) _
  rwa [l, u, base_frozen] at k'

theorem kite (E : c.HasEstimates g p gap) {x y}
    (hx : g.ins.B x p) (hy : g.ins.B y p) (d : g.ins.B (x - y) r) :
    g.outs.Kite r (frozen c x) (frozen c y) (var (frozen c.dual (both y (x - y)))) (100 * p) :=
  preserve (y := both y (x - y)) c E ⟨hx, hy, d.mono (le_add_of_nonneg_right E.nn), g.ins.refl⟩

end LayerSplice

namespace DifferentialLayer.Cell.HasEstimates

public section
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A] [CompleteSpace A]
  {g : Gauge A} {p gap r : ℝ} {c : Cell A} (E : c.HasEstimates g p gap)
include E

theorem still_lip {x x'}
    (hx : g.ins.B x p) (hx' : g.ins.B x' p) (d : g.ins.B (x - x') r) :
    g.outs.B (LayerSplice.frozen c x - LayerSplice.frozen c x') (r + 100 * p) :=
  (kite c E hx hx' d).diff

/-- Linearization at zero child stress. -/
theorem still_err {x x' : Inputs A} (hr : r ≤ p) (z : x.2.1 = 0)
    (hx : g.ins.B x p) (d : g.ins.B (x' - x) r) :
    g.outs.B (LayerSplice.frozen c x' - LayerSplice.frozen c x -
      LayerSplice.lin c x.1 x.2.2.2.1 (x' - x))
      (r + r + 100 * p) := by
  rw [← var_frozen c z]
  exact (kite c E ((d.mono hr).of_sub hx) hx d).error

theorem child_frozen {F F' v v' u}
    (hF : g.defo.B F p) (hv : g.vec.B v p)
    (hF' : g.defo.B F' p) (hv' : g.vec.B v' p)
    (dF : g.defo.B (F - F') u) (dv : g.vec.B (v - v') u) (le : -gap ≤ u) :
    g.defo.B (c.child F v - c.fChild F' v') (u + 100 * p) :=
  have x : g.ins.B (F, 0, 0, v, 0) p := ⟨hF, g.mat3.zero, g.vec.zero, hv, g.zero⟩
  have y : g.ins.B (F', 0, 0, v', 0) p := ⟨hF', g.mat3.zero, g.vec.zero, hv', g.zero⟩
  ((E.readout_gap x).mono (by gcongr) |>.trans
    (E.still_lip x y ⟨dF, g.mat3.refl, g.vec.refl, dv, g.refl⟩)).1

end
end DifferentialLayer.Cell.HasEstimates

/-! ## Linearity by scaling dual numbers -/

namespace LayerSplice

variable {A : Type} [CommRing A]

def stretch (a : A) : Tgt A →+* Tgt A where
  toFun x := both (base x) (a * var x)
  map_zero' := stereo_ext (by simp) (by simp)
  map_one' := stereo_ext (by simp) (by simp)
  map_add' x y := stereo_ext (by simp) (by simp [mul_add])
  map_mul' x y := stereo_ext (by simp) (by simp; ring)

theorem frozen_again [Algebra ℚ A] (c : Cell A) : frozen c.frozen = frozen c := rfl

public theorem lin_smul [Algebra ℚ A] {c : Cell A}
    (l : c.Laws) {a} (ha : c.slow a) (ht : c.dt a = 0) (F v x) :
    lin c F v (a • x) = a • lin c F v x := by
  let : TopologicalSpace (Tgt A) := ⊥
  have : DiscreteTopology (Tgt A) := ⟨rfl⟩
  have deriv {L : Der A} (h : L a = 0) (y) : a * L y = L (a * y) := by
    rw [der_mul, h, zero_mul, zero_add]
  have s : c.dual.frozen.Hom c.dual.frozen (stretch a) := {
    cont := continuous_of_discreteTopology
    d i y := stereo_ext rfl (deriv (l.b_zero i ha) (var y))
    b i y := stereo_ext rfl (deriv (l.b_zero i ha) (var y))
    dt y := stereo_ext rfl (deriv ht (var y))
    prim y := stereo_ext rfl (l.prim_mul ht (var y)).symm
    init y := stereo_ext rfl
      (show a * c.init _ = c.init (a * var y) by rw [map_mul, l.init_of_dt ht])
    avg y := stereo_ext rfl (l.avg_mul_left ha (var y)).symm }
  have eq (y) : var (frozen c.dual (both (F, 0, 0, v, 0) y)) = lin c F v y :=
    var_frozen _ rfl y
  rw [← eq, ← eq]
  have fm := map_frozen s (both (F, 0, 0, v, 0) x)
  rw [frozen_again] at fm
  exact congrArg var fm.symm

end LayerSplice
end GaugeSpace

end

end OAI.Analysis.AsymptoticField
