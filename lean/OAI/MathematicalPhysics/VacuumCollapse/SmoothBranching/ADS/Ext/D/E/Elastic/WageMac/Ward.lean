module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnOreLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassBadge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Recovering by Ward identities

First part: local estimate on a missing label; analytic batching of
identities.

Second part: Rank and clearance of the four pins of the transmission
solve (`Pins.clear`), formulated directly for this application of
the Ward identities in the sampled response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Ward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

/-!
# Ward estimate on a missing label

For the compact axial transmission (F.D5). This is the price step in
recovering the rows of the missing equations omitted when solving for
a prescribed stress. The argument is local in the active patch.
Widths and prices are in the patch coordinates.

A density F at momentum "offset − p" has vanishing shifted divergence
and solves the complementary tests. We show it is bounded in terms of
its remaining TT tests. Then we estimate the connection variation,
from a primary of momentum p, applied to F. Up to a gaining error it
just reads a TT test, times a column proportional to p.

This version avoids needing extra global bounds on the density
itself; one can start the bootstrap on each slightly smaller disc.
-/

section

open ZoomCalc Ultra Place
open scoped Matrix
open Taylor.Oven

section
variable [Zoom]

abbrev V := SW.Vec KC
abbrev M := SW.Mat KC

/-- Complexified momentum. -/
def waveNo (p : Freq) (x : Pnt) : V := fun i => ↑(p x i)

def slope (b : Patch) (f : Wave) (x : Pnt) : Fin 4 → M :=
  fun i => difZ f x (b.partials i)

def carrier (t : KC) (p : Freq) (x : Pnt) : V := t • waveNo p x

structure Geometry (b : Patch) (p off : Freq) (t : KC) (d w : ℝ) : Prop where
  nonneg : 0 ≤ w
  small : w < 0.001 * d
  fee : Price d t
  nu : Price 0 b.ν
  offset {x} : x ∈ b.area → Price (-w) (waveNo off x)
  wide {x} : x ∈ b.area → disc w x ⊆ b.area
  hol {x} : x ∈ b.area → Hol b.bg (disc w x)
  inv {x} : x ∈ b.area → b.bg x * (b.bg x)⁻¹ = 1
  bg {x} : x ∈ b.area → Price 0 (b.bg x)
  upper {x} : x ∈ b.area → Price 0 (b.bg x)⁻¹
  setup {x} : x ∈ b.area → (b.bench p x).Setup
  q {x} : x ∈ b.area → Price 0 (b.bench p x).complexQ
  u {x} : x ∈ b.area → Price 0 (b.bench p x).complexU
  h {x} : x ∈ b.area → Price 0 (b.bench p x).h
  carrier {x} : x ∈ b.area → Price (-w) (Ward.carrier t p x)
  low {x} : x ∈ b.area → Low w (Ward.carrier t p x 0)

structure Law (b : Patch) (p off : Freq) (w : ℝ) (F : Wave) : Prop where
  hol {x} : x ∈ b.area → Hol F (disc w x)
  symm {x} : x ∈ b.area → (F x).IsSymm
  rest : b.Four p F
  div {x} : x ∈ b.area → b.div (off - p) F x = 0

/-! ## Some price estimates -/

def couple (Γ : Fin 4 → Fin 4 → Fin 4 → KC) (F : M) : V :=
  fun k => ∑ i, ∑ j, Γ k i j * F i j

section
variable {q r : ℝ}

lemma half : Price 0 (EE.half : KC) := by
  rw [EE.half, map_inv₀, map_ofNat]
  zprice []

lemma price_christ {u : M} {g : Fin 4 → M} (hu : Price q u) (hg : Price r g) :
    Price (q + r) (EE.christ u g) := by
  intro i j k
  rw [EE.christ]
  apply (half.mul (q := q + r) ?_).mono (by rw [zero_add])
  exact Price.sum fun l _ => (hu i l).mul (((hg j k l).add (hg k j l)).sub (hg l j k))

lemma price_couple {Γ F} (hp : Price q Γ) (hf : Price r F) :
    Price (q + r) (couple Γ F) :=
  fun k => Price.sum fun i _ => Price.sum fun j _ => (hp k i j).mul (hf i j)

lemma price_raise {u F : M} (hu : Price 0 u) (hf : Price r F) :
    Price r (EE.raise u F) := by
  simpa only [add_zero, zero_add, EE.raise] using (hu.matMul hf).matMul hu

lemma price_pair {F G : M} (hf : Price q F) (hg : Price r G) :
    Price (q + r) (EE.pair F G) :=
  Price.sum fun i _ => Price.sum fun j _ => (hf i j).mul (hg i j)

lemma price_axis : Price 0 (axis : V) := by
  intro i
  rw [axis, Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-- If the complementary test is solved, the density is bounded in
terms of test and momentum contraction. -/
lemma price_of_bench [SW.Theory] {F : M} (z : Bench) (hz : z.Setup)
    (hq : Price 0 z.complexQ) (hu : Price 0 z.complexU) (hh : Price 0 z.h)
    (hs : F.IsSymm) (hr : z.rest F = 0) (hp : Price q (F *ᵥ z.complexQ))
    (ht : Price q (z.test F)) : Price q F := by
  rw [← SW.Theory.test_decomp z.complexQ axis F hs]
  apply Price.add
  · have h := SW.Theory.symbol_complement hz.rules hz.null hz.frame F
    unfold Bench.rest at hr
    rw [hr, ← (SW.lin_sym z.complexQ).map_zero,
      SW.Theory.symbol_gauge hz.rules.g_symm hz.rules.inv] at h
    rw [sub_eq_zero.mp h.symm]
    apply Price.sum
    intro j _
    replace ht : Price q (EE.pair (z.h j) F) := ht j
    exact ((half.mul ht).smul (price_raise hu (hh j))).mono (by simp)
  · have hsq : Price q (SW.sq F z.complexQ) := by
      rw [SW.sq, dotProduct]; exact Price.sum fun i _ => ((hq i).mul (hp i)).mono (by simp)
    have h := hp.sub (((half.mul hsq).smul price_axis).mono (by simp))
    intro i j
    exact (((price_axis i).mul (h j)).mono (by simp)).add
      (((h i).mul (price_axis j)).mono (by simp))

end

/-! ## Recovering a density -/

variable {b : Patch} {p off : Freq} {x : Pnt} {d w q r : ℝ} {t : KC} {F : Wave}

lemma der_zero (b : Patch) (i : Fin 4) (f : Wave) (x) :
    b.der 0 i f x = slope b f x i := by
  simp [Patch.der, slope]

lemma div_shift (hs : (F x).IsSymm) :
    b.div (off - p) F x = b.div off F x - KC.I • (F x *ᵥ waveNo p x) := by
  funext i
  rw [Patch.div, Pi.sub_apply, Patch.div, EE.divDen, EE.divDen, add_sub_right_comm,
    Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Patch.der, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, waveNo,
    Pi.sub_apply, KC.ofK_sub]
  rw [hs.apply i j]
  ring

namespace Geometry

variable (g : Geometry b p off t d w)
include g

lemma dir (i : Fin 4) : Price 0 (b.partials i) := by
  fin_cases i <;> simp [Patch.partials] <;> intro j <;>
    rw [Pi.single_apply] <;> split <;> first | exact g.nu.neg | exact .one | exact .zero

variable [ArcTheory]

lemma slope_fee (h : Hol F (disc r x)) (hp : ∀ y ∈ disc r x, Price q (F y)) :
    Price (q - r) (slope b F x) :=
  fun i => (h.price_difZ_disc hp mem_disc_self (g.dir i)).mono (by simp)

lemma dg_fee (hx : x ∈ b.area) : Price (-w) (fun i => b.der 0 i b.bg x) := by
  simp only [der_zero]
  exact (g.slope_fee (g.hol hx) (fun _ hy => g.bg (g.wide hx hy))).mono (by simp)

lemma gamma_fee (hx : x ∈ b.area) : Price (-w) (b.gamma x) :=
  (price_christ (g.upper hx) (g.dg_fee hx)).mono (by simp)

lemma mulVec_waveNo (hx : x ∈ b.area) (hs : (F x).IsSymm)
    (he : b.div (off - p) F x = 0) (hr : w ≤ r)
    (h : Hol F (disc r x)) (hp : ∀ y ∈ disc r x, Price q (F y)) :
    Price (q - r) (F x *ᵥ waveNo p x) := by
  have py := hp x mem_disc_self
  have hd : Price (q - r) (fun i => b.der off i F x) := fun i =>
    (g.slope_fee h hp i).add (((Price.I.mul (g.offset hx i)).smul py).mono (by zprice [hr]))
  have pd : Price (q - r) (b.div off F x) := fun i =>
    (Price.sum fun j _ => hd j j i).add ((price_couple (g.gamma_fee hx) py i).mono (by zprice [hr]))
  rw [div_shift hs, sub_eq_zero] at he
  rw [he] at pd
  have z := (Price.I.smul pd).neg
  simpa only [smul_smul, KC.I_mul_I, neg_smul, one_smul, neg_neg, zero_add] using z

omit [ArcTheory] in
lemma inv_fee (hx : x ∈ b.area) : Price (d - w) (waveNo p x 0)⁻¹ := by
  have h : Low w (t * waveNo p x 0) := g.low hx
  zprice [h, g.fee]

omit [ArcTheory] g in
lemma complexQ (b : Patch) (p : Freq) (x) :
    (b.bench p x).complexQ = (waveNo p x 0)⁻¹ • waveNo p x := by
  funext i
  simp [Patch.bench, Bench.complexQ, Bench.q, waveNo]

variable [SW.Theory]

lemma improve (hx : x ∈ b.area) (hl : Law b p off w F) (ht : Price q (b.test p F x))
    (hp : ∀ y ∈ disc (0.1 * d) x, Price r (F y)) :
    Price (min q (r + 0.5 * d)) (F x) := by
  have hw : w ≤ 0.1 * d := by zprice [g.small, g.nonneg]
  have h := g.mulVec_waveNo hx (hl.symm hx) (hl.div hx) hw ((hl.hol hx).mono (disc_anti hw)) hp
  refine price_of_bench _ (g.setup hx) (g.q hx) (g.u hx) (g.h hx)
    (hl.symm hx) (hl.rest x hx) ?_ (ht.mono (min_le_left ..))
  rw [complexQ, Matrix.mulVec_smul]
  exact ((g.inv_fee hx).smul h).mono ((min_le_right ..).trans (by zprice [g.nonneg, g.small]))

/-- Density recovery, by a bootstrap on a smaller disc. -/
theorem recover (hx : x ∈ b.area) (hl : Law b p off w F)
    (ht : ∀ y ∈ b.area, Price q (b.test p F y)) : Price q (F x) := by
  have hw : w < 0.1 * d := by zprice [g.small, g.nonneg]
  obtain ⟨r, hp⟩ := (hl.hol hx).exists_price hw
  have hd : 0 < 0.5 * d := by zprice [g.nonneg, g.small]
  have h (n : ℕ) : ∀ y ∈ disc (0.1 * d) x, Price (min q (r + n * (0.5 * d))) (F y) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero] using
        (fun y (hy : y ∈ disc (0.1 * d) x) => (hp y hy.price).mono (min_le_right q _))
    | succ n ih =>
      intro y hy
      have ha := g.wide hx (disc_anti hw.le hy)
      apply (g.improve ha hl (ht y ha) (fun z hz => ih z (disc_subset hy hz))).mono
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← min_add_add_right]
      exact le_min (min_le_left ..) (min_le_min (by zprice [hd]) le_rfl)
  obtain ⟨n, hn⟩ := exists_nat_ge ((q - r) / (0.5 * d))
  exact (h n x mem_disc_self).mono (le_min le_rfl (by zprice [(div_le_iff₀ hd).mp hn]))

end Geometry

/-! ## Connection term -/

/-- Contracted lowered Christoffel symbols. -/
def force (δ : Fin 4 → M) (f : M) : V :=
  fun a => EE.half * ∑ i, ∑ j, (δ i j a + δ j i a - δ a i j) * f i j

lemma couple_christ (u : M) (δ : Fin 4 → M) (f : M) :
    couple (EE.christ u δ) f = u *ᵥ force δ f := by
  funext k
  simp only [couple, EE.christ, force, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma price_force {δ f} (hd : Price q δ) (hf : Price r f) :
    Price (q + r) (force δ f) :=
  fun a => (half.mul (Price.sum fun i _ => Price.sum fun j _ =>
    (((hd i j a).add (hd j i a)).sub (hd a i j)).mul (hf i j))).mono (by simp)

lemma force_add (δ δ' : Fin 4 → M) (f : M) :
    force (δ + δ') f = force δ f + force δ' f := by
  funext k
  simp only [force, Pi.add_apply, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

def side (p : V) (h f : M) : V := KC.I • (hᵀ *ᵥ (f *ᵥ p))

lemma force_phase (p : V) (h : M) {f : M} (hs : f.IsSymm) :
    force (fun i => (KC.I * p i) • h) f =
      EE.half (R := KC) • (side p h f + side p h f - (KC.I * EE.pair h f) • p) := by
  funext k
  simp only [force, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
  congr 1
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [Finset.sum_comm]
    simp only [side, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs.apply i j]
    ring
  · simp only [side, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [EE.pair, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

lemma bend_expand (inv : b.bg x * (b.bg x)⁻¹ = 1)
    (y : Wave) {f : M} (hf : f.IsSymm) :
    b.bg x *ᵥ b.bendOn p y f x +
      (EE.half * KC.I * EE.pair (y x) f) • waveNo p x =
    force (slope b y x) f +
      EE.half (R := KC) • (side (waveNo p x) (y x) f + side (waveNo p x) (y x) f) +
      b.bg x *ᵥ (EE.linInv (b.bg x)⁻¹ (y x) *ᵥ force (slope b b.bg x) f) := by
  have ha (u v : Fin 4 → Fin 4 → Fin 4 → KC) :
      couple (u + v) f = couple u f + couple v f := by
    funext
    simp [couple, add_mul, Finset.sum_add_distrib]
  have hd : (fun i => b.der p i y x) =
      slope b y x + fun i => (KC.I * waveNo p x i) • y x := rfl
  have h0 : (fun i => b.der 0 i b.bg x) = slope b b.bg x := funext fun i => der_zero ..
  change b.bg x *ᵥ couple (b.bend p y x) f + _ = _
  rw [Patch.bend, hd, h0, EE.linChrist, ha, couple_christ, couple_christ, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, inv, Matrix.one_mulVec, force_add, force_phase _ _ hf, smul_sub,
    smul_smul, ← mul_assoc]
  abel

variable [ArcTheory] [SW.Theory]

lemma Geometry.leading (g : Geometry b p off t d w)
    (hx : x ∈ b.area) (hl : Law b p off w F)
    (ht : ∀ z ∈ b.area, Price q (b.test p F z))
    {y : Wave} (hy : Hol y (disc w x)) (py : ∀ z ∈ b.area, Price 0 (y z)) :
    Price (q - w)
      (b.bg x *ᵥ b.bendOn p y (F x) x +
        (EE.half * KC.I * EE.pair (y x) (F x)) • waveNo p x) := by
  have pf := g.recover hx hl ht
  have kp := g.mulVec_waveNo hx (hl.symm hx) (hl.div hx) le_rfl (hl.hol hx)
    (fun _ h => g.recover (g.wide hx h) hl ht)
  have pt : Price 0 (y x)ᵀ := fun i j => py x hx j i
  have ps : Price (q - w) (side (waveNo p x) (y x) (F x)) :=
    (Price.I.smul (pt.mulVec kp)).mono (by simp)
  rw [bend_expand (g.inv hx) y (hl.symm hx)]
  refine Price.add (Price.add ?_ ((half.smul (ps.add ps)).mono (by simp))) ?_
  · exact (price_force (g.slope_fee hy (fun _ h => py _ (g.wide hx h))) pf).mono (by zprice [])
  · have pi : Price 0 (EE.linInv (b.bg x)⁻¹ (y x)) :=
      (price_raise (g.upper hx) (py x hx)).neg
    have pk := price_force
      (g.slope_fee (g.hol hx) (fun _ h => g.bg (g.wide hx h))) pf
    exact ((g.bg hx).mulVec (pi.mulVec pk)).mono (by zprice [])

/-- Ward kernel. Approved test price implies the scaled Ward term
is given to better price by just the corresponding TT test. -/
theorem Geometry.kick (g : Geometry b p off t d w)
    (hx : x ∈ b.area) (hl : Law b p off w F)
    (ht : ∀ z ∈ b.area, Price q (b.test p F z))
    {y : Wave} (hy : Hol y (disc w x)) (py : ∀ z ∈ b.area, Price 0 (y z))
    {a : Fin 2} {m : KC}
    (near : Price (0.04 * d) (y x - m • (b.bench p x).h a)) :
    Price (q + 0.03 * d)
      (t • (b.bg x *ᵥ b.bendOn p y (F x) x) +
        (m * b.test p F x a) • ((EE.half * KC.I) • Ward.carrier t p x)) := by
  have z := (g.fee.smul (g.leading hx hl ht hy py)).mono
    (show q + 0.03 * d ≤ _ by zprice [g.nonneg, g.small])
  have h : EE.pair (y x - m • (b.bench p x).h a) (F x) =
      EE.pair (y x) (F x) - m * b.test p F x a := by
    simp [EE.pair, Patch.test, Bench.test, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_assoc]
  have pd := price_pair near (g.recover hx hl ht)
  rw [h] at pd
  have w := (pd.smul ((half.mul Price.I).smul (g.carrier hx))).mono
    (show q + 0.03 * d ≤ _ by zprice [g.nonneg, g.small])
  rw [smul_add, smul_comm t, mul_comm (EE.half * KC.I), mul_smul] at z
  rw [sub_smul] at w
  simpa only [Ward.carrier, add_sub, ← sub_add, add_sub_cancel_right] using z.sub w

end

open scoped ZoomCalc.Tablet
variable [Zoom] {b : Patch} {p off : Freq} {w : ℝ} {x : Pnt}
variable {A R : Type} [Reps A R] [Tabular A]

def Hot (b : Patch) (w : ℝ) (F : Wave) : Prop :=
  ∀ x ∈ b.area, Hol F (disc w x)

def Wide (b : Patch) (w : ℝ) : Prop :=
  ∀ x ∈ b.area, disc w x ⊆ b.area

abbrev Jet := M × (Fin 4 → M)

def jet (b : Patch) (p : Freq) (x : Pnt) (f : Wave) : Jet :=
  (f x, fun i => b.der p i f x)

def divK (b : Patch) (x : Pnt) (z : Jet) : V :=
  EE.divDen (b.gamma x) z.1 z.2

lemma divK_lin : IsLinearMap KC (divK b x) where
  map_add u v := by
    funext
    simp [divK, EE.divDen, mul_add, Finset.sum_add_distrib]
    abel
  map_smul c v := by
    funext
    simp [divK, EE.divDen, Finset.mul_sum, mul_add, mul_left_comm]

lemma bend_lin (b : Patch) (p : Freq) (y : Wave) (x : Pnt) :
    IsLinearMap KC (fun f => b.bendOn p y f x) where
  map_add u v := by
    funext
    simp [Patch.bendOn, mul_add, Finset.sum_add_distrib]
  map_smul c v := by
    funext
    simp [Patch.bendOn, Finset.mul_sum, mul_left_comm]

lemma test_lin (z : Bench) : IsLinearMap KC z.test where
  map_add u v := funext fun _ => (SW.lin_pair _).map_add u v
  map_smul c v := funext fun _ => (SW.lin_pair _).map_smul c v

lemma rest_lin (z : Bench) : IsLinearMap KC z.rest := SW.lin_complement ..

variable {F G : Wave}

lemma Hot.add (h : Hot b w F) (g : Hot b w G) : Hot b w (F + G) :=
  fun x hx => (h x hx).add (g x hx)

lemma Hot.cmul (h : Hot b w F) (c : KC) : Hot b w (c • F) :=
  fun x hx => (h x hx).linear ((LinearMap.lsmul KC M c).restrictScalars K)

section
variable [ArcTheory]

lemma div_add (p : Freq) (hx : x ∈ b.area) (h : Hot b w F) (g : Hot b w G) :
    b.div p (F + G) x = b.div p F x + b.div p G x := by
  have eq : jet b p x (F + G) = jet b p x F + jet b p x G := by
    refine Prod.ext rfl ?_
    funext i
    have z : difZ (F + G) x (b.partials i) = _ :=
      ((HolAt.hasDifZ ⟨_, h x hx⟩ _).add (HolAt.hasDifZ ⟨_, g x hx⟩ _)).difZ
    simp only [jet, Patch.der, Prod.snd_add, Pi.add_apply, z, smul_add]
    abel
  change divK b x (jet b p x (F + G)) = _
  rw [eq, divK_lin.map_add]
  rfl

lemma div_cmul (p : Freq) (hx : x ∈ b.area) (h : Hot b w F) (c : KC) :
    b.div p (c • F) x = c • b.div p F x := by
  have eq : jet b p x (c • F) = c • jet b p x F := by
    refine Prod.ext rfl ?_
    funext i
    have z : difZ (c • F) x (b.partials i) = c • difZ F x (b.partials i) :=
      ((HolAt.hasDifZ ⟨_, h x hx⟩ _).linear ((LinearMap.lsmul KC M c).restrictScalars K)).difZ
    simp only [jet, Patch.der, Prod.smul_snd, Pi.smul_apply, z, smul_add]
    rw [smul_comm _ c]
  change divK b x (jet b p x (c • F)) = _
  rw [eq, divK_lin.map_smul]
  rfl

end

lemma Law.hot (h : Law b p off w F) : Hot b w F := fun _ hx => h.hol hx

lemma Law.add [ArcTheory] (h : Law b p off w F) (g : Law b p off w G) :
    Law b p off w (F + G) where
  hol {_} := h.hot.add g.hot _
  symm hx := (h.symm hx).add (g.symm hx)
  rest x hx := by rw [Pi.add_apply, (rest_lin _).map_add, h.rest x hx, g.rest x hx, add_zero]
  div hx := by rw [div_add _ hx h.hot g.hot, h.div hx, g.div hx, add_zero]

lemma Law.cmul [ArcTheory] (h : Law b p off w F) (c : KC) : Law b p off w (c • F) where
  hol {_} := h.hot.cmul c _
  symm hx := (h.symm hx).smul c
  rest x hx := by rw [Pi.smul_apply, (rest_lin _).map_smul, h.rest x hx, smul_zero]
  div hx := by rw [div_cmul _ hx h.hot, h.div hx, smul_zero]

lemma Hot.zero : Hot b w 0 := fun _ _ => .const 0

lemma div_zero [ArcTheory] (p : Freq) (hx : x ∈ b.area) : b.div p 0 x = 0 := by
  simpa only [zero_smul] using div_cmul p hx (Hot.zero (w := 0)) 0

lemma Law.zero [ArcTheory] : Law b p off w 0 where
  hol {_} := Hot.zero _
  symm _ := Matrix.isSymm_zero
  rest _ _ := (rest_lin _).map_zero
  div := div_zero _

lemma ctab
    {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Module KC X] [IsScalarTower K KC X]
    {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Module KC Y] [IsScalarTower K KC Y]
    {L : X → Y} (h : IsLinearMap KC L) (f : A → X) :
    L (integralZ (tabZ A) f) = ∫ᶻ i, L (f i) ∂tabZ A :=
  map_integralZ _ _ ((h.mk' L).restrictScalars K)

def collect (f : A → Wave) : Wave :=
  fun x => ∫ᶻ i, f i x ∂tabZ A

section
variable [GenericTheory] [IntegrationTheory] {f : A → Wave}

lemma Hot.collect (hw : Wide b w) (h : ∀ i, Hot b w (f i))
    (hl : ∀ x ∈ b.area, Lifts (fun i => f i x)) :
    Hot b w (Ward.collect f) :=
  fun x hx => hol_integralZ (fun i _ => h i x hx)
    (fun _ hy => (hl _ (hw x hx hy)).integrableZ _)

lemma div_collect (p : Freq) (hw : Wide b w) (hx : x ∈ b.area)
    (h : ∀ i, Hot b w (f i)) (hl : ∀ x ∈ b.area, Lifts (fun i => f i x)) :
    b.div p (collect f) x = ∫ᶻ i, b.div p (f i) x ∂tabZ A := by
  have hj : jet b p x (collect f) = ∫ᶻ i, jet b p x (f i) ∂tabZ A := by
    apply Prod.ext
    · rw [fst_integralZ]
      rfl
    · funext i
      rw [snd_integralZ, integralZ_apply]
      have he : difZ (collect f) x (b.partials i) = ∫ᶻ j, difZ (f j) x (b.partials i) ∂tabZ A :=
        (hasDifZ_integralZ_finite_hol (f := fun x i => f i x) (fun i _ => h i x hx)
          (fun _ hy => hl _ (hw x hx hy)) (NearZ.disc w x) _).difZ
      simp only [jet, Patch.der, he, integralZ_add, integralZ_csmul, collect]
  change divK b x (jet b p x (collect f)) = _
  rw [hj, ctab divK_lin]
  rfl

lemma Law.collect (hw : Wide b w) (h : ∀ i, Law b p off w (f i))
    (hl : ∀ x ∈ b.area, Lifts (fun i => f i x)) :
    Law b p off w (Ward.collect f) where
  hol {_} := Hot.collect hw (fun i => (h i).hot) hl _
  symm {x} hx := by
    have t : IsLinearMap KC (Matrix.transpose : M → M) :=
      ⟨Matrix.transpose_add, Matrix.transpose_smul⟩
    rw [Matrix.IsSymm, Ward.collect, ctab t]
    exact tabInt_congr fun i => (h i).symm hx
  rest x hx := by
    rw [Ward.collect, ctab (rest_lin _)]
    exact tabInt_zero fun i => (h i).rest x hx
  div hx := by
    rw [div_collect _ hw hx (fun i => (h i).hot) hl]
    exact tabInt_zero fun i => (h i).div hx

end

/-! ## Collecting Ward identities

Here we record what happens when summing the Ward identities for the
separated packets: group by leg and by mode to form the open test fee.
We work at fixed patch and fixed passive parameters. The density
`F` associated to these fees only needs to witness a Ward identity.
-/

variable {I J R' : Type} [Fintype I] [Reps J R'] [Tabular J]

/-- Launch family `y i j` indexed by leg i, mode j. -/
structure Bank (I J : Type) where
  patch : Patch
  w : ℝ
  off : Freq
  p : I → Freq
  y : I → J → Wave

namespace Bank

variable (a : Bank I J)

def bend (i : I) (j : J) (f : M) (x : Pnt) : V :=
  a.patch.bendOn (a.p i) (a.y i j) f x

def balance (S : Wave) (F : I → J → Wave) (x : Pnt) : V :=
  a.patch.div a.off S x + ∑ i, ∫ᶻ j, a.bend i j (F i j x) x ∂tabZ J

/-- Stress S and test fees B satisfying the collected Ward identity. -/
def Just (S : Wave) (B : I → J → Probe) : Prop :=
  Hot a.patch a.w S ∧
  ∃ F : I → J → Wave,
    (∀ i j, Law a.patch (a.p i) a.off a.w (F i j)) ∧
    (∀ i x, x ∈ a.patch.area → Lifts (fun j => F i j x)) ∧
    (∀ i j x, x ∈ a.patch.area → a.patch.test (a.p i) (F i j) x = B i j x) ∧
    (∀ x, x ∈ a.patch.area → a.balance S F x = 0)

omit [Fintype I] [Tabular J] [Reps J R'] in
lemma bend_linear (i : I) (j : J) (x : Pnt) :
    IsLinearMap KC (fun f => a.bend i j f x) := bend_lin ..

variable {a} {S S' : Wave} {B B' : I → J → Probe}

section
variable [ArcTheory]

lemma Just.zero : a.Just 0 0 := by
  refine ⟨.zero, fun _ _ => 0, fun _ _ => .zero, fun _ _ _ => .const 0,
    fun _ _ _ _ => (test_lin _).map_zero, fun x hx => ?_⟩
  rw [balance, div_zero _ hx, zero_add]
  exact Finset.sum_eq_zero fun i _ => tabInt_zero fun j => (a.bend_linear i j x).map_zero

lemma Just.add (h : a.Just S B) (h' : a.Just S' B') : a.Just (S + S') (B + B') := by
  obtain ⟨s, F, g, l, t, e⟩ := h
  obtain ⟨s', F', g', l', t', e'⟩ := h'
  refine ⟨s.add s', F + F', fun i j => (g i j).add (g' i j),
    fun i x hx => (l i x hx).add (l' i x hx),
    fun i j x hx => ((test_lin _).map_add _ _).trans (congrArg₂ _ (t i j x hx) (t' i j x hx)),
    fun x hx => ?_⟩
  have hb (i j) := (a.bend_linear i j x).map_add
  simp_rw [balance, div_add _ hx s s', Pi.add_apply, hb, integralZ_add,
    Finset.sum_add_distrib]
  rw [add_add_add_comm]
  change a.balance S F x + a.balance S' F' x = 0
  rw [e x hx, e' x hx, add_zero]

lemma Just.sum {ι : Type} (T : Finset ι) {s : ι → Wave} {f : ι → I → J → Probe}
    (h : ∀ i ∈ T, a.Just (s i) (f i)) :
    a.Just (∑ i ∈ T, s i) (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Just.zero (a := a))
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Just.cmul (h : a.Just S B) (c : KC) : a.Just (c • S) (c • B) := by
  obtain ⟨s, F, g, l, t, e⟩ := h
  refine ⟨s.cmul _, c • F, fun i j => (g i j).cmul c,
    fun i x hx => (LiftsOn.const c).smul (l i x hx),
    fun i j x hx => ((test_lin _).map_smul _ _).trans (congrArg (c • ·) (t i j x hx)),
    fun x hx => ?_⟩
  have hb (i j) := (a.bend_linear i j x).map_smul
  simp_rw [balance, div_cmul _ hx s, Pi.smul_apply, hb, integralZ_csmul,
    ← Finset.smul_sum, ← smul_add]
  change c • a.balance S F x = 0
  rw [e x hx, smul_zero]

end

variable [GenericTheory] [IntegrationTheory]

omit [Fintype I] in
structure Valid (a : Bank I J) : Prop where
  wide : Wide a.patch a.w
  hot i j : Hot a.patch a.w (a.y i j)
  lift i x : x ∈ a.patch.area → Lifts (fun j => a.y i j x)

omit [Fintype I] in
lemma Valid.dif (ha : a.Valid) (i) (hx : x ∈ a.patch.area) (v : Pnt) :
    Lifts (fun j => difZ (a.y i j) x v) :=
  (integrableZ_difZ_hol (μ := tabZ J) (f := fun x j => a.y i j x)
    (fun j _ => ha.hot i j x hx)
    (fun _ hy => (ha.lift i _ (ha.wide x hx hy)).integrableZ _) (NearZ.disc _ _) v).lifts

omit [GenericTheory] [IntegrationTheory] [Tabular J] in
lemma lift_christ {u : J → M} {g : J → Fin 4 → M} (hu : Lifts u) (hg : Lifts g) (k i j) :
    Lifts (fun t => EE.christ (u t) (g t) k i j) :=
  (LiftsOn.const _).mul (LiftsOn.sum fun l _ => (hu.entry k l).mul
    ((((hg.apply i).entry j l).add ((hg.apply j).entry i l)).sub ((hg.apply l).entry i j)))

omit [Fintype I] in
lemma Valid.lin (ha : a.Valid) (i) (hx : x ∈ a.patch.area) (k l m) :
    Lifts (fun j => a.patch.bend (a.p i) (a.y i j) x k l m) :=
  (lift_christ (.const _) (.pi fun _ =>
    (ha.dif i hx _).add ((LiftsOn.const _).smul (ha.lift i x hx))) k l m).add
    (lift_christ (((LiftsOn.const _).matMul (ha.lift i x hx)).matMul (.const _)).neg
      (.const _) k l m)

omit [Fintype I] [Tabular A] in
lemma Valid.bend (ha : a.Valid) (i) (hx : x ∈ a.patch.area)
    {j : A → J} {f : A → M} (hj : Lifts j) (hf : Lifts f) :
    Lifts (fun t => a.bend i (j t) (f t) x) :=
  .pi fun k => .sum (s := Finset.univ) fun l _ => .sum (s := Finset.univ) fun m _ =>
    (hj.post (ha.lin i hx k l m)).mul (hf.entry l m)

variable [ArcTheory] [DecidableEq J]

theorem batch (ha : a.Valid)
    {j : I → A → J} {S : A → Wave} {T : I → A → Probe}
    (F : I → A → Wave)
    (hs : ∀ t, Hot a.patch a.w (S t))
    (hf : ∀ i t, Law a.patch (a.p i) a.off a.w (F i t))
    (hj : ∀ i, Lifts (j i))
    (ls : ∀ x ∈ a.patch.area, Lifts (fun t => S t x))
    (lf : ∀ i x, x ∈ a.patch.area → Lifts (fun t => F i t x))
    (ht : ∀ i t x, x ∈ a.patch.area →
      a.patch.test (a.p i) (F i t) x = T i t x)
    (eq : ∀ t x, x ∈ a.patch.area →
      a.patch.div a.off (S t) x + ∑ i, a.bend i (j i t) (F i t x) x = 0) :
    a.Just (collect S) (fun i l x => ∫ᶻ t, (if j i t = l then T i t x else 0) ∂tabZ A) := by
  let G i l t := if j i t = l then F i t else 0
  have hg i l t : Law a.patch (a.p i) a.off a.w (G i l t) := by
    unfold G
    split
    · exact hf ..
    · exact .zero
  have lg i x (hx : x ∈ a.patch.area) : Lifts (fun p : J × A => G i p.1 p.2 x) := by
    simp only [G, ite_apply, Pi.zero_apply]
    exact ((LiftsOn.id.snd.post (hj i)).eq LiftsOn.id.fst).if_then_else
      (LiftsOn.id.snd.post (lf i x hx)) (.const _)
  refine ⟨Hot.collect ha.wide hs ls, fun i l => collect (G i l),
    fun i l => Law.collect ha.wide (hg i l) (fun x hx =>
      ((LiftsOn.const l).pair LiftsOn.id).post (lg i x hx)),
    fun i x hx => LiftsOn.tabInt (lg i x hx), fun i l x hx => ?_, fun x hx => ?_⟩
  · simp only [Patch.test, collect, ctab (test_lin _)]
    apply tabInt_congr
    intro t
    unfold G
    split
    · exact ht _ _ _ hx
    · exact (test_lin _).map_zero
  · have hh i : (∫ᶻ l, a.bend i l (collect (G i l) x) x ∂tabZ J) =
        ∫ᶻ t, a.bend i (j i t) (F i t x) x ∂tabZ A := by
      have h (l : J) := ctab (a.bend_linear i l x) (fun t => G i l t x)
      simp_rw [collect, h]
      rw [tabInt_swap (ha.bend i hx LiftsOn.id.fst (lg i x hx))]
      apply tabInt_congr
      intro t
      rw [tabInt_single (j i t)]
      · simp only [G, ite_eq_left]
      · intro l hl
        unfold G
        rw [ite_eq_right (Ne.symm hl)]
        exact (a.bend_linear ..).map_zero
    simp_rw [balance, div_collect _ ha.wide hx hs ls, hh]
    rw [← integralZ_sum, ← integralZ_add]
    exact tabInt_zero (fun t => eq _ _ hx)

theorem weighted (ha : a.Valid)
    {j : I → A → J} {S : A → Wave} {T : I → A → Probe}
    (F : I → A → Wave)
    (hs : ∀ t, Hot a.patch a.w (S t))
    (hf : ∀ i t, Law a.patch (a.p i) a.off a.w (F i t))
    (hj : ∀ i, Lifts (j i))
    (ls : ∀ x ∈ a.patch.area, Lifts (fun t => S t x))
    (lf : ∀ i x, x ∈ a.patch.area → Lifts (fun t => F i t x))
    (ht : ∀ i t x, x ∈ a.patch.area →
      a.patch.test (a.p i) (F i t) x = T i t x)
    (eq : ∀ t x, x ∈ a.patch.area →
      a.patch.div a.off (S t) x + ∑ i, a.bend i (j i t) (F i t x) x = 0)
    {c : A → KC} (hc : Lifts c) :
    a.Just (collect fun t => c t • S t)
      (fun i l x => ∫ᶻ t, (if j i t = l then c t • T i t x else 0) ∂tabZ A) := by
  apply batch ha (T := fun i t x => c t • T i t x) (fun i t => c t • F i t)
    (fun t => (hs t).cmul _) (fun i t => (hf i t).cmul _) hj
    (fun x hx => hc.smul (ls x hx)) (fun i x hx => hc.smul (lf i x hx))
  · intro i t x hx
    exact ((test_lin _).map_smul _ _).trans (congrArg (c t • ·) (ht _ _ _ hx))
  · intro t x hx
    have hb (i j) := (a.bend_linear i j x).map_smul
    simp_rw [div_cmul _ hx (hs t), Pi.smul_apply, hb, ← Finset.smul_sum,
      ← smul_add, eq t x hx, smul_zero]

omit [DecidableEq J] in
/-- Collected Ward identity to leading order. If the total stress
is divergence free, the open TT test fees gain price on their
raywise diagonal, after contracting with the primary momentum columns.
This is the step used to recover rows after pinning. -/
theorem Just.diagonal [SW.Theory] (h : a.Just S B) (ha : a.Valid)
    (hx : x ∈ a.patch.area) (hs : a.patch.div a.off S x = 0)
    {t : KC} {d q r : ℝ}
    (geom : ∀ i, Geometry a.patch (a.p i) a.off t d a.w)
    (card : Price r (tabCard J))
    (pb : ∀ i j z, z ∈ a.patch.area → Price q (B i j z))
    (py : ∀ i j z, z ∈ a.patch.area → Price 0 (a.y i j z))
    (pol : J → Fin 2) (m : I → J → KC)
    (near : ∀ i j, Price (0.04 * d)
      (a.y i j x - m i j • (a.patch.bench (a.p i) x).h (pol j)))
    (lm : ∀ i, Lifts (fun j => m i j * B i j x (pol j))) :
    Price (r + (q + 0.03 * d))
      (∑ i, (∫ᶻ j, m i j * B i j x (pol j) ∂tabZ J) • carrier t (a.p i) x) := by
  obtain ⟨-, F, f, l, tests, e⟩ := h
  have hz := e x hx
  rw [balance, hs, zero_add] at hz
  let L : V →ₗ[K] V :=
    ((LinearMap.lsmul KC V t).comp (Matrix.mulVecLin (a.patch.bg x))).restrictScalars K
  let c := EE.half * KC.I
  have lc : Low 0 c := by
    unfold c
    rw [EE.half, map_inv₀, map_ofNat]
    zprice []
  suffices h : Price (r + (q + 0.03 * d))
      (c • ∑ i, (∫ᶻ j, m i j * B i j x (pol j) ∂tabZ J) • carrier t (a.p i) x) by
    zprice [lc, h]
  rw [← zero_add (c • _), ← L.map_zero, ← hz, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Price.sum
  intro i _
  rw [map_integralZ, smul_comm c, ← integralZ_csmul_const, ← integralZ_add]
  apply price_tabInt card
  · exact ((ha.bend i hx LiftsOn.id (l i x hx)).linear L).add
      ((lm i).smul (.const _))
  intro j
  rw [← tests i j x hx]
  apply (geom i).kick hx (f i j) _ (ha.hot i j x hx) (py i j) (near i j)
  exact fun z hz => (tests i j z hz).symm ▸ pb i j z hz
end Bank

end

/-!
# Ward clearance of pinned missing equations

The analytic part of removing the finite-rank obstruction (cf. F.D5).
The criterion won't depend on packet implementation. We give the
geometry of the carrier calculation, an exact batching rule for Ward
identities, and a sampler-based diagonal improvement argument.
-/

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Taylor Taylor.Oven ScopeGlass Symbol Tensor
open scoped Matrix

section Geometry

variable [Zoom]
theorem bench_inv {z : Bench} (h : z.Setup) : IsUnit z.g.det := by
  by_contra hn
  have : z.complexU = 0 := by
    change KC.cmat z.u = _
    simp [Bench.u, Matrix.nonsing_inv_apply_not_isUnit _ hn, SW.sq]
  simpa [this] using h.rules.inv

theorem fits_price {s : Taylor.Scene} {P : Glass.Pattern} {g} (h : s.Fits P g)
    {x} (hx : x ∈ s.area) : Price 0 (g x) :=
  price_matrix_iff.mpr fun i j => by simpa using h 0 x hx i j

theorem plane : Price 0 (Glass.plane (R := K)) := by
  refine price_matrix_iff.mpr fun i j => ?_
  fin_cases i <;> fin_cases j <;> first | exact .zero | exact .one | exact .neg .one

theorem flat {l : Taylor.Rail} (px : Price 0 l.x) (pz : Price 0 l.z) :
    Price 0 (flatQ l) ∧ Price 0 (flatH l) := by
  have half : Price 0 ((2 : K)⁻¹) := by
    zprice []
  have : Price 0 l.cost := by
    rw [Taylor.Rail.cost, div_eq_mul_inv]
    zprice [px, pz, half]
  have v : Price 0 (flatCo l) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact .zero | exact .one | exact .neg px | exact .neg pz
  constructor
  · intro i
    fin_cases i
    exact .one
    exact .neg pz
    exact .neg px
    exact this
  · intro i
    refine Price.cmat (price_matrix_iff.mpr fun a b => ?_)
    unfold SW.pols
    split <;>
      simp only [EE.sym, Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.sub_apply] <;>
      zprice [v]

variable [Request] [Design] [Forecast] {b : Book} {a : Atlas b}
  {n : Node b.page} {p : PS a} {i : Leg n.kind}

/-- The frequency small parameter. -/
abbrev ink (a : Atlas b) : KC := ↑(a.lamp.τ ^ (5 * Rung.freq))

variable [FrameTheory]

omit [FrameTheory] in
theorem small (b : Book) : b.i 50 < 0.001 * b.d := by eprice [fpos b]

omit [Forecast] in
theorem scale {s : Taylor.Scene} (h : s.Sound) :
    ExactPrice (Rung.freq * s.d) (↑(s.t Rung.freq) : KC) := by
  unfold Taylor.Scene.t
  convert (h.tau.pow (5 * Rung.freq)).ofK using 1
  push_cast
  ring
omit [FrameTheory] in
private theorem field (p : PS a) (i : Leg n.kind) (x) :
    carrier (ink a) (line n p i).p x =
      KC.cvec ((stage n p).t Rung.freq • (line n p i).p x) :=
  (KC.cvec_smul ..).symm

theorem geometry (h : Reading b (stage n p) (line n p i)) :
    Geometry (stage n p).toPatch (line n p i).p (stage n p).offset
      (ink a) b.d (b.i 50) := by
  have hd := dpos b
  have ok := h.sound
  have r := h.scene
  have w := r.weight
  have fl := flat r.x r.z
  have cheap : 0 ≤ 0.09 * b.d := by positivity
  refine ⟨ok.width, small b, ((scale ok).price.mono ?_), ?_, ?_,
    fun hx => ok.wide _ hx, fun hx => (ok.hol _ hx).cmat, ?_,
    fun hx => (fits_price ok.fits hx).cmat, ?_, fun hx => h.setup _ hx,
    ?_, ?_, ?_, ?_, ?_⟩
  · change b.d ≤ _ * b.d
    eprice [fpos b]
  · rw [ok.shift]
    exact (ok.tau.price.pow 3).mono (by change _ ≤ _ * (b.d / 5); positivity)
  · intro x hx j
    unfold waveNo Taylor.Scene.offset
    rw [Pi.single_apply]
    split
    exact ok.zeta.ofK
    simp
  · intro x hx
    change KC.cmat _ * (KC.cmat _)⁻¹ = _
    rw [← KC.cmat_inv, ← KC.cmat_mul, Matrix.mul_nonsing_inv, KC.cmat_one]
    exact bench_inv (z := (stage n p).bench (line n p i).p _) (h.setup _ hx)
  · intro x hx
    change Price _ (KC.cmat _)⁻¹
    rw [← KC.cmat_inv]
    exact (fits_price ok.cofits hx).cmat
  · intro x hx
    have := ((h.q _ hx).mono cheap).add fl.1
    rw [sub_add_cancel] at this
    exact this.cvec
  · intro x hx
    have := ((h.u _ hx).mono cheap).add plane
    rw [sub_add_cancel] at this
    exact this.cmat
  · intro x hx α
    have := ((h.h _ hx α).mono cheap).add (fl.2 α)
    rwa [sub_add_cancel] at this
  · intro x hx
    rw [field]
    have : -(stage n p).w ≤ _ := (neg_nonpos.mpr ok.width).trans cheap
    have := ((h.grad _ hx).mono this).add ((w.smul fl.1).mono (add_zero _).ge)
    rw [sub_add_cancel] at this
    exact this.cvec
  · intro x hx
    rw [field]
    have h0 := (h.grad _ hx) 0
    rw [Pi.sub_apply, Pi.smul_apply (line n p i).weight] at h0
    change Price _ (_ - _ * (1 : K)) at h0
    rw [mul_one] at h0
    have g : (stage n p).w < 0.09 * b.d := (small b).trans (by linarith only [hd])
    have := r.low.add (h0.high g)
    rw [add_sub_cancel] at this
    exact this.ofK

end Geometry

/-! ## Four pinned columns -/

section Rank

variable [Zoom] {q r : ℝ}

/-- Recover coefficients supported on a nondegenerate minor. -/
theorem minor {I : Type} [Fintype I] {u : Fin 4 → I} (inj : Function.Injective u)
    {w : I → KC} (support : ∀ i, w i ≠ 0 → ∃ j, i = u j)
    {v : I → V} (cost : Price 0 v)
    (rank : Low r (Matrix.of fun j => v (u j)).det)
    (total : Price q (∑ i, w i • v i)) :
    Price (q - r) w := by
  let A := (Matrix.of fun j => v (u j))ᵀ
  have d : Low r A.det := by rw [Matrix.det_transpose]; exact rank
  have m : Price 0 A := fun _ _ => cost _ _
  have t : Price q (A *ᵥ (w ∘ u)) := by
    rw [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
    have : (∑ j, w (u j) • v (u j)) = ∑ i, w i • v i := by
      rw [← Finset.sum_image (f := fun i => w i • v i) inj.injOn]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have : w i = 0 := by
        by_contra h
        obtain ⟨j, rfl⟩ := support _ h
        simp at hi
      rw [this, zero_smul]
    rwa [← this] at total
  have := (m.matrix_invZ d).mulVec t
  rw [mul_zero, add_zero, add_comm, ← sub_eq_add_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d.ne_zero), Matrix.one_mulVec] at this
  intro i
  by_cases h : w i = 0
  · simp [h]
  obtain ⟨j, rfl⟩ := support _ h
  exact this j

omit [Zoom] in
theorem pin_inj (d : Dim) {k : Kind} (h : k = .loom) :
    Function.Injective (pin d k) := by
  subst k
  intro i j h
  simp only [pin, d.patch_inj] at h
  exact (stars d).injective h.2

variable [Request] [Design] [Forecast] {b : Book}

theorem pin_rank [Boards] [Wicket] {k : Kind} (h : k = .loom) {s : Sample (Leg k) K}
    (warm : ∀ f, Warm (k := .square) b (s.fiber f)) :
    Low (b.i 10) (Matrix.of fun j => s.k (pin dims k j)).det := by
  subst k
  exact (Wicket.loom warm).gap (.four 0 (stars dims))

variable {a : Atlas b} {n : Node b.page} {p : PS a}

theorem project (p : PS a) (i : Leg n.kind) :
    Glass.plane *ᵥ flatQ (line n p i) = (a.design p.1.cell n none).k i := by
  funext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Glass.plane, flatQ,
    Sample.k, Sample.cost, Taylor.Rail.cost]
  · have h : EE.half (R := K) = (2 : K)⁻¹ := by norm_num [EE.half]
    rw [h, div_eq_mul_inv, mul_comm]
    rfl
  · rfl
  · rfl

/-- Recover all diagonal coefficients from the Ward kick. -/
theorem rank [Boards] [Wicket] [FrameTheory] (loom : n.kind = .loom)
    (badge : Prints a n) (works : a.works p.1.cell n.job)
    (reads : ∀ i, Reading b (stage n p) (line n p i))
    {x} (hx : x ∈ (stage n p).area)
    {d : Leg n.kind → KC} (support : ∀ i, d i ≠ 0 → ∃ j, i = pin dims n.kind j)
    (price : Price q d)
    (total : Price (q + 0.02 * b.d)
      (∑ i, d i • carrier (ink a) (line n p i).p x)) :
    Price (q + 0.01 * b.d) d := by
  let l := line n p
  let w (i) := d i * (↑(l i).weight : KC)
  let s := a.design p.1.cell n none
  have err : Price (q + 0.09 * b.d)
      ((∑ i, d i • carrier (ink a) (l i).p x) -
        ∑ i, w i • KC.cvec (flatQ (l i))) := by
    rw [← Finset.sum_sub_distrib]
    refine .sum fun i _ => ?_
    unfold w l
    rw [field, mul_smul, ← smul_sub, ← KC.cvec_smul, ← KC.cvec_sub]
    exact (price i).smul ((reads i).grad _ hx).cvec
  have next := total.sub (err.mono (by linarith only [dpos b]))
  rw [sub_sub_cancel] at next
  have t := plane.cmat.mulVec next
  rw [zero_add, Matrix.mulVec_sum] at t
  simp only [l, Matrix.mulVec_smul, ← KC.cvec_mulVec, project] at t
  have pw : Price (q + 0.02 * b.d - b.i 10) w := by
    refine minor (pin_inj dims loom) ?_ (v := fun i => KC.cvec (s.k i)) ?_ ?_ t
    · intro i hi
      apply support
      intro hd
      simp [w, hd] at hi
    · intro i
      have h := (reads i).scene
      exact ((project p i) ▸ ((plane.mulVec (flat h.x h.z).1).mono (zero_add _).ge)).cvec
    · have g := (pin_rank loom (badge.fiber works (x := none) trivial)).ofK
      rw [KC.c_det] at g
      exact g
  intro i
  have hw := (reads i).low.ofK
  have := (pw i).mul hw.inv
  unfold w l at this
  rw [mul_inv_cancel_right₀ hw.ne_zero] at this
  have a1 : b.i 10 ≤ 0.001 * b.d := by eprice [fpos b]
  have a2 : b.i 21 ≤ 0.001 * b.d := by eprice [fpos b]
  exact this.mono (by linarith only [a1, a2, dpos b])

end Rank

/-! ## Exact Ward aggregation on the interaction graph -/

namespace Bank

variable [Zoom] {d : Dim} {k : Kind} {J : Tablet}
  (a : Bank (d.Leg k) J)

structure WLot (e : d.Edge k)
    (S : (d.Part → J) → Wave) (T : (d.Part → J) → d.Part → Probe)
    (F : (d.Part → J) → d.Part → Wave) : Prop where
  hs v : Hot a.patch a.w (S v)
  hf v l : Law a.patch (a.p (d.hit e l)) a.off a.w (F v l)
  ls x : x ∈ a.patch.area → Lifts (fun v => S v x)
  lf l x : x ∈ a.patch.area → Lifts (fun v => F v l x)
  ht v l x : x ∈ a.patch.area → a.patch.test (a.p (d.hit e l)) (F v l) x = T v l x
  eq v x : x ∈ a.patch.area →
    a.patch.div a.off (S v) x + ∑ l, a.bend (d.hit e l) (v l) (F v l x) x = 0

structure KLot (i : d.Leg k) (S : J → Wave) (T : J → Probe) (F : J → Wave) : Prop where
  hs j : Hot a.patch a.w (S j)
  hf j : Law a.patch (a.p i) a.off a.w (F j)
  ls x : x ∈ a.patch.area → Lifts (fun j => S j x)
  lf x : x ∈ a.patch.area → Lifts (fun j => F j x)
  ht j x : x ∈ a.patch.area → a.patch.test (a.p i) (F j) x = T j x
  eq j x : x ∈ a.patch.area → a.patch.div a.off (S j) x + a.bend i j (F j x) x = 0

variable {a} [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem WLot.run {e S T F} (h : a.WLot e S T F) (ha : a.Valid)
    {c : (d.Part → J) → KC} (hc : Lifts c) :
    a.Just (collect fun v => c v • S v) (fun i j x => if d.On e i then
      ∫ᶻ v, (if v (d.part i) = j then c v • T v (d.part i) x else 0) ∂tabZ _ else 0) := by
  let f i v := if d.On e i then F v (d.part i) else 0
  convert weighted ha (j := fun i v => v (d.part i))
    (T := fun i v => if d.On e i then T v (d.part i) else 0)
    f h.hs ?_ (fun _ => .apply .id _) h.ls ?_ ?_ ?_ hc using 1
  · funext i j x
    by_cases b : d.On e i <;> simp [b]
  · intro i v
    by_cases b : d.On e i
    · simpa [f, b, show d.hit e (d.part i) = i from b] using h.hf v (d.part i)
    · simpa [f, b] using Law.zero
  · intro i x hx
    by_cases b : d.On e i
    · simpa [f, b] using h.lf (d.part i) _ hx
    · simp only [f, b, ↓reduceIte]
      exact .const _
  · intro i v x hx
    by_cases b : d.On e i
    · simpa [f, b, show d.hit e (d.part i) = i from b] using h.ht v (d.part i) _ hx
    · simp only [f, b, ↓reduceIte]
      exact (test_lin _).map_zero
  · intro v x hx
    convert h.eq v x hx using 2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (d.hit e))) ?_,
      Finset.sum_image (d.hit_inj e).injOn]
    · exact Finset.sum_congr rfl fun l _ => by simp [f, Dim.On, d.part_hit]
    · intro i _ hi
      have : ¬ d.On e i := fun b => hi <| Finset.mem_image.mpr ⟨_, Finset.mem_univ _, b⟩
      simp only [f, this, ↓reduceIte]
      exact (a.bend_linear ..).map_zero

theorem KLot.run {i S T F} (h : a.KLot i S T F) (ha : a.Valid) :
    a.Just (collect S) (fun k => if k = i then T else 0) := by
  let f k := if k = i then F else 0
  convert batch ha (j := fun _ j => j) (T := fun k => if k = i then T else 0) f
    h.hs ?_ (fun _ => .id) h.ls ?_ ?_ ?_ using 1
  · funext k j x
    exact (tabInt_ite_eq' j (fun j => (if k = i then T else 0) j x)).symm
  · intro k j
    unfold f
    split
    · subst k; exact h.hf j
    · exact .zero
  · intro k x hx
    unfold f
    split
    · exact h.lf x hx
    · exact .const _
  · intro k j x hx
    unfold f
    split
    · subst k; exact h.ht j x hx
    · exact (test_lin _).map_zero
  · intro j x hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa [f] using h.eq j x hx
    · intro k _ hk
      rw [show f k = 0 by simp [f, hk]]
      exact (a.bend_linear ..).map_zero
theorem book (ha : a.Valid)
    {sW : _ → _} {mW : _ → _} {fW : _ → _} {sK : _ → _} {mK : _ → _} {fK : _ → _}
    (hW : ∀ e, a.WLot e (sW e) (mW e) (fW e))
    (hK : ∀ i, a.KLot i (sK i) (mK i) (fK i))
    {c : d.Edge k → (d.Part → J) → KC} (hc : ∀ e, Lifts (c e)) :
    a.Just
      ((∑ e, collect fun v => c e v • sW e v) + ∑ i, collect (sK i))
      (fun i j x => mK i j x + ∑ e ∈ Finset.univ.filter (d.On · i), ∫ᶻ v,
        (if v (d.part i) = j then c e v • mW e v (d.part i) x else 0) ∂tabZ _) := by
  convert (Just.sum Finset.univ (fun e _ => (hW e).run ha (hc e))).add
    (Just.sum Finset.univ (fun i _ => (hK i).run ha)) using 1
  funext i j x
  rw [add_comm]
  simp [Finset.sum_apply, Finset.sum_filter]

end Bank

/-! ## Pinned clearance -/

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
  {n : Node b.page} {p : PS a} {s : Roll a n} {U : Set (Session a)}

/-- Missing-response values at sampler nodes. -/
def sampled (s : Roll a n) (p : PS a) (R : Due a n) (tv : TV)
    (i : Leg n.kind) (j : Band s) : Probe :=
  fun x c => R i j.1 c p ((x, tv), s.node i p j.2)

def weight (s : Roll a n) (p : PS a) (z : Booth) (i : Leg n.kind) (j : Band s) : KC :=
  s.mode i p j.2 (score n p i z)

def bank (s : Roll a n) (p : PS a) (y : Leg n.kind → Band s → Wave) :
    Bank (Leg n.kind) (Band s) :=
  ⟨(stage n p).toPatch, b.i 50, (stage n p).offset, fun i => (line n p i).p, y⟩

structure Balanced (s : Roll a n) (p : PS a) (R : Due a n) (tv : TV)
    (y : Leg n.kind → Band s → Wave) (S : Wave) : Prop where
  valid : (bank s p y).Valid
  price i j x : x ∈ (stage n p).area → Price 0 (y i j x)
  near i j x : x ∈ (stage n p).area → Price (0.04 * b.d)
    (y i j x - weight s p (x, tv) i j • ((stage n p).bench (line n p i).p x).h j.1)
  just : (bank s p y).Just S (sampled s p R tv)
  div x : x ∈ (stage n p).area → (stage n p).div (stage n p).offset S x = 0
abbrev across (p : PS a) (R : Due a n) (i) (α β) := R i α β p

abbrev trace (p : PS a) (R : Due a n) (z : Booth) (i) :=
  across p R i 0 0 (z, score n p i z)

structure Pins (p : PS a) (R : Due a n) : Prop where
  price : ∃ q, Price q (across p R)
  support i α β : across p R i α β ≠ 0 → (∃ j, i = pin dims n.kind j) ∧ α = 0 ∧ β = 0
  diag q : (∀ i z, Price q (trace p R z i)) → Price q (across p R)

abbrev Samples (s : Roll a n) (p : PS a) (R : Due a n) :=
  ∀ i, SampK s p i (across p R i 0 0)

variable {R : Due a n}

theorem two [Tensor.Theory] (st : WageMac.Setup a n) {x} (hx : OK n U x)
    (hr : OpenOK n U R) (p : PS a) :
    ∃ s, Match s x ∧ Samples s p R := by
  obtain ⟨u, h⟩ := st.samplers
  have := h.neBot
  have f := many (x := ((0, R) : Pairing a n)) ⟨.zero, hr⟩ h
  obtain ⟨s, hx, hr⟩ := ((many hx h).and f).exists
  exact ⟨s, hx, fun i => hr.k p i 0 0⟩

def kick (s : Roll a n) (p : PS a) (R : Due a n) (z : Booth) (i : Leg n.kind) (j : Band s) : KC :=
  weight s p z i j * sampled s p R z.2 i j z.1 j.1

theorem kick_lift (hr : OpenOK n U R) (s : Roll a n) (p : PS a) (z : Booth) (i) :
    Lifts (kick s p R z i) :=
  (pull (s.lift_mode i) (.pair (.const p) (.pair (.snd .id) (.const _)))).mul <|
    pick (.fst .id) (fun α => slice_lift s hr i α (.const _) .id (.const _))

theorem Pins.kick_eq [GenericTheory] (h : Pins p R) (hr : OpenOK n U R)
    (m : Samples s p R) (z : Booth) (i) :
    integralZ (tabZ _) (kick s p R z i) = trace p R z i := by
  rw [← band_sum s _ (fun α j => kick s p R z i (α, j))
    (fun _ => pull (kick_lift hr s p z i) (.pair (.const _) .id))
    (fun _ _ => rfl), Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · exact (m i z _).symm
  intro α _ hα
  refine tabInt_zero (fun j => ?_)
  have : R i α α p = 0 := by
    by_contra hn
    exact hα (h.support _ _ _ hn).2.1
  simp [kick, sampled, this]

/-- Vanishing criterion for a residual with four pins. -/
theorem Pins.clear [GenericTheory] [IntegrationTheory] [ArcTheory] [SW.Theory]
    [Boards] [FrameTheory] [Wicket] (h : Pins p R) (hr : OpenOK n U R)
    (loom : n.kind = .loom) (badge : Prints a n) (works : a.works p.1.cell n.job)
    (reads : ∀ i, Reading b (stage n p) (line n p i))
    (m : Samples s p R) (card : Price (-tap b) (tabCard (Band s)))
    (hb : ∀ tv, ∃ y S, Balanced s p R tv y S) :
    across p R = 0 := by
  obtain ⟨r, pr⟩ := h.price
  let d := 0.01 * b.d
  have pos : 0 < d := mul_pos (by norm_num) (dpos b)
  suffices step : ∀ q, Price q (across p R) → Price (q + d) (across p R) by
    have it (l : ℕ) : Price (r + l * d) (across p R) := by
      induction l with
      | zero => simpa
      | succ l ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact step _ ih
    refine zero_of_price fun q => ?_
    obtain ⟨l, hl⟩ := exists_nat_ge ((q - r) / d)
    exact (it l).mono ((sub_le_iff_le_add').mp ((div_le_iff₀ pos).mp hl))
  intro q pq
  refine h.diag _ fun i z => ?_
  by_cases hx : z.1 ∈ (stage n p).area
  swap
  · have : trace p R z i = 0 := by
      by_contra hn
      exact hx (((hr.1 i 0 0).fit p).supp hn).1.1
    exact this ▸ Price.zero
  obtain ⟨y, S, c⟩ := hb z.2
  refine rank loom badge works reads hx (d := trace p R z) ?_ (fun _ => pq _ _ _ _) ?_ i
  · intro j hj
    exact (h.support j 0 0 (fun g => hj (congrFun g _))).1
  have w := c.just.diagonal c.valid hx (c.div _ hx)
    (fun i => geometry (reads i)) card (fun _ _ _ _ _ => pq _ _ _ _)
    c.price (fun j => j.1) (weight s p z) (fun i j => c.near i j _ hx)
    (kick_lift hr s p z)
  change Price _ (∑ i, integralZ _ (kick s p R z i) • _) at w
  simp only [h.kick_eq hr m] at w
  exact w.mono (by linarith only [tap_cost b, entropy b])

/-! ## Primary launch estimate for applying the criterion -/

variable {t : Ticket} {tv : TV} {i : Leg n.kind}
    {α : Fin 2} {f : YT → KC} {y : Wave}

/-- A prepared launch. -/
theorem lit (hf : FitsY n i p f) (pf : Price 0 f)
    (lab : ∀ x ∈ (stage n p).area, x 2 = (stage n p).sRef →
      (stage n p).lab (line n p i).p y x = issue t n p i α f (atRay n p i (x, tv))) :
    Lit Rung.freq t (stage n p) (line n p i) α (atTV f tv) y where
  hol _ _ := hf.hol _ _
  bound _ _ _ _ := (pf _).mono (neg_nonpos.mpr (ipos b).le)
  lab _ h r := (lab _ h r).trans (issue_spark ..)

omit [Request] [Design] [Forecast] in
theorem flat_eq (l : Taylor.Rail) (α : Fin 2) :
    (l.flatH α).map KC.ofK = flatH l α := by
  have : SW.Rosen.co 1 1 ![-l.z, -l.x] = flatCo l := by
    funext i
    fin_cases i <;>
      simp [SW.Rosen.co, SW.Rosen.vec, flatCo, dotProduct, Matrix.one_apply]
  rw [Taylor.Rail.flatH, Gen.pol, this]
  rfl

theorem primary [FrameTheory] {C} (tick : Suitable Rung.freq t C) (hc : C ≤ c 16)
    (read : Reading b (stage n p) (line n p i))
    (pf : Price 0 f)
    (hy : (stage n p).Primary (stage n p).w (line n p i).p y)
    (hy' : Lit Rung.freq t (stage n p) (line n p i) α (atTV f tv) y)
    {x} (hx : x ∈ (stage n p).area) :
    Price 0 (y x) ∧ Price (0.04 * b.d)
      (y x - f (score n p i (x, tv)) • ((stage n p).bench (line n p i).p x).h α) := by
  have h := (tick _ read.sound (cstrict b hc) _ read.scene _ _ _ hy hy' _ hx).1
  rw [Taylor.Rail.lead, flat_eq] at h
  have hd := dpos b
  have r := read.scene
  let m := f (score n p i (x, tv))
  change Price (0.1 * b.d) (y x - m • _) at h
  have pm : Price 0 m := pf _
  constructor
  · have := (h.mono (show 0 ≤ _ by positivity)).add
      ((pm.smul ((flat r.x r.z).2 α)).mono (add_zero _).ge)
    rwa [sub_add_cancel] at this
  · have := (h.mono (show 0.04 * b.d ≤ _ by linarith only [hd])).sub
      ((pm.smul (read.h _ hx α)).mono (by linarith only [hd]))
    rwa [smul_sub, sub_sub_sub_cancel_right] at this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Ward
