module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Position
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Low jet estimates in the pockets

Tools to work in a pocket neighborhood, in particular to
convert the bounds on Cartesian metric errors (scale hierarchy
of the annular construction in ADS) into bounds on metric jets
in normalized coordinates.

We work directly to second order. For example, to get sharp
Lipschitz estimates through first jets of the pulled error,
we will use second jets of the error, third jets of the chart,
then MVT *in pocket coordinates*.

See `Shoal.calibrated` for the pilot (including its
convexity-calibrated bend), and `Shoal.trained` for the
gauge estimates along any ride in an admissible `Current`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Env

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped KSolve
open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ Filter T.Glide Geod DSL
open scoped Matrix Short ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-! ## Through D2 -/

section
open scoped KSize
open scoped FastAdd

variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

@[expose] def second (f : A → B) (x v w : A) :=
  difZ (fun y => difZ f y w) x v

/-- D1 and D2 bound. -/
structure Slope (f : A → B) (x : A) (m : K) : Prop where
  nonneg : 0 ≤ m
  hol : HolAt f x
  first (v) : size (difZ f x v) ≤ m * size v
  next (v w) : size (second f x v w) ≤ m * size v * size w

/-- Also including the value. -/
structure Bound (f : A → B) (x : A) (m : K) : Prop extends Slope f x m where
  val : size (f x) ≤ m

variable {f g : A → B} {x : A} {m n : K}

private theorem second_congr (h : f =ᶠ[nhdsZ x] g) (v w) :
    second f x v w = second g x v w :=
  difZ_congr ((eventually_eventually_nhdsZ h).mono fun _ hy => difZ_congr hy w) v

theorem Bound.congr (hf : Bound f x m) (e : f =ᶠ[nhdsZ x] g) : Bound g x m where
  nonneg := hf.nonneg
  hol := hf.hol.congr e
  first v := difZ_congr e v ▸ hf.first v
  next v w := second_congr e v w ▸ hf.next v w
  val := (show f x = g x from of_eventually_nhdsZ (x := x) (P := fun y => f y = g y) e) ▸ hf.val

section
variable [ArcTheory]

private theorem second_full (hf : HolAt f x) (w v a : A) :
    difZ (fun z : A × A => difZ f z.1 z.2) (x, w) (v, a) =
      second f x v w + difZ f x a := by
  have H := hf.holAt_difZ w
  rw [show (v, a) = (v, 0)+(0, a) by simp, H.difZ_dir_add]
  have h₁ := (((HasDifZ.id (x := x) (v := v)).pair (.const w)).comp H).difZ
  have h₂ := (((HasDifZ.const (x := w) (v := a) x).pair .id).comp H).difZ
  rw [← h₁, ← h₂]
  exact congrArg (_ + ·) (HasDifZ.id.linear hf.difZLinear).difZ

private theorem second_comp {j : B → C} (hj : HolAt j (f x)) (hf : HolAt f x) (v w) :
    second (fun y => j (f y)) x v w =
      second j (f x) (difZ f x v) (difZ f x w) + difZ j (f x) (second f x v w) := by
  rw [← second_full hj]
  apply HasDifZ.difZ
  refine (((hf.hasDifZ v).pair ((hf.holAt_difZ_const w).hasDifZ v)).comp
    (hj.holAt_difZ _)).congr ?_
  filter_upwards [hf.eventually, hf.contAtZ.tendsto.eventually hj.eventually] with y hy hz
  exact (hz.difZ_comp hy w).symm

end

variable [GenericTheory]

theorem Slope.mono (hf : Slope f x m) (e : m ≤ n) : Slope f x n where
  nonneg := hf.nonneg.trans e
  hol := hf.hol
  first v := (hf.first v).trans (mul_le_mul_of_nonneg_right e (size_nonneg _))
  next v w := (hf.next v w).trans (by gcongr <;> exact size_nonneg _)

theorem Bound.mono (hf : Bound f x m) (e : m ≤ n) : Bound f x n :=
  ⟨hf.toSlope.mono e, hf.val.trans e⟩

private theorem rescale (v : A) : ∃ w : A, size w ≤ 1 ∧ v = size v • w := by
  by_cases h : v = 0
  · exact ⟨0, by simp [size_zero], by simp [h]⟩
  have p := size_pos.mpr h
  refine ⟨(size v)⁻¹ • v, ?_, (smul_inv_smul₀ p.ne' _).symm⟩
  rw [size_smul, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']

omit [GenericTheory] in
theorem Slope.first_unit (hf : Slope f x m) {v} (hv : size v ≤ 1) :
    size (difZ f x v) ≤ m :=
  (hf.first v).trans (mul_le_of_le_one_right hf.nonneg hv)

theorem Slope.next_unit (hf : Slope f x m) {v w} (hv : size v ≤ 1) (hw : size w ≤ 1) :
    size (second f x v w) ≤ m :=
  (hf.next v w).trans (by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hf.nonneg ((mul_le_of_le_one_left (size_nonneg _) hv).trans hw))

variable [ArcTheory]

private theorem slope_of (hf : HolAt f x)
    (d : ∀ v, size v ≤ 1 → size (difZ f x v) ≤ m)
    (h : ∀ v w, size v ≤ 1 → size w ≤ 1 → size (second f x v w) ≤ m) :
    Slope f x m where
  nonneg := (size_nonneg _).trans (d 0 (by simp [size_zero]))
  hol := hf
  first v := by
    obtain ⟨a, ha, e⟩ := rescale v
    nth_rw 1 [e]
    rw [hf.difZ_dir_smul, size_smul, abs_of_nonneg (size_nonneg _), mul_comm m]
    exact mul_le_mul_of_nonneg_left (d a ha) (size_nonneg _)
  next v w := by
    obtain ⟨a, ha, e⟩ := rescale v
    obtain ⟨b, hb, l⟩ := rescale w
    nth_rw 1 [e]; nth_rw 1 [l]
    rw [second, (hf.holAt_difZ_const _).difZ_dir_smul, hf.difZ_comm,
      (hf.holAt_difZ_const _).difZ_dir_smul, size_smul, size_smul,
      abs_of_nonneg (size_nonneg _), abs_of_nonneg (size_nonneg _),
      mul_comm m, mul_assoc, mul_comm m]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h b a hb ha) (size_nonneg _)) (size_nonneg _)

theorem Slope.of_iter (hf : HolAt f x)
    (h : ∀ j, 0 < j → j ≤ 2 → ∀ v, (∀ i, size (v i) ≤ 1) → size (iterZ j f x v) ≤ m) :
    Slope f x m := by
  apply slope_of hf
  · intro v hv
    simpa only [iterZ_succ, iterZ_zero] using h 1 (by decide) (by decide) (fun _ => v) (fun _ => hv)
  intro v w hv hw
  have d := h 2 (by decide) le_rfl ![v, w] (by intro i; fin_cases i; exact hv; exact hw)
  simp only [iterZ_succ, iterZ_zero] at d
  exact d

theorem Bound.of_iter (hf : HolAt f x)
    (h : ∀ j, j ≤ 2 → ∀ v, (∀ i, size (v i) ≤ 1) → size (iterZ j f x v) ≤ m) :
    Bound f x m where
  toSlope := .of_iter hf (fun j _ => h j)
  val := by simpa only [iterZ_zero] using h 0 (Nat.zero_le _) 0 (fun i => i.elim0)

theorem Slope.comp {j : B → C} (hj : Slope j (f x) m) (hf : Slope f x n) :
    Slope (fun y => j (f y)) x (m*n*n + m*n + m) := by
  apply slope_of (hj.hol.comp hf.hol)
  · intro v hv
    rw [hj.hol.difZ_comp hf.hol]
    ksize [hj.first (difZ f x v), hf.first_unit hv, hj.nonneg, hf.nonneg]
  intro v w hv hw
  rw [second_comp hj.hol hf.hol]
  ksize [hj.next (difZ f x v) (difZ f x w), hj.first (second f x v w),
    hf.first_unit hv, hf.first_unit hw, hf.next_unit hv hw, hj.nonneg, hf.nonneg]

theorem Bound.comp {j : B → C} (hj : Bound j (f x) m) (hf : Slope f x n) :
    Bound (fun y => j (f y)) x (m*n*n + m*n + m) :=
  ⟨hj.toSlope.comp hf, hj.val.trans (by ksolve [hf.nonneg, hj.nonneg])⟩

theorem Bound.const {b : B} (h : size b ≤ m) :
    Bound (fun _ => b) x m := by
  have hm := (size_nonneg _).trans h
  exact ⟨slope_of (.const b)
    (by simp only [difZ_const, size_zero, hm, implies_true])
    (by simp only [second, difZ_const, size_zero, hm, implies_true]), h⟩

theorem Slope.affine (b : B) (L : A →ₗ[K] B)
    (h : ∀ v, size v ≤ 1 → size (L v) ≤ m) :
    Slope (fun y => b + L y) x m := by
  have hm := (size_nonneg _).trans (h 0 (by simp [size_zero]))
  have d (y v : A) : difZ (fun y => b + L y) y v = L v :=
    ((HasDifZ.const _).add (HasDifZ.id.linear L)).difZ.trans (zero_add _)
  apply slope_of ((HolAt.const b).add (.linear .id L))
  · simpa only [d]
  simp only [second, d, difZ_const, size_zero, hm, implies_true]

theorem Slope.pair_left (b : B) : Slope (fun y => (b, y)) x 1 := by
  simpa using affine (b, (0 : A)) (x := x) (m := 1) (LinearMap.inr K B A)
    (by intro v hv; exact size_prod_le (by simp [size_zero]) hv)

omit [GenericTheory] in
private theorem second_linear (hf : HolAt f x) (L : B →ₗ[K] C) (v w) :
    second (fun y => L (f y)) x v w = L (second f x v w) :=
  (difZ_congr (hf.eventually.mono fun _ h => h.difZ_linear L w) v).trans
    ((hf.holAt_difZ_const w).difZ_linear L v)

private theorem Bound.linear (hf : Bound f x m) (L : B →ₗ[K] C)
    (h : ∀ v, size v ≤ m → size (L v) ≤ n) :
    Bound (fun y => L (f y)) x n := by
  refine ⟨slope_of (hf.hol.linear L) ?_ ?_, h _ hf.val⟩
  · intro v hv
    rw [hf.hol.difZ_linear]
    exact h _ (hf.first_unit hv)
  intro v w hv hw
  rw [second_linear hf.hol]
  exact h _ (hf.next_unit hv hw)

theorem Bound.smul (hf : Bound f x m) (c : K) :
    Bound (fun y => c • f y) x (|c| * m) :=
  hf.linear (c • LinearMap.id) (by
    intro v hv
    change size (c • v) ≤ _
    rw [size_smul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem Bound.add (hf : Bound f x m) (hg : Bound g x n) :
    Bound (fun y => f y + g y) x (m+n) := by
  refine ⟨slope_of (hf.hol.add hg.hol) ?_ ?_,
    (size_add_le ..).trans (add_le_add hf.val hg.val)⟩
  · intro v hv
    rw [hf.hol.difZ_add hg.hol]
    exact (size_add_le ..).trans (add_le_add (hf.first_unit hv) (hg.first_unit hv))
  intro v w hv hw
  rw [second, difZ_congr ((hf.hol.eventually.and hg.hol.eventually).mono
    (fun _ h => h.1.difZ_add h.2 w)) v,
    (hf.hol.holAt_difZ_const w).difZ_add (hg.hol.holAt_difZ_const w)]
  exact (size_add_le ..).trans (add_le_add (hf.next_unit hv hw) (hg.next_unit hv hw))

section
variable {g h : A → Mat4 K}

theorem Bound.transpose (p : Bound g x m) : Bound (fun y => (g y)ᵀ) x m :=
  p.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
    (fun v hv => (size_transpose v).trans_le hv)

theorem Bound.mul (p : Bound g x m) (q : Bound h x n) :
    Bound (fun y => g y * h y) x (16*m*n) := by
  refine ⟨slope_of (p.hol.mul q.hol) ?_ ?_, by ksize [p.val, q.val]⟩
  · intro v hv
    rw [p.hol.difZ_mul q.hol]
    ksize [p.first_unit hv, p.val, q.first_unit hv, q.val]
  intro v w hv hw
  have pg := p.hol.holAt_difZ_const w
  have qh := q.hol.holAt_difZ_const w
  rw [second, difZ_congr ((p.hol.eventually.and q.hol.eventually).mono
    (fun _ hg => hg.1.difZ_mul hg.2 w)) v,
    (pg.mul q.hol).difZ_add (p.hol.mul qh),
    pg.difZ_mul q.hol, p.hol.difZ_mul qh, ← second, ← second]
  ksize [p.next_unit hv hw, p.first_unit hw, p.first_unit hv, p.val,
    q.next_unit hv hw, q.first_unit hw, q.first_unit hv, q.val]

end

section
variable {i : K4 → K4} {u : K4}

omit [ArcTheory] in
private theorem by_col {M : Mat4 K}
    (h : ∀ v, size v ≤ 1 → size (M *ᵥ v) ≤ m) : size M ≤ m := by
  refine size_matrixK_le_iff.mpr (fun k j => ?_)
  have g := h (Pi.single j 1) (by simp [size_single, size_k])
  rw [Matrix.mulVec_single_one] at g
  exact (abs_apply_le_size _ k).trans g

theorem Bound.jac_of_iter (hi : HolAt i u)
    (h : ∀ j, 0 < j → j ≤ 3 → ∀ v, (∀ k, size (v k) ≤ 1) → size (iterZ j i u v) ≤ m) :
    Bound (T.Glide.jac i) u m := by
  have hs := Slope.of_iter hi (fun j hp hq => h j hp (by omega))
  refine ⟨slope_of (jac_holAt hi) ?_ ?_, by_col fun v hv =>
    (jac_mulVec hi v).symm ▸ hs.first_unit hv⟩
  · intro v hv
    refine by_col fun w hw => ?_
    rw [difZ_jac hi]
    exact hs.next_unit hv hw
  intro v w hv hw
  refine by_col fun z hz => ?_
  let L : Mat4 K →ₗ[K] K4 := {
    toFun := (· *ᵥ z), map_add' := by simp [Matrix.add_mulVec],
    map_smul' := by simp [Matrix.smul_mulVec] }
  change size (L _) ≤ m
  rw [← second_linear (jac_holAt hi), second_congr
    (f := fun y => L (T.Glide.jac i y)) (g := fun y => difZ i y z)
    (hi.eventually.mono fun _ hy => jac_mulVec hy z)]
  have bound := h 3 (by decide) le_rfl ![v, w, z]
    (by intro k; fin_cases k; exact hv; exact hw; exact hz)
  simp only [iterZ_succ, iterZ_zero] at bound
  exact bound

end
end

/-! ## Gauge comparison on the sea -/

section
open Gauge
variable {g f : Background K} {m : K} {x y : K4}

theorem gauge_congr (h : f =ᶠ[nhdsZ x] g) :
    atPoint f x = atPoint g x :=
  Gauge.ext (of_eventually_nhdsZ (P := fun y => f y = g y) h)
    (funext (difZ_congr h))

variable [ArcTheory]

theorem gauge_shift {v : K4} (hf : HolAt f (x + v))
    (h : ∀ᶠ y in nhdsZ x, f (y + v) = g y) :
    atPoint f (x + v) = atPoint g x := by
  refine Gauge.ext (of_eventually_nhdsZ (P := fun y => f (y + v) = g y) h) ?_
  funext w
  have d : HasDifZ (fun y => y + v) x w w := by
    simpa using (HasDifZ.id (x := x) (v := w)).add (HasDifZ.const v)
  exact ((d.comp hf).congr h).difZ.symm

theorem Bound.gauge_diff (h : Bound (fun y => f y - g y) x m)
    (hf : HolAt f x) (hg : HolAt g x) :
    (atPoint f x).Diff (atPoint g x) m := by
  refine ⟨h.val, fun v => ?_⟩
  exact (hf.difZ_sub hg v) ▸ h.first v

theorem gauge_cancel (hf : HolAt f x) (hg : HolAt g x)
    (hf' : HolAt f y) (hg' : HolAt g y) (h : atPoint g x = atPoint g y)
    (d : (atPoint (f-g) x).Diff (atPoint (f-g) y) m) :
    (atPoint f x).Diff (atPoint f y) m := by
  constructor
  · have e := d.val
    have a : g x = g y := congrArg Gauge.g h
    change size (f x - g x - (f y - g y)) ≤ m at e
    rw [a, sub_sub_sub_cancel_right] at e
    exact e
  intro v
  have e := d.grad v
  have a : difZ g x = difZ g y := congrArg Gauge.grad h
  change size (difZ (fun z => f z - g z) x v - difZ (fun z => f z - g z) y v) ≤ _ at e
  rw [hf.difZ_sub hg, hf'.difZ_sub hg', a, sub_sub_sub_cancel_right] at e
  exact e

variable [GenericTheory] [IntegrationTheory]
  [Request] [Design] [Block] {p : Park}

private theorem mean_step (hx : p.Sea x) (hy : p.Sea y)
    (l : LiftsOn f {z | p.Sea z})
    (d : ∀ z, p.Sea z → HolAt f z ∧ size (difZ f z (x-y)) ≤ m) :
    size (f x - f y) ≤ m := by
  let r (t : K) := y + t • (x-y)
  have s : Set.MapsTo r (Set.uIcc 0 1) {z | p.Sea z} := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    change |y 2 + t * (x 2 - y 2)| ≤ _
    unfold Park.Sea at hx hy
    ksolve [ht.1, ht.2, hx, hy]
  have h : size (f (r 1) - f (r 0)) ≤ m * |1-0| := by
    have lr : LiftsOn r (Set.uIcc 0 1) :=
      (LiftsOn.const y).add (LiftsOn.id.smul (LiftsOn.const (x-y)))
    refine Bounds.step (f := fun t => f (r t)) (l.comp lr s) ?_
    intro t ht
    have e : HasDifZ r t 1 (x-y) := by
      simpa using (HasDifZ.const y).add
        ((HasDifZ.id (x := t) (v := 1)).smul (.const (x-y)))
    exact ⟨_, e.comp (d _ (s ht)).1, (d _ (s ht)).2⟩
  simpa [r] using h

theorem gauge_lip [TransferTheory] [FilterTheory] {c : ℝ} {U : Set K4}
    (l : LiftsOn f U) (hol : ∀ z, p.Sea z → disc c z ⊆ U ∧ Hol f (disc c z))
    (d : ∀ z, p.Sea z → Slope f z m)
    (hx : p.Sea x) (hy : p.Sea y) :
    (atPoint f x).Diff (atPoint f y) (m * size (x-y)) where
  val := mean_step hx hy
    (l.mono fun _ hz => (hol _ hz).1 (mem_disc_self ..))
    (fun z hz => ⟨(d z hz).hol, (d z hz).first _⟩)
  grad v := mean_step hx hy (f := fun z => difZ f z v)
    (.difZ_family
      (l.comp LiftsOn.id.snd fun _ h => (hol _ h.1).1 h.2)
      (fun z h => (hol z h).2) .id (.const _))
    (fun z hz => ⟨(d z hz).hol.holAt_difZ_const _, (d z hz).next _ _⟩)

end

/-! ## Using the static pocket scales

`Shoal` records coarse bounds and widths supplied for the
**static** environment. We use an input fee `c`, covering
the scale d to slot 612. In particular discs of this fee
are much smaller than sea depth. In applications this
fee is cheap compared with the fee of the shots (possibly,
both are zero).
-/

section
variable [Request] [Design] [Block]

structure Shoal (p : Park) (c : ℝ) : Prop where
  draft : Low c (p.ε 612)
  regular : p.b.Regular c
  coarse : p.b.Coarse (p.M 600)
  chart : DerBound 3 (p.M 600) p.b.band p.b.chart
  pilot {x} : x ∈ p.b.tube → Bound p.b.gCart x (p.M 600)

/-- Uniformly open halo around the pockets, in their coordinates. -/
@[expose] def bay (p : Park) (c : ℝ) : Set K4 :=
  {u | ∃ v : K4, |v 2| ≤ 2 * p.ε 603 ∧ u ∈ disc c v}

variable {p : Park} {c : ℝ} {u : K4}

theorem mem_bay (hu : |u 2| ≤ 2 * p.ε 603) : u ∈ bay p c := ⟨u, hu, mem_disc_self⟩

theorem sea_bay (hu : p.Sea u) : u ∈ bay p c :=
  mem_bay (hu.trans (by ks p []))

theorem bay_disc (hu : u ∈ bay p c) : disc c u ⊆ bay p c := by
  obtain ⟨v, hv, h⟩ := hu
  rw [disc_eq h]
  exact fun _ e => ⟨v, hv, e⟩

theorem bay_near (hu : u ∈ bay p c) : ∀ᶠ v in nhdsZ u, v ∈ bay p c :=
  mem_of_superset (disc_mem_nhdsZ c) (bay_disc hu)

end

theorem turn_zero : Turn 0 := by rw [Turn, zero_div]; exact IntK.zero

/-- Which of the centers? Northern index. -/
@[expose] def centerIndex : Gate → Fin 4
  | .east => 0
  | .west => 1

/-! ### Reversal and pocket scaling -/

section
variable (e : Bool)

@[expose] def turnM : Mat4 K := if e then AxK.revM else 1

theorem turn_rev (v : K4) : turn true v = AxK.rev v := by
  ext i; fin_cases i <;> rfl

theorem turn_abs (v : K4) (i) : |turn e v i| = |v i| := by
  cases e
  · rfl
  fin_cases i
  · exact abs_neg (v 0)
  · rfl
  · exact abs_neg (v 2)
  · exact abs_neg (v 3)

theorem turn_size [GenericTheory] (v : K4) : size (turn e v) = size v :=
  le_antisymm
    (size_vector_le_iff.mpr fun i => (turn_abs e v i).trans_le (abs_apply_le_size ..))
    (size_vector_le_iff.mpr fun i => (turn_abs e v i).symm.trans_le (abs_apply_le_size ..))

variable [AxK.Theory]

theorem turn_twice (v : K4) : turn e (turn e v) = v := by
  cases e
  · rfl
  rw [turn_rev, turn_rev, AxK.rev_rev]

theorem turnM_mulVec (v : K4) : turnM e *ᵥ v = turn e v := by
  cases e
  · exact Matrix.one_mulVec v
  · rw [turn_rev]; exact AxK.revM_mulVec v

private theorem turn_linear : turn e = (fun v => turnM e *ᵥ v) :=
  funext (fun v => (turnM_mulVec e v).symm)

theorem turn_sub (v w : K4) : turn e (v-w) = turn e v - turn e w := by
  rw [turn_linear]
  exact Matrix.mulVec_sub ..

theorem turn_hol : Hol (turn e : K4 → K4) Set.univ := by
  rw [turn_linear]; exact Hol.id.linear (turnM e).mulVecLin

theorem turn_lifts : Lifts (turn e : K4 → K4) := by
  rw [turn_linear]; exact LiftsOn.id.linear (turnM e).mulVecLin

private theorem turn_jac (v : K4) : T.Glide.jac (turn e) v = turnM e := by
  rw [turn_linear]; exact jac_mulVec_const ..

variable [GenericTheory]

theorem turnM_size : size (turnM e) ≤ 1 :=
  by_col (fun v hv => by rw [turnM_mulVec, turn_size]; exact hv)

theorem turn_shade (v : K4) : Shade 0 v (turn e) where
  nonneg := le_rfl
  hol := (turn_hol e).mono (Set.subset_univ _)
  small h := by
    rw [← turn_sub, ← high_size, turn_size, high_size]
    exact h

private theorem turn_slope [ArcTheory] (v : K4) : Slope (turn e) v 1 := by
  rw [turn_linear]
  have h := Slope.affine (x := v) (m := 1) 0 (turnM e).mulVecLin (fun w hw => by
    rw [Matrix.mulVecLin_apply, turnM_mulVec, turn_size]; exact hw)
  simpa only [zero_add, Matrix.mulVecLin_apply] using h

end

section
variable (b : Ann K)

/-- Differential of the affine scaling. -/
@[expose] def scaler : Mat4 K :=
  Matrix.diagonal ![b.pocketUnit * b.red, b.pocketUnit / 3, b.a⁻¹, b.a⁻¹]

theorem pocket_affine : b.pocket = (fun u =>
    (![0, 0, b.pdag, 0] : K4) + scaler b *ᵥ u) := by
  funext u i
  rw [Pi.add_apply, scaler, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [Ann.pocket, Ann.atDepth] <;> ring

theorem pocket_jac (u) : T.Glide.jac b.pocket u = scaler b := by
  rw [pocket_affine]; exact jac_affine ..

theorem pocket_at (u) : HolAt b.pocket u := by
  rw [pocket_affine]
  exact (HolAt.const _).add (.linear .id (scaler b).mulVecLin)

private theorem pocket_lifts : Lifts b.pocket := by
  rw [pocket_affine]
  exact (LiftsOn.const _).add (.linear .id (scaler b).mulVecLin)

theorem pocket_sub (u v) :
    b.pocket u - b.pocket v = scaler b *ᵥ (u-v) := by
  rw [pocket_affine]
  simp only [add_sub_add_left_eq_sub, Matrix.mulVec_sub]

theorem unpocket_at (q) : HolAt b.unpocket q := by
  -- Its linear part.
  let M : Mat4 K := Matrix.diagonal
    ![b.red⁻¹ / b.pocketUnit, 3 / b.pocketUnit, b.a, b.a]
  have e : b.unpocket = fun v =>
      (![0, 0, -(b.a*b.pdag), 0] : K4) + M *ᵥ v := by
    funext v i
    rw [Pi.add_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [Ann.unpocket, Ann.x] <;> ring
  rw [e]
  exact (HolAt.const _).add (.linear .id M.mulVecLin)

end

/-! ### Coarse constants and widths -/

variable [Request] [Design] [Block]

namespace Shoal
variable {p : Park} {c : ℝ} (a : Shoal p c)

private theorem between {z} (h : Between (p.M 600) z) :
    p.ε 600 ≤ z ∧ z ≤ p.M 600 :=
  ⟨by simpa [Park.M] using h.1, h.2⟩

include a

theorem nonneg : 0 ≤ c := a.regular.width

theorem red : 1 ≤ p.b.red ∧ p.b.red ≤ 2 := by
  rw [a.regular.red]; ksolve []

theorem depth : p.ε 600 ≤ p.b.a ∧ p.b.a ≤ p.M 600 := between a.coarse.a

theorem door : p.ε 600 ≤ p.b.door := (between a.coarse.door).1

theorem unit : p.ε 600 ≤ p.b.pocketUnit ∧ p.b.pocketUnit ≤ p.M 600 := by
  unfold Spine.pocketUnit
  ks p [a.depth, a.regular.a_le, between a.coarse.len, a.regular.len_small]

theorem low {z} (hz : p.ε 612 ≤ z) : Low c z :=
  a.draft.of_abs_le ((abs_of_pos (p.pos _)).trans_le (hz.trans (le_abs_self _)))

variable [GenericTheory]

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem price {z : A} (hz : size z ≤ p.M 612) : Price (-c) z :=
  price_size.mp (a.draft.inv.of_le (size_nonneg _) hz)

theorem small {x y : A} (h : x ∈ disc c y) : size (x-y) ≤ p.ε 612 := by
  simpa only [abs_of_nonneg (size_nonneg _), abs_of_pos (p.pos _)] using
    ((high_size.mpr (show High c (x-y) from h)).abs_lt a.draft).le

end

private theorem scaler_size : size (scaler p.b) ≤ 2 * p.M 600 := by
  apply size_matrixK_le_iff.mpr
  intro i j
  unfold scaler
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    have d : |p.b.a⁻¹| ≤ 2 * p.M 600 := by ks p [a.depth]
    fin_cases i
    · change |p.b.pocketUnit * p.b.red| ≤ _; ks p [a.unit, a.red]
    · change |p.b.pocketUnit / 3| ≤ _; ks p [a.unit]
    · exact d
    · exact d
  rw [Matrix.diagonal_apply_ne _ h]; ks p []

private theorem scaler_mul (v : K4) :
    size (scaler p.b *ᵥ v) ≤ p.M 600.1 * size v := by kv p [a.scaler_size]

theorem pocket_lip (u v : K4) :
    size (p.b.pocket u - p.b.pocket v) ≤ p.M 600.1 * size (u-v) := by
  rw [pocket_sub]
  exact a.scaler_mul _

theorem pocket_shade (u) : Shade c u p.b.pocket where
  nonneg := a.nonneg
  hol := by
    rw [pocket_affine]
    exact (Hol.const _).add (.linear .id (scaler p.b).mulVecLin)
  small h := by
    rw [pocket_sub]
    have e := a.price (a.scaler_size.trans (by ks p []))
    zprice [h, e]

variable {u : K4}

theorem bay_depth (hu : u ∈ bay p c) : |u 2| ≤ 3 * p.ε 603 := by
  obtain ⟨v, hv, h⟩ := hu
  have d : |u 2 - v 2| ≤ p.ε 612 := (abs_apply_le_size (u-v) 2).trans (a.small h)
  ks p [hv, d]

theorem quiet (hu : u ∈ bay p c) : p.b.Quiet (p.b.atDepth (u 2)) := by
  rw [Spine.Quiet, Ann.atDepth, add_sub_right_comm]
  ks p [a.bay_depth hu, a.depth, a.regular.pdag, between a.coarse.quiet]

theorem band (hu : u ∈ bay p c) : p.b.pocket u ∈ p.b.band :=
  a.regular.near_wide (a.regular.quiet_near (a.quiet hu))

variable (e : Bool)

omit [GenericTheory] in
theorem pitch_turn (x : K4) : p.b.pitch (turn e x) = p.b.pitch x := by
  cases e
  · rfl
  rw [turn_rev, a.regular.pitch_rev]

theorem pitch (hu : u ∈ bay p c) :
    p.b.pitch (p.m.chart e u) = p.b.atDepth (u 2) :=
  (a.pitch_turn e _).trans (a.regular.pitch_chart (a.band hu))

theorem tube (hu : u ∈ bay p c) : p.m.chart e u ∈ p.b.tube := by
  change p.b.Wide (p.b.pitch _)
  rw [a.pitch e hu]
  exact a.band hu

theorem level (hu : u ∈ bay p c) :
    p.b.level (p.m.chart e u) = u 2 := by
  rw [Ann.level, a.pitch e hu, Ann.x_atDepth _ a.regular.a.pos.ne']

omit [GenericTheory] in
theorem level_shade [ArcTheory] {x} (hx : x ∈ p.b.tube) :
    Shade (2*c) x p.b.level := by
  have g := a.regular.pitch_reg
  have h := Shade.of_fair ⟨a.nonneg, g.hol _ hx, g.val _ hx⟩
  exact (h.sub (.const h.nonneg p.b.pdag)).left
    (Price.one.of_le a.regular.a.pos.le a.regular.a_le)

variable [AxK.Theory]

theorem chart_lifts : LiftsOn (p.m.chart e) (bay p c) :=
  (turn_lifts e).comp
    (a.regular.chart_reg.lifts.comp
      ((pocket_lifts p.b).mono (Set.subset_univ _))
      (fun _ hu => a.band hu))
    (Set.mapsTo_univ ..)

variable [ArcTheory]

theorem chart_shade (hu : u ∈ bay p c) :
    Shade (2*c) u (p.m.chart e) := by
  have g := a.regular.chart_reg
  have h : Shade c (p.b.pocket u) p.b.chart :=
    ⟨a.nonneg, g.hol _ (a.band hu), fun hv => g.diff _ (a.band hu) _ hv⟩
  exact ((turn_shade e _).comp (h.comp (a.pocket_shade u))).mono (by linarith)

theorem chart_hol (hu : u ∈ bay p c) : HolAt (p.m.chart e) u :=
  (a.chart_shade e hu).hol.at_disc mem_disc_self

theorem J_hol (hu : u ∈ bay p c) :
    Hol (p.m.J e) (disc (2*c) u) := by
  intro r hr hm i j
  exact (((a.chart_shade e hu).hol.apply i).hol_difZ_const
    ⟨_, fun _ h => (disc_eq h).le⟩ (Pi.single j 1)) hr hm

theorem J_lifts [TransferTheory] [FilterTheory] :
    LiftsOn (p.m.J e) (bay p c) := by
  have h : c ≤ 2*c := by linarith [a.nonneg]
  apply LiftsOn.matrix
  intro i j
  have d := ((a.chart_lifts e).apply i).difZ_local (fun _ hu =>
    ⟨(disc_anti h).trans (bay_disc hu), (a.chart_shade e hu).hol.apply i⟩)
  have l : LiftsOn (fun x => (x, (Pi.single j 1 : K4))) (bay p c) :=
    LiftsOn.id.pair (LiftsOn.const _)
  have f := d.comp l (fun _ hu => ⟨hu, trivial⟩)
  exact f

/-! ### Bounding derivatives of the chart and pocket metric -/

omit [AxK.Theory] in
private theorem pocket_slope (u) :
    Slope p.b.pocket u (p.M 600.1) := by
  rw [pocket_affine]
  exact .affine _ (scaler p.b).mulVecLin (fun v hv =>
    (a.scaler_mul v).trans (by ks p [hv]))

omit [AxK.Theory] [ArcTheory] in
theorem native_hol (hu : u ∈ bay p c) :
    HolAt p.b.chart (p.b.pocket u) :=
  (a.regular.chart_reg.hol _ (a.band hu)).at_disc mem_disc_self

private theorem chart_slope (hu : u ∈ bay p c) :
    Slope (p.m.chart e) u (p.M 600.3) := by
  have hm := Slope.of_iter (a.native_hol hu)
    (fun j hj hk => a.chart _ (a.band hu) j hj (by omega))
  have hs : Slope p.b.pocketChart u (p.M 600.2) :=
    (hm.comp (a.pocket_slope u)).mono (by ks p [])
  exact ((turn_slope e _).comp hs).mono (by ks p [])

theorem J_turn (hu : u ∈ bay p c) :
    p.m.J e u = turnM e * T.Glide.jac p.b.pocketChart u := by
  rw [← turn_jac e (p.b.pocketChart u)]
  exact jac_comp (turn_slope e _).hol ((a.native_hol hu).comp (pocket_at ..))

private theorem J_bound (hu : u ∈ bay p c) :
    Bound (p.m.J e) u (p.M 600.3) := by
  have hn := Bound.jac_of_iter (a.native_hol hu) (a.chart _ (a.band hu))
  have h := (Bound.const (turnM_size e)).mul
    ((hn.comp (a.pocket_slope u)).mul (.const a.scaler_size))
  refine (h.mono (by ks p [])).congr ?_
  filter_upwards [bay_near hu] with v hv
  rw [a.J_turn e hv, ← pocket_jac p.b v, ← jac_comp (a.native_hol hv) (pocket_at ..)]
  rfl

variable {g : Background K}

theorem metric_bound (hu : u ∈ bay p c) {m}
    (h : Bound g (p.m.chart e u) m) :
    Bound (p.m.metric e g) u (m * p.M 600.5) := by
  have j := a.J_bound e hu
  have z := ((j.transpose.mul (h.comp (a.chart_slope e hu))).mul j).smul
    (p.b.pocketUnit ^ 2)⁻¹
  have sc : |(p.b.pocketUnit ^ 2)⁻¹| ≤ p.M 600.1 := by ks p [a.unit]
  exact z.mono (by ks p [sc, h.nonneg])

theorem metric_hol (hu : u ∈ bay p c) {b : ℝ} (hb : 0 ≤ b)
    (h : Hol g (disc b (p.m.chart e u))) :
    Hol (p.m.metric e g) (disc (2*c+b) u) := by
  have s := a.chart_shade e hu
  have d : disc (2*c+b) u ⊆ disc (2*c) u := disc_anti (by linarith)
  have j := (a.J_hol e hu).mono d
  have l : Hol (fun v => (p.m.J e v)ᵀ) _ :=
    j.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  exact (Hol.const _).smul
    ((l.mul (h.comp (s.hol.mono d) (s.maps hb))).mul j)

section
variable [TransferTheory] [FilterTheory]

theorem metric_lifts (h : LiftsOn g p.b.tube) :
    LiftsOn (p.m.metric e g) (bay p c) := by
  have j := a.J_lifts e
  have l : LiftsOn (fun v => (p.m.J e v)ᵀ) (bay p c) :=
    j.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  have d := h.comp (a.chart_lifts e) (fun _ hu => a.tube e hu)
  have k := (LiftsOn.const (p.b.pocketUnit ^ 2)⁻¹).smul ((l.matMul d).matMul j)
  exact k

theorem metric_lip [IntegrationTheory] {m} {b : ℝ} (hb : 0 ≤ b)
    (l : LiftsOn g p.b.tube) (h : ∀ x ∈ p.b.tube, Hol g (disc b x))
    (d : ∀ x, p.Sea x → Bound g (p.m.chart e x) m)
    {x y} (hx : p.Sea x) (hy : p.Sea y) :
    (Gauge.atPoint (p.m.metric e g) x).Diff (Gauge.atPoint (p.m.metric e g) y)
      (m * p.M 600.5 * size (x-y)) := by
  have k : c ≤ 2*c+b := by linarith [a.nonneg]
  apply gauge_lip (c := 2*c+b) (a.metric_lifts e l) _ _ hx hy
  · intro z hz
    have hu := sea_bay (c := c) hz
    exact ⟨(disc_anti k).trans (bay_disc hu),
      a.metric_hol e hu hb (h _ (a.tube e hu))⟩
  · exact fun z hz => (a.metric_bound e (sea_bay hz) (d z hz)).toSlope

end

/-! ### Pilot identification

For the static pilot, the *normalized* metric pulled by the
pocket chart coincides with the annulus-side definition in
glider units, after accounting for the depth normalization.
-/

omit [GenericTheory] [ArcTheory] in
private theorem reversed {x} (hx : x ∈ p.b.tube) :
    (turnM e)ᵀ * p.b.gCart (turn e x) * turnM e = p.b.gCart x := by
  cases e
  · simp [turnM, turn]
  have r := a.regular.rev hx
  unfold AxK.ReversibleAt at r
  change AxK.revMᵀ * _ * AxK.revM = _
  rw [turn_rev, r, AxK.transpose_revM, ← mul_assoc, ← mul_assoc,
    AxK.revM_mul_self, one_mul, mul_assoc, AxK.revM_mul_self, mul_one]

theorem baseline (hu : u ∈ bay p c) :
    p.m.metric e p.b.gCart u = p.b.gPocket u := by
  have hh : p.b.pocketChart u ∈ p.b.tube := a.tube false hu
  have sc : (p.b.pocketUnit ^ 2)⁻¹ = p.b.a ^ 2 * (p.b.len ^ 2)⁻¹ := by
    rw [Spine.pocketUnit, div_pow, inv_div, div_eq_mul_inv]
  change (p.b.pocketUnit ^ 2)⁻¹ •
    ((p.m.J e u)ᵀ * p.b.gCart (turn e (p.b.pocketChart u)) * p.m.J e u) = _
  rw [a.J_turn e hu, Matrix.transpose_mul, mul_assoc _ (turnM e)ᵀ,
    ← mul_assoc, mul_assoc _ _ (turnM e), a.reversed e hh, sc]
  change _ • T.Glide.pull _ (p.b.chart ∘ p.b.pocket) u = _
  rw [pull_comp _ (a.native_hol hu) (pocket_at ..), Ann.gPocket]
  simp only [T.Glide.pull, Spine.g, mul_smul_comm, smul_mul_assoc, smul_smul]

theorem baseline_gauge (hu : u ∈ bay p c) :
    Gauge.atPoint (p.m.metric e p.b.gCart) u = p.jet u :=
  gauge_congr ((bay_near hu).mono fun _ h => a.baseline e h)

omit [GenericTheory] [AxK.Theory] [ArcTheory] [Request] [Design] [Block] a in
theorem pocket_slide (b : Ann K) (x v : K4) (hd : v 2 = 0) (hy : v 3 = 0) :
    b.pocket (x+v) = T.Glide.slide (v 0 * b.pocketUnit * b.red)
      (v 1 * b.pocketUnit / 3) (b.pocket x) := by
  ext i; fin_cases i <;> simp [Ann.pocket, T.Glide.slide, hd, hy, add_mul, add_div]

section
omit [AxK.Theory]

omit [ArcTheory] in
private theorem baseline_slide (hu : u ∈ bay p c) {v : K4}
    (hd : v 2 = 0) (hy : v 3 = 0) :
    p.b.gPocket (u+v) = p.b.gPocket u := by
  simp only [Ann.gPocket, T.Glide.pull, pocket_jac, pocket_slide _ _ _ hd hy,
    a.regular.g_slide (a.band hu)]

omit [ArcTheory] in
private theorem baseline_at (hu : p.Sea u) : HolAt p.b.gPocket u :=
  (a.regular.pocket_reg.hol _ (a.band (sea_bay hu))).at_disc mem_disc_self

theorem jet_slide (hu : p.Sea u) {v : K4} (hd : u 2 = v 2) (hy : u 3 = v 3) :
    p.jet u = p.jet v := by
  have hv : p.Sea v := by unfold Park.Sea; rw [← hd]; exact hu
  have g := a.baseline_at hu
  rw [← add_sub_cancel v u]
  apply gauge_shift (by rw [add_sub_cancel]; exact g)
  exact (bay_near (sea_bay hv)).mono fun _ hz =>
    a.baseline_slide hz (sub_eq_zero.mpr hd) (sub_eq_zero.mpr hy)

end
end Shoal

/-! ## Through a metric change

The sea is our region for course comparisons. For pilots and
changed metrics alike, we will have:
- nominal error bound (Cartesian metric compared to the static one)
  through two derivatives on the sea,
- lifting on the tube and a uniform width cost.

That's enough for sharp metric and gauge estimates including
Lipschitz control on the sea. The error estimates are linear in
the Cartesian discrepancies.
-/

/-- Conditions on a Cartesian metric. -/
structure Current (p : Park) (b : ℝ) (g : Background K) : Prop where
  nonneg : 0 ≤ b
  lifts : LiftsOn g p.b.tube
  hol x : x ∈ p.b.tube → Hol g (disc b x)
  symm x : x ∈ p.b.tube → (g x).IsSymm
  error (e : Bool) {u} : p.Sea u →
    Bound (g - p.b.gCart) (p.m.chart e u) (p.ε 648)

open D.Geo Gauge

namespace Shoal
variable {p : Park} {c : ℝ} (a : Shoal p c)
variable (e : Bool) {b : ℝ} {g : Background K} {u : K4}

private theorem metric_sub (p : Park) (e : Bool) (f g : Background K) :
    p.m.metric e (f-g) = p.m.metric e f - p.m.metric e g := by
  funext x
  simp [Stone.metric, mul_sub, sub_mul, smul_sub]

variable [GenericTheory] [ArcTheory]
include a

theorem static : Current p c p.b.gCart where
  nonneg := a.nonneg
  lifts := a.regular.cart_reg.lifts
  hol := a.regular.cart_reg.hol
  symm _ := a.regular.cart_symm
  error _ _ _ := by
    rw [sub_self]
    exact Bound.const (b := (0 : Mat4 K)) (by rw [size_zero]; exact (p.pos _).le)

theorem cart_bound (h : Current p b g) (hu : p.Sea u) :
    Bound g (p.m.chart e u) (p.M 600.1) := by
  have d := (h.error e hu).add (a.pilot (a.tube e (sea_bay hu)))
  exact (d.mono (by ks p [])).congr (.of_forall fun _ => sub_add_cancel ..)

variable [AxK.Theory]

theorem metric_at (h : Current p b g) (hu : u ∈ bay p c) :
    HolAt (p.m.metric e g) u :=
  (a.metric_hol e hu h.nonneg (h.hol _ (a.tube e hu))).at_disc mem_disc_self

theorem metric_diff {m} {b'} {f} (hf : Current p b' f) (hg : Current p b g)
    (hu : u ∈ bay p c)
    (d : Bound (f-g) (p.m.chart e u) m) :
    (atPoint (p.m.metric e f) u).Diff (atPoint (p.m.metric e g) u) (m * p.M 600.5) := by
  have hm := a.metric_bound e hu d
  rw [metric_sub] at hm
  exact hm.gauge_diff (a.metric_at e hf hu) (a.metric_at e hg hu)

private theorem jet_match (h : Current p b g) (hu : p.Sea u) :
    (atPoint (p.m.metric e g) u).Diff (p.jet u) (p.ε 643) := by
  rw [← a.baseline_gauge e (sea_bay hu)]
  exact (a.metric_diff e h a.static (sea_bay hu) (h.error e hu)).mono (by ks p [])

variable [MeridianTheory]

private theorem jet_well (h : Current p b g) (hu : p.Sea u) :
    (atPoint (p.m.metric e g) u).Well (p.M 601) := by
  have close : Meridian.Close (p.m.metric e g u) := by
    constructor
    · have s := (h.symm _ (a.tube e (sea_bay hu))).eq
      simp [Stone.metric, Matrix.transpose_mul, s, mul_assoc]
    intro i j
    have k : Meridian.mink = keta 4 := by
      rw [Aim.mink_eq, keta]
      congr 1; funext r; fin_cases r <;> rfl
    have d : |p.m.metric e g u i j - p.b.gPocket u i j| ≤ p.ε 643 :=
      (abs_entry_le_size _ i j).trans (a.jet_match e h hu).val
    rw [k]
    ks p [d, a.regular.close (a.band (sea_bay hu)) i j]
  have d := (a.metric_bound e (sea_bay hu) (a.cart_bound e h hu)).mono
    (n := p.M 601) (by ks p [])
  exact ⟨⟨close⟩, isUnit_iff_ne_zero.mpr (MeridianTheory.isFrame close false).g_det,
    d.first, d.hol.difZ_dir_sub, by ks p []⟩

private theorem canonical_well (hu : p.Sea u) :
    (p.jet u).Well (p.M 601) := by
  rw [← a.baseline_gauge false (sea_bay hu)]
  exact a.jet_well false a.static hu

/-! ### Calibrating the bend by convexity -/

variable (i : Seat)

omit [MeridianTheory] in
private theorem pole : p.b.gPocket (p.point i) = p.ref i := by
  have em : p.m.embed pen i 0 = p.point i := by
    have d : p.m.crop pen 115 120 0 = 0 := by simp [Stone.crop]
    rw [Stone.embed, d]
    funext j; fin_cases j <;> rfl
  rw [← a.baseline false (sea_bay Park.point_sea)]
  change _ = p.m.metric false p.b.gCart (p.m.embed pen i 0)
  rw [em]

section
omit [MeridianTheory] [AxK.Theory]

omit a [GenericTheory] [Request] [Design] [Block] in
private theorem connection_smul {f : Background K} (hf : HolAt f u)
    (v : K4) (t : K) :
    connection f u (t • v) = (t^2) • connection f u v := by
  have h : (fun i => T.Glide.pair (difZ f u (Pi.single i 1)) (t • v) (t • v) / 2) =
      (t^2) • (fun i => T.Glide.pair (difZ f u (Pi.single i 1)) v v / 2) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [T.Glide.pair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [connection, hf.difZ_dir_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    ← sq, h, ← smul_sub, Matrix.mulVec_smul, connection]

omit a [GenericTheory] [ArcTheory] in
theorem center (p : Park) (q : Gate) :
    p.m.center pen q = p.b.a * p.b.center (centerIndex q) := by
  cases q <;> rfl

omit [GenericTheory] [ArcTheory] in
private theorem in_pocket : p.b.Pocket (p.point i 3 / p.b.a) := by
  rw [Park.point_last, Park.y, center, add_div, mul_div_cancel_left₀ _ a.regular.a.pos.ne']
  apply Or.inr
  refine ⟨centerIndex i.gate, 0, turn_zero, ?_⟩
  rw [add_zero, add_sub_cancel_left]
  have bar : |i.band.bar (A := K)| ≤ 1 := by cases i.band <;> norm_num [Band.bar]
  ks p [a.door, a.depth, bar]

end

private theorem bend : |p.bend i - 0.5| ≤ 0.001 := by
  have m : Aim.Mild (p.ref i) := by
    rw [← a.pole i]; exact (a.canonical_well Park.point_sea).toMild
  obtain ⟨h, h1⟩ := m.meridian (q := 0) (by norm_num)
  rw [zero_mul] at h1
  change Aim.Target _ _ (p.vec i) at h
  have vy : 0 < p.vy i := by unfold Park.vy; ksolve [h.vy]
  let v := (p.vy i)⁻¹ • p.vec i
  have d := a.regular.convex (a.regular.quiet_near (a.quiet (sea_bay Park.point_sea)))
    (a.in_pocket i) v
  have lower : p.b.gPocket (p.point i) *ᵥ v =
      (p.vy i)⁻¹ • (-D.Geo.heading (p.ref i) false 0) := by
    rw [a.pole i, h.lower, neg_neg]
    exact Matrix.mulVec_smul ..
  have null : T.Glide.pair (p.b.gPocket (p.point i)) v v = 0 := by
    rw [T.Glide.pair, lower, dotProduct_comm, smul_dotProduct, neg_dotProduct]
    unfold v; rw [dotProduct_smul, h.null]; simp
  have cn := d null (by rw [lower, Pi.smul_apply, Pi.neg_apply, h1, neg_zero, smul_zero])
    (by simp [v, h.tangent])
    (show (p.vy i)⁻¹ * p.vy i = 1 from inv_mul_cancel₀ vy.ne')
  have hol : HolAt p.b.gPocket (p.point i) :=
    a.baseline_at Park.point_sea
  unfold v at cn
  rw [connection_smul hol, Pi.smul_apply, smul_eq_mul, inv_pow] at cn
  change |(p.vy i ^ 2)⁻¹ * p.accel i - 1| ≤ _ at cn
  rw [Park.bend, div_eq_mul_inv, mul_inv_rev]
  ksolve [cn]

/-! ### Training -/

variable [TransferTheory] [FilterTheory] [IntegrationTheory]

omit [MeridianTheory] in
private theorem jet_lip (h : Current p b g) {x y} (hx : p.Sea x) (hy : p.Sea y) :
    (atPoint (p.m.metric e g) x).Diff (atPoint (p.m.metric e g) y)
      (p.M 601 * size (x-y)) :=
  (a.metric_lip e h.nonneg h.lifts h.hol (fun _ => a.cart_bound e h) hx hy).mono
    (mul_le_mul_of_nonneg_right (by ks p []) (size_nonneg _))

theorem calibrated : p.Pilot where
  pole := a.pole
  bend := a.bend
  well := a.canonical_well
  lip hx hy := by
    rw [← a.baseline_gauge false (sea_bay hx), ← a.baseline_gauge false (sea_bay hy)]
    exact a.jet_lip false a.static hx hy
  slide hx := a.jet_slide hx

omit [MeridianTheory] in
private theorem sliding (h : Current p b g) {x y} (hx : p.Sea x)
    (hd : x 2 = y 2) (hv : x 3 = y 3) :
    (atPoint (p.m.metric e g) x).Diff (atPoint (p.m.metric e g) y)
      (p.ε 643 * size (x-y)) := by
  have hy : p.Sea y := by unfold Park.Sea; rw [← hd]; exact hx
  apply gauge_cancel (a.metric_at e h (sea_bay hx)) (a.metric_at e a.static (sea_bay hx))
    (a.metric_at e h (sea_bay hy)) (a.metric_at e a.static (sea_bay hy))
  · rw [a.baseline_gauge e (sea_bay hx), a.baseline_gauge e (sea_bay hy)]
    exact a.jet_slide hx hd hv
  rw [← metric_sub]
  refine (a.metric_lip e (b := max b c) (le_max_of_le_left h.nonneg)
    (h.lifts.sub a.static.lifts)
    (fun z hz => ((h.hol z hz).mono (disc_anti (le_max_left ..))).sub
      ((a.static.hol z hz).mono (disc_anti (le_max_right ..))))
    (fun _ => h.error e) hx hy).mono ?_
  exact mul_le_mul_of_nonneg_right (by ks p []) (size_nonneg _)

theorem trained {i : Seat} {r : Ride p i} (h : Current p b r.g)
    (t : |r.t| ≤ p.ε 643) : r.Trained where
  pilot := a.calibrated
  increment := t
  well := a.jet_well i.south h
  lip := a.jet_lip i.south h
  match_pilot := a.jet_match i.south h
  slide := a.sliding i.south h

end Shoal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Env
