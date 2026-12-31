module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Algebra on ordinary smooth cylinder data

`SwiftC`: test fields with rapid decay (members of the full Sobolev scale).
`Rigid`: matrix operators preserving test fields and admitting their adjoint
there, all on one cylinder of fixed period.

This is a convenience interface: by lifting test fields to a `TestDom` we get
all the algebra and automation of `Ready` (from nonstandard analysis), now
for ordinary mathematical objects.

## Usage

* `Rigid.ap` acts on `SwiftC` fields; `law` is adjoint identity, `mul_ap`
  is product action.
* `Station.rigid` via the station estimates (`[StationAPI]`).
* Given `hA : Rigid A`, `hB : Rigid B` and `hx : SwiftC x`,
  use e.g. `charge [hA, hB, hx]` to show `Rigid (B ⊚ A)` or `SwiftC (A x)`.
  Import `Caps.Ergo.Matcalc` to use e.g.
  `matcalc using [hA.ready, hB.ready, hx.ready]`.
* `Rigid.maps_into` is automatic continuity. This also justifies the
  action on `MildC` (moderate) data. See `ap_mild`, `law_mild`,
  `mul_ap_mild`, `appOK_mild`. Use `charge` with explicit
  `hx.mild` as needed. (`matcalc` is for test vectors as above,
  not the pairing with moderate data.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

open scoped Charge FilterAll

open Micro Ultra

variable {I J K L : Type} {α : Type*} [Period]

def SwiftC (x : CField I) : Prop := ∀ s, Fits (full s) x

structure Rigid (T : COp I J) : Prop where
  ap {x} : SwiftC x → SwiftC (T x)
  adj {y} : SwiftC y → SwiftC (T† y)
  law {x y} : SwiftC x → SwiftC y → pair (T x) y = pair x (T† y)

attribute [charge_rule] Rigid.ap

namespace SwiftC

variable {x y : CField I}

theorem fits (hx : SwiftC x) (s) : Fits (full s) x := hx s

theorem fits_one (hx : SwiftC x) : Fits 1 x := full.zero ▸ hx 0

theorem of_finSupp (hx : FinSupp x) : SwiftC x := fun _ => hx.fits _

@[charge_rule] theorem unit (i : CIdx × I) : SwiftC (unit i) := of_finSupp (.unit i)

@[charge_rule] theorem zero : SwiftC (0 : CField I) := fun _ => .zero

@[charge_rule] theorem add (hx : SwiftC x) (hy : SwiftC y) : SwiftC (x + y) :=
  fun _ => (hx _).add (hy _)

@[charge_rule] theorem sub (hx : SwiftC x) (hy : SwiftC y) : SwiftC (x - y) :=
  fun _ => (hx _).sub (hy _)

@[charge_rule] theorem neg (hx : SwiftC x) : SwiftC (-x) :=
  fun _ => (hx _).neg

@[charge_rule] theorem smul (hx : SwiftC x) (c : ℂ) : SwiftC (c • x) :=
  fun _ => (hx _).smul _

@[charge_rule] theorem rsmul (hx : SwiftC x) (c : ℝ) : SwiftC (c • x) :=
  fun _ => (hx _).rsmul _

@[charge_rule] theorem sum {s : Finset α} {f : α → CField I}
    (hf : ∀ i ∈ s, SwiftC (f i)) : SwiftC (∑ i ∈ s, f i) :=
  fun _ => .sum fun i h => hf i h _

@[charge_rule] theorem bar (hx : SwiftC x) : SwiftC (barOp x) :=
  fun _ => (bar_ball (radial_full _) (hx _).self).fits

end SwiftC

theorem ext_swiftC {T S : COp I J} (h : ∀ x, SwiftC x → T x = S x) : T = S := by
  refine MatOp.ext fun j i => ?_
  simpa only [MatOp.ap_unit, MatOp.col_apply] using congrFun (h _ (.unit i)) j

def swiftDom (x : Hy (CField I)) : Prop := Ev (SwiftC x)

theorem TestDom.swiftDom : TestDom (swiftDom (I := I)) where
  fin hx := filter_all _ => SwiftC.of_finSupp ¡hx
  congr hx h := filter_all _ => (congrArg SwiftC ¡h).mp ¡hx
  add hx hy := filter_all _ => (¡hx).add ¡hy
  smul c hx := filter_all _ => (¡hx).smul c

theorem SwiftC.ready {x : CField I} (hx : SwiftC x) : swiftDom x := ev_const.mpr hx

theorem Rigid.ready {T : COp I J} (h : Rigid T) : Ready swiftDom swiftDom T where
  left := .swiftDom
  right := .swiftDom
  ap hx := filter_all _ => h.ap ¡hx
  adj hy := filter_all _ => h.adj ¡hy
  law hx hy := filter_all _ => h.law ¡hx ¡hy

theorem Ready.rigid {T : COp I J} (h : Ready swiftDom swiftDom T) : Rigid T where
  ap hx := ev_const.mp (h.ap hx.ready)
  adj hy := ev_const.mp (h.adj hy.ready)
  law hx hy := ev_const.mp (h.law hx.ready hy.ready)

namespace Rigid

variable {T S : COp I J} {A : COp J K} {B : COp K L}

theorem law' (h : Rigid T) {x y} (hx : SwiftC x) (hy : SwiftC y) :
    pair y (T x) = pair (T† y) x := ev_const.mp (h.ready.law' hx.ready hy.ready)

@[charge_rule] theorem col (h : Rigid T) (i) : SwiftC (T.col i) :=
  ev_const.mp (h.ready.col i)

@[charge_rule] theorem dag (h : Rigid T) : Rigid T† := Ready.rigid h.ready.dag

@[charge_rule] theorem zero : Rigid (0 : COp I J) := Ready.rigid (.zero .swiftDom .swiftDom)

@[charge_rule] theorem one : Rigid (1 : COp I I) := Ready.rigid (.one .swiftDom)

@[charge_rule] theorem add (h : Rigid T) (k : Rigid S) : Rigid (T + S) :=
  Ready.rigid (h.ready.add k.ready)

@[charge_rule] theorem sub (h : Rigid T) (k : Rigid S) : Rigid (T - S) :=
  Ready.rigid (h.ready.sub k.ready)

@[charge_rule] theorem neg (h : Rigid T) : Rigid (-T) :=
  Ready.rigid h.ready.neg

@[charge_rule] theorem smul (h : Rigid T) (c : ℂ) : Rigid (c • T) :=
  Ready.rigid (h.ready.smul c)

@[charge_rule] theorem rsmul (h : Rigid T) (c : ℝ) : Rigid (c • T) :=
  Ready.rigid (h.ready.rsmul c)

@[charge_rule] theorem sum {s : Finset α} {f : α → COp I J}
    (hf : ∀ i ∈ s, Rigid (f i)) : Rigid (∑ i ∈ s, f i) :=
  Ready.rigid (.sum .swiftDom .swiftDom fun i hi => (hf i hi).ready)

@[charge_rule] theorem mul (h : Rigid A) (k : Rigid T) : Rigid (A ⊚ T) :=
  Ready.rigid (h.ready.mul k.ready)

theorem mul_ap (h : Rigid A) (k : Rigid T) {x} (hx : SwiftC x) :
    (A ⊚ T) x = A (T x) := ev_const.mp (h.ready.mul_ap k.ready hx.ready)

theorem dag_mul_ap (h : Rigid A) (k : Rigid T) {y} (hy : SwiftC y) :
    (A ⊚ T)† y = T† (A† y) := ev_const.mp (h.ready.dag_mul_ap k.ready hy.ready)

theorem mul_assoc (g : Rigid B) (h : Rigid A) (k : Rigid T) :
    (B ⊚ A) ⊚ T = B ⊚ A ⊚ T :=
  ev_const.mp (g.ready.mul_assoc h.ready k.ready)

@[charge_rule] theorem pow {X : COp I I} (h : Rigid X) (n : ℕ) : Rigid (X ^ n) :=
  Ready.rigid (h.ready.pow n)

theorem of_maps (m : ℝ) (h : ∀ s, MMaps (full (s + m)) (full s) T) : Rigid T where
  ap hx s := (h s).ap (hx _)
  adj hy s := by
    have a := (h (-s - m)).dag
    rw [sub_add_cancel, full.inv, full.inv, neg_neg] at a
    exact a.ap (hy _)
  law hx hy := (h 0).law (hx _) (by rw [full.inv]; exact hy _)

end Rigid

theorem Station.rigid [StationAPI] [Fintype I] [Fintype J]
    {m : ℝ} {T : PerOp I J} (h : Station m T) : Rigid T :=
  .of_maps m (fun s => h.maps s)

/-! ## Some basic operators -/

theorem Rigid.of_maps_zero {T : COp I J} (h : ∀ s, MMaps (full s) (full s) T) :
    Rigid T := .of_maps 0 (by simp only [add_zero]; exact h)

@[charge_rule]
theorem rigid_frameOp [Base.CFrame] (i : Fin 4) : Rigid (frameOp (I := I) i) :=
  .of_maps 1 fun s => (mbd_frameOp i s).maps

@[charge_rule]
theorem rigid_framesOp [Base.CFrame] (l : List (Fin 4)) : Rigid (framesOp (I := I) l) :=
  .of_maps l.length fun s => (mbd_framesOp l s).maps

@[charge_rule]
theorem rigid_mirrorOp : Rigid (mirrorOp (I := I)) :=
  .of_maps_zero fun s => (mbd_mirrorOp (radial_full s)).maps

@[charge_rule]
theorem rigid_oppositeOp : Rigid (oppositeOp (I := I)) :=
  .of_maps_zero fun _ => (mbd_oppositeOp _).maps

@[charge_rule]
theorem rigid_shiftOp (t : ℝ) : Rigid (shiftOp (I := I) t) :=
  .of_maps_zero fun _ => (mbd_shiftOp _ t).maps

section
open scoped Extensions.Matrix
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
variable [Fintype I] [Fintype J]

@[charge_rule]
theorem rigid_matrixOp [Base.CRegular] {F : ESU → Matrix J I ℂ} (hp : Per F)
    (hc : Cm ESU ∞ F) : Rigid (matrixOp F) :=
  .of_maps_zero fun s =>
    mmaps_matrixOp_full hp (hc.of_le (WithTop.coe_le_coe.mpr le_top)) (Nat.le_ceil |s|)

@[charge_rule]
theorem rigid_scalarOp [Base.CRegular] {f : ESU → ℂ} (hp : Per f)
    (hc : Cm ESU ∞ f) : Rigid (scalarOp (I := I) f) :=
  .of_maps_zero fun s =>
    mmaps_scalarOp_full hp (hc.of_le (WithTop.coe_le_coe.mpr le_top)) (Nat.le_ceil |s|)

theorem SwiftC.cm [Base.CSynthesis] {x : CField I} (hx : SwiftC x) :
    Cm ESU ∞ (toFn x) := cm_toFn_infty hx

@[charge_rule]
theorem swiftC_coeff [Base.CDifferential] {f : ESU → Arr I} (hp : Per f)
    (hc : Cm ESU ∞ f) : SwiftC (coeff f) := fits_full_coeff_infty hp hc

end

/-! ## Automatic continuity

As in the closed graph theorem. `Rigid` is phrased purely on test vectors,
but it automatically gives continuity in the Fréchet topology and thus
also acts on moderate data by duality. We give a direct proof in terms of
the Sobolev balls.
-/

namespace Rigid

open Filter Set
open scoped Topology

variable {T : COp I J}

/-- The image of a bounded set of test vectors is bounded. -/
theorem bounded (h : Rigid T) (r : ℝ → ℝ) (s : ℝ) :
    ∃ c, ∀ x, (∀ t, Ball (full t) x (r t)) → Ball (full s) (T x) c := by
  -- On the compact intersection of balls, each output coordinate is continuous.
  let D : Set (CField I) := {x | ∀ t, Ball (full t) x (r t)}
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨0, fun x hx => (hD.false ⟨x, hx⟩).elim⟩
  have dk : IsCompact D :=
    (isCompact_ball (full 0) (r 0)).of_isClosed_subset
      (by unfold D; rw [ofPred_forall]; exact isClosed_iInter fun _ => isClosed_ball ..)
      (fun _ hx => hx 0)
  have := isCompact_iff_compactSpace.mp dk
  have hc : Continuous (fun x : D => T x) := by
    refine continuous_pi fun j => ?_
    simp only [MatOp.ap_eq]
    have hj : Fits (full 0)⁻¹ (T†.col j) := full.inv 0 ▸ h.dag.col j (-0)
    exact continuous_iff_continuousAt.mpr fun x => hj.tendsto_pair
      (continuous_subtype_val.tendsto x) (.of_forall fun y => y.2 0)

  -- Thus some fixed output bound works on a relative neighborhood of a point x.
  let A (n : ℕ) : Set D := {x | Ball (full s) (T x) n}
  have cover : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨b, hb⟩ := h.ap (fun t => (x.2 t).fits) s
    exact mem_iUnion.mpr ⟨_, hb.mono (Nat.le_ceil b)⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun _ => (isClosed_ball ..).preimage hc) cover
  obtain ⟨U, hU, eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := A n))
  have hxU : ↑x ∈ U := show x ∈ Subtype.val ⁻¹' U from eq.symm ▸ hx

  -- Interpolate each test vector a little way from x, uniformly by compactness.
  let f (p : ℝ × CField I) := (1 - p.1) • x.val + p.1 • p.2
  have sub : ({0} : Set ℝ) ×ˢ D ⊆ f ⁻¹' U := by
    rintro ⟨a, y⟩ ⟨rfl : a = 0, _⟩
    simpa [f] using hxU
  obtain ⟨u, _, hu, _, hu0, hv, hu'⟩ :=
    generalized_tube_lemma isCompact_singleton dk (hU.preimage (by unfold f; fun_prop)) sub
  have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ u :=
    mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hu0 rfl))
  obtain ⟨a, ha, ha0, ha1⟩ :=
    (ev.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  refine ⟨|a⁻¹| * (n + |1 - a| * n), fun y hy => ?_⟩
  have mem : f (a, y) ∈ D := fun t => by
    have b := ((x.2 t).rsmul (1 - a)).add ((hy t).rsmul a)
    rwa [abs_of_nonneg (sub_nonneg.mpr ha1), abs_of_pos ha0, ← add_mul,
      sub_add_cancel, one_mul] at b
  have into : (⟨_, mem⟩ : D) ∈ interior (A n) := by
    rw [← eq]
    exact hu' (a := (a, y)) ⟨ha, hv hy⟩
  have b : Ball (full s) (T ((1 - a) • x.val + a • y)) n := (interior_subset into :)
  have c : Ball (full s) (T x) n := (interior_subset hx :)
  replace b := (b.sub (c.rsmul (1 - a))).rsmul a⁻¹
  rwa [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, add_sub_cancel_left,
    inv_smul_smul₀ ha0.ne'] at b

theorem maps_into (h : Rigid T) (s : ℝ) : ∃ t, MMaps (full t) (full s) T := by
  by_contra! hn
  have bad (n : ℕ) :
      ∃ x, FinSupp x ∧ Ball (full n) x 1 ∧ ¬ Ball (full s) (T x) n := by
    by_contra! no
    exact hn n (MBd.of_test (fun _ hx ux => no _ hx ux)).maps
  choose x hx ux high using bad
  -- But this sequence is bounded.
  have bdd (t : ℝ) : ∃ r, ∀ n, Ball (full t) (x n) r := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨c, hc⟩ := ((finite_lt_nat N).image (fun n => wnorm (full t) (x n))).bddAbove
    refine ⟨max c 1, fun n => ?_⟩
    rcases lt_or_ge n N with l | l
    · exact ((hx n).fits _).self.mono (le_max_of_le_left (hc (mem_image_of_mem _ l)))
    · exact ((ux n).wmono (full.mono (hN.le.trans (Nat.cast_le.mpr l)))).mono (le_max_right ..)
  choose r hr using bdd
  obtain ⟨c, hc⟩ := h.bounded r s
  exact high ⌈c⌉₊ ((hc _ (fun t => hr t _)).mono (Nat.le_ceil c))

theorem maps_from (h : Rigid T) (s : ℝ) : ∃ t, MMaps (full s) (full t) T := by
  obtain ⟨t, ht⟩ := h.dag.maps_into (-s)
  exact ⟨-t, by simpa using ht.dag⟩

end Rigid

/-! ## Moderate data -/

def MildC (x : CField I) : Prop := ∃ s, Fits (full s) x

theorem SwiftC.mild {x : CField I} (hx : SwiftC x) : MildC x := ⟨0, hx 0⟩

namespace MildC

variable {x y : CField I}

theorem of_one (hx : Fits 1 x) : MildC x := ⟨0, full.zero.symm ▸ hx⟩

@[charge_rule] theorem unit (i : CIdx × I) : MildC (unit i) := (SwiftC.unit i).mild

@[charge_rule] theorem zero : MildC (0 : CField I) := SwiftC.zero.mild

@[charge_rule] theorem add (hx : MildC x) (hy : MildC y) : MildC (x + y) :=
  let ⟨s, h⟩ := hx
  let ⟨t, k⟩ := hy
  ⟨min s t, (h.wmono (full.mono (min_le_left ..))).add
    (k.wmono (full.mono (min_le_right ..)))⟩

@[charge_rule] theorem neg (hx : MildC x) : MildC (-x) :=
  let ⟨s, h⟩ := hx; ⟨s, h.neg⟩

@[charge_rule] theorem sub (hx : MildC x) (hy : MildC y) : MildC (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

@[charge_rule] theorem smul (hx : MildC x) (c : ℂ) : MildC (c • x) :=
  let ⟨s, h⟩ := hx; ⟨s, h.smul c⟩

@[charge_rule] theorem rsmul (hx : MildC x) (c : ℝ) : MildC (c • x) :=
  let ⟨s, h⟩ := hx; ⟨s, h.rsmul c⟩

@[charge_rule] theorem sum {s : Finset α} {f : α → CField I}
    (hf : ∀ i ∈ s, MildC (f i)) : MildC (∑ i ∈ s, f i) :=
  Finset.sum_induction _ MildC (fun _ _ => add) zero hf

@[charge_rule] theorem bar (hx : MildC x) : MildC (barOp x) :=
  let ⟨s, h⟩ := hx; ⟨s, (bar_ball (radial_full _) h.self).fits⟩

end MildC

namespace Rigid

variable {T : COp I J} {A : COp J K} {x : CField I}

@[charge_rule] theorem ap_mild (h : Rigid T) (hx : MildC x) : MildC (T x) :=
  let ⟨s, hs⟩ := hx
  let ⟨t, ht⟩ := h.maps_from s
  ⟨t, ht.ap hs⟩

theorem law_mild (h : Rigid T) (hx : MildC x) {y} (hy : SwiftC y) :
    pair (T x) y = pair x (T† y) :=
  let ⟨s, hs⟩ := hx
  let ⟨_, ht⟩ := h.maps_from s
  ht.law hs (by rw [full.inv]; exact hy _)

theorem law'_mild (h : Rigid T) (hx : MildC x) {y} (hy : SwiftC y) :
    pair y (T x) = pair (T† y) x :=
  let ⟨s, hs⟩ := hx
  let ⟨_, ht⟩ := h.maps_from s
  ht.law' hs (by rw [full.inv]; exact hy _)

theorem mul_ap_mild (h : Rigid A) (k : Rigid T) (hx : MildC x) : (A ⊚ T) x = A (T x) :=
  let ⟨s, hs⟩ := hx
  let ⟨t, ht⟩ := k.maps_from s
  let ⟨_, hu⟩ := h.maps_from t
  hu.mul_ap ht hs

end Rigid

/-! ## Absolute convergence and symmetries -/

namespace Rigid

variable {T : COp I J} {A : COp J K}

theorem appOK_mild (h : Rigid T) {x} (hx : MildC x) : T.AppOK x := fun j => by
  obtain ⟨s, hs⟩ := hx
  have hj : Fits (full s)⁻¹ (T†.col j) := full.inv _ ▸ h.dag.col j (-s)
  simpa only [MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply] using
    (hj.hasSum_pair hs).summable

theorem appOK (h : Rigid T) {x} (hx : SwiftC x) : T.AppOK x := h.appOK_mild hx.mild

theorem compOK (h : Rigid A) (k : Rigid T) : A.CompOK T := fun i => h.appOK (k.col i)

variable [Base.SignedTheory]

/-- Transport rigidity by a conjugation symmetry preserving test fields. -/
theorem bars (h : Rigid T)
    {s : Signed (CIdx × I)} {t : Signed (CIdx × J)}
    (hs : ∀ {x}, SwiftC x → SwiftC (s.bar x)) (ht : ∀ {y}, SwiftC y → SwiftC (t.bar y)) :
    Rigid (s.bars t T) where
  ap {x} hx := by
    rw [← s.bar_bar x, s.bars_ap_bar t (h.appOK (hs hx))]
    exact ht (h.ap (hs hx))
  adj {y} hy := by
    rw [Signed.dag_bars, ← t.bar_bar y, t.bars_ap_bar s (h.dag.appOK (ht hy))]
    exact hs (h.adj (ht hy))
  law {x y} hx hy := by
    rw [Signed.dag_bars, ← s.bar_bar x, ← t.bar_bar y,
      s.bars_ap_bar t (h.appOK (hs hx)), t.bars_ap_bar s (h.dag.appOK (ht hy)),
      t.pair_bar_of_one (h.ap (hs hx)).fits_one (ht hy).fits_one,
      s.pair_bar_of_one (hs hx).fits_one (h.adj (ht hy)).fits_one,
      h.law (hs hx) (ht hy)]

@[charge_rule] theorem bar (h : Rigid T) : Rigid (barMat T) :=
  h.bars (fun hx => bar_signed _ ▸ hx.bar) (fun hy => bar_signed _ ▸ hy.bar)

end Rigid

section Swap

variable [Swap I] [Swap J]

private theorem full_cbar (s : ℝ) {x : CField I} (h : Fits (full s) x) :
    Fits (full s) (cbar x) := by
  have inv (i : CIdx × I) : full s (cbarSigned.idx i) = full s i :=
    barSigned_inv (radial_full _) i
  rw [cbar]
  exact (cbarSigned.bar_ball inv h.self).fits

@[charge_rule] theorem SwiftC.cbar {x : CField I} (h : SwiftC x) : SwiftC (cbar x) :=
  fun s => full_cbar s (h s)

@[charge_rule] theorem MildC.cbar {x : CField I} (h : MildC x) : MildC (cbar x) :=
  let ⟨s, hs⟩ := h; ⟨s, full_cbar s hs⟩

@[charge_rule] theorem Rigid.cbar [Base.SignedTheory] {T : COp I J} (h : Rigid T) :
    Rigid (cbarMat T) := by
  rw [cbarMat]
  apply h.bars <;> intro _ hx <;> rw [← RM.cbar] <;> exact hx.cbar

end Swap

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
