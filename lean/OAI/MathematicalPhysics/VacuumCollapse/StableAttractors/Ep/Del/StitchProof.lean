module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.StitchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLineJoinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRasterKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-!
# Stitching theorem for displacement wave assembly

Proof of the construction rules of `Stitch` (under assumptions; see
`Fifth.Delivery.Stitch` for the final generic theorem `stitch`).

The first part handles addition of flights, tiling, and upgrading to the
final equation in jets. The second handles stitching one shot (`Run.flight`),
given the long-solution contract. It uses a local join theorem
(`Wave.Window.join_jets`, `Wave.Window.join_sym`), after verifying
the Cauchy match in Eulerian coordinates.

## Equation tools

The linear operator on the wave is the acceleration-system operator: its
value is linear in the two-jet with moderate coefficients. Consequently:

* respects negligible differences of jets;
* commutes with sums;
* respects a cap (of a suitably wide exponent).

No support hypothesis on mailed terms is needed in the tiling rule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del

set_option autoImplicit false
noncomputable section

open scoped Accelerate FastAdditive

open ER Fifth

section Wave

abbrev Notes := Tape (Fin 4) (Ten ℝ) 2

def first : Notes →L[ℝ] (Option (Fin 4) → Ten ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun j := ER.lo (j ⟨[], by decide⟩) (fun i => j ⟨[i], by simp⟩)
    map_add' _ _ := funext fun k => by cases k <;> rfl
    map_smul' _ _ := funext fun k => by cases k <;> rfl
  }

def second (i k : Fin 4) : Notes →L[ℝ] Ten ℝ := .proj ⟨[i, k], by simp⟩

def hessian : Notes →L[ℝ] (Fin 3 → Fin 4 → Ten ℝ) :=
  .pi fun i => .pi fun k => (1/2 : ℝ) • (second i.succ k + second k i.succ)

open Wave.Cauchy in
def rhs : Wave.Coeff IdS →L[ℝ] Notes →L[ℝ] Ten ℝ :=
  (principal _).bilinearComp (.fst ..) hessian +
  (lower _ _).bilinearComp (.snd ..) first

/-- Frozen linearized operator as a function of the two-jet.
Time-time entry minus spatial/mixed principal and lower order RHS.
Use the symmetrized Hessian in the principal part (`Inp.slot`
convention), so we don't need regularity for this formula.
(The expression as time-time derivative minus `acc` in `lin_eqn`
below does ask for it.) -/
theorem lin_op {s : Frozen} {g f : TenF} {x : X 4}
    (ht : Temporal (unpack (g x))) :
    s.linF g f x = (second 0 0 - rhs (s.eWave g x)) (tape 2 f x) :=
  Inp.linF_eq_rhs (j := s.input g x) ht (δ := (0 : Frozen).input f x)
    (congrFun Frozen.data_zero x)

variable [Epoch]

abbrev lin [Cur] (v : Low) : TenF → TenF :=
  (frozen v.lf).linF (metric v.lf)
abbrev coeff [Cur] (v : Low) : Wave.LinearEq IdS :=
  (frozen v.lf).eWave (metric v.lf)

/-- Working assumptions for stitching. -/
class Port : Prop extends Ladder, Photo, ScreenKit where
  time : Ev (∀ b, printTime b ∈ Set.Ioo 0 (Δ-1))
  rim : Rims
  temp {v : ℋ Low} : Low.Good v → ∀ x : ℋ (X 4), (workV 35).has x →
    Ev (Temporal (unpack (metric v.lf x)))
  bounds {v : ℋ Low} : Low.Good v →
    (workV 35).Band 0 1 1 (coeff v)

variable [Port] {v : ℋ Low} {x : ℋ (X 4)} {f g : ℋ TenF}

theorem coeff_bd (hv : Low.Good v) (hx : (workV 35).has x) :
    K.Bd 1 (coeff v x) :=
  (Port.bounds hv).bd.of_val _ hx

theorem lin_eqn (hv : Low.Good v) (hx : (workV 35).has x)
    (hf : Ev (CAt 2 f x)) :
    Ev (lin v f x = pds [0, 0] f x - (coeff v x).acc f x) := by
  evt [Port.temp hv x hx, hf] with ht hf
  exact Frozen.linF_eq_acc _ ht hf

def opAt [Cur] (v : Low) (x : X 4) : Notes →L[ℝ] Ten ℝ :=
  second 0 0 - rhs (coeff v x)

theorem op_band (hv : Low.Good v) :
    (workV 35).Band 0 1 1 (opAt v) :=
  let h := (K.const_bd (second 0 0)).mono zero_le_one
  ((View.Band.const h).restrict View.of_sub_all).sub ((Port.bounds hv).map rhs)

theorem lin_opAt (hv : Low.Good v) (hx : (workV 35).has x) :
    Ev (∀ f, lin v f x = opAt v x (tape 2 f x)) :=
  (Port.temp hv x hx).mono fun ht _ => lin_op ht

theorem op_negl (hv : Low.Good v) (hx : (workV 35).has x)
    {j : ℋ Notes} (hj : ∀ w, K.Negl (j w)) :
    K.Negl (opAt v x j) := by
  have hb := (op_band hv).bd.of_val x hx
  exact fun b => (hb.clm_apply (.pi fun w => hj w (b-1))).mono (by linarith)

theorem lin_match (hv : Low.Good v) (hx : (workV 35).has x)
    (he : ∀ w, K.Negl (pds w f x - pds w g x)) :
    K.Negl (lin v f x - lin v g x) := by
  refine (op_negl hv hx (j := tape 2 f x - tape 2 g x)
    (fun w => he w.val)).congr ?_
  evt [lin_opAt hv hx] with h
  rw [map_sub, h, h]

theorem lin_hsum (hv : Low.Good v) (hx : (workV 35).has x)
    {ι : Type} {s : ℋ (Finset ι)} {f : ℋ (ι → TenF)}
    (hf : Ev (∀ i ∈ s, CAt 2 (f i) x)) :
    Ev (lin v (∑ i ∈ s, f i) x = ∑ i ∈ s, lin v (f i) x) := by
  evt [lin_opAt hv hx, hf] with op hf
  have h : tape 2 (∑ i ∈ s, f i) x = ∑ i ∈ s, tape 2 (f i) x := by
    funext w
    rw [Finset.sum_apply, Finset.sum_fn]
    exact pds_sum w.val (fun i hi => (hf i hi).lower (by exact_mod_cast w.property))
  simp only [op, h, map_sum]

/-! For `stitch_residual`, we want to upgrade the pointwise equation to jets by
regular-domain interpolation, so we also check that an arbitrary-order cap on
the displacement implies a cap on the resulting acceleration. -/

theorem to35 (hx : (workV 30).has x) : (workV 35).has x :=
  (Port.rim.work_sub (by norm_num : (30 : ℝ) ≤ 35) x hx).1

theorem lin_cap (hv : Low.Good v) {c : ℝ} (hc : 1 ≤ c)
    (hf : (workV 20).Cap c f) :
    (workV 20).Cap c (lin v f) := by
  have hJ : (workV 20).Cap c (tape 2 f) :=
    View.Cap.pi (a := fun w : TapeIdx (Fin 4) 2 => pds w.val f) fun w => hf.pds w.val
  have hO := ((op_band hv).cap.mono hc).restrict
    (Port.rim.work_sub (by norm_num : (20 : ℝ) ≤ 35))
  apply (hJ.apply hO).germ
  intro x hx
  have ht : Ev (∀ y ∈ work 35, Temporal (unpack (metric v.lf y))) :=
    Ev.forall_imp.mpr (Port.temp hv)
  change Ev (x ∈ work 20) at hx
  evt [hx, ht, Port.rim.work_interior (levN 20) (levN 35) (by norm_num)] with hx ht hi
  exact Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hi hx))
    (fun y hy => (lin_op (ht y hy)).symm)

theorem stitch_residual [RasterKit] {A : ℋ Album} {v : ℋ Low} {r : ℝ} {wave mail : ℋ TenF}
    (ha : Album.Valid A)
    (hv : Low.Good v)
    (hs : Shipment r A v wave mail)
    {d : ℝ} (hm : (workV 20).Cap d mail) :
    (workV 20).Null
      ((frozen v.lf).linF (metric v.lf) wave - raster A v + mail) := by
  -- Upgrade with no concern for the size of the joint cap.
  let c := max (max 1 d) (max eps0 p)
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left ..)
  have hcd : d ≤ c := le_max_of_le_left (le_max_right ..)
  have hce : eps0 ≤ c := le_max_of_le_right (le_max_left ..)
  have hcp : p ≤ c := le_max_of_le_right (le_max_right ..)
  have sub := Port.rim.work_sub (by norm_num : (20 : ℝ) ≤ 30)
  have he := lin_cap hv hc1 ((hs.light.band.cap.mono hce).restrict sub)
  have hr := (RasterKit.band ha hv).cap.mono hcp
  refine (Port.rim.work_reg (levEv 20)).null
    ((he.sub (hr.restrict View.of_sub_all)).add (hm.mono hcd)) ?_
  intro b
  apply View.bd_of.mpr
  intro x hx
  exact ((hs.eqn x (sub x hx).1) b).congr
    (Ev.all (sub_add_eq_add_sub _ _ _).symm)

theorem stitch_sum {ι : Type} [Fintype ι] {r : ℝ}
    {A : ℋ (ι → Album)} {v : ℋ Low} {i : ℋ ℤ}
    {wave mail : ℋ (ι → TenF)}
    (hv : Low.Good v)
    (h : ∀ j : ι, Flight r (A j) v i (wave j) (mail j)) :
    Flight r (∑ j, A j) v i (∑ j, wave j) (∑ j, mail j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.sum_fn (α := X 4)]
    exact ⟨View.Band.sum _ (fun j _ => (h j).light.band),
      View.Band.sum _ (fun j _ => (h j).light.sup)⟩
  · intro x hx hfar
    simp only [Finset.sum_apply]
    exact .fsum fun j => (h j).by_epoch _ hx hfar
  · intro x hx
    have he := lin_hsum hv (to35 hx) (s := Finset.univ) (f := wave)
      (Ev.forall_finite.mpr fun j => ((h j).light.band.uc x hx 2 le_top).mono fun hf _ => hf)
    refine (Scale.Negl.fsum (fun j => (h j).eqn x hx)).congr ?_
    evt [he]
    unfold lin at he
    simp only [he, rasterAt_sum, Finset.sum_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-! ### Tiling

The jet of the tiled wave is a tile of jets in powers.
Indeed both match a common *unweighted* sum; see `tile_pds`, `tile_eq`
in `Fifth.Tile`. Thus `lin` also commutes with tiling in powers.
We keep the weighted sum to combine the equations, giving `stitch_tile`.
-/

theorem by_epoch_pds {c : ℝ} {i : ℋ ℤ}
    (hc : (workV 30).Cap c f) (h : ByEpoch (workV 30) i f)
    (w : List (Fin 4)) : ByEpoch (workV 30) i (pds w f) := by
  intro x hx hfar
  refine (Port.rim.work_reg (levEv 30)).local_negl 1 hc hx ?_ w
  intro y hy hyx
  apply h _ hy
  intro hnear
  have hd : ordinary.Dom (y 0 - x 0) (Real.log K.val) :=
    .of_le (((hyx.coord 0).ev_lt K.log_mag.lo (by norm_num)).mono le_of_lt)
  apply hfar
  simpa only [sub_sub_sub_cancel_left] using hnear.sub hd

variable {wave : ℋ (ℤ → TenF)} {c r : ℝ}

theorem tile_tape
    (hc : ∀ i : ℋ ℤ, (workV 30).Band 0 c r (wave i))
    (h : ∀ i : ℋ ℤ, ByEpoch (workV 30) i (wave i))
    (hx : (workV 30).has x) (w : List (Fin 4)) :
    K.Negl (pds w (tile wave) x - tile (fun i => pds w (wave i)) x) := by
  have hs := tile_pds (d := workV 30) (Port.rim.work_reg (levEv 30)) hc h hx w
  have ht := tile_eq (f := fun i => pds w (wave i)) (d := workV 30)
    (fun i => by_epoch_pds (hc i).cap (h i) w) hx
  exact (hs.sub ht).congr (by evt []; rw [sub_sub_sub_cancel_right])

theorem lin_tile (hv : Low.Good v)
    (hc : ∀ i : ℋ ℤ, (workV 30).Band 0 c r (wave i))
    (h : ∀ i : ℋ ℤ, ByEpoch (workV 30) i (wave i))
    (hx : (workV 30).has x) :
    K.Negl (lin v (tile wave) x - tile (fun i => lin v (wave i)) x) := by
  let j : ℋ Notes := tape 2 (tile wave) x - tile (fun i => tape 2 (wave i)) x
  have hj (w : TapeIdx (Fin 4) 2) : K.Negl (j w) := by
    simp only [j, Pi.sub_apply, tile, Finset.sum_apply, Pi.smul_apply]
    exact tile_tape hc h hx w.val
  apply (op_negl hv (to35 hx) (j := j) hj).congr
  evt [lin_opAt hv (to35 hx)] with hi
  dsimp only [j]
  rw [hi, map_sub]
  simp only [tile, map_sum, map_smul, hi]

omit [Port] in
theorem negl_tile (h : ∀ i : ℋ ℤ, K.Negl (wave i x)) :
    K.Negl (tile wave x) := by
  apply Scale.Negl.hsum (tiles_card _).modt
  exact fun i _ => ((tileWeight_band (mark i)).bd.all_val x).modt.smul_negl (h i)

theorem stitch_tile {A : ℋ Album} {v : ℋ Low} {r : ℝ}
    {wave mail : ℋ (ℤ → TenF)}
    (hv : Low.Good v)
    (h : ∀ i : ℋ ℤ, Flight r A v i (wave i) (mail i)) :
    Shipment r A v (tile wave) (tile mail) := by
  refine ⟨⟨tile_band (fun i => (h i).light.band),
    tile_band (fun i => (h i).light.sup)⟩, ?_⟩
  intro x hx
  have he := lin_tile hv (wave := wave) (fun i => (h i).light.sup) (fun i => (h i).by_epoch) hx
  have hs := negl_tile (x := x) (wave :=
    (fun i => lin v (wave i)) + mail - rasterAt A v)
    (fun i => (h i).eqn _ hx)
  refine (he.add hs).congr ?_
  evt []
  rw [tile_sub, tile_add, Pi.sub_apply, Pi.add_apply, ← add_sub_assoc, ← add_assoc,
    sub_add_cancel]
  rfl

end Wave

/-! ## Cauchy-data calculus

A tensor pullback transports a negligible jet, by ordinary symbol calculus;
we use it just for first jets. And negligible values along a short backwards
coordinate ray give a negligible partial, by capping and interpolating on
that ray.
-/

section Transport
variable {K : Scale} {c : ℝ} {x : ℋ (X 4)} {φ : ℋ (X 4 → X 4)}
variable {u : ℋ TenF} {k : ℕ∞} {a : ℋ ℝ}

theorem sym_pull (hφ : K.Wander c (-c) φ x)
    (hu : K.g.Sym k u (φ x) (fun _ => K.val ^ c) a) :
    K.g.Sym k (pullTen φ u) x (fun _ => K.val ^ c) a := by
  have hj := hφ.along_jac_iso (l := k) le_top
  simp only [← fun [Cur] => Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero] at hj
  have hc := hu.comp (hφ.kfits.lower le_top)
  exact (hc.along_unpack.pull_bounded hj).along_pack

theorem jets_pull (hφ : K.Wander c (-c) φ x)
    (hu : UCAt k u (φ x))
    (h : ∀ w : List (Fin 4), (w.length : ℕ∞) ≤ k → K.Negl (pds w u (φ x)))
    (w : List (Fin 4)) (hw : (w.length : ℕ∞) ≤ k) :
    K.Negl (pds w (pullTen φ u) x) := by
  intro b
  let d := b - c * w.length
  have weight (w : List (Fin 4)) : K.Mag (d + c * w.length)
      (K.val ^ d * (w.map (fun _ => K.val ^ c)).prod) := by
    simpa using (K.pow_mag d).mul ((K.pow_mag c).pow w.length)
  have hs : K.g.Sym k u (φ x) (fun _ => K.val ^ c) (K.val ^ d) :=
    ⟨hu, fun w hw _ => (h w hw _).dom_of_lo (weight w).lo⟩
  exact (Scale.of_dom_bd ((sym_pull hφ hs).bound w hw) (weight w).bd).mono
    (sub_add_cancel ..).le

theorem backwards : (View.of K (Set.Iic (0 : ℝ))).Reg 1 := by
  intro y (hy : Ev (y ≤ 0))
  refine ⟨-1, 1, K.const_bd _, Ev.all zero_lt_one, (K.const_mag one_ne_zero).lo,
    fun z hz _ _ s _ hs => ⟨?_, .refl⟩⟩
  change Ev (y + s • z ≤ 0)
  evt [hy, hz, hs]
  rw [Real.dist_eq, abs_le] at hz
  exact add_nonpos hy (mul_nonpos_of_nonneg_of_nonpos hs (by linarith only [hz.2]))

/-- Vanishing on a backwards ray determines the partial. -/
theorem pd_vanish {i : Fin 4} {b : ℝ}
    (h : ∀ y : ℋ (X 4), K.Bd (-1) (y-x) → Ev (∃ t : ℝ, t ≤ 0 ∧ y = x + t • axis (X 4) i) →
      K.Sym 1 b u y ∧ K.Negl (u y)) :
    K.Negl (u x) ∧ K.Negl (pd i u x) := by
  let J := (View.of K (Set.Iic (0 : ℝ))).restrict fun t => K.Bd (-1) (t-0)
  have hr : J.Reg 1 := max_self (1 : ℝ) ▸ backwards.restrict_bd 0 1
  let y : ℋ (ℝ → X 4) := fun t => x + t • axis (X 4) i
  have test (t : ℋ ℝ) (ht : J.has t) : K.Sym 1 b u (y t) ∧ K.Negl (u (y t)) := by
    refine h _ ?_ (ht.1.mono fun hp => ⟨t, hp, rfl⟩)
    simpa [y] using ht.2.smul (K.const_bd (axis (X 4) i))
  have hb : J.bare.Band 0 1 b (u ∘ y) := by
    refine (View.band_zero_bare zero_le_one).mpr fun t ht => ?_
    have hy : K.Wander 1 (-1) y t :=
      (Gauge.Drift.const x).add ((Gauge.Drift.kid t).clm (.toSpanSingleton ℝ _))
    exact hy.kthen (test t ht).1
  obtain ⟨hx, hv⟩ := h x (by simp only [sub_self]; exact .zero)
    (Ev.all ⟨0, le_rfl, by simp⟩)
  refine ⟨hv, ?_⟩
  have hz : J.has 0 :=
    ⟨Ev.all (show (0 : ℝ) ≤ 0 from le_rfl), by simp only [sub_self]; exact .zero⟩
  exact (hr.local_negl 1 hb.cap hz (fun t ht _ => (test t ht).2) [()]).congr
    ((hx.uc.diff le_top).mono fun h => h.lineDeriv_eq_fderiv)

/-- On a slice in φ-coordinates: negligible pulled data give negligible data
in original coordinates. Interpolate on the slice for the remaining entries
of the first jet; pull it back. -/
theorem cauchy_pull {ψ : ℋ (X 4 → X 4)} {b : ℝ}
    (hφ : ∀ y : ℋ (X 4), K.Wander 1 (-1) φ y)
    (hψ : ∀ p : ℋ (X 4), K.Wander 1 (-1) ψ p)
    (hid : Ev (φ ∘ ψ = id))
    (hx : Ev (ψ x 0 = 0))
    (h : ∀ y : ℋ (X 4), Ev (y 0 = 0) → K.Bd (-1) (y - ψ x) →
      K.Sym 1 b u (φ y) ∧ K.Negl (pullTen φ u y) ∧ K.Negl (pd 0 (pullTen φ u) y)) :
    K.Negl (u x) ∧ K.Negl (pd 0 u x) := by
  obtain ⟨hr, hv, hp⟩ := h _ hx (by simp only [sub_self]; exact .zero)
  have hd (i : Fin 4) : K.Negl (pd i (pullTen φ u) (ψ x)) := by
    rcases eq_or_ne i 0 with rfl | hne
    · exact hp
    refine (pd_vanish (b := b) ?_).2
    intro y hb hy
    have hs : Ev (y 0 = 0) := by
      evt [hx, hy]
      obtain ⟨t, _, he⟩ := hy
      simp [he, hx, Ne.symm hne]
    obtain ⟨hr', hv', -⟩ := h _ hs hb
    exact ⟨sym_pull (hφ _) hr', hv'⟩
  have he : Ev (pullTen ψ (pullTen φ u) = u) := by
    have h1 : Ev (∀ x, DifferentiableAt ℝ ψ x) :=
      Ev.forall_iff.mpr fun p => (hψ p).uc.diff le_top
    have h2 : Ev (∀ y, DifferentiableAt ℝ φ y) :=
      Ev.forall_iff.mpr fun y => (hφ y).uc.diff le_top
    evt [hid, h1, h2]
    funext z
    rw [← pullTen_comp (h2 (ψ z)) (h1 z), hid, pullTen_id]
  have hr' : UCAt 1 (pullTen φ u) (ψ x) := (sym_pull (hφ _) hr).uc.lower le_top
  have hj (w : List (Fin 4)) (hw : (w.length : ℕ∞) ≤ 1) : K.Negl (pds w u x) := by
    refine (jets_pull (hψ _) hr' ?_ w hw).congr (by evt [he]; rw [he])
    rintro (_|⟨i, _|⟨j, w⟩⟩) hw
    · exact hv
    · exact hd i
    · have : w.length+2 ≤ 1 := by exact_mod_cast hw
      omega
  exact ⟨hj [] (by decide), hj [0] (by decide)⟩

end Transport

/-! ## The short wave

Transfer properties from the screen prescription. Besides size and
support we need sync, including macro causality: short waves either vanish in powers
at the test point, or we are already late enough for the sync
hypothesis to cover print (see `short_sync`).
-/

open Filter Topology
variable [Epoch]

section Sprig
open scoped Price
local macro "rate" : tactic =>
  `(tactic| (have : StableAttractors.Ladder := inferInstance; price only))

variable [Port] {a : ℋ Aim} {c : Tint} {p : ℋ Song} {v : ℋ Low} {i : ℋ ℤ}
  {x : ℋ (X 4)}

theorem wanders_from (c : Tint) (i : ℋ ℤ) (y : ℋ (X 4)) :
    K.Wander 1 (-1) (fromPrint c.sender i) y :=
  (Photo.from_reg _ _ _).kpay (by rate) (by simp)

theorem wanders_to (c : Tint) (i : ℋ ℤ) (y : ℋ (X 4)) :
    K.Wander 1 (-1) (toPrint c.sender i) y :=
  (Photo.to_reg _ _ _).kpay (by rate) (by simp)

theorem print_diff (c : Tint) (i : ℋ ℤ) {y : ℋ (X 4)} (h : K.Bd (-1) (x-y)) :
    K.Bd (-1) (toPrint c.sender i x - toPrint c.sender i y) :=
  (h.wander_lip fun z _ => wanders_to c i z).mono (by simp)

theorem print_world {y : ℋ (X 4)} (hy : K.Bd (-0.8*l) y) (ht : Ev (y 0 = 0)) :
    (after c i).has (fromPrint c.sender i y) := by
  refine has_after ((Port.rim.work_sub (by norm_num : (1 : ℝ) ≤ 35) _ ?_).1) ?_
  · exact (Photo.world _ _ hy).2.2.1.mono (fun h => h i)
  · evt [Photo.data, ht] with h ht
    rw [h.from_time, ht, zero_add]
    exact le_rfl

theorem x_cost (c : Tint) :
    3*z ≤ c.x ∧ c.x ≤ eps0 := by
  cases c <;> simp only [Tint.x] <;> rate

omit [Port] in
theorem fee_negl {t : ℋ (Ten ℝ)} (c : Tint) (h : K.Negl t) :
    K.Negl (fee c • t) :=
  (K.pow_mag (-c.price)).bd.modt.smul_negl h

theorem short_near (ha : Aim.Valid a c) (hp : Song.Valid p a c) (hv : Low.Good v)
    (h : ¬K.Negl (short a c p v i x)) :
    K.Bd (-0.8*l) (toPrint c.sender i x) :=
  (((ScreenKit.report ha).data hp hv i).support x (fun h' => h (fee_negl c h'))).mono (by rate)

theorem near_time (h : K.Bd (-0.8*l) (toPrint c.sender i x)) :
    Ev (|x 0 - mark i| ≤ Δ) := by
  have ht := h.coord 0 0 (by rate)
  evt [Photo.data, Port.time, ht] with h hp ht
  rw [h.to_time, Real.rpow_zero] at ht
  price only [ht, hp c.sender]

theorem short_sync (ha : Aim.Valid a c) (hp : Song.Valid p a c)
    {v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (hs : Low.Sync τ v v')
    (ht : τ.has (x 0)) :
    K.Negl (short a c p v i x - short a c p v' (i+τ.epochs) (x+τ.offset)) := by
  by_cases h : K.Bd (-0.8*l) (toPrint c.sender i x)
  · have hi : τ.has (mark i) := ht.of_le Δ (by evt [near_time h] with h; price only [h])
    exact (fee_negl c ((ScreenKit.report ha).disp_sync hp hv hv' hs.1
      (fun _ => hs.2) hi x)).congr (Ev.all (smul_sub ..))
  apply Scale.Negl.sub
  · exact of_not_not (fun h' => h (short_near ha hp hv h'))
  · exact of_not_not (fun h' => h ((short_near ha hp hv' h').congr
      (Photo.data.mono fun h => h.to_shift ..)))

theorem short_reg (ha : Aim.Valid a c) (hp : Song.Valid p a c) (hv : Low.Good v)
    (i : ℋ ℤ) (x : ℋ (X 4)) :
    K.Sym c.x (-c.price + 10000) (short a c p v i) x :=
  (Gauge.Sym.kconst (K.pow_mag (-c.price)).bd).ksmul
    (((ScreenKit.report ha).data hp hv i).reg x)

theorem light_of_reg {d : View K (X 4)} {f : ℋ TenF} {r : ℝ} (hr : 1e5 ≤ r)
    (h : ∀ x : ℋ (X 4), d.has x → K.Sym c.x (-c.price + 10000) f x) :
    Light d.bare r f := by
  obtain ⟨lo, hi⟩ := x_cost c
  have hx : 0 ≤ c.x := le_trans (by rate) lo
  have hs : (root : ℝ) ≤ s := by price only [s_close]
  have b := (View.band_zero_bare hx).mpr h
  have : Ladder := inferInstance
  exact ⟨((b.trade root).widen hi).grow (by price only [hs, hx, hr]),
    (b.widen hi).grow (by price only [lo, hr])⟩

/-! ## Stitching -/

/-- A run of both waves from the same launch. -/
structure Run (a : ℋ Aim) (c : Tint) (p : ℋ Song) (v : ℋ Low) (i : ℋ ℤ)
    (long mail : ℋ TenF) (r : ℝ) : Prop where
  aim : Aim.Valid a c
  song : Song.Valid p a c
  low : Low.Good v
  tube : Long r a c p v i long mail

namespace Run

variable {long mail : ℋ TenF} {r : ℝ} (h : Run a c p v i long mail r)

local notation "F" => short a c p v i
abbrev loss (c : Tint) (r : ℝ) : ℝ := max (-c.price + 10000) r

theorem x_le (c : Tint) : c.x ≤ 1 := (x_cost c).2.trans (by rate)

include h

theorem fast (x : ℋ (X 4)) : K.Sym 1 (loss c r) F x :=
  ((short_reg h.aim h.song h.low i x).kcost (x_le c)).kmono (le_max_left ..)

theorem slow (hx : (after c i).has x) : K.Sym 1 (loss c r) long x :=
  ((View.Band.bare_sym (d := after c i) h.tube.light.band (by rate) x hx).kcost
    (by rate)).kmono (le_max_right ..)

/-! ### Cauchy match

Near print ("in film"), both waves agree with the screen data in aligned coordinates.
Away, both vanish on and slightly before the slice. -/

theorem film {y : ℋ (X 4)} (hy : K.Bd (-0.8*l) y) (ht : Ev (y 0 = 0)) :
    K.Sym 1 (loss c r) (F - long) (fromPrint c.sender i y) ∧
    K.Negl (pullTen (fromPrint c.sender i) (F - long) y) ∧
    K.Negl (pd 0 (pullTen (fromPrint c.sender i) (F - long)) y) := by
  have hl := h.slow (print_world hy ht)
  have hf := h.fast (fromPrint c.sender i y)
  have data := (ScreenKit.report h.aim).data h.song h.low i
  have ey : Ev (X.cons 0 y.tail = y) := by evt [ht]; rw [← ht, X.cons_tail]
  refine ⟨hf.sub hl, ?_, ?_⟩
  · refine ((fee_negl c (data.val _ hy.tail)).sub (h.tube.val _ hy.tail)).congr ?_
    evt [ey]
    rw [smul_sub, sub_sub_sub_cancel_right, ey, pullTen_sub, short, pullTen_smul]
    rfl
  · have hφ := wanders_from c i y
    have h₀ := (sym_pull hφ ((data.reg _).kcost (x_le c))).uc
    have h₁ := (sym_pull hφ hf).uc
    have h₂ := (sym_pull hφ hl).uc
    refine ((fee_negl c (data.vel _ hy.tail)).sub (h.tube.vel _ hy.tail)).congr ?_
    evt [ey, h₀.diff le_top, h₁.diff le_top, h₂.diff le_top] with ey h₀ h₁ h₂
    rw [smul_sub, sub_sub_sub_cancel_right, ey, pullTen_sub]
    refine Eq.trans ?_ (pd_sub _ h₁ h₂).symm
    rw [short, pullTen_smul]
    congr 1
    symm
    simpa using! pd_smul 0 (differentiableAt_const (fee c)) h₀

theorem in_film (ht : Ev (x 0 = atSlice c i)) (hx : K.Bd (-0.8*l) (toPrint c.sender i x)) :
    K.Negl ((F - long) x) ∧ K.Negl (pd 0 (F - long) x) := by
  refine cauchy_pull (b := loss c r) (wanders_from c i) (wanders_to c i)
    (Photo.data.mono fun hh => funext (hh.from_to _ _)) ?_ ?_
  · evt [ht, Photo.data] with ht hh
    rw [hh.to_time, ht, atSlice, sub_self]
  · intro y h0 hy
    exact h.film (((hy.mono (by rate)).add hx).congr (Ev.all (sub_add_cancel ..))) h0

theorem outside_film (hx : (after c i).has x) (ht : Ev (x 0 ≤ atSlice c i))
    (hfar : ¬K.Bd (-0.8*l) (toPrint c.sender i x)) :
    K.Negl ((F - long) x) :=
  Scale.Negl.sub
    (of_not_not fun hn => hfar (short_near h.aim h.song h.low hn))
    (of_not_not fun hn => hfar (h.tube.near _ hx ht hn))

theorem cauchy (ht : Ev (x 0 = atSlice c i))
    (hd : ∀ y : ℋ (X 4), K.Bd (-1) (y-x) → (after c i).has y) :
    K.Negl ((F - long) x) ∧ K.Negl (pd 0 (F - long) x) := by
  by_cases hh : K.Bd (-0.8*l) (toPrint c.sender i x)
  · exact h.in_film ht hh
  -- Outside the print film. Both vanish even slightly before the slice.
  refine pd_vanish (b := loss c r) ?_
  intro y hy hxy
  have ha := hd y hy
  have hp : Ev (y 0 ≤ atSlice c i) := by
    evt [ht, hxy]
    obtain ⟨t, ht', he⟩ := hxy
    simp [he, ht, ht']
  refine ⟨(h.fast y).sub (h.slow ha), h.outside_film ha hp fun hy' => hh ?_⟩
  exact (hy'.sub ((print_diff c i hy).mono (by rate))).congr (Ev.all (sub_sub_cancel ..))

/-! ### Building the window

In the overlap before (and through) the slice the waves also solve
the same equation in powers. So in any small box lying in the
continuation region, centered on the slice, we have a `Window`.
-/

theorem short_eqn (hx : (workV 35).has x) (ht : Ev (x 0 ≤ atSlice c i)) :
    K.Negl (lin v F x + mail x - rasterAt (a.album p) v i x) :=
  ((ScreenKit.equation h.aim h.song h.low i _ hx ht).add
    (h.tube.mail_past _ hx ht)).congr (Ev.all (sub_add_eq_add_sub ..))

theorem long_eqn (hx : (after c i).has x) :
    K.Negl (lin v long x + mail x - rasterAt (a.album p) v i x) :=
  (h.tube.eqn _ hx).sub (ScreenKit.future h.aim h.song h.low i _ hx.1 hx.2)

theorem window (o : ℋ (X 4)) (hs : Ev (o 0 = atSlice c i))
    (ha : ∀ x : ℋ (X 4), K.Bd (-1) (x-o) → (after c i).has x) :
    Wave.Window K o (coeff v) F long := by
  constructor
  · exact fun x hx _ => coeff_bd h.low (ha x hx).1
  · exact ⟨(loss c r), fun x hx _ => ⟨h.fast x, h.slow (ha x hx)⟩⟩
  · intro x hx ht
    have ht' : Ev (x 0 ≤ atSlice c i) := by evt [ht, hs]; exact ht.trans hs.le
    have hx' := ha x hx
    refine ((h.short_eqn hx'.1 ht').sub (h.long_eqn hx')).congr ?_
    evt [lin_eqn h.low hx'.1 ((h.fast x).uc 2 le_top),
         lin_eqn h.low hx'.1 ((h.slow hx').uc 2 le_top)] with e₁ e₂
    rw [e₁, e₂, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
  · intro x hx ht
    have ht' : Ev (x 0 = atSlice c i) := by evt [ht, hs]; exact ht.trans hs
    obtain ⟨hv, hp⟩ := h.cauchy ht' fun y hy =>
      ha y (by simpa using hy.add hx)
    refine ⟨hv, hp.congr ?_⟩
    evt [(h.fast x).uc.diff le_top, (h.slow (ha x hx)).uc.diff le_top] with h₁ h₂
    exact pd_sub _ h₁ h₂

omit h [Port] in
theorem recent (he : ¬ Ev ((x 0 - atSlice c i) * K.val ^ 4 < -2)) :
    Ev (-K.val ^ (-1 : ℝ) ≤ x 0 - atSlice c i) := by
  have hk : Ev (2 ≤ K.val) := K.tendsto.eventually (eventually_ge_atTop _)
  evt [Ev.not_iff.mpr he, hk] with he hk
  rw [Real.rpow_neg K.pos.le, Real.rpow_one]
  apply le_of_mul_le_mul_right _ (pow_pos K.pos 4)
  refine le_trans ?_ (le_of_not_gt he)
  rw [neg_mul, pow_succ' _ 3, inv_mul_cancel_left₀ K.pos.ne']
  price only [hk]

/-- Window criterion for the transition zone. If the splice cutoff may
matter at `x` (through the slice), center a box on the slice by changing
`x`'s time coordinate.
Keep `snap 0` for fast center inference in `Wave.Window` lemmas. -/
theorem underway (hx : (workV 30).has x) (ht : Ev (x 0 ≤ atSlice c i)) :
    let snap : ℋ (X 4) := X.cons (atSlice c i) x.tail
    ¬ Ev ((x 0 - snap 0) * K.val ^ 4 < -2) →
      Wave.Window K snap (coeff v) F long ∧ K.Bd (-1) (x - snap) := by
  intro snap he
  have hb : K.Bd (-1) (x 0 - atSlice c i) := by
    refine .of_dom (.of_le ?_)
    evt [recent he, ht] with he ht
    exact le_trans (abs_le.mpr ⟨he, (sub_nonpos.mpr ht).trans
      (Real.rpow_nonneg K.pos.le _)⟩) (le_abs_self _)
  have hd : K.Bd (-1) (x - snap) :=
    (hb.cons .zero).congr
      (by evt []; apply X.ext_tail <;> simp [snap])
  refine ⟨h.window _ (Ev.all rfl) fun y hy => ?_, hd⟩
  refine ⟨Port.rim.work_near (levN 30) (levN 35) (by norm_num) hx
    ((hy.sub hd).congr (Ev.all (sub_sub_sub_cancel_right ..))) (by norm_num), ?_⟩
  evt [(hy.coord 0) (-0.9) (by norm_num)] with hy
  simp only [snap, Pi.sub_apply, X.cons_zero, Real.norm_eq_abs, abs_le] at hy
  linarith only [hy.1]

/-! ### The spliced wave

Still in the past of the slice the splice only changes the short wave
negligibly through derivatives by the window matching theorem. From the slice
on it's exactly the long wave (even as a germ).
-/

local notation "S" => shot a c p v i long

theorem early (hx : (workV 30).has x) (ht : Ev (x 0 ≤ atSlice c i)) (w : List (Fin 4)) :
    K.Negl (pds w S x - pds w F x) :=
  Wave.Window.join_jets (h.underway hx ht) ht _

omit h [Port] in
theorem late (ht : Ev (atSlice c i ≤ x 0)) :
    Ev (S =ᶠ[𝓝 x] long) :=
  ht.mono fun ht => K.join_late _ _
    ((by norm_num : (-1 : ℝ) < 0).trans_le (mul_nonneg (sub_nonneg.mpr ht) (by positivity)))

omit h [Port] in
theorem split (c : Tint) (i : ℋ ℤ) (x : ℋ (X 4)) :
    Ev (x 0 ≤ atSlice c i) ∨ Ev (atSlice c i ≤ x 0) :=
  Ev.or_iff.mp (Ev.all (le_total ..))

theorem light (hr : 1e5 ≤ r) : Light (workV 30) r S := by
  let d := (workV 30).restrict fun x => Ev (x 0 ≤ atSlice c i)
  have hp : Light d.bare r S := light_of_reg hr fun x hx =>
    Wave.Window.join_sym (h.underway hx.1 hx.2) hx.2 (short_reg h.aim h.song h.low i x)
  have unify {n : ℕ} {b : ℝ} (hp : d.bare.Band n eps0 b S)
      (hf : (after c i).Band n eps0 b long) : (workV 30).Band n eps0 b S := by
    intro m x hx
    rcases split c i x with ht | ht
    · exact hp m x ⟨hx, ht⟩
    · exact (hf m x (has_after (to35 hx) ht)).congr (late ht)
  exact ⟨unify hp.band h.tube.light.band, unify hp.sup h.tube.light.sup⟩

theorem detect (hx : (workV 30).has x) (hn : ¬ K.Negl (S x)) :
    K.Bd (-0.8*l) (toPrint c.sender i x) ∨ (after c i).has x ∧ ¬ K.Negl (long x) := by
  rcases split c i x with ht | ht
  · have e : K.Negl (S x - F x) := h.early hx ht []
    left
    exact short_near h.aim h.song h.low fun hf =>
      hn ((e.add hf).congr (Ev.all (sub_add_cancel ..)))
  · right
    exact ⟨has_after (to35 hx) ht, fun hl =>
      hn (hl.congr ((late ht).mono fun h => h.self_of_nhds.symm))⟩

theorem by_epoch : ByEpoch (workV 30) i S := by
  intro x hx hfar
  by_contra hn
  rcases h.detect hx hn with hg | ⟨ha, hl⟩
  · apply hfar
    apply Gauge.Dom.of_le
    have ht := near_time hg
    have hl : Ev (Δ ≤ Real.log K.val) := K.log_tendsto.eventually (eventually_ge_atTop _)
    evt [ht, hl]
    exact le_trans (ht.trans hl) (le_abs_self _)
  · exact hl (h.tube.by_epoch x ha hfar)

theorem flight (hr : 1e5 ≤ r) : Flight r (a.album p) v i S mail := by
  refine ⟨h.light hr, h.by_epoch, ?_⟩
  intro x hx
  have transfer (u : ℋ TenF)
      (he : K.Negl (lin v u x + mail x - rasterAt (a.album p) v i x))
      (hs : ∀ w, K.Negl (pds w S x - pds w u x)) :
      K.Negl (lin v S x + mail x - rasterAt (a.album p) v i x) :=
    ((lin_match h.low (to35 hx) hs).add he).congr (by evt []; abel)
  rcases split c i x with ht | ht
  · exact transfer F (h.short_eqn (to35 hx) ht) (h.early hx ht)
  · have ha := has_after (to35 hx) ht
    exact transfer long (h.long_eqn ha) fun w =>
      Scale.Negl.zero.congr ((late ht).mono fun h => (sub_eq_zero.mpr (pds_congr w h)).symm)

end Run

/-! ### Plot and sync -/

omit [Port] in
theorem cut_bd (c : Tint) (i : ℋ ℤ) (x : ℋ (X 4)) : K.Bd 0 (K.joinCut (atSlice c i) (x 0)) := by
  refine .of_dom (.of_le ?_)
  evt []
  rw [Real.rpow_zero, abs_one, Real.norm_eq_abs,
    Scale.joinCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem cut_split (c : Tint) (i : ℋ ℤ) (hx : (workV 30).has x) :
    Ev (K.joinCut (atSlice c i) (x 0) = 0) ∨ (after c i).has x := by
  by_cases he : Ev ((x 0 - atSlice c i) * K.val ^ 4 < -2)
  · exact .inl (he.mono fun h => Real.smoothTransition.zero_of_nonpos (by linarith only [h]))
  · refine .inr ⟨to35 hx, ?_⟩
    evt [Run.recent he] with h
    linarith only [h, Real.rpow_le_rpow_of_exponent_le K.one_lt.le
      (by norm_num : (-1 : ℝ) ≤ -0.9)]

theorem stitch_plot {a : ℋ Aim} {c : Tint} {p : ℋ Song}
    (ha : Aim.Valid a c) (hp : Song.Valid p a c)
    {v : ℋ (ℝ → Low)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t))
    (hpv : Low.Plots .arc v)
    {i : ℋ ℤ} {long : ℋ (ℝ → TenF)} (h : (after c i).Plot .arc long) :
    (workV 30).Plot .arc (fun t => shot a c p (v t) i (long t)) := by
  intro x hx
  have hf : K.Plot .arc (fun t => short a c p (v t) i x) :=
    (Scale.Plot.const_bd (K.pow_mag (-c.price)).bd).smul
      ((ScreenKit.report ha).disp_plot hp hv hpv i x)
  rcases cut_split c i hx with hz | hs
  · exact hf.congr (fun _ _ => by evt [hz]; rw [shot, Scale.join, hz, zero_smul, add_zero])
  · exact hf.add ((Scale.Plot.const_bd (cut_bd c i x)).smul ((h x hs).sub hf))

theorem stitch_sync {a : ℋ Aim} {c : Tint} {p : ℋ Song}
    (ha : Aim.Valid a c) (hp : Song.Valid p a c)
    {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (hs : Low.Sync τ v v')
    {i : ℋ ℤ} {long long' : ℋ TenF} (h : τ.Agrees (after c i) long long') :
    τ.Agrees (workV 30) (shot a c p v i long)
      (shot a c p v' (i + τ.epochs) long') := by
  intro x hx ht
  have e : Ev (K.joinCut (atSlice c (i + τ.epochs)) ((x + τ.offset) 0) =
      K.joinCut (atSlice c i) (x 0)) := by
    evt []
    simp only [RefTime.offset, RefTime.seconds, Scale.joinCut, Pi.add_apply, X.cons_zero,
      atSlice, mark_add, ← add_assoc, add_sub_add_right_eq_sub]
  have hf := short_sync (i := i) ha hp hv hv' hs ht
  rcases cut_split c i hx with hz | ha
  · apply hf.congr
    evt [e, hz]
    simp only [shot, Scale.join, e, hz, zero_smul, add_zero]
  · refine (hf.add ((cut_bd c i x).modt.smul_negl ((h x ha ht).sub hf))).congr ?_
    evt [e]
    rw [shot, shot, Scale.join, Scale.join, e, sub_sub_sub_comm, smul_sub, sub_add_sub_comm]

/-! ## Assembly -/

theorem stitched [RasterKit] (hp : Ev (readPatch ⊆ work 30)) : Stitch where
  flight ha hp hv _ _ _ hr h := (Run.mk ha hp hv h).flight hr
  past ha hp hv _ _ _ h _ hx ht := (Run.mk ha hp hv h).early hx ht []
  future _ _ _ _ _ _ _ ht := (Run.late ht).mono fun h => h.self_of_nhds
  plot := stitch_plot
  sync := stitch_sync
  sum := stitch_sum
  tile := stitch_tile
  residual := stitch_residual
  detect ha hp hv _ _ _ h _ hx hn := (Run.mk ha hp hv h).detect hx hn
  print_diff c i _ _ h := print_diff c i h
  regular := Port.rim.work_reg (levEv 30)
  patch := hp

end Sprig

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del
