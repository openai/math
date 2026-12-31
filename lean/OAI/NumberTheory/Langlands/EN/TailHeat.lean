module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.Tits.Tail
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-! # Heat-ray certificates for suffixes in local lattice spaces -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN
open _root_.Filter Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A certificate that heat from `x` toward `r` agrees with `y` from
time `h`, and Busemann at `x` (normalized at `r 0`) is `-k`. -/
structure Suffix (r y : ℝ → X) (x : X) (h q k : ℝ) : Prop where
  rate (s t : ℝ) : dist (r s) (r t) ^ 2 = (s-t)^2 * q
  toOutput (t : ℝ) : h ≤ t → dist x (y t) ^ 2 = t^2 * q
  along (s t : ℝ) : dist (y s) (y t) ^ 2 = (s-t)^2 * q
  cross (s t : ℝ) : dist (y s) (r t) ^ 2 =
    dist (y 0) (r 0) ^ 2 + 2*(s-t)*k + (s-t)^2 * q

namespace Suffix
variable {r y : ℝ → X} {x : X} {h q k : ℝ} (d : Suffix r y x h q k)

include d

lemma map {f : X → Y} (hf : Isometry f) :
    Suffix (f ∘ r) (f ∘ y) (f x) h q k := by
  constructor
  · simpa [hf.dist_eq] using d.rate
  · simpa [hf.dist_eq] using d.toOutput
  · simpa [hf.dist_eq] using d.along
  · simpa [hf.dist_eq] using d.cross

lemma sq : dist (r 1) (r 0) ^ 2 = q := by simpa using d.rate 1 0

lemma isRay : IsGeoRay r := by
  intro s t _ _
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),d.rate,mul_pow,d.sq,sq_abs]

variable [CAT0 X] [CompleteSpace X]

theorem speed : dist (titsEnd r) 0 ^ 2 = q := by rw [d.isRay.speed,d.sq]

theorem heat {t : ℝ} (ht : 0 ≤ t) (hs : h ≤ t) : (titsEnd r).ray x t = y t := by
  have b {u} (hu : t ≤ u) : dist x (y u) = u * dist (r 1) (r 0) := by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (ht.trans hu) dist_nonneg),
      d.toOutput _ (hs.trans hu),mul_pow,d.sq]
  apply Tits.at_tail _ ht (b le_rfl).le (o := r 0) (C := dist (y 0) (r 0))
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop t] with u hu
  refine ⟨y u,(b hu).ge,le_of_eq ?_,le_of_eq ?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr hu) dist_nonneg),
      d.along, mul_pow,d.sq]
    ring
  · rw [d.isRay.titsEnd_ray (ht.trans hu), ← sq_eq_sq₀ dist_nonneg dist_nonneg,d.cross]
    ring

theorem busemann : (titsEnd r).busemann (r 0) x = -k := by
  let s := max h 0
  have a : (titsEnd r).busemann (r 0) (y s) = -k - s*q := by
    let c := (dist (y 0) (r 0) ^ 2 + 2*s*k + s^2*q)/2
    have t : Tendsto (fun t : ℝ => (-k - s*q) + c/t) atTop (𝓝 (-k - s*q)) := by
      simpa using (tendsto_const_nhds (x := -k - s*q)).add
        (tendsto_const_nhds.div_atTop tendsto_id (a := c))
    refine tendsto_nhds_unique ((titsEnd r).tendsto_Q ..) (t.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Tits.Q,d.isRay.titsEnd_ray hu.le,d.cross,d.speed]
    dsimp only [c]
    field_simp
    ring
  have s0 : 0 ≤ s := le_max_right ..
  rw [← d.heat s0 (le_max_left ..), Tits.busemann_ray' _ _ _ s0,d.speed] at a
  exact sub_left_inj.mp a

theorem early {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : h ≤ t) :
    (titsEnd r).ray x s = interp x (y t) (s/t) := by
  have z := ((titsEnd r).isGeoRay x).interp_zero hs hst
  rwa [Tits.ray_zero,d.heat (hs.trans hst) ht,eq_comm] at z

end Suffix

theorem suffix_snd {K : LabelKit} {G : Geo K} {A B : Lab K} {h : ℝ}
    (x : State G (A.prod B)) (y : State G A) (z : State G B)
    (hd : ∀ t ≥ h, dist x (y ⊗ₑ warm z t) ^ 2 = t^2 * G.rate B) :
    Suffix (fun t => 0 ⊗ₑ anchor G B t) (fun t => y ⊗ₑ warm z t)
      x h (G.rate B) (lon z) where
  rate s t := by
    rw [dist_tens_tens_left,dist_anchor,mul_pow,sq_abs,Real.sq_sqrt (rate_nonneg ..)]
  toOutput := hd
  along s t := by
    rw [dist_tens_tens_left,dist_warm_warm_self,mul_pow,sq_abs,
      Real.sq_sqrt (rate_nonneg ..)]
  cross s t := by
    rw [dist_tens_sq, dist_tens_sq, anchor_zero,warm_zero]
    rw [anchor,dist_warm_warm,dist_warm_sq,lon_zero]
    ring

end OAI.NumberTheory.Langlands.EN
