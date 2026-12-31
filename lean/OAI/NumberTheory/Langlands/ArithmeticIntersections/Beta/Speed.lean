module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Places
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Contact
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Paths from the origin

Elementary linkage for physical digit paths in the blade theorem.
We need only constancy of endpoints on uniformly small disks.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open BLine _root_.Filter Topology

variable {p : ℕ} [Fact p.Prime] {a : Params p} (D : Chamber a)
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Path speed hypothesis. -/
structure Speed (a : Params p) (T : ℝ) (o : X) (x : C p → ℝ → X) : Prop where
  peak : a.peak ≤ T
  start : ∀ z ∈ a.disk, x z 0 = o
  speed : ∃ c : ℝ, ∀ z ∈ a.disk, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
    dist (x z s) (x z t) = c * |s - t|

/-- Uniform disk constancy on the smaller disk containing all inner samples. -/
def Width (a : Params p) (ε : ℝ) {α : Type*} (f : C p → α) : Prop :=
  ∀ z, ‖z‖ ≤ rad p a.j → ∀ w, ‖w‖ ≤ rad p a.j → dist z w < ε → f z = f w

lemma Hit.norm_inner {k : ℤ} {z} (h : Hit p k (a.depth k) z) :
    ‖z‖ ≤ rad p k := by
  have hk := zpow_pos (p_pos p) k
  have hh := ((hit_iff ..).mp h).2
  rw [Params.depth, ← dist_eq_norm] at hh
  push_cast at hh
  rw [mul_div_cancel_right₀ _ hk.ne'] at hh
  have hu : dist 0 (F p (-k) z).sharp ≤ pRad p 1 := by
    refine (IsUltrametricDist.dist_triangle_max _ _ _).trans
      (max_le ?_ (hh.trans ((pRad_strictAnti p).antitone a.one_le_m)))
    rw [dist_zero_left, ← sharp_beta_zero, Tilt.norm_sharp, norm_beta, rad, zpow_zero]
  rw [dist_zero_left, Tilt.norm_sharp, norm_F, zpow_neg] at hu
  have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hu hk.le
  rwa [pRad, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk.ne', Real.rpow_one,
    ← Real.rpow_mul (p_pos p).le, neg_one_mul] at this

lemma Chamber.core {v z} (hv : v ∈ D.box.bd) (hi : v ≠ D.box.outer.g)
    (hz : dist z (D.sample v) < D.r v) : ‖z‖ ≤ rad p a.j :=
  (D.hit v hv hi z hz).norm_inner.trans
    (rad_anti p (a.jump _ (D.k_mem v hv hi))).le

namespace Speed

variable {T : ℝ} {o : X} {x : C p → ℝ → X}

lemma top_pos (h : Speed a T o x) : 0 < T := a.peak_pos.trans_le h.peak

lemma map (h : Speed a T o x) (φ : X → Y) (c : ℝ)
    (hφ : ∀ s t, dist (φ s) (φ t) = c * dist s t) :
    Speed a T (φ o) (fun z t ↦ φ (x z t)) where
  peak := h.peak
  start z hz := congrArg φ (h.start z hz)
  speed := by
    obtain ⟨d,hd⟩ := h.speed
    exact ⟨c*d, fun z hz s hs t ht ↦ by rw [hφ, hd z hz s hs t ht, mul_assoc]⟩

lemma end_const (h : Speed a T o x) : ∃ c, ∀ z ∈ a.disk, dist o (x z T) = c := by
  obtain ⟨c,hc⟩ := h.speed
  exact ⟨_, fun z hz ↦ by
    rw [← h.start z hz, hc z hz 0 ⟨le_rfl,h.top_pos.le⟩ T ⟨h.top_pos.le,le_rfl⟩]⟩

variable [CAT0 X]

lemma interp_eq (h : Speed a T o x) {z} (hz : z ∈ a.disk) {t} (ht : t ∈ Set.Icc 0 T) :
    x z t = interp o (x z T) (t / T) := by
  obtain ⟨c,hc⟩ := h.speed
  have h₀ : 0 ∈ Set.Icc 0 T := ⟨le_rfl,h.top_pos.le⟩
  have h₁ : T ∈ Set.Icc 0 T := ⟨h.top_pos.le,le_rfl⟩
  have := h.top_pos.ne'
  rw [← h.start z hz]
  apply eq_interp (div_nonneg ht.1 h.top_pos.le) ((div_le_one h.top_pos).mpr ht.2) <;>
    rw [hc z hz 0 h₀ T h₁, zero_sub, abs_neg, abs_of_pos h.top_pos]
  · rw [hc z hz t ht 0 h₀, sub_zero, abs_of_nonneg ht.1]
    apply le_of_eq; field_simp
  · rw [hc z hz t ht T h₁, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    apply le_of_eq; field_simp; ring

variable [IsAlgClosed (C p)]

lemma link (h : Speed a T o x) {ε} (hr : ∀ v, D.r v < ε)
    (hw : Width a ε (fun z ↦ x z T)) :
    D.stage.Link (fun i ↦ x (D.location i) (D.height i)) (fun z ↦ x z (D.H z)) where
  center := by change x a.center a.centerHeight = x a.center (D.H a.center); rw [D.center_H]
  near v hv := by
    rw [place_germ _ _ _ hv]
    let t := extend D.H v
    have ht : t ∈ Set.Icc 0 T :=
      ⟨D.bd_nonneg v hv,(D.bd_peak v hv).trans h.peak⟩
    have hx : ∀ᶠ z in v.cn, z ∈ a.disk → x (D.sample v) t = x z t := by
      have hs : D.sample v ∈ a.disk := D.location_disk (some ⟨v,hv⟩)
      by_cases hi : v = D.box.outer.g
      · have : t = 0 := by rw [← D.outer_H, ← hi]
        rw [this, h.start _ hs]
        exact Eventually.of_forall (fun z hz ↦ (h.start z hz).symm)
      filter_upwards [D.collar hv hi] with z hz
      intro hzd
      rw [h.interp_eq hs ht, h.interp_eq hzd ht,
        show x z T = _ from hw z (D.core hv hi hz) _
          (D.core hv hi (by simpa using dist_nonneg.trans_lt hz)) (hz.trans (hr v))]
    obtain ⟨c,hc⟩ := h.speed
    have lim : Tendsto (fun z ↦ c * |t - D.H z|) v.cn (𝓝 0) := by
      simpa [t] using
        ((tendsto_const_nhds (x := t)).sub (D.tendsto (D.box.bd_subset hv))).abs.const_mul c
    refine (lim.mono_left inf_le_left).congr' (eventually_inf_principal.mpr ?_)
    filter_upwards [hx] with z hzx
    intro hz
    have hz' := D.trunk_disk hz
    change _ = dist (x (D.sample v) t) _
    rw [hzx hz', hc z hz' t ht _ ⟨(D.heights hz).1.le,(D.heights hz).2.trans h.peak⟩]

end Speed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
