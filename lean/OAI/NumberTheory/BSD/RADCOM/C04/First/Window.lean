module
public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Windows for local specialization

`Win Y t` is a rank lattice in which length is computed in Y, unlike on
an interval away from zero. We put a d₁ metric by definition to use
`OAI.NumberTheory.HeckeWeil.AR.RankLat`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

/-- Local window of duration t. Collapses for t≤0. -/
@[ext] structure Win (Y : Type*) [WBT Y] (t : ℝ) where
  val : Y
  cap : InCap 0 (max t 0) val

namespace Win

variable {Y : Type*} [WBT Y] {t : ℝ}

lemma nonneg (x : Win Y t) : 0 ≤ x.val :=
  (anchor_zero (X := Y)) ▸ x.cap.1

lemma upper (x : Win Y t) (ht : 0 ≤ t) : x.val ≤ anchor t :=
  by simpa only [max_eq_left ht] using x.cap.2

lemma tight (x : Win Y t) : Tight x.val :=
  x.cap.capped.tight

section
local instance valLat : ValLat (Win Y t) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := Win.ext (le_antisymm h k)
  sup x y := ⟨x.val ⊔ y.val, x.cap.sup y.cap⟩
  inf x y := ⟨x.val ⊓ y.val, x.cap.inf y.cap⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  len x := len x.val
  len_mono _ _ h := len_mono h
  len_val x y := len_val x.val y.val

local instance bounded : BoundedOrder (Win Y t) where
  bot := ⟨0, by
    have : (anchor 0 : Y) ≤ anchor (max t 0) := monotone_shift 0 (le_max_right ..)
    simpa using (show InCap _ _ (anchor 0) from ⟨le_rfl, this⟩)⟩
  top := ⟨anchor (max t 0), monotone_shift 0 (le_max_right ..), le_rfl⟩
  bot_le x := x.nonneg
  le_top x := x.cap.2

local instance strict : Strict (Win Y t) where
  strictMono_len := fun {x y} h => lt_of_not_ge fun k =>
    h.ne (Win.ext (x.tight.eq_of_len y.tight h.le k))

local instance metric : MetricSpace (Win Y t) := rankMetric _

private lemma aux : UniformContinuous (val : Win Y t → Y) := by
  rw [Metric.uniformContinuous_iff]
  intro ε h
  refine ⟨ε^2 / (max t 0 + 1), by positivity, fun x y hxy => ?_⟩
  have e : dist x.val y.val ^ 2 ≤ (max t 0 - 0) * dist x y :=
    dist_sq_cap x.cap y.cap
  rw [lt_div_iff₀ (by positivity)] at hxy
  nlinarith [dist_nonneg (x := x) (y := y)]

local instance complete : CompleteSpace (Win Y t) where
  complete {f} hf := by
    obtain ⟨x, hx⟩ := CompleteSpace.complete (hf.map aux)
    have := hf.1
    change Tendsto (val : Win Y t → Y) f (𝓝 x) at hx
    let w : Win Y t := ⟨x, ge_of_tendsto' hx (fun i => i.cap.1), le_of_tendsto' hx (fun i => i.cap.2)⟩
    refine ⟨w, tendsto_id'.mp (tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
    have H := (tendsto_iff_dist_tendsto_zero.mp hx).const_mul √(rate Y)
    rw [mul_zero] at H
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => d1_le i.val x) H

instance rankLat : RankLat (Win Y t) :=
  RankLat.of _ len_zero (fun _ _ => rfl)

end

@[simp] lemma val_le_val (x y : Win Y t) : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] lemma val_bot : (⊥ : Win Y t).val = 0 := rfl
@[simp] lemma val_top : (⊤ : Win Y t).val = anchor (max t 0) := rfl

@[simp] lemma val_sup (x y : Win Y t) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf (x y : Win Y t) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp] lemma len_val (x : Win Y t) : len x.val = len x := rfl

lemma uniformContinuous_val : UniformContinuous (val : Win Y t → Y) := aux

variable {s : ℝ}

/-- Prefix inclusion. -/
def widen (h : s ≤ t) (x : Win Y s) : Win Y t :=
  ⟨x.val, x.cap.1, x.cap.2.trans (monotone_shift 0 (max_le_max_right _ h))⟩

@[simp] lemma val_widen (h : s ≤ t) (x : Win Y s) : (widen h x).val = x.val := rfl

@[simp] lemma len_widen (h : s ≤ t) (x : Win Y s) : len (widen h x) = len x := rfl

@[simp] lemma widen_le_widen (h : s ≤ t) (x y : Win Y s) :
    widen h x ≤ widen h y ↔ x ≤ y := Iff.rfl

end Win
end OAI.NumberTheory.BSD.RADCOM.First
