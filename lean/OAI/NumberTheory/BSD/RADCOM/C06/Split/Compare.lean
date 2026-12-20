module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Scale
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Comparing intervals at conditioning scale

Work in a valued lattice with a supermodular degree `D` on regular cuts.
For sequences of cuts within a cap `u`, nearness means negligible rank distance at scale `p`.
A `Roof` (resp. `Floor`) is safe as an upper (lower) constraint on an optimizer: enforcing
the constraint on approximate members by meet (join) has negligible score loss.
Roofs are closed under meets; floors are closed under joins.

Compare intervals with safe endpoints and witnessed slope profile (a law whose closed tails
give lengths of some optimizers, after scaling). If both corresponding endpoints are near,
profiles coincide and corresponding optimizers are near. Proof by sorting the optimizers
between intervals, at strictly ordered thresholds. Then repair interval constraints by
clamping as above, and finally bring thresholds together by left continuity of tails.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Scale
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [ValLat L] (p : Scale) (D : Deg L ℝ)

structure Roof (u y : ℕ → L) : Prop where
  reg (n) : D.Reg (y n)
  le : y ≤ u
  clamp {z : ℕ → L} : (∀ n, D.Reg (z n)) → z ≤ u → p.Below z y → ∀ t,
    p.Pre (fun n => D.score t (z n)) (fun n => D.score t (z n ⊓ y n))

structure Floor (x : ℕ → L) : Prop where
  reg (n) : D.Reg (x n)
  clamp {z : ℕ → L} : (∀ n, D.Reg (z n)) → p.Below x z → ∀ t,
    p.Pre (fun n => D.score t (z n)) (fun n => D.score t (z n ⊔ x n))

structure Peak (x y : ℕ → L) (σ : SLaw) (t : ℝ) (a : ℕ → L) : Prop where
  reg (n) : D.Reg (a n)
  lower : x ≤ a
  upper : a ≤ y
  opt (n) {z} : D.Reg z → x n ≤ z → z ≤ y n → D.score t z ≤ D.score t (a n)
  size (n) : len (a n) - len (x n) = σ.μ.real (Set.Ici t) * p.mass n

structure Profile (u x y : ℕ → L) (σ : SLaw) : Prop where
  floor : p.Floor D x
  roof : p.Roof D u y
  peak (t) : ∃ a, p.Peak D x y σ t a

variable {p D} [Bot L] {u x y x' y' : ℕ → L}

theorem Roof.inf (h : p.Roof D u y) (h' : p.Roof D u y') (hD : D.Law) :
    p.Roof D u (y ⊓ y') where
  reg n := hD.inf (h.reg n) (h'.reg n)
  le := inf_le_left.trans h.le
  clamp {z} hz hle hb t := by
    refine (h.clamp hz hle (hb.trans_of_le inf_le_left) t).trans ?_
    simp only [Pi.inf_apply, ← inf_assoc]
    exact h'.clamp (z := z ⊓ y) (fun n => hD.inf (hz n) (h.reg n))
      (inf_le_left.trans hle) ((hb.trans_of_le inf_le_right).of_le_trans inf_le_left) t

theorem Floor.sup (h : p.Floor D x) (h' : p.Floor D x') (hD : D.Law) :
    p.Floor D (x ⊔ x') where
  reg n := hD.sup (h.reg n) (h'.reg n)
  clamp {z} hz hb t := by
    refine (h.clamp hz (hb.of_le_trans le_sup_left) t).trans ?_
    simp only [Pi.sup_apply, ← sup_assoc]
    exact h'.clamp (z := z ⊔ x) (fun n => hD.sup (hz n) (h.reg n))
      ((hb.of_le_trans le_sup_right).trans_of_le le_sup_left) t

private theorem sort_score (hD : D.Law) {a b : L} (ha : D.Reg a) (hb : D.Reg b)
    (t s : ℝ) :
    (t - s) * gap a b ≤
      D.score t (a ⊓ b) + D.score s (a ⊔ b) - (D.score t a + D.score s b) := by
  rw [sub_mul]
  nth_rw 1 [gap_eq]
  rw [gap_eq_sup]
  unfold Deg.score
  linear_combination hD.supermod ha hb

theorem roof_of_bound (hD : D.Law) (hy : ∀ n, D.Reg (y n)) (hle : y ≤ u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ t, ∃ s ≥ t, ∀ n z, D.Reg z → y n ≤ z → z ≤ u n →
      D.score s z - D.score s (y n) ≤ ε * p.mass n) :
    p.Roof D u y where
  reg := hy
  le := hle
  clamp {z} hz hzu hb t := by
    refine Pre.of_forall_add fun ε hε => ?_
    obtain ⟨s, hs, hbound⟩ := h ε hε t
    refine (hb.gap_pre.const_mul_zero (sub_nonneg.mpr hs)).of_sub_le fun n => ?_
    linear_combination sort_score hD (hz n) (hy n) t s +
      hbound n _ (hD.sup (hz n) (hy n)) le_sup_right (sup_le (hzu n) (hle n))

theorem floor_of_bound (hD : D.Law) (hx : ∀ n, D.Reg (x n))
    (h : ∀ ε : ℝ, 0 < ε → ∀ t, ∃ s ≤ t, ∀ n z, D.Reg z → z ≤ x n →
      D.score s z - D.score s (x n) ≤ ε * p.mass n) :
    p.Floor D x where
  reg := hx
  clamp {z} hz hb t := by
    refine Pre.of_forall_add fun ε hε => ?_
    obtain ⟨s, hs, hbound⟩ := h ε hε t
    refine (hb.gap_pre.const_mul_zero (sub_nonneg.mpr hs)).of_sub_le fun n => ?_
    rw [sup_comm]
    linear_combination sort_score hD (hx n) (hz n) s t +
      hbound n _ (hD.inf (hx n) (hz n)) inf_le_left

variable {σ τ : SLaw} {t s : ℝ} {a b : ℕ → L}

open MeasureTheory Filter Set

private theorem tail_approx (τ : SLaw) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s < t, τ.μ.real (Ici s) - τ.μ.real (Ici t) ≤ ε := by
  obtain ⟨w, hw, hlt, lim⟩ := exists_seq_strictMono_tendsto t
  have eq : (⋂ n, Ici (w n)) = Ici t := by
    ext z
    rw [mem_iInter]
    exact ⟨fun hz => le_of_tendsto' lim hz, fun hz n => (hlt n).le.trans hz⟩
  have lim' := tendsto_measure_iInter_atTop (μ := τ.μ) (s := fun n => Ici (w n))
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ le => Ici_subset_Ici.mpr (hw.monotone le)) ⟨0, measure_ne_top _ _⟩
  rw [eq] at lim'
  have tlim := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim').sub_const
    (τ.μ (Ici t)).toReal
  rw [sub_self] at tlim
  obtain ⟨n, hn⟩ := (tlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, hlt n, hn.le⟩

namespace Profile

variable (h : p.Profile D u x y σ) (h' : p.Profile D u x' y' τ) (hD : D.Law)
  (hx : p.Near x x') (hy : p.Near y y')
include h h' hD hx hy

theorem sort (ha : p.Peak D x y σ t a) (hb : p.Peak D x' y' τ s b)
    (hst : s < t) : p.Below a b := by
  have h₁ : p.Pre (fun n => D.score t (a n ⊓ b n)) (fun n => D.score t (a n)) :=
    (h.floor.clamp (z := a ⊓ b) (fun n => hD.inf (ha.reg n) (hb.reg n))
      (Below.below_inf (.of_le ha.lower) (hx.1.trans_of_le hb.lower)) t).trans_of_le
      (fun n => ha.opt n (hD.sup (hD.inf (ha.reg n) (hb.reg n)) (h.floor.reg n))
        le_sup_right
        ((sup_le inf_le_left (ha.lower n)).trans (ha.upper n)))
  have h₂ : p.Pre (fun n => D.score s (a n ⊔ b n)) (fun n => D.score s (b n)) :=
    (h'.roof.clamp (z := a ⊔ b) (fun n => hD.sup (ha.reg n) (hb.reg n))
      (sup_le (ha.upper.trans h.roof.le) (hb.upper.trans h'.roof.le))
      ((hy.1.of_le_trans ha.upper).sup_below (.of_le hb.upper)) s).trans_of_le
      (fun n => hb.opt n (hD.inf (hD.sup (ha.reg n) (hb.reg n)) (h'.roof.reg n))
        ((hb.lower n).trans (le_inf le_sup_right (hb.upper n)))
        inf_le_right)
  exact Pre.of_const_mul_zero (sub_pos.mpr hst)
    ((h₁.add h₂).of_sub_le fun n => by rw [sub_zero]; exact sort_score hD (ha.reg n) (hb.reg n) _ _)

theorem below_peak (ha : p.Peak D x y σ t a) (hb : p.Peak D x' y' τ t b) :
    p.Below a b := by
  refine Pre.of_forall_pos fun ε hε => ?_
  obtain ⟨s, hst, hsmall⟩ := tail_approx τ t hε
  obtain ⟨c, hc⟩ := h'.peak s
  have hac := h.sort h' hD hx hy ha hc hst
  have hbc := h'.sort h' hD (.refl _ _) (.refl _ _) hb hc hst
  refine (hac.gap_pre.add_err hbc.gap_pre).of_sub_le fun n => ?_
  unfold mul
  linear_combination gap_triangle (a n) (c n) (b n) +
    gap_sub_rev (c n) (b n) + hc.size n - hb.size n +
    mul_le_mul_of_nonneg_right hsmall (p.mass_pos n).le

theorem near_peak (ha : p.Peak D x y σ t a) (hb : p.Peak D x' y' τ t b) :
    p.Near a b :=
  ⟨h.below_peak h' hD hx hy ha hb, h'.below_peak h hD hx.symm hy.symm hb ha⟩

theorem tail_le (t : ℝ) : σ.μ.real (Ici t) ≤ τ.μ.real (Ici t) := by
  obtain ⟨a, ha⟩ := h.peak t
  obtain ⟨b, hb⟩ := h'.peak t
  refine pre_mul_iff.mp (((h.below_peak h' hD hx hy ha hb).len_pre.add
    hx.2.len_pre).of_sub_le fun n => ?_)
  unfold mul
  rw [← ha.size, ← hb.size]
  exact le_of_eq (by ring)

theorem compare : σ = τ :=
  SLaw.ext (Measure.ext_of_Ici _ _ fun t =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (le_antisymm (h.tail_le h' hD hx hy t) (h'.tail_le h hD hx.symm hy.symm t)))

end Profile
end OAI.NumberTheory.BSD.RADCOM.Split.Scale
