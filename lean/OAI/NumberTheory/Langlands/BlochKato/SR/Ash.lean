module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Triad
public import OAI.NumberTheory.Langlands.BlochKato.SR.Timbre
import OAI.NumberTheory.Langlands.BlochKato.SR.Trestle

/-!
# Ash estimate

Meter leakage on a main curve via a triad with auxiliaries
the two transverse roof readings. Expense charged to both
residual bills at the observation root. This needs the root point
in joint domain. Apply first to ignite any central level.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open _root_.Matrix Probability.Langlands.Cov
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

def rateCard (C : ℝ) := 20 * (amplify C-1) * amplify C

lemma rateCard_pos (C) : 0 < rateCard C := by
  have := one_lt_amplify C
  unfold rateCard; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

lemma Sampled.leak {t u C m} {f l r}
    (h : Sampled t u C m 1 f l r) {w} (wp : 0 < w) {x y}
    (p : ∀ s, 0 < s → w * (u-(u-1)+(l s u - l s (u-1))/s) ≤ 10 * x)
    (q : ∀ s, 0 < s → w * (u-(u-1)+(r s u - r s (u-1))/s) ≤ 10 * y)
    {s} (hs : 0 < s) :
    w * (f s (t+1)/s - f s t/s + m) ≤ rateCard C * (x+y) := by
  have a := one_lt_amplify C
  let b := 2*amplify C*s
  have hb : 0 < b := by unfold b; positivity
  have k : 0 < amplify C-1 := sub_pos.mpr a
  specialize p b hb
  specialize q b hb
  field_simp at p q ⊢
  unfold rateCard
  unfold b at p q
  linear_combination w*(h s hs 1 zero_le_one) + (amplify C-1)*(p+q)

namespace Sky

variable (Y : Sky T)

def ash (x : Y.g.X a) := Y.cinder false x + Y.cinder true x

abbrev Clearcast (o : Bool) {f} (w : Y.stage.FaceSpot f) {a : T.R}
    (d r : (Y.roof o w).TraceOf a) :=
  (Y.roof o w).Triad o d r (Y.weft o w) (Y.warp o w)

namespace Ignited

open Probability.Langlands

variable {Y} (h : Y.Ignited) {x : Y.g.X a}
include h

lemma ash_nonneg (hx : x ∈ (Y.g.d a).dom) :
    0 ≤ Y.ash x :=
  add_nonneg (h.cinder_nonneg hx.1) (h.cinder_nonneg hx.2)

variable [Compression] {o : Bool} {f} {w : Y.stage.FaceSpot f} {b c : T.R}

lemma secant (hx : x ∈ (Y.g.d a).dom) {j : Join a b c} {d y}
    (op : (Y.roof o w).OpenAir j x d y)
    {r M N} (clear : Y.Clearcast o w d r M N)
    {C t u} (F : Frame b.ι)
    (l : ‖whisk F (u-t) M‖ ≤ C) (v : ‖whisk F (u-t) N‖ ≤ C)
    {i : ℕ} (far : 5*i + 1 ≤ u)
    {s} (hs : 0 < s) :
    let g := (Y.roof o w).arc j r y (F • 1) s
    stakeW Y.C i * (g (t+1)/s - g t/s + Y.g.mass b) ≤
      rateCard C * Y.ash x := by
  rw [show Y.ash x = Y.cinder o x + Y.cinder (!o) x by cases o; rfl; exact add_comm ..]
  have mem (o) : x ∈ (side (Y.g.d a) o).dom := by cases o; exact hx.1; exact hx.2
  exact (op.sample clear l v).leak (stakeW.pos h.cpos i)
    (fun _ g => h.roof_leak (.plain ..) (mem _) w g (by linarith) _)
    (fun _ g => h.warp_leak o w (.plain ..) (mem _) g (by linarith) _) hs

lemma secant_ins [Hearing] (hx : x ∈ (Y.g.d a).dom) (j : Join a b c)
    {r M N} (clear : Y.Clearcast o w 0 (a := b) r M N)
    {C t : ℝ} (l : ‖M‖ ≤ C) (v : ‖N‖ ≤ C)
    {i : ℕ} (far : 5*i + 1 ≤ t)
    {s} (hs : 0 < s) :
    let g := fun r' => (Y.roof o w).pay j.right r s (Y.g.split j x r')
    stakeW Y.C i * (g (t+1)/s - g t/s + Y.g.mass b) ≤
      rateCard C * Y.ash x := by
  have e := h.secant hx ((h.roof o w).ins j x) clear (t := t) 1
    (C := C) (u := t) (by simpa [whisk] using l) (by simpa [whisk] using v) far hs
  simpa only [Kiln.arc,one_smul,Cov.scale_one,Grove.split,ballQ] using e

variable [Hearing]

lemma spark_level (l : Fin 20) : Y.Crackle l := by
  intro a c o j x hx
  obtain ⟨w⟩ := h.front_spot
  let p := Y.roof o w
  have wv : Y.Clearcast o w (a := T.spotlight o l) 0 (Y.weft o w) 1 0 :=
    ⟨1,0,p.level _ _ _ _,p.circuit.zero _ _,Eventually.of_forall (by simp)⟩
  let C := ‖(1 : Matrix (Entries n) (Entries n) ℂ)‖
  obtain ⟨D,d,g⟩ := stake_spark h.cpos
    (mul_nonneg (rateCard_pos C).le (h.ash_nonneg hx)) zero_le_one
  refine ⟨D,d,fun t => g t _ (((h.miss_mem j x (show t ≤ t+1 by linarith)).2).trans
    (by linarith)) (fun i mi => ?_)⟩
  rw [miss,(h.zenith j zero_lt_one).buse,div_one,div_one,
    ←h.hot_roof zero_lt_one (h.zenith j zero_lt_one) w,
    add_sub_cancel_left,add_comm (1:ℝ)]
  simpa only [h.spot_mass,div_one] using h.secant_ins hx j wv
    (C := C) le_rfl (by rw [norm_zero]; exact norm_nonneg _) mi zero_lt_one

theorem levels (l) : Y.Bright l :=
  h.bright_of_crackle (h.spark_level l)

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
