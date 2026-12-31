module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island

/-!
A template for the pointwise geography and widths in a horizontal
crossing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY

open LatticeModifications Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

structure ArcBand (p : Nat.Primes) where
  z : Bool → Cyc.Pt p
  /-- Additional mining-depth cutoff (to account for lags in other blocks). -/
  L : ℝ
  pos : 0 < L

namespace ArcBand

variable (d : ArcBand p)

def val (e : Bool) : ℝ := (chart p).val (d.z e)

lemma val_pos (e) : 0 < d.val e := (chart p).pos _

def mine : ℝ := min d.L (min (d.val false) (d.val true)) / 3

lemma mine_pos : 0 < d.mine :=
  div_pos (lt_min d.pos (lt_min (d.val_pos _) (d.val_pos _))) (by norm_num)

lemma mine_le : 3 * d.mine ≤ d.L := by
  unfold mine
  rw [mul_div_cancel₀ _ (by norm_num)]
  exact min_le_left ..

lemma mine_le_val (e) : 3 * d.mine ≤ d.val e := by
  unfold mine
  rw [mul_div_cancel₀ _ (by norm_num)]
  refine (min_le_right ..).trans ?_
  cases e
  · exact min_le_left ..
  · exact min_le_right ..

lemma fits (e) :
    d.val e ∈ Set.Ioc d.mine (max (d.val false) (d.val true)) := by
  refine ⟨by linarith [d.mine_pos, d.mine_le_val e], ?_⟩
  cases e
  · exact le_max_left ..
  · exact le_max_right ..

variable {I : Type} {u : Filter I}

lemma tendsto_mine {d : I → ArcBand p} (h : Tendsto (L ∘ d) u atTop)
    (hv : ∀ e, Tendsto (fun i => (d i).val e) u atTop) :
    Tendsto (mine ∘ d) u atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (x*3)),
    (hv false).eventually (eventually_ge_atTop (x*3)),
    (hv true).eventually (eventually_ge_atTop (x*3))] with i g s t
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr (le_min g (le_min s t))

def a : Display.Band (chart p) where
  c := d.mine
  C := max (d.val false) (d.val true)
  pos := d.mine_pos
  lt := (d.fits false).1.trans_le (d.fits false).2

def b : Display.Band (chart p) where
  c := d.a.c / 2
  C := d.a.C
  pos := half_pos d.a.pos
  lt := (half_lt_self d.a.pos).trans d.a.lt

end ArcBand

structure Widths where
  W : ℝ
  h : ℝ
  step : ℝ

def Widths.broad (W : ℝ) : Widths :=
  ⟨W,W^2,W⟩

def Widths.thin (W d : ℝ) : Widths :=
  ⟨W, Real.sqrt d, 3*d⟩

namespace ArcBand

variable (d : ArcBand p)

structure Map (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  base : Terrain l y
  motif : ℕ → S.clock.Panel → Cyc.Motif p
  venue : Bool → Venue l y

variable (m : Map l y) (w : Widths)

def v : Vesper l y where
  a := d.a
  b := d.b
  nest_lo := half_lt_self d.a.pos
  nest_hi := le_rfl
  base := m.base
  motif := m.motif

def island : Island l y where
  v := d.v m
  z e := ⟨d.z e, d.fits e⟩
  venue := m.venue
  W := w.W
  h₃ := w.h
  h₂ := w.h + w.step
  h₁ := w.h + w.step + w.step

structure Ready : Prop where
  deep : 1 ≤ d.mine
  wide : 1 ≤ w.W
  pos : 0 < w.h
  step : 0 < w.step
  close : ∃ q, (chart p).Close (d.z false) (d.z true) q ∧ w.W < (q - d.mine) * w.step

lemma span (r : d.Ready w) :
    (d.island m w).Span where
  mine := r.deep
  wide := r.wide
  pos := r.pos
  lt32 := (lt_add_iff_pos_right _).mpr r.step
  lt21 := (lt_add_iff_pos_right _).mpr r.step
  close := by
    obtain ⟨q,hc,h⟩ := r.close
    refine ⟨q,hc,?_,?_⟩ <;> simpa only [island, add_sub_cancel_left] using! h

lemma broad {W : ℝ} (hd : 1 ≤ d.mine) (hw : 1 ≤ W) : d.Ready (.broad W) where
  deep := hd
  wide := hw
  pos := pow_pos (by linarith) _
  step := zero_lt_one.trans_le hw
  close := by
    refine ⟨min (d.val false) (d.val true), (chart p).close_min _ _, ?_⟩
    exact lt_mul_of_one_lt_left (by linarith : 0 < W) (by
      linarith [le_min (d.mine_le_val false) (d.mine_le_val true)])

lemma thin {W δ Q : ℝ} (hd : 1 ≤ d.mine) (hw : 1 ≤ W) (hp : 0 < δ)
    (eq : W = δ * Q) (hc : (chart p).Close (d.z false) (d.z true) Q)
    (hb : 2 * d.mine ≤ Q) : d.Ready (.thin W δ) where
  deep := hd
  wide := hw
  pos := Real.sqrt_pos.2 hp
  step := mul_pos (by norm_num) hp
  close := by
    refine ⟨Q,hc,?_⟩
    have a : Q < (Q - d.mine) * 3 := by linarith
    change W < _ * (3 * δ)
    rwa [eq, mul_comm δ, ← mul_assoc, mul_lt_mul_iff_left₀ hp]

end ArcBand

namespace Widths

variable {I : Type} {u : Filter I}

def Smooth (u : Filter I) (w : I → Widths) : Prop :=
  Tendsto (fun i => (w i).step / (w i).h) u (𝓝 0)

lemma smooth_broad {W : I → ℝ} (h : Tendsto W u atTop) :
    Smooth u (broad ∘ W) :=
  h.inv_tendsto_atTop.congr' (by
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
    change (W i)⁻¹ = W i / (W i)^2
    field_simp)

lemma smooth_thin (W : I → ℝ) {δ : I → ℝ} (h : Tendsto δ u (𝓝 0)) (hp : ∀ᶠ i in u, 0 < δ i) :
    Smooth u (fun i => thin (W i) (δ i)) := by
  have g := h.sqrt.const_mul 3
  rw [Real.sqrt_zero, mul_zero] at g
  refine g.congr' ?_
  filter_upwards [hp] with i hi
  change _ = 3 * δ i / Real.sqrt (δ i)
  rw [eq_div_iff (Real.sqrt_pos.2 hi).ne', mul_assoc, Real.mul_self_sqrt hi.le]

lemma Smooth.ratio (d : I → ArcBand p) (m : I → ArcBand.Map l y) (w : I → Widths)
    (s : Smooth u w) (r : ∀ᶠ i in u, (d i).Ready (w i)) :
    Tendsto (fun i => ((d i).island (m i) (w i)).h₃ / ((d i).island (m i) (w i)).h₁) u (𝓝 1) := by
  have h : Tendsto (fun i => 1 + ((w i).step / (w i).h + (w i).step / (w i).h)) u (𝓝 1) := by
    unfold Smooth at s
    simpa using (s.add s).const_add 1
  rw [← inv_one]
  refine (h.inv₀ one_ne_zero).congr' ?_
  filter_upwards [r] with i hi
  change _ = (w i).h / ((w i).h + (w i).step + (w i).step)
  rw [← add_div, ← div_self hi.pos.ne', ← add_div, ← add_assoc, inv_div]

end Widths
end OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY
