module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera

/-!
# Sites from literal snipping

Sandwich any word tested by a converging sequence of order thresholds
between site windows. Its cut is exact because site rank is continuous.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Camera

variable (c : Camera g μ)

variable {i : μ} {x : Option K} {k : ℕ → ℕ} {f : ℕ → Poly μ} {t s : ℝ}

abbrev endDeg (i : μ) (n : ℕ) := deg n (c.a (c.e i))

lemma endDeg_eq (i : μ) :
    ∀ᶠ n in U.f, n.factorial * (c.a ∘ c.e) i = (c.endDeg i n : ℝ) + 1 := by
  filter_upwards [deg_eq (c.pos (c.e i)), tick_rat (c.pos (c.e i)).le (c.rat (c.e i))]
    with n h e
  rw [Function.comp_apply, ← e, ← h]
  exact Nat.cast_add_one _

def snips (i : μ) (x : Option K) (k : ℕ → ℕ) (f : ℕ → Poly μ) : Prop :=
  ∀ᶠ n in U.f, snipAt i x (c.endDeg i n) (k n) (f n)

variable {c}

lemma snips.weaker (h : c.snips i x k f)
    (hr : (↑f : Raw μ U.ultra) ∈ rect U.ultra 0 (c.a ∘ c.e))
    (hk : ∀ᶠ n in U.f, n.factorial * s ≤ k n) :
    (↑f : Raw μ U.ultra) ∈ sprig U.ultra (c.a ∘ c.e) i x s := by
  cases x with
  | some =>
    apply mem_jet.mpr
    filter_upwards [h,hk] with n hn he
    exact dvd_trans (pow_dvd_pow _ (by simpa using Nat.floor_mono he)) hn
  | none =>
    apply mem_rect.mpr
    filter_upwards [h, hk, mem_rect.mp hr, c.endDeg_eq i] with n hn he hr' hd z hz j
    refine ⟨(hr' _ hz _).1,?_⟩
    rcases eq_or_ne j i with rfl|hne
    · rw [shorten_here,mul_sub,hd]
      have hh : (z j : ℝ) + k n ≤ c.endDeg j n := by exact_mod_cast hn z hz
      linarith
    · rw [shorten_other hne]; exact (hr' _ hz _).2

lemma snips.of_stronger (h : (↑f : Raw μ U.ultra) ∈ sprig U.ultra (c.a ∘ c.e) i x s)
    (hk : ∀ᶠ n in U.f, (k n : ℝ) ≤ n.factorial * s) : c.snips i x k f := by
  cases x with
  | some =>
    filter_upwards [mem_jet.mp h,hk] with n hn he
    exact dvd_trans (pow_dvd_pow _ (Nat.le_floor he)) hn
  | none =>
    filter_upwards [mem_rect.mp h,hk,c.endDeg_eq i] with n hn he hd z hz
    have hh := (hn _ hz i).2
    rw [shorten_here,mul_sub,hd] at hh
    have hlt : (z i : ℝ) + k n < c.endDeg i n + (1:ℝ) := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)

variable (c) (i x)

lemma window_start (h : t ≤ 0) : c.window (.site i x) t = c.box :=
  Dial.lit_low h

lemma window_zero : c.window (.site i x) (max t 0) = c.window (.site i x) t := by
  rcases le_total 0 t with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h,window_start _ _ _ le_rfl,window_start _ _ _ h]

variable {i x} [SceneAPI]

lemma site_continuous (hx : (Dial.site i x).Over c.F) :
    Continuous (fun u => rk (c.slide (.site i x) u)) := by
  simp only [slide_rk,window,Dial.rate_sky omega_free hx]
  exact continuous_const.mul (continuous_pile_site omega_free ..)

lemma site_snips (hx : (Dial.site i x).Over c.F)
    (hk : Tendsto (fun n => (k n : ℝ) / n.factorial) U.f (𝓝 (max t 0)))
    {X : Word μ U.ultra} (le : X ≤ c.box)
    (h : ∀ f : ℕ → Poly μ, (↑f : Raw μ U.ultra) ∈ c.box →
      ((↑f : Raw μ U.ultra) ∈ X ↔ c.snips i x k f)) :
    c.still X = c.slide (.site i x) t := by
  have e : c.slide (.site i x) (max t 0) = c.slide (.site i x) t :=
    congrArg c.still (c.window_zero ..)
  rw [← e]
  apply eq_of_le_of_rk_ge
  · apply c.still_mono
    rw [window,Dial.lit_site]
    refine le_inf le (Edge.le_close_iff.mpr fun s hs => ?_)
    intro z
    induction z using Germ.inductionOn
    intro hz
    refine ((h _ (le hz)).mp hz).weaker (book_rect (le hz)) ?_
    exact (hk.eventually (le_mem_nhds hs)).mono fun n => (le_div_iff₀' (fac_pos n)).mp
  · refine le_of_tendsto ((c.site_continuous hx).continuousWithinAt
      (s := Set.Ioi (max t 0)) (x := max t 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    apply rk_mono
    apply c.still_mono
    obtain ⟨s,hs,hs'⟩ := exists_between (show max t 0 < u from hu)
    rw [window,Dial.lit_site]
    intro z
    induction z using Germ.inductionOn
    rintro ⟨hz,hz'⟩
    refine (h _ hz).mpr (snips.of_stronger
      (Edge.close_le (sprig U.ultra (c.a ∘ c.e) i x) hs' hz') ?_)
    exact (hk.eventually (ge_mem_nhds hs)).mono fun n => (div_le_iff₀' (fac_pos n)).mp

end Camera

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
