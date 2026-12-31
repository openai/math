module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Match
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Tell

/-!
# Match: metric transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Topology

namespace Cartridge

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {p : Pin} {a : μ → ℝ} {c : ℝ}
variable {x y : L} {X Y : GField → Word μ u}

variable {d : Dial μ} {t : ℝ}

lemma Match.congr (hx : C.Match u p a c x X) (he : X =ᶠ[atTop] Y) :
    C.Match u p a c x Y where
  legal := (hx.legal.and he).mono fun _ h => h.2 ▸ h.1
  approx ε hε := by
    obtain ⟨d,t,h,h'⟩ := hx.approx ε hε
    exact ⟨d,t,h,(h'.and he).mono fun _ hh => hh.2 ▸ hh.1⟩

section
variable [Finite μ] [BookAPI] (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma match_level :
    C.Match u p a c ((C.eval d).ge t) (fun F => d.lit u F p a t) where
  legal := Eventually.of_forall fun _ => Dial.legal_lit hu
  approx ε hε := ⟨d,t,by simpa using hε.le, Eventually.of_forall (fun _ => by
    rw [distW_self, mul_zero]; exact hε.le)⟩

lemma match_top : C.Match u p a c ⊤ (fun F => deck u F p a) := by
  simpa only [eval, Score.ge_constant, Dial.lit_const, ite_eq_left le_rfl] using
    (match_level (C := C) (d := .const 0) (t := 0) (p := p) (a := a) (c := c) hu)

lemma match_bot : C.Match u p a c ⊥ (fun _ => ⊥) := by
  simpa only [eval, Score.ge_constant, Dial.lit_const, ite_eq_right zero_lt_one.not_ge] using
    (match_level (C := C) (d := .const 0) (t := 1) (p := p) (a := a) (c := c) hu)

end

variable [Finite μ]

lemma Match.inf [BookAPI] (hx : C.Match u p a c x X) (hy : C.Match u p a c y Y)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c) :
    C.Match u p a c (x ⊓ y) (fun F => X F ⊓ Y F) where
  legal := (hx.legal.and hy.legal).mono fun _ h => h.1.inf h.2
  approx ε hε := by
    obtain ⟨d,s,hx',hX⟩ := hx.approx _ (half_pos hε)
    obtain ⟨e,t,hy',hY⟩ := hy.approx _ (half_pos hε)
    refine ⟨d.stack s e t,0,?_,?_⟩
    · rw [ge_stack]
      refine (le_add_of_nonneg_left (rdist_nonneg _ _)).trans
        ((rdist_sup_add_rdist_inf ..).trans ?_)
      linarith
    · filter_upwards [hx.legal,hy.legal,hX,hY] with F hl hl' hx hy
      rw [Dial.lit_stack]
      apply (mul_le_mul_of_nonneg_left
        (distW_inf hu F hl hl' (Dial.legal_lit hu) (Dial.legal_lit hu)) hc).trans
      rw [mul_add]
      linarith

variable [SceneAPI]

namespace Match

theorem rank_limit (hx : C.Match u p a c x X)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (h : C.Tells u (Pin.width p) a c) :
    Tendsto (fun F => c * rate F (X F)) atTop (𝓝 (rk x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,t,hr,hR⟩ := hx.approx (ε/3) (by positivity)
  filter_upwards [hx.legal,hR,p.eventually_galois,d.eventually_over] with F hl hR hp hd
  let Y := d.lit u F p a t
  have hy : Legal Y := Dial.legal_lit hu
  have h₁ : rate F (X F) - rate F Y ≤ distW F (X F) Y :=
    (sub_rate_le_gapW F _ hy.fits).trans (gapW_le_distW _ _ hy.fits)
  have h₂ : rate F Y - rate F (X F) ≤ distW F (X F) Y := by
    rw [distW_comm]
    exact (sub_rate_le_gapW F _ hl.fits).trans (gapW_le_distW _ _ hl.fits)
  have h₃ := abs_le.mp ((abs_rk_sub_le_rdist ..).trans hr)
  rw [TellsFor.ge_rate (h.part F) hu hp rfl hd] at h₃
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂ hc,h₃,hR,hε]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hc,h₃,hR,hε]

theorem gap_limit (hx : C.Match u p a c x X) (hy : C.Match u p a c y Y)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (h : C.Tells u (Pin.width p) a c) :
    Tendsto (fun F => c * gapW F (X F) (Y F)) atTop (𝓝 (gap x y)) := by
  simp only [gap, gapW, mul_sub]
  exact (hx.rank_limit hu hc h).sub ((hx.inf hy hu hc).rank_limit hu hc h)

theorem dist_limit (hx : C.Match u p a c x X) (hy : C.Match u p a c y Y)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (h : C.Tells u (Pin.width p) a c) :
    Tendsto (fun F => c * distW F (X F) (Y F)) atTop (𝓝 (rdist x y)) := by
  simp only [rdist, distW, mul_add]
  exact (hx.gap_limit hy hu hc h).add (hy.gap_limit hx hu hc h)

theorem le_of (hx : C.Match u p a c x X) (hy : C.Match u p a c y Y)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (h : C.Tells u (Pin.width p) a c) (hxy : ∀ᶠ F in atTop, X F ≤ Y F) :
    x ≤ y :=
  gap_nonpos.mp (le_of_tendsto (hx.gap_limit hy hu hc h)
    (hxy.mono fun F hF => by rw [gapW_of_le F hF, mul_zero]))

end Match

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
