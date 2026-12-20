module
public import OAI.NumberTheory.BSD.C02.Shear.Calipers
public import OAI.NumberTheory.BSD.C02.Mark.Sigma

/-!
# Shorten before taking the sigma limit

Combined prices may have wire costs without finite standard part. No fresh
application of the extension lemma to those prices: we apply to component prices
instead (with finite fees).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Ink

open Filter

universe u v

variable {M : Type u} {K : Type} [Field K] {D : Catalog Arena2}
variable [HeckeWeil.T.WidthRules]

theorem sigma_shortening {I : M → Type v} {C : ∀ m, Canvas (I m) K}
    {U : Ultrafilter M} {p q : ∀ m, Ink (C m) D} {j : ℝ}
    (h : ∀ᶠ m in U, (p m).Shortening (q m) j) :
    (sigma U p).Shortening (sigma U q) j where
  sharp := sigma_sharp (h.mono fun _ hm => hm.sharp)
  le := sigma_mono (h.mono fun _ hm => hm.le)
  bound {R} T hT {b} hb hp := by
    let e := 32 * Fintype.card R.Pos * b^2 / j
    have he : Cost.sigma U (fun m => Cost.real (C m).U e)
        = Cost.real (Canvas.sigma U C).U e :=
      Cost.sigma_real U _ _
    rw [sigma_val, sigma_val, ← he, ← Cost.sigmaB_coe, ← Cost.sigmaB_add]
    apply Cost.sigmaB_mono
    obtain ⟨a, ha⟩ := hT
    filter_upwards [h, eventually_ufSigma.mp ha, eventually_ufSigma.mp hp] with m hm ha' hp'
    exact hm.bound (T.pull (Sigma.mk m)) ⟨a, ha'⟩ hb hp'

theorem sigma_calipers [ShortenAPI] {I : M → Type 1} {C : ∀ m, Canvas (I m) K}
    (U : Ultrafilter M) (p : ∀ m, Ink (C m) D) (w : M → ℝ)
    (hw : Tendsto w U atTop)
    (hp : ∀ᶠ m in U, (p m).Sharp (w m)) (hf : ∀ᶠ m in U, (p m).FiniteFee) :
    ∃ q, Calipers (sigma U p) q := by
  classical
  let q (j : ℝ) (m : M) : Ink (C m) D :=
    if h : ∃ t, (p m).Shortening t j then h.choose else p m
  refine ⟨fun j => sigma U (q j), sigma_sound (hp.mono fun _ h => h.toSound), ?_⟩
  intro j hj
  apply sigma_shortening
  filter_upwards [hw.eventually (eventually_ge_atTop j), hp, hf] with m hl hm hf
  have h := ShortenAPI.shorten hm hf hj hl
  dsimp only [q]
  rw [dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.BSD.C02.Ink
