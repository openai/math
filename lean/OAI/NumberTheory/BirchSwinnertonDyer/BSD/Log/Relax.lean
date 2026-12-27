module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Polynomial budget relaxation

To reconcile the geometric conventions (bounds exponential in the
parameter) with those for the logarithmic ring (bounds exponential in
a polynomial), we allow a polynomial change of relative size of a
budget. It does not change tameness. This file packages "for a
sufficiently large polynomial relaxation" as a filter.

For example, if an edge is allowed to vary in families controlled at
parameter `b.u`, we might want to allow families controlled at any of
the relaxed parameters as well. One reason is to make the class of
families stable under all of the budget reindexings (not just linear
changes of relative size). Then, when proving a result on any
particular family, we can change budget so that we are working at the
unrelaxed parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound Filter

namespace BSD.Log

variable {ι κ : Type} {b c : Budget ι}

namespace Budget

/-- An allowed growth rate for the geometric parameter. -/
def Allowed (b : Budget ι) (w : ι → ℝ) : Prop :=
  Poly b.v (fun i ↦ w i / scale (b.T i))

/-- Scale-preserving polynomial relaxation of a budget. -/
def step (b : Budget ι) (n : ℕ) : Budget ι :=
  ⟨fun i ↦ (2 + |b.v i|) ^ (n+1), b.T⟩

/-- Filter on budget relaxations. -/
def relax (b : Budget ι) : Filter (Budget ι) :=
  atTop.map b.step

instance (b : Budget ι) : b.relax.NeBot := by
  unfold relax
  infer_instance

variable {w : ι → ℝ}


lemma allowed_u (b : Budget ι) : b.Allowed b.u := by
  apply ((Poly.const b.v 1).add (Poly.refl b.v).abs).congr
  intro i
  unfold u
  field_simp

lemma Allowed.comp (hw : b.Allowed w) (f : κ → ι) :
    (b.comp f).Allowed (w ∘ f) :=
  Poly.comp hw f

lemma Allowed.mono (hw : b.Allowed w) (h : b.Le c) : c.Allowed w := by
  apply ((h.rel.trans hw).mul h.scaleRatio).congr
  intro i
  field_simp

lemma Allowed.eventually_le (hw : b.Allowed w) :
    ∀ᶠ c in b.relax, ∀ i, |w i| ≤ c.u i := by
  obtain ⟨g, hg⟩ := hw
  obtain ⟨m, hm⟩ := g.power
  simp only [relax, eventually_map]
  filter_upwards [eventually_ge_atTop m] with n hn i
  have h := hg i
  rw [abs_div, abs_of_pos (scale_pos _)] at h
  simp only [u, step]
  rw [mul_comm]
  apply (div_le_iff₀ (scale_pos _)).mp
  refine (h.trans (hm _ (abs_nonneg _))).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (le_abs_self _)
  exact pow_le_pow_right₀ (by linarith [abs_nonneg (b.v i)]) (by omega)

lemma Allowed.eventually_lin (hw : b.Allowed w) :
    ∀ᶠ c in b.relax, Lin c.u w := by
  filter_upwards [hw.eventually_le] with c h using (Lin.refl _).of_le' h

lemma relax_equiv (b : Budget ι) :
    ∀ᶠ c in b.relax, c.Le b ∧ b.Le c := by
  simp only [relax, eventually_map]
  filter_upwards with n
  constructor
  · refine ⟨((Poly.const _ 2).add (Poly.refl _).abs).pow _, ?_, ?_⟩ <;>
      simp [step, ne_of_gt (scale_pos _), Poly.const]
  · refine ⟨(Poly.refl _).of_le' ?_, ?_, ?_⟩
    · intro i
      have hh : 1 ≤ 2 + |b.v i| := by linarith [abs_nonneg (b.v i)]
      exact (le_add_of_nonneg_left zero_le_two).trans (le_self_pow₀ hh (Nat.succ_ne_zero n))
    all_goals simp [step, ne_of_gt (scale_pos _), Poly.const]

lemma relax_le (b : Budget ι) : ∀ᶠ c in b.relax, c.Le b :=
  b.relax_equiv.mono fun _ h => h.1

lemma relax_allowed (b : Budget ι) : ∀ᶠ c in b.relax, b.Allowed c.u :=
  b.relax_le.mono fun _ h => (allowed_u _).mono h

lemma Allowed.trans {v} (hv : b.Allowed v) (hw : Lin v w) : b.Allowed w := by
  obtain ⟨s, hs₀, hs⟩ := hw
  refine ((Poly.const b.v s).mul ((Poly.const _ 1).add (Poly.abs hv))).of_le' ?_
  intro i
  rw [abs_div, abs_div, abs_of_pos (scale_pos _)]
  rw [div_le_iff₀ (scale_pos _)]
  refine (hs i).trans ?_
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ (scale_pos _).ne', one_mul]
  gcongr
  exact one_le_scale _

lemma allowed_iff (b : Budget ι) :
    b.Allowed w ↔ ∀ᶠ c in b.relax, Lin c.u w := by
  refine ⟨fun h => h.eventually_lin, fun h => ?_⟩
  obtain ⟨_, hc, hw⟩ := (b.relax_allowed.and h).exists
  exact hc.trans hw

lemma scalable_iff (b : Budget ι) :
    ScaledModerate b.v b.T w ↔ ∀ᶠ c in b.relax, ExpLin c.u w :=
  allowed_iff b (w := ell ∘ w)

end Budget

/-- Like `Scope`, but using linear changes of a single parameter instead
of budget comparisons. -/
structure HardScope (X : Type*) where
  Good : X → Prop
  Fam : ∀ {ι : Type}, (ι → ℝ) → (ι → X) → Prop
  good : ∀ {ι : Type} {u : ι → ℝ} {x : ι → X}, Fam u x → ∀ i, Good (x i)
  reindex : ∀ {ι κ : Type} {u : ι → ℝ} {x : ι → X} {v : κ → ℝ},
    Fam u x → ∀ f : κ → ι, Lin v (u ∘ f) → Fam v (x ∘ f)

namespace HardScope

variable {X : Type*} (G : HardScope X)

/-- Allow growth polynomial in the relative budget size. -/
def relax : Scope X where
  Good := G.Good
  Fam b x := ∀ᶠ c in b.relax, G.Fam c.u x
  good h := by
    obtain ⟨_, hc⟩ := h.exists
    exact G.good hc
  reindex {ι κ b x c} h f hf := by
    obtain ⟨d, hd, hdx⟩ := (b.relax_allowed.and h).exists
    filter_upwards [((hd.comp f).mono hf).eventually_lin] with _ h'
    exact G.reindex hdx f h'

variable {x : ι → X} {u : ι → ℝ}

lemma mono {v} (hx : G.Fam u x) (h : Lin v u) : G.Fam v x :=
  G.reindex hx id h

lemma fam_allowed (hu : b.Allowed u) (hx : G.Fam u x) : G.relax.Fam b x :=
  hu.eventually_lin.mono fun _ h => G.mono hx h

lemma soft (hx : G.Fam b.u x) : G.relax.Fam b x :=
  G.fam_allowed b.allowed_u hx

end HardScope
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
