module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slides
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Lift

/-!
# Finding small representatives to launch into the slots
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter

namespace Scale

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (src n).R (V n)]
variable {P : ∀ i, ℝ → Set (V i)} {g : Gauge src P}
variable {X : Type} [AddCommGroup X] [Module T.target.R X]
variable (w : Window (g.ball T) X)

private lemma fit (k : ℕ) (p : Padding) :
    ∀ᶠ n in uf.f, p.val.rep n * (liftD k n * topCut.rep n) ≤ liftD k n * (q n : ℝ) ∧
      1 ≤ p.val.rep n * (liftD k n * topCut.rep n) := by
  have d := den_liftD k
  have le : p.val * topCut ≤ Q.intReal := by
    growth [Q_space p.property.2, den_Q.one_le]
  have h := And.intro
    (show p.val * ((uf.cls (liftD k)).intReal * topCut) ≤
        (uf.cls (liftD k)).intReal * Q.intReal by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left le (zero_le_one.trans d.one_le))
    (one_le_mul_of_one_le_of_one_le p.property.1 (d.raise topCut_ge))
  unfold Q at h; ultra at h
  simpa using h

lemma Window.starting_shot (x : X) :
    ∀ᶠ k in atTop, ∃ t, w.Rep (uf.cls (liftD k)) t x ∧ ∀ᶠ ω in T.env,
      T.rep t ω ∈ P (T.idx ω) (liftD k (T.idx ω) * (q (T.idx ω) : ℝ)) := by
  obtain ⟨t, rfl⟩ := w.surj x
  have tt := T.lift_low g (r := topCut.rep) (by rw [topCut.cls_rep]; exact topCut_ge)
    (x := t.val) (by rw [topCut.cls_rep]; exact t.property)
  obtain ⟨_, _, _, hh⟩ := id g
  filter_upwards [tt] with k hk
  refine ⟨_, w.rep_π _ _, ?_⟩
  obtain ⟨p, hp⟩ := hk.exists
  change ∀ᶠ ω in T.env, T.rep (T.hz V _ t.val) ω ∈ _
  filter_upwards [hp, T.rep_hz (d := liftD k) rfl t.val, T.eventually (fit k p), T.eventually hh]
    with ω hx e fee h
  rw [e]
  exact h.mono fee.2 fee.1 hx

end Scale

namespace Studio.Aura

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [MeasurableSpace K] [BorelSpace K]
variable {A : Aura K}

lemma Lamp.shoot (l : A.Lamp) {I : Batch} (x : l.Slides I) :
    ∀ᶠ k in atTop, ∃ t : A.T.Obj (A.volley I), (l.drum I).Rep (uf.cls (liftD k)) t x ∧
      ∀ᶠ ω in A.T.env, ∀ i, A.T.rep t ω i ∈ l.thin (mg (A.T.idx ω))
        (liftD k (A.T.idx ω) * (q (A.T.idx ω) : ℝ)) := (l.drum I).starting_shot x

end Studio.Aura
end OAI.NumberTheory.Langlands.BlochKato.TP
