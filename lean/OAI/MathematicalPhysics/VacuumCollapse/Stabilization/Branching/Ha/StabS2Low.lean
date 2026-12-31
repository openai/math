module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHeGlyph
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Low-regularity stability

Contract for S2 in the level-one regime. With cold rays, we have
a weak estimate on bounded whole-line solutions (for undelayed evolution).
With stability at the reference, we have strict decay under perturbations.
One only needs smallness of changes of instantaneous coefficients in a
level-zero norm if also supplied uniform torus prices and a robust transport
condition at level one.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Admit a stencil working at a seam. -/
def Shop.Tight (c : Shop) : Prop :=
  ∃ st : Stencil 3, st.Inward c.out ∧ st.Inward (c.inner 0)

namespace Machine

def bareWave (l : Machine I) : TrajOp (WaveIdx 3 I) (WaveIdx 3 I) :=
  instant fun t => (l.w t).trueGen

structure Lower [DecidableEq I] (l : Machine I) (c : Shop) (P : ℝ)
    (l' : Hy (Machine I)) (T : Hy (Set ℝ)) : Prop where
  change : Change l l' 0 T
  ready : Ev (l'.Ready c threshold T)
  tor : ∀ i : Hy ℤ, Ev (Icc (i * P) ((i + 1) * P) ⊆ T) →
    UWPOn .base (fixedQ (waveWt 1)) (Icc 0 P) (l'.advance (i * P)).bareWave ∧
    He.NearWave P l.w (He.period P 1 (l'.advance (i * P)).bareWave)

/-- A priori estimate at level one, with an error at level zero. -/
def Weak (l : Machine I) (c : Shop) (C : ℝ) : Prop :=
  ∀ ⦃f u⦄ ⦃A B : ℝ⦄, l.Sol c 20 univ f u → (c.erase.force 20 univ).mem f →
    WS 0 0 univ f A → Wave 0 univ u B → Wave 1 univ u (C * (A + B))

theorem Bare.bareWave {l : Machine I} (h : l.Bare) :
    He.wave l.choice l.damp l.k l.w = l.bareWave := by
  rw [h.1, h.2, He.wave_off]
  rfl

end Machine

open Machine in
class LowStabilityAPI : Prop where
  price {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P : ℝ}
      (h : l.Post c P threshold)
      {l' : Hy (Machine I)} {T : Hy (Set ℝ)}
      (hl : Lower l c P l' T) :
    ∃ C : ℝ, Ev (l'.Price c P 1 T C)

  weak {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P : ℝ}
      (h : l.Post c P threshold) (ht : c.Tight)
      (hn : l.NoDelay) (hc : l.Cold c P 1 0)
      {l' : Hy (Machine I)}
      (hl : Lower l c P l' univ) :
    ∃ C : ℝ, Ev (l'.Weak c C)

  brisk {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P α : ℝ}
      (h : l.Post c P threshold) (ht : c.Tight)
      (hc : l.Cold c P 1 α)
      (hc' : l.Cold c P 32 α) (hz : l.Zero c P 32 α)
      {l' : Hy (Machine I)} {T : Hy (Set ℝ)}
      (hl : Lower l c P l' T) :
    Brisk l' c P 1 T α

omit [Fintype I] in
theorem Shop.Accepts.tight {c : Shop} {st : Stencil 3} (h : c.Accepts st) : c.Tight :=
  ⟨_, h.out, h.inner _⟩

namespace Machine

variable [LowStabilityAPI] [DecidableEq I]
  {l : Machine I} {c : Shop} {P α : ℝ}
  {l' : Hy (Machine I)} {T : Hy (Set ℝ)}

theorem Lower.brisk (hl : Lower l c P l' T)
    (h : l.Post c P threshold) (ht : c.Tight)
    (hc : l.Cold c P 1 α)
    (hc' : l.Cold c P 32 α) (hz : l.Zero c P 32 α) :
    Brisk l' c P 1 T α :=
  LowStabilityAPI.brisk h ht hc hc' hz hl

theorem Lower.weak (hl : Lower l c P l' univ)
    (h : l.Post c P threshold) (ht : c.Tight)
    (hn : l.NoDelay) (hc : l.Cold c P 1 0)
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {f u : Hy (Ground (I → ℝ))} {d : Hy ℝ}
    (hu : Ev (l'.Sol c 20 univ f u)) (hf : Ev ((c.erase.force 20 univ).mem f))
    (hb : GBound R (WS 0 0 univ) f d) (hw : GBound R (Wave 0 univ) u d) :
    GBound R (Wave 1 univ) u d := by
  obtain ⟨C, hC⟩ := LowStabilityAPI.weak h ht hn hc hl
  obtain ⟨A, hb, ha⟩ := hb
  obtain ⟨B, hw, ha'⟩ := hw
  refine ⟨C * (A + B), ?_, ?_⟩
  · filter_upwards [hC, hu, hf, hb, hw] with _ hC hu hf hb hw using hC hu hf hb hw
  · simpa only [one_mul] using GRel.mul_right (b.of_bound (.const C)) (GRel.add ha ha')

end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
