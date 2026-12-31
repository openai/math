module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Residual
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemDTurn

/-! # Spin weights of AP residuals -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate
open Filter Topology

@[expose] public section

/-- Compare equations at p and p.turn d. Allows e.g. rotating a solution
before we know equivariance. Only needs field equality on a neighborhood. -/
structure TurnAt (d : ℂ) (l l' : Pt → ℝ) (s s' : Pt → State) (p : Pt) : Prop where
  ne : d ≠ 0
  ds : DifferentiableAt ℝ s p
  dl : DifferentiableAt ℝ l p
  state : ∀ᶠ q in 𝓝 p, s' (q.turn d) = (s q).turn d
  lapse : ∀ᶠ q in 𝓝 p, l' (q.turn d) = l q

namespace TurnAt
variable {d : ℂ} {l l' : Pt → ℝ} {s s' : Pt → State} {p : Pt}

lemma of_equiv (hd : d ≠ 0) (hu : p.u ≠ 0)
    (hs : DifferentiableAt ℝ s p) (hl : DifferentiableAt ℝ l p)
    (he : IsEquiv s) (hi : IsInv l) : TurnAt d l l s s p := by
  have h := continuous_snd.continuousAt.eventually_ne hu
  exact ⟨hd,hs,hl,h.mono (fun q hq => he q hq d hd),
    h.mono (fun q hq => hi q hq d hd)⟩

variable (h : TurnAt d l l' s s' p)

include h

def change (e : ℝ) : (Grade.turn h.ne).Change e e l l' s s' p (p.turn d) := by
  have ht : Tendsto (Pt.turn d⁻¹) (𝓝 (p.turn d)) (𝓝 p) := by
    have hh : ContinuousAt (Pt.turn d⁻¹) (p.turn d) :=
      (Pt.turnL _).continuous.continuousAt
    rw [ContinuousAt, Pt.turn_inv_turn p h.ne] at hh
    exact hh
  exact {
    T := Pt.turn d⁻¹
    S := State.turn d
    center := p.turn_inv_turn h.ne
    depth := .same ..
    scale := .same ..
    rel := Grade.turn_rel h.ne
    pull := by
      intro f _ i
      refine Grade.W.of_eq (rot_ne_zero h.ne) ?_
      rw [D_turn d h.ne]
      simp only [Function.comp_apply, Pt.turn_inv_turn _ h.ne]
      rfl
    ds := h.ds
    dl := h.dl
    state := by
      filter_upwards [ht.eventually h.state] with q hq
      rw [Pt.turn_turn_inv q h.ne] at hq; exact hq
    lapse := by
      filter_upwards [ht.eventually h.lapse] with q hq
      rw [Pt.turn_turn_inv q h.ne] at hq; exact hq
  }

omit h in
/-- Spin weight of each curvature (excluding coordinate indices). -/
def curvature (k : Fin 6) : ℤ :=
  if k.val == 0 then 0
  else if k.val == 1 then 1
  else if k.val == 2 then -1
  else if k.val == 3 then 1
  else 0

lemma F (e : ℝ) (i j) (k) :
    F e l' s' (p.turn d) i j k =
    rot d ^ (curvature k + wt i + wt j) * F e l s p i j k := by
  have he : curvature k = (Grade.turn h.ne).curvature k := by
    fin_cases k <;> rfl
  rw [he]
  exact ((h.change e).F_weight i j k).eq

lemma nab (e : ℝ) (j : ℕ) (i) :
    nab e s' (p.turn d) j i =
    rot d ^ ((j : ℤ) - 2 + wt i) * nab e s p j i := by
  rw [← Grade.turn_weyl h.ne]
  exact ((h.change e).nab_weight j i).eq

lemma A (e : ℝ) (j : ℕ) :
    A e s' (p.turn d) j =
    rot d ^ ((j : ℤ) - 2) * A e s p j := by
  have ha := (h.change e).A_weight j
  rw [Grade.turn_weyl, show (Grade.turn h.ne).d = 0 from rfl, add_zero] at ha
  exact ha.eq

lemma B (e : ℝ) (j : ℕ) :
    B e l' s' (p.turn d) j =
    rot d ^ ((j : ℤ) - 1) * B e l s p j := by
  have hb := (h.change e).B_weight j
  rw [Grade.turn_weyl,
    show (Grade.turn h.ne).bar (Grade.turn h.ne).h = 1 from rfl,
    show (j:ℤ)-2+1 = (j:ℤ)-1 by omega] at hb
  exact hb.eq

lemma full {e : ℝ} (hf : FullAt e l s p) : FullAt e l' s' (p.turn d) :=
  (h.change e).full hf

end TurnAt

lemma FullAt.turn {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt}
    (hf : FullAt e l s p) (hu : p.u ≠ 0)
    (hs : DifferentiableAt ℝ s p) (hl : DifferentiableAt ℝ l p)
    (he : IsEquiv s) (hi : IsInv l) {d : ℂ} (hd : d ≠ 0) :
    FullAt e l s (p.turn d) :=
  (TurnAt.of_equiv hd hu hs hl he hi).full hf

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
