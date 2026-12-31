module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Pull
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Budget

/-!
# Spectator splitting from the bounded-score criterion

This module proves the splitting law from the intermediate criterion
about bounded scores, using the tame estimates for pullbacks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Gait Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (S : Finset (Place ℚ)) {J : Type} [Fintype J] (r : Echo.Radar K J)

/-- The remaining inputs to splitting. -/
structure Inputs : Prop where
  duet : Duet B T S r
  he : B.Endorsed T
  res {d : Desk K} (p : d.Plays D S) : (d.tactus B T r).Result

namespace Inputs

variable {B T S r} (h : Inputs B T S r)
  {A : Finset ℕ} {z : ℕ} {d d' e : Desk K}

local notation "hall" d:arg => Orchestra.auditorium (Desk.orchestra d B T r) A

include h

private theorem ball (p : d.Plays D S) (a) :
    (hall d).ball a = full B T r d A a :=
  ((h.res p).ready A 0.06).ball a

private theorem off (p : d.Plays D S) {y} (hy : y ∈ sol B T r d A) :
    ∀ x ∉ A, y x = 0 :=
  (((h.res p).ready A 0.06).tame.mp hy).2.1

private theorem raise (s : Step D S A z d e) :
    Set.MapsTo (push B T r d e) (sol B T r d A) (sol B T r e A) := by
  refine maps_tame (hall d) (hall e) _ (fun a y hy => ?_)
  rw [h.ball s.src] at hy
  have ok := h.duet.raise s hy (s.bare_ball h.he hy)
  rw [← h.ball s.dst] at ok
  exact (hall e).bounded ok

private theorem pulled (s : Tripod D S A z d d' e) :
    Set.MapsTo (pull B T r d d' e) (sol B T r e A) (sol B T r d A) := by
  -- Start with a bounded solution.
  refine maps_tame (hall e) (hall d) _ (fun b u hu c hc => ?_)
  have ok := (h.ball s.left.dst b) ▸ hu
  -- Pay for bare bounds on both pulls.
  have res := h.res s.left.dst
  have pos := ENNReal.half_pos hc.ne'
  obtain ⟨a, pay⟩ := s.bare_tame h.he res ok _ pos
  obtain ⟨a', pay'⟩ := s.swap.bare_tame h.he res ok _ pos
  refine ⟨a, (T.target.payBoth pay pay' ?_).trans (ENNReal.add_halves c).le⟩
  intro m hy hy'
  rw [← T.target.equivar_linearMap, h.ball s.left.src]
  rw [← T.target.equivar_linearMap] at hy hy'
  -- The bounded-score criterion now applies at this m.
  have big := (hall e).stable b m hu
  rw [h.ball s.left.dst] at big
  refine h.duet.split s (b := b) hy hy' (fun x hx => pull_off (big.2.1 x hx)) ?_
  exact (s.push_pull h.he big.2.1).symm ▸ big

theorem law : Law B T S r where
  raise := h.raise
  tame s _ hx k _ hyn :=
    h.he.rise_tame (page_high s.src _ k) ((s.shared hx).page k) hyn
  split {A z d d' e} h₁ h₂ cut := by
    have s : Tripod D S A z d d' e := ⟨h₁, h₂, cut⟩
    refine Set.InvOn.bijOn (f' := fun u => (pull B T r d d' e u, pull B T r d' d e u)) ⟨?_, ?_⟩
      (fun _ hy => (sol B T r e A).add_mem (h.raise h₁ hy.1) (h.raise h₂ hy.2))
      (fun _ hu => ⟨h.pulled s hu, h.pulled s.swap hu⟩)
    · intro y hy
      beta_reduce
      have oy := h.off h₁.src hy.1
      have oy' := h.off h₂.src hy.2
      rw [LinearMap.coprod_apply, s.pull_push h.he oy oy', add_comm, s.swap.pull_push h.he oy' oy]
    · exact fun _ hu => s.push_pull h.he (h.off h₁.dst hu)

end Inputs

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
