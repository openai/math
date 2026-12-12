module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Generic
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Lines

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridSystem
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)

open Lines

theorem eta_hi (β : ★ ℝ) : m.eta β ≤ 1 := by
  refine (gap_mono_left ((pulse_soft m.huge_k β).le (m.node (1,0))) _).trans ?_
  rw [gap_of_le (m.node_mono (show (0,0) ≤ (1,0) from ⟨by decide,le_rfl⟩))]
  simp

variable {i j : ℤ × ℤ} {β : ★ ℝ}

theorem eta_step (h : Listen β) (s : Step i j) :
    gap (scale (pulse k β) (m.node j)) (m.node i) = m.eta β := by
  rcases s with rfl|rfl
  · exact m.eta_x h _ _
  exact m.eta_y h _ _

private theorem ht_step (s : Step i j) :
    tally (m.node j) = tally (m.node i) + 1 := by
  rcases s with rfl|rfl <;> simp <;> ring

private theorem pulse_full (h : Listen β) (t : Tiny β) (ij : i ≤ j) :
    active (pulse k β) (m.node i) (m.node j) = m.node j := by
  have hz := pulse_soft m.huge_k β
  refine walk (fun x => active (pulse k β) (m.node i) (m.node x) = m.node x)
    ij (hz.active_self _) ?_
  intro x y ix s _ ih
  refine hz.trans (m.node_mono ix) (m.node_mono s.le) ih ?_
  refine eq_of_ht_le (hz.active_le (m.node_mono s.le)) ?_
  rw [ht_active,m.eta_step h s,m.ht_step s]
  have l := m.eta_lo h
  rw [trim_of_limited h.limited,t.st_zero,map_zero,sub_zero] at l
  gcongr

variable {P : ℕ} {z : ★ ℂ}

/-- Full activity at smaller contractions (§L3). -/
theorem full {I : Type} [FrameIx I] [Finite I] (soft : Soft k z)
    (p : Subpower k (sLog (cnorm z)⁻¹)) {X : m.Orb I} (hx : X ∈ m.box P I) :
    active z (padSections I (m.lo P)) X = X := by
  obtain ⟨β,h,t,l⟩ := pulse_zero m.huge_k (cnorm_pos soft.ne) p
  refine soft.sub ?_ le_rfl hx.1 hx.2
  apply soft.full_of (pulse_ne _ _) l (m.bound P I)
  rw [active_tutti (pulse_ne _ _),lo,hi,m.pulse_full h t (south_north P)]

theorem full_scalar (soft : Soft k z) (p : Poly k (cnorm z)⁻¹)
    {X : m.Orb Unit} (hx : X ∈ Set.Icc (m.lo P) (m.hi P)) :
    active z (m.lo P) X = X := by
  simpa using m.full soft (p.subpower_log (inv_pos.mpr (cnorm_pos soft.ne)) m.huge_k)
    (X:=X) ((m.box_unit P).symm ▸ hx)

namespace Generic
variable {m} (h : m.Generic β)
include h

theorem cut_nodes (ij : i ≤ j) : Cuts (pulse k β) (m.node i) (m.node j) := by
  let Q := i.1.natAbs + i.2.natAbs + j.1.natAbs + j.2.natAbs
  have a : south Q ≤ i := by simp [Prod.le_def,south]; omega
  have b : j ≤ north Q := by simp [Prod.le_def,north]; omega
  exact (h.cut Q).shrink (m.node_mono a) (m.node_mono ij) (m.node_mono b)

theorem active_nodes (ij : i ≤ j) :
    tally (active (pulse k β) (m.node i) (m.node j)) =
      tally (m.node i) + m.eta β * (tally (m.node j) - tally (m.node i)) := by
  have c := h.cut_nodes ij
  refine walk (fun x => tally (active (pulse k β) (m.node i) (m.node x)) =
    tally (m.node i) + m.eta β * (tally (m.node x) - tally (m.node i))) ij
    (by rw [c.active_self, sub_self,mul_zero,add_zero]) ?_
  intro x y ix s yj ih
  have g := c.gain (m.node_mono ix) (m.node_mono s.le) (m.node_mono yj)
  rw [m.eta_step h.listen s,ih] at g
  rw [m.ht_step s]
  linarith only [g]

theorem dormant_nodes (ij : i ≤ j) :
    tally (dormant (pulse k β) (m.node i) (m.node j)) =
      tally (m.node i) + (1 - m.eta β) * (tally (m.node j) - tally (m.node i)) := by
  have r := (h.cut_nodes ij).rank (m.node i) (m.node j)
  rw [h.active_nodes ij] at r
  linarith only [r]

end Generic

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridSystem
