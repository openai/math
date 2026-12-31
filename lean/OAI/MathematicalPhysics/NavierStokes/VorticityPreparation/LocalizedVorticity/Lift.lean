module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Block
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cable
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract

/-! # From blocks to cables

Interface between active-block estimates and cable operations.
Work within a pocket of radius `R`. `ready` checks input conditions,
e.g. for `Block.Law.activate` applied to `p.packWire c w`. Arithmetic
primitives estimate how individual packets traverse a block and reach
their destinations; `works` only needs the final fine-scale tail estimate.

The cut here is spatial, solenoidal, and uses a separate trim at
each child location to extract the component (in particular this can
verify a split).
-/

open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric

namespace VorticityPreparation.LocalizedVorticity
open scoped FastVector FastNormed

section
variable {ι κ : Type}

def Cell.packWire (p : Cell) (c : ι → R3) (w : Wire ι) :=
  w.packets p.toRoom (p.port ∘ c)

variable [Fintype ι]

def Cell.received (p : Cell) (S : MotionSchedule) (e : Env) (c : ι → R3)
    (w : Wire ι) (i : ι) : VF :=
  tested p.toRoom S e (p.packWire c w) i S.b

def Cell.cut (p : Cell) (S : MotionSchedule) (c : ι → R3)
    (c' : κ → R3) (parent : κ → ι) (ρ : ℝ) :=
  Cable.cut p.toRoom S (p.port ∘ c) (p.port ∘ c') parent ρ

end

structure Destination (p : Cell) (R : ℝ) {ι κ : Type} [Fintype κ]
    (c' : κ → R3) (parent : κ → ι) (ρ : ℝ) : Prop where
  radius : ρ ∈ Icc 1 (p.N ^ (0.6 : ℝ))
  inside (j) : ‖c' j‖ ≤ 3 * R
  sep (j k) : j ≠ k → parent j = parent k → 3 * p.h * ρ ≤ dist (c' j) (c' k)
  card : (Fintype.card κ : ℝ) ≤ p.V ^ 5

namespace Cell

variable {ι κ : Type} [Fintype ι] (p : Cell) (S : MotionSchedule)
  (c : ι → R3) (c' : κ → R3) (parent : κ → ι) (ρ : ℝ)

omit [Fintype ι] in
theorem packWire_f (w : Wire ι) (i : ι) :
    (p.packWire c w).f i = p.pack (c i) (w.f i) := rfl

omit [Fintype ι] in
theorem packWire_c (w : Wire ι) : (p.packWire c w).c = w.c := rfl

theorem cut_f (e : Env) (w : Wire ι) (j : κ) :
    ((p.cut S c c' parent ρ).out e w).f j =
    (p.port (c' j)).extract ρ (p.received S e c w (parent j)) :=
  -- Compare whole wires first (cheap defeq, not unfolding the trim).
  have eq : (p.cut S c c' parent ρ).out e w =
      ⟨fun j => (p.port (c' j)).extract ρ (p.received S e c w (parent j)),
       fun b j => w.ink b (parent j)⟩ := rfl
  congrArg (fun u => Wire.f u j) eq

theorem cut_ink (e : Env) (w : Wire ι) (b : Bool) (j : κ) :
    ((p.cut S c c' parent ρ).out e w).ink b j = w.ink b (parent j) := rfl

end Cell

/-! ## Numeric headroom -/

namespace CutPay
attribute [scoped trop_rule] Cell.expTail.eq_def extractCost.eq_def
end CutPay

open scoped StrokePay PocketPay

theorem PocketCash.bog {p : Cell} (h : PocketCash p) :
    1 ≤ Bog.totalCost ∧ Bog.totalCost ≤ p.N ^ (1e-8 : ℝ) :=
  ⟨Bog.one_le_totalCost, by pay [Bog.totalCost_le]⟩

/-- Geometric room and numeric headroom for pocket cuts. -/
structure CutSpace (p : Cell) (R : ℝ) : Prop where
  cash : PocketCash p
  facts : 1 ≤ R ∧ 32 * R ≤ p.L

open Analysis.AsymptoticField Filter

theorem PocketScale.cash_cut [Scale] {p r R a g s b}
    (h : PocketScale p r R a g s b) :
    Ev i, CutSpace (p i) (R i) := by
  filter_upwards [h.pocketCash, h.good, h.seat, h.radius, h.within] with i hc hn hs hr hw
  exact ⟨hc,
    hr.1, by pay [hr.1, hw, hs, hn.work_min, hn.support_min, hn.room]⟩

/-! ## Inputs and destinations -/
section

variable {p : Cell}
variable {ι κ : Type} {R ρ M : ℝ}

theorem CutSpace.fits (h : CutSpace p R) {c : R3}
    (hc : ‖c‖ ≤ 3 * R) (hρ : ρ ≤ p.N ^ (0.6 : ℝ)) :
    p.Fits c ρ :=
  have := h.cash
  ⟨by pay, by pay, by pay [hc, h.facts, hρ]⟩

theorem Seated.fits_cut [Fintype ι] {c : ι → R3}
    (h : Seated p R c) (hr : CutSpace p R)
    (hρ : ρ ≤ p.N ^ (0.6 : ℝ)) (i) :
    p.Fits (c i) ρ :=
  hr.fits (by pay [hr.facts, h.inside i]) hρ

theorem CutSpace.destination [Fintype κ] {c : κ → R3} {parent : κ → ι}
    (hr : CutSpace p R) (h : Seated p R c)
    (hρ : ρ ∈ Icc 1 (p.N ^ (0.6 : ℝ))) :
    Destination p R c parent ρ :=
  have := hr.cash
  { radius := hρ
    inside j := by pay [hr.facts, h.inside j]
    sep i j ne _ := by pay [hρ.1, hρ.2, h.sep i j ne]
    card := by pay [h.card] }

namespace Destination

variable [Fintype κ] {c : κ → R3} {parent : κ → ι}
  (h : Destination p R c parent ρ)
include h

theorem pos : 0 < ρ := zero_lt_one.trans_le h.radius.1

theorem fits_cut (hr : CutSpace p R) (j) : p.Fits (c j) ρ :=
  hr.fits (h.inside j) h.radius.2

end Destination

theorem CutSpace.ready [Fintype ι] {c : ι → R3} {w : Wire ι} {A : Set R3}
    (hr : CutSpace p R) (h : Seated p R c)
    (hw : w.Valid p ρ M) (hρ : ρ ≤ p.N ^ (0.6 : ℝ)) (hM : M ≤ p.allowance)
    (hA : closedBall 0 (3 * R) ⊆ A) :
    p.Ready A c (p.packWire c w) :=
  have := hr.cash
  {
    card := h.card
    sparse x := by
      have hle : p.h * p.E ^ 14 ≤ p.h * p.E ^ 22 := by pay
      refine le_trans ?_ ((h.sparse x).trans (by pay))
      refine Nat.cast_le.mpr (Finset.card_le_card (fun i hi => ?_))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hle⟩
    region i := by
      refine ⟨by pay [h.inside i, hr.facts], ?_⟩
      refine (closedBall_subset_closedBall' ?_).trans hA
      rw [dist_zero_right, show 3 * R = R + 2 * R by ring]
      exact add_le_add (by pay [hr.facts]) (h.inside i)
    strength i := by
      rw [Cell.packWire_c]
      exact (hw.coeff false i).trans (by pay [hM])
    well i := by
      rw [Cell.packWire_f]
      exact (h.fits_cut hr hρ i).pack_field (hw.packet i)
    bound i := by
      rw [Cell.packWire_f]
      exact (h.fits_cut hr hρ i).sup_pack (hw.packet i).supp ((hw.sup i).mono hM)
    supp i := by
      rw [Cell.packWire_f]
      intro x hx
      exact (h.fits_cut hr hρ i).pack_eq_zero (hw.packet i).supp (by pay [hx, hρ])
  }

end

/-! ## Cutting theorem interface -/

/-- A cut can be made into a cable when a block succeeds, with small
tails away from destinations, at every allowed input and environment. -/
structure PocketCut (p : Cell) (R : ℝ) : Prop extends CutSpace p R where
  works {ι κ : Type} [Fintype ι] [Fintype κ] {D : Wire ι → Prop}
    {c : ι → R3} {c' : κ → R3} {parent : κ → ι} {ρ ρ' M : ℝ}
    {P : ControlBudget} {W : ℝ} (B : Block) :
    Seated p R c → Destination p R c' parent ρ' →
    B.score.Performs P →
    ρ ≤ p.N ^ (0.6 : ℝ) → M ≤ p.allowance →
    (∀ w, D w → w.Valid p ρ M) →
    (∀ e w, Env.Allowed p B.score.I e → D w →
      Block.Success p W B e (p.packWire c w) ∧
      GoesTo p.toRoom (p.received B.score e c w) parent (p.port ∘ c') ρ' (p.expTail 0.0091)) →
    (p.cut B.score c c' parent ρ').Works p P W p.groupBudget (p.port ∘ c)
      (p.port ∘ c') D

/-- Block-to-cable interface, available throughout the scale regime. -/
class PocketCutAPI : Prop where
  pocketCut [Scale] {p : RepresentativeSequence Cell}
    {r : RepresentativeSequence Lens.Rig} {R : RepresentativeSequence ℝ} {a g s b : ℝ} :
    PocketScale p r R a g s b → Ev i, PocketCut (p i) (R i)

export PocketCutAPI (pocketCut)

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
