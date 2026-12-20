module

public import OAI.NumberTheory.BSD.C11.D.Joint.Extract
public import OAI.NumberTheory.BSD.C11.D.Joint.Pass
public import OAI.NumberTheory.BSD.C11.D.Joint.Align
public import OAI.NumberTheory.BSD.C11.D.Surface.Variation
import OAI.NumberTheory.BSD.C11.B.BoundedEnergy
import OAI.NumberTheory.BSD.C11.D.Joint.Proximal
import OAI.NumberTheory.BSD.Prob.Energy.Closed

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open Paints HeckeWeil.AR ShaFiniteness

variable {L : Type*} [RankLat L] {ι S : Type} [Fintype ι] [Fintype S]

namespace Degree

theorem BlockSemistable.finite {D : Degree L} {b : Blocks L S} {l}
    (h : D.BlockSemistable b l) : D.Finite :=
  h.bounded.elim fun _ hb => hb.finite

end Degree

namespace Paints.MatrixDegree

theorem BlockSemistable.finite {P : Paint} {D : MatrixDegree P L} {b : Blocks L S} {l}
    (h : D.BlockSemistable b l) : D.Finite :=
  fun _ hX => (h.view hX).finite

end Paints.MatrixDegree

namespace C11.D.Lattice

variable (b : Blocks L S) (l : S → (inkD ι).Swatch)
    (d : (ι → ℤ) → Degree L) (e : (inkD ι).Euler)

/-- Hypotheses in the scalar integral directions. -/
structure Setup : Prop where
  closed (x) : (d x).Closed
  double (x) : d (x+x) = (d x).scale 4
  block (x) : (d x).BlockSemistable b (fun s => latticeProbe x ⬝ₘ l s)
  symm : ∀ X Y, e X Y = e Y X
  variation : HasVariation d (fun x y => e (latticeProbe x) (latticeProbe y))

variable {b l d e}

namespace Setup

variable (h : Setup b l d e)
include h

theorem finite (x) : (d x).Finite := (h.block x).finite

theorem ready : Ready d := by
  refine ready_of_block (fun A hA =>
    ParLaw.of_le (h.variation.parallelogram h.closed h.finite hA) ?_) h.block
  intro x
  change (d (x+x)).d A = _
  rw [h.double, Degree.d_scale _ (by norm_num)]

theorem captures : Captures d (extract d) := h.ready.captures

theorem block_extract : (extract d).BlockSemistable b l :=
  h.captures.block h.block

theorem closed_extract : (extract d).Closed := h.captures.closed h.closed

variable {κ : Type} [Fintype κ] {U : κ → L} {a : κ → ℝ}

theorem aligned (x) :
    (extract d).Aligned (d x) (latticeProbe x) where
  nonneg := latticeProbe_nonneg x
  part := {
    reg := fun k => (h.captures.reg _).mp k x
    d := fun k => h.captures.view k x }
  solves {κ} _ {U} hU {a} ha := by
    obtain ⟨_,hb⟩ := (h.block x).bounded
    refine ⟨_, ((h.closed x).fee U a).maximizer_probe ((hb.fee U a).finite),
      h.captures.regular.mpr fun y => ?_⟩
    exact (h.variation x y 0 a ha U (fun j => (h.captures.reg _).mp (hU j) _)
      ((d x).fee U a) rfl (fun _ => (d x).d_fee U ha)).1

theorem call (x) :
    ((extract d).view (latticeProbe x)).CallPart (d x) :=
  (h.aligned x).callPart (h.closed x).regularUSC

open MatrixDegree

private theorem slopes (hU : ∀ j, (extract d).reg (U j)) (ha : 0 ≤ a) (x y : ι → ℤ) (r) :
    (extract d).PaysSlopes e U () (rvec x) a
      ((extract d).opt (bid (latticeProbe x) U a)) (rvec y) (rvec r) := by
  rw [PaysSlopes, due_slopes _ _ _ _ _ _ _ rfl, eval_bid]
  have hup (j) : (inkD ι).probe () (rvec y + rvec r j • rvec x) ⬝ₘ (extract d).d (U j) =
      (d (y + r j • x)).d (U j) := by
    rw [← h.captures.probe (hU j), latticeProbe, rvec_add, rvec_zsmul]
    rfl
  simp_rw [hup, HeckeWeil.AR.pair_comm (indic _)]
  rw [← latticeProbe, ← latticeProbe, h.captures.spread ((h.aligned x).attains hU ha).regular,
    (h.aligned x).opt_eq hU ha]
  exact (h.variation x y r a ha U (fun j => (h.captures.reg _).mp (hU j) _)
    ((d x).fee U a) rfl (fun _ => (d x).d_fee U ha)).2

theorem paid (hU : ∀ j, (extract d).reg (U j)) (ha : 0 ≤ a) (x : ι → ℤ) :
    (extract d).PaidProbe e U () (rvec x) a where
  attains := (h.aligned x).attains hU ha
  cross _ hn := (hn rfl).elim
  mix y _ _ hb hc := ((h.aligned x).attains hU ha).ok.mix_of_slopes hU ha
    (paysSlopes_of_int (h.slopes hU ha x) y) hb hc

theorem probeChecks : (extract d).ProbeChecks e where
  finite := h.block_extract.finite
  symm := h.symm
  pass hU _ := pass_of_int h.block_extract.finite fun x =>
    pass_of_paid h.block_extract.finite fun _ ha => h.paid hU ha x

end Setup
end C11.D.Lattice
end OAI.NumberTheory.BSD
