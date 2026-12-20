module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Coprime
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSlope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-! Place lines and coprimality in limits -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceProofs
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable {v : ∀ i, (W i).Place} {w : V.Place}

variable [∀ i, (W i).Core]

public theorem getLines (L : Ultra U W V) [L.BundleLaws] (v : ∀ i, (W i).Place)
    (r : ℝ) (hr : ∀ᶠ i in U, (v i).weight = r) :
    ∃ w, L.Lines v w := by
  have adm (t : ℝ) : Adm U W (fun i => (v i).line t) := by
    refine ⟨.of_forall fun i => ((v i).isLine t).bundle, ?_⟩
    refine (SLaw.UI.of_tendsto
      ((1 : L.BLink).slope.slShift (tendsto_const_nhds (x := r*t)))).congr ?_
    filter_upwards [hr, (1 : L.BLink).bundle_src] with i hi b
    rw [← hi, ← (v i).slope_shift t b]
    simp [Place.shift]
  let a (t : ℝ) := L.mkBLink (adm t) 1 (.of_forall fun i => ((v i).isLine t).eta)

  refine ⟨Place.basic r (fun t => (a t).tgt) ?_ ?_ ?_ ?_ ?_ ?_, hr, fun t => (a t).pass⟩
  · obtain ⟨i, h⟩ := hr.exists
    exact h ▸ (v i).pos
  · exact BLink.tgt_eq (a := a 0) (b := 1) (.of_forall fun i => (v i).zero) rfl
  · exact fun s t => BLink.tgt_eq (a := a (s+t)) (b := a s * a t)
      (.of_forall fun i => (v i).add s t) (one_mul 1).symm
  · exact fun t => ⟨(a t).bundle_tgt, (a t).eta_tgt⟩
  · exact fun {s t} e => (a s).below (a t) rfl (.of_forall fun i => (v i).mono e)
  · intro t
    exact tendsto_nhds_unique (a t).d
      (tendsto_const_nhds.congr' (hr.mono fun i hi =>
        (show r*t = (W i).d ((v i).line t) by rw [(v i).d_line, hi])))

variable [V.Strict] [L.FractionLaws] [L.CutLaws]

public theorem coprime {v' w'} (p : L.Lines v w) (p' : L.Lines v' w')
    (h : ∀ᶠ i in U, (v i).Coprime (v' i)) :
    w.Coprime w' := by
  apply Place.coprime_of_disjoint
  rintro A ⟨s, b⟩ ⟨t, c⟩
  let x := p.red b.nonneg 1 * p'.red c.nonneg 1
  have z : w.red s 1 * w'.red t 1 = 0 := by
    apply x.tor_tgt.eq_zero
    apply le_of_tendsto x.d
    filter_upwards [h] with i hi
    change (W i).d ((v i).red s 1 * (v' i).red t 1) ≤ 0
    rw [hi.mul_eq_zero ⟨_, (v i).killed_red b.nonneg 1⟩ ⟨_, (v' i).killed_red c.nonneg 1⟩, d_zero]
  have e := congrArg (· * A) z
  rw [mul_assoc, c.red_mul_eq, one_mul, b.red_mul_eq, one_mul, zero_mul] at e
  exact e

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceProofs
