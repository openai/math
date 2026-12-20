module
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.ST.CosetService
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.PhaseTape
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Frame
import OAI.NumberTheory.BSD.RADCOM.ST.Haar
import OAI.NumberTheory.BSD.RADCOM.ST.Sigma
import OAI.NumberTheory.BSD.RADCOM.ST.Propagate
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Density
import OAI.NumberTheory.BSD.RADCOM.Cat.Length

namespace OAI.NumberTheory.BSD.RADCOM.ST
open PhaseRF Filter OAI.NumberTheory.HeckeWeil.AR Sheet

section

variable [EvalTheory] [KernelTheory]
  {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
  {U : Ultrafilter ℝ}

private theorem band [CheapService] (h : F.Seeded R) (hU : U.toFilter ≤ atTop)
    {w : ℝ} (hw : 0 < w) :
    R.BandKill U w (fun P => len (F.ker w P) / F.fam.ρ) :=
  Coset.bandKill_of_triple (h.tapeLaws hw)
    (Coset.tripleKill_of_cheap (h.tapeLaws hw) hU
      (fun _ => R.isOpen_excess U w) (CheapService.cheap h hU hw))

private theorem from_kill (h : F.Seeded R) (hU : U.toFilter ≤ atTop)
    (kill : ∀ w > 0, R.ExcessKill U w (fun P => len (F.ker w P) / F.fam.ρ)) :
    R.σ U = kappa G ∧ F.Haar ∧ F.Interpolates := by
  obtain ⟨hh, hs, hr⟩ := haar_interpolation (R.σ_time hU)
    (fun _ hw => (h.tapeLaws hw).r_zero)
    (fun _ hw => (h.tapeLaws hw).r_nonneg)
    (fun _ hw => (h.tapeLaws hw).r_lip) kill
  refine ⟨hs, hh, fun w P => ?_⟩
  rcases lt_or_ge 0 w with hw|hw
  · rw [← hr w hw P, mul_div_cancel₀ _ h.ρ_pos.ne']
  · rw [max_eq_right (sub_nonpos.mpr (hw.trans P.mass_nonneg)), mul_zero]
    exact le_antisymm
      ((len_mono (h.k.host_ker w P).le).trans_eq
        ((h.rf.rank_T w).trans (by rw [max_eq_right hw, mul_zero])))
      (Cut.len_nonneg _)

public theorem prefull_of_haar [CheapService] (h : F.Seeded R) (r : R.Haar) : F.Prefull R := by
  have hU := Ultrafilter.of_le (atTop (α := ℝ))
  obtain ⟨-, hh, hi⟩ := from_kill h hU (fun _ hw => r.excessKill hU (band h hU hw))
  exact ⟨h, r, hh, hi⟩

end

public theorem finish [EvalTheory] [KernelTheory] [CheapService] [CosetService] :
    FinishService where
  haar {_} _ _ {_ _ _ R} h full {_} trace minimal := R.haar_iff.mpr fun _ hU =>
    let gen := R.generates density trace minimal (CosetService.coset h full)
    (from_kill h hU (fun _ hw => R.propagate gen hU hw
      (h.tapeLaws hw).r_nonneg (h.tapeLaws hw).r_subadd
      (CheapService.cheap h hU hw) (band h hU hw))).1

end OAI.NumberTheory.BSD.RADCOM.ST
