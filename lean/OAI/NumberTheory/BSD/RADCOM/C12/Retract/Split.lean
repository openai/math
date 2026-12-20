module

public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Integral
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Splitting integral retracts

Given generic splitting of an integral idempotent, we find integral
structure (`retract_spec`). Moreover an integral retract is saturated,
so computes degrees on its image (`IRetract.deg_map`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Arr Ob

theorem Sheet.Retract.proj {C : Sheet} {X Y : C.Ob} {i p : C.Arr}
    (R : Retract X Y i p) : (i ⊚ p).Proj Y :=
  ⟨⟨R.right.src,R.left.tgt⟩, R.idem⟩

namespace Coh
variable {W : Coh} {A B : W.C.Ob} {i p : W.G.Arr} {X : W.G.Ob}

namespace IRetract
variable (R : W.IRetract A B i p)
include R

theorem saturated : W.Saturated B (W.lift A B i).im := by
  rw [← R.lift.im, ← R.lift.proj.ker_rest]
  exact R.right.saturated_ker R.lift.proj.rest.toOn

theorem deg_map {U} (h : W.Reg A U) : W.deg B (i.map U) = W.deg A U := by
  rw [← R.inc.eta_lift]
  exact h.deg_map_of_mono R.lift.left R.lift.mono R.saturated

theorem reg_map_iff {U : W.G.Cut} (hu : U ≤ (W.η.ob A).full) :
    W.Reg B (i.map U) ↔ W.Reg A U :=
  ⟨fun h => (R.gen.mono.comap_map (R.inc.on.src.symm ▸ hu)) ▸ R.inc.reg_comap h,
    R.inc.reg_map⟩

theorem reg_im : W.Reg B i.im := by
  rw [← map_full R.inc.on.src]
  exact R.inc.reg_map R.left.reg_full

theorem d : W.d A = W.deg B i.im := by
  rw [← map_full R.inc.on.src, R.deg_map R.left.reg_full, deg_full]

end IRetract

variable [W.Strict]

/-- Canonical inclusion case of splitting. -/
theorem Reg.iRetract {U} (h : W.Reg B U)
    (R : Retract ((W.η.ob B).sub U) (W.η.ob B) ((W.η.ob B).incl U) p)
    (e : W.Integral B B ((W.η.ob B).incl U ⊚ p)) :
    W.IRetract (W.pre B U) B ((W.η.ob B).incl U) p :=
  ⟨h.integral_incl, (h.integral_incl_comp R.right.tgt).mp e, by rw [R.comp, h.eta_pre]⟩

variable (W)

theorem exists_iRetract (R : Retract X (W.η.ob B) i p)
    (e : W.Integral B B (i ⊚ p)) : ∃ A, W.IRetract A B i p := by
  have reg : W.Reg B i.im := by
    rw [← R.im, ← map_full e.on.src]
    exact e.reg_map e.left.reg_full
  have hi := R.left
  have hp := R.right
  let j := (W.η.ob B).incl i.im
  -- Generic comparison k : sub → X. Transport pre along k.
  obtain ⟨k, hk, ik, sq⟩ : ∃ k, (k :ₒ (W.η.ob B).sub i.im ⟶ X) ∧ k.Iso ∧ i ⊚ k = j :=
    ⟨j.into i, by unfold j; wt,
      iso_into (mono_incl ..) R.mono (by wt) (im_incl reg.le),
      comp_into R.mono (by unfold j; wt) (im_incl reg.le).le⟩
  have sq' : j ⊚ k.inv = i := by rwₒ [← sq, comp_assoc, ik.comp_inv, comp_id]
  have tr := W.transport_isom reg.bundle_pre (hk.src.trans reg.eta_pre.symm) ik
  refine ⟨W.transport (W.pre B i.im) k, ?_, ?_, ?_⟩
  · have t := reg.integral_incl.comp tr.inv.toIntegral
    rwa [sq'] at t
  · have pk : W.Integral B (W.pre B i.im) (k.inv ⊚ p) := by
      rwₒ [← reg.integral_incl_comp, ← comp_assoc, sq']
      exact e
    have t := tr.toIntegral.comp pk
    rwa [← comp_assoc, ik.comp_inv, id_comp (by wt)] at t
  · rw [R.comp, ← tr.on.tgt, hk.tgt]

theorem retract_spec (R : Retract X (W.η.ob B) i p)
    (e : W.Integral B B (i ⊚ p)) :
    W.IRetract (W.retract B i p) B i p :=
  Classical.epsilon_spec (W.exists_iRetract R e)

theorem IRetract.retract_eq {W : Coh} [W.Strict] {A B i p}
    (R : W.IRetract A B i p) : W.retract B i p = A :=
  (W.retract_spec R.gen R.projector).unique R

end Coh
end OAI.NumberTheory.BSD.RADCOM
