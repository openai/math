module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundBasic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing

/-! Existence of bounds (Serre vanishing). -/

public section

open _root_.AlgebraicGeometry CategoryTheory Filter
namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod} {L : X.Line}

lemma FP.exists_regular (h : M.FP) (pol : L.Polarized) :
    ∃ b : ℤ, 0 ≤ b ∧ M.Regular L b := by
  obtain ⟨_,_,_,f,_⟩ := pol.proper
  have := pol.noetherian
  obtain ⟨d,hd,hv⟩ := pol.ample.exists_isVeryAmple f
  obtain ⟨ι,_,g,_,e⟩ := hv.exists_closed
  have ev : ∀ᶠ n : ℕ in atTop, (M.twist (L^n)).Acyclic := by
    apply LineBundle.eventually_of_progressions hd
    intro r
    filter_upwards [OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Twists.vanishing_affine f g (h.twist (L^r))] with n hn
    rw [pow_add, pow_mul, ← twist_twist]
    exact Acyclic.of_equiv hn ((M.twist _).twistIso (e.pow n))
  obtain ⟨b,hb⟩ := eventually_atTop.mp ev
  refine ⟨b, by omega, ?_⟩
  intro n hn
  lift n to ℕ using by omega
  rw [zpow_natCast]
  exact hb _ (by omega)

lemma VB.exists_bound (h : M.VB) (pol : L.Polarized) :
    ∃ b : ℤ, 0 ≤ b ∧ M.HasBound L b := by
  obtain ⟨a,ha,ra⟩ := h.fp.exists_regular pol
  obtain ⟨b,hb,rb⟩ := h.dual.fp.exists_regular pol
  exact ⟨max a b, by omega, h, ra.mono (le_max_left ..), rb.mono (le_max_right ..)⟩

end OAI.NumberTheory.Transcendence.ModSh
