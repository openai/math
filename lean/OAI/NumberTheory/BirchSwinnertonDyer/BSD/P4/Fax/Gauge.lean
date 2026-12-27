module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT

/-!
# Clearance gauge

A heavy seam on the outside (departing) axis suffices to detect the
arrival pin, independently of all other twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist

variable {C : Context} {W : WX C} {i j : W.I} {t : W.T}

structure Spare (j : W.I) (t : W.T) : Prop where
  leg : t.leg j = 0
  width : ∀ k, t.twist.width j k = C.R.b

namespace Route
variable {E : Cut Seam} (r : Route i j E)
include r

private lemma width (s : Spare j t) (k) :
    (t - (edge i j E).val).twist.width j k = C.R.b - E.val.nu := by
  simp only [twist_sub,Twist.width_sub,edge,coe_edgeCut,twist_pair,Twist.width_pair_right r.ne,
    Pi.sub_apply,Ctrl.sub_apply,s.width]
  rw [← Seam.mass_rev]
  rfl


variable [Subsingleton W.α]

private lemma low (s : Spare j t) (mass : C.R.b < E.val.nu)
    (m : Msg) (h) (x : Wrd W.I) (hx : j ∉ x.axes) :
    Limits.IsZero ((Γ (QSlot (W.station.X (fun _ => x)) [m.q W i h])).obj
      (t - (edge i j E).val)) := by
  apply Γ_zero_iff.mpr
  have hw : W.Valid (fun _ => x) := ((m.line i h).solid x).valid
  have f : W.Rooted false [m.q W i h] [i] := ⟨0,.cons (.mark (.pin _)) (by simp) .nil⟩
  apply (W.loose_ord (.clear _)).lower_slack hw f _ (Away.nil.pin r.ne.symm _) (by simp [r.ne.symm])
  refine ⟨_,sub_pos.mpr mass,fun k => ?_⟩
  rw [Ctrl.neg_apply,r.width s]
  simp [WX.margins,s.leg,WW.margin_of_notMem _ _ _ hx]


theorem reach_mono (s : Spare j t) (mass : C.R.b < E.val.nu)
    (m : Msg) (h) (x : Wrd W.I) (hx : j ∉ x.axes) :
    Mono (((r.reach m h).turn t).ink x) := by
  rw [Sheet.Edge.turn_ink (r.reach m h)]
  change Mono ((Γmap (QSlot.res _ _ (_ :: _) _)).app t)
  erw [QSlot.res_cons_pi]
  exact ((((r.joint m h).solid x).reg.head.exact_sections t).mono_iff.mpr
    ((r.low s mass m h x hx).eq_of_src _ _))

end Route
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
