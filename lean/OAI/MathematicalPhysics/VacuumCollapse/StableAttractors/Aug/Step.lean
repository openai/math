module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-! Linear step: algebra and the seam eigenmode criterion -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
public section

variable {c : Source.Config} {p : Play c} {k : ℕ}

theorem Feed.ofReal_add (u v : Feed ℝ) : (u+v).ofReal = u.ofReal + v.ofReal := /-impl-/ by
  refine Prod.ext (funext fun _ => Complex.ofReal_add ..) (Prod.ext ?_ ?_) <;>
    exact funext fun _ => funext fun _ => Complex.ofReal_add ..

theorem Feed.ofReal_smul (a : ℝ) (u : Feed ℝ) : (a • u).ofReal = (a : ℂ) • u.ofReal := /-impl-/ by
  refine Prod.ext (funext fun _ => Complex.ofReal_mul ..) (Prod.ext ?_ ?_) <;>
    exact funext fun _ => funext fun _ => Complex.ofReal_mul ..

namespace Play

theorem Admits.ofProfile {φ : Source.Profile} (hφ : Source.Valid φ) :
    p.Admits k (.ofProfile φ) := /-impl-/ ⟨⟨hφ, Feed.Reg.zero.force⟩, Or.inl rfl⟩

theorem Window.step : p.Window false 0 p.L := /-impl-/ ⟨(zero_add _).ge, fun _ => rfl⟩

namespace Host

variable [c.Ready] (hp : p.Host) (hk : Working c k)
  {f : Bool} {s t : ℝ} (hw : p.Window f s t) (hst : s ≤ t)
  {u : Feed ℝ} {v : State c} (hu : p.Admits k u) (hv : v.Has k)
include hp hk hw hst hu hv

theorem propR_has : (p.propR f s t u v).Has k := /-impl-/
  hp.prop_has hk hw hst hu.ofReal hv

theorem propR_real (hr : v.Real) : (p.propR f s t u v).Real := /-impl-/
  hp.prop_real hk hw hst hu hv hr

theorem propR_split : p.propR f s t u v = p.propR f s t u 0 + p.propR f s t 0 v := /-impl-/
  hp.prop_split hk hw hst hu.ofReal hv

theorem propR_add {u' : Feed ℝ} {v' : State c} (hu' : p.Admits k u') (hv' : v'.Has k) :
    p.propR f s t (u+u') (v+v') = p.propR f s t u v + p.propR f s t u' v' := /-impl-/ by
  rw [propR, Feed.ofReal_add]
  exact hp.prop_add hk hw hst hu.ofReal hv hu'.ofReal hv'

theorem propR_smul (a : ℝ) : p.propR f s t (a • u) (a • v) = a • p.propR f s t u v := /-impl-/ by
  rw [propR, Feed.ofReal_smul, ← Complex.coe_smul a v, ← Complex.coe_smul a (p.propR f s t u v)]
  exact hp.prop_smul hk hw hst hu.ofReal hv _

omit hw hst

theorem stepR_has : (p.stepR u v).Has k := /-impl-/
  hp.prop_has hk .step hp.stage.pos.le hu.ofReal hv

theorem stepR_real (hr : v.Real) : (p.stepR u v).Real := /-impl-/
  hp.prop_real hk .step hp.stage.pos.le hu hv hr

theorem stepR_split : p.stepR u v = p.stepR u 0 + p.mon v := /-impl-/
  hp.prop_split hk .step hp.stage.pos.le hu.ofReal hv

theorem stepR_add {u' : Feed ℝ} {v' : State c} (hu' : p.Admits k u') (hv' : v'.Has k) :
    p.stepR (u+u') (v+v') = p.stepR u v + p.stepR u' v' := /-impl-/
  hp.propR_add hk .step hp.stage.pos.le hu hv hu' hv'

theorem stepR_smul (a : ℝ) : p.stepR (a • u) (a • v) = a • p.stepR u v := /-impl-/
  hp.propR_smul hk .step hp.stage.pos.le hu hv a

end Host
end Play

/-- Move holds at the end seam back to the beginning. -/
theorem Stage.Valid.holds_back {s : Stage} (hs : s.Valid) {a : Snap c ℂ} {v : State c}
    (hh : s.Holds k s.L a v) : s.Holds k 0 a v := /-impl-/ by
  simpa using hh.shift hs (-1)

/-- Snapshot stability criterion agrees with no eigenmodes of modulus at least one. -/
theorem Play.Host.stable_iff_no_eigen [c.Ready] (hp : p.Host) :
    p.Stable ↔ ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ x, p.mono (work c) x = z • x → x = 0 := /-impl-/ by
  have wk := work_working (c := c)
  have five := five_work (c := c)
  constructor
  · intro hs z hz x he
    obtain ⟨hlin, h₀, -⟩ := hp.response wk .step hp.stage.pos .zero x.property
    have hL := hp.stage.holds_back (hp.holdsC wk .step hp.stage.pos .zero x.property hlin h₀
      (Set.right_mem_Icc.mpr hp.stage.pos.le))
    have hzval : p.mon x.val = z • x.val := by rw [← hp.mono_val wk x, he]; rfl
    change p.Holds _ 0 _ (p.mon x.val) at hL
    rw [hzval] at hL
    have hdata := Snap.hasC_iff.mpr ⟨_, x.property, h₀⟩
    have htw := h₀.smul z
    rw [← State.decode_smul five x.property] at htw
    have ha := hs z hz _ hlin hdata (hL.agree.trans htw.symm)
    have hzero := (hL.agree.trans htw.symm).trans (ha.smul z)
    rw [smul_zero] at hzero
    have he' := (hL.agree_iff hp.stage five (.zero hp.stage)).mp hzero
    have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
    exact HScale.Space.ext ((smul_eq_zero.mp he').resolve_left hn)
  · intro hs z hz x hlin hdata htw
    have h₀ := hp.stage.holds_encode five hdata
    have hL := hp.stage.holds_back (hp.holdsC wk .step hp.stage.pos .zero h₀.has hlin h₀.agree
      (Set.right_mem_Icc.mpr hp.stage.pos.le))
    have he := (hL.agree_iff hp.stage five (h₀.smul hp.stage five z)).mp htw
    let y : Space c (work c) := ⟨_, h₀.has⟩
    have hzero := hs z hz y (HScale.Space.ext ((hp.mono_val wk y).trans he))
    exact (h₀.agree_iff hp.stage five (.zero hp.stage)).mpr (congrArg HScale.Space.val hzero)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
