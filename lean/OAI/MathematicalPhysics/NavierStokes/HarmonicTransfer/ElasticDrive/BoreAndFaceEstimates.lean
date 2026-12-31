module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.BoreBounds.AreaAndFluxEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ElasticDrive.BoreBounds

open Analysis.AsymptoticField Set Packet
open scoped FastPack
open ContinuousLinearMap renaming map_add → ladd, map_zero → lzero, map_sub → lsub

variable [Scale] {μ : Bool} {w : Width} {s : State}

@[expose] public section

section

lemma half_over {R} : WOver (ExteriorPotential.half : Skt) tWeight R (.const 1) := by
  rw [ExteriorPotential.half_real]
  exact (WOver.cone.smul _).mono (by cost_le)

namespace Raw

variable (h : Raw μ w s)
include h

lemma valid : ExteriorPotential.Valid s.iY := by
  rw [ExteriorPotential.Valid, iY_sub]
  exact (h.diY.bound.mono (by cost_le)).norm_const

variable [Vacuum] [ExteriorPotential.API]

lemma outputs : ExteriorPotential.Outputs fun g => Good w (g s.iY s.iF) :=
  iY_outputs h.valid h.diY.good h.iF.good

lemma dip_good : Good w s.dip := (h.outputs.pressure .inner).add h.inp.feed.good.ip

end Raw

variable {R : Set (𝓡 × 𝓡)}

lemma cv_bound [PatchSet R] {f : Skt} {c} (hs : Macro w f)
    (hf : WOver f tWeight R c) :
    WOver (cv f) tWeight R
      ((tCost w).had c ⊔ ‖U‖ • zCost.had c) :=
  (hf.dt hs.t).add ((hf.dz hs.z).smul _)

lemma cv_rough [PatchSet R] {f : Skt} {m : ℝ} (hs : Macro w f)
    (hf : WOver f tWeight R (.const m)) (hm : 0 ≤ m) :
    WOver (cv f) tWeight R (.const (‖K‖ * m)) := by
  exact (cv_bound hs.wide hf).mono (by cost_le [hm])

variable [Vacuum]

abbrev flat (s : State) := ExteriorPotential.flatPot .inner s.iF
abbrev bern (s : State) := ExteriorPotential.bern .inner s.iY s.iF
abbrev pot (s : State) := ExteriorPotential.pot .inner s.iY s.iF

structure LocalVac (s : State) (R : Set (𝓡 × 𝓡)) (m : ℝ) : Prop where
  pot_sub : WOver (pot s - flat s) tWeight R (.const (m * m))
  bern : WOver (bern s) tWeight R (.const (m * m))

lemma dip_eq (s : State) : s.dip = -cv (pot s) + red (bern s) + s.feed.ip := by
  rw [State.dip, ExteriorPotential.pressure_eq, cv_coe]

lemma dip_add (s : State) :
    s.dip + cv (flat s) = -cv (pot s - flat s) + red (bern s) + s.feed.ip := by
  rw [dip_eq, cv_sub, neg_sub, sub_eq_add_neg, add_comm _ (cv (flat s)),
    ←add_assoc, ←add_assoc]

namespace Raw

variable [ExteriorPotential.API] (h : Raw μ w s)
include h

lemma flatMacro : Macro w (flat s) := (h.outputs.flatPot .inner).macro
lemma potMacro : Macro w (pot s) := (h.outputs.pot .inner).macro
lemma bernMacro : Macro w (bern s) := (h.outputs.bern .inner).macro

lemma dip_error [PatchSet R] {m} (hv : LocalVac s R m) :
    WOver (s.dip + cv (flat s)) tWeight R (.const (max (‖K‖ * (m * m)) tol)) := by
  rw [dip_add]
  have hm := mul_self_nonneg m
  have he := cv_rough (h.potMacro.sub h.flatMacro) hv.pot_sub hm
  have hb := hv.bern.red h.bernMacro.z
  exact (he.neg.add_same (hb.le (le_mul_of_one_le_left hm (by tfast)))).cadd
    (h.inp.feed.bounds.ip.restrict (subset_univ _))

omit [ExteriorPotential.API] in
lemma localVac [ExteriorPotential.WSharpAPI] {m : ℝ} [PatchSet R]
    (hm : 0 ≤ m) (hme : m ≤ Real.exp (-0.30))
    (hy : WOver s.diY tWeight R (.const m))
    (hf : WOver s.iF tWeight R (.const m))
    (hc : WOver (cv s.diY) tWeight R (.const m)) : LocalVac s R m := by
  have hv := ExteriorPotential.wsharp h.valid (yMacro h.diY.good) h.iF.good.macro hm hme hm
    (by rw [iY_sub]; exact hy) hf
  refine ⟨hv.pot_sub, ?_⟩
  have hy' : WOver s.iY tWeight R (.const 1) := by
    rw [iY_eq]
    exact half_over.add_same (hy.le (hme.trans (by tfast)))
  rw [bern, ExteriorPotential.bern, ExteriorPotential.bernTerm, cv_coe, cv_iY]
  have sq (d) := (hv.vel d).cpow 2
  have hl : 1 * m ^ 2 ≤ m * m := by rw [one_mul, pow_two]
  exact (((hv.vel _).cmul hc).sub_same ((half_over.cmul (sq _)).le hl)).sub_same
    ((hy'.cmul ((sq _).add_same (sq _))).le hl)

end Raw
end

/-!
## Bore pressure

Global and sharper far-field estimates, at direct trials. Upstream
we need the full rate gain twice; downstream in the narrow case we
need one gain.
-/

section

/-- Envelope for the largest (K) bore response allowed at trials. -/
abbrev big := ‖A‖ * ‖D‖ ^ 480

abbrev dipCost : Cost := ⟨lowErr, price, big⟩

/-- Precision also used in the impedance estimate. -/
abbrev linearErr := ‖A‖ * Real.exp (-0.2875)

variable [Vacuum] [ExteriorPotential.WSharpAPI]

namespace Raw

variable (h : Raw μ w s)
include h

lemma vac : LocalVac s univ big :=
  h.localVac (by tfast) (by tfast) (h.diY.bound.mono (by cost_le))
    (h.iF.bound.mono (by cost_le)) (h.diY.convect.bound.mono (by cost_le))

lemma flat_bound : WOver (flat s) tWeight univ njCost :=
  (ExteriorPotential.wover_flatPot h.iF.good.macro h.iF.bound).mono
    (by cost_le)

lemma pot_bound : WOver (pot s) tWeight univ njCost := by
  have he := h.vac.pot_sub.mono (show _ ≤ njCost by cost_le)
  rw [← sub_add_cancel (pot s) (flat s)]
  exact he.add_same h.flat_bound

variable [ExteriorPotential.API]

lemma linearize : WOver (s.dip + cv (flat s)) tWeight univ (.const linearErr) :=
  (h.dip_error h.vac).le (by tfast)

lemma dip : WOver s.dip tWeight univ dipCost := by
  have hl : WOver (cv (flat s)) tWeight univ dipCost :=
    (cv_bound h.flatMacro h.flat_bound).mono (by cases w <;> cost_le)
  have he := h.linearize.mono (show _ ≤ dipCost by cost_le)
  rw [← add_sub_cancel_right s.dip (cv (flat s))]
  exact he.sub_same hl

end Raw

/-! ### Upstream -/

namespace Raw

variable (h : Raw μ w s) {z : 𝓡}
include h

lemma vac_up (hz : ZLeft ‖B‖ z) : LocalVac s (ZPatch z) (Real.exp (-5)) :=
  have he := mul_le_of_le_one_right (Real.exp_pos (-5)).le (zGain_le z)
  h.localVac (by tfast) (by tfast) (h.diY.up hz) ((h.iF.up hz).le he)
    ((h.diY.convect.up hz).le he)

lemma flat_up (hz : ZLeft ‖B‖ z) : WOver (cv (flat s)) tWeight (ZPatch z) (u2 z) := by
  have hf := (h.iF.up_t hz).add_same (vert_drift.wPatch (h.iF.up_z hz))
  have hm := h.iF.good.macro
  have hl := ExteriorPotential.wover_flatPot (hm.dt.add (hm.dz.smul U)) hf
  rw [ladd, LinearMapClass.map_smul_of_tower,
    ExteriorPotential.flatPot_dt, ExteriorPotential.flatPot_dz] at hl
  exact hl.mono (by cost_le (atoms := [zGain z]) [zGain_pos z])

lemma dip_up [ExteriorPotential.API] (hz : ZLeft ‖B‖ z) : WOver s.dip tWeight (ZPatch z) (u2 z) := by
  rw [← add_sub_cancel_right s.dip (cv (flat s))]
  refine WOver.sub_same ((h.dip_error (h.vac_up hz)).mono ?_) (h.flat_up hz)
  cost_le (atoms := [zGain z]) [zGain_lower z]

end Raw

/-! ### Far downstream (narrow)

Both terms gain: convective derivative because of the slow
rates, and reduced Bernoulli term because only the angular mean
survives.
-/

lemma Raw.dip_down [ExteriorPotential.API] (h : Raw μ .narrow s) {z : 𝓡} (hz : ZRight ‖B‖ z) :
    WOver s.dip tWeight (ZPatch z) (.const (price * zGain z)) := by
  have hp : WOver (pot s) tWeight (ZPatch z) (.const price) :=
    (h.pot_bound.restrict (subset_univ _)).mono (by cost_le)
  have hb : WOver (bern s) tWeight (ZPatch z) (.const price) :=
    (h.vac.bern.restrict (subset_univ _)).le (by tfast)
  rw [dip_eq, mul_comm price]
  have ht := hp.dt_far h.potMacro hz.1
  have hz' := vert_drift.wPatch (hp.dz_far h.potMacro hz.1 (.inl rfl))
  refine (((ht.mono ?_).add_same hz').neg.add_same (hb.red_far h.bernMacro hz.1)).add_same ?_
  · cost_le (atoms := [zGain z]) [zGain_lower z]
  · exact (h.inp.feed.bounds.ip.restrict (subset_univ _)).mono
      (by cost_le (atoms := [zGain z]) [zGain_lower z])

end

end

/-!
## Assembly of the pressure estimates

The K part of pressure has to track its assigned leading value.
The rest only has size conditions.
-/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y} {f g f₀ g₀ : Packet a}

namespace Paid

lemma add (hf : Paid μ w f f₀) (hg : Paid μ w g g₀) : Paid μ w (f + g) (f₀ + g₀) where
  good := hf.good.add hg.good
  bound := hf.bound.add_same hg.bound
  approx := by rw [add_sub_add_comm]; exact hf.approx.add_same hg.approx
  up h := (hf.up h).add_same (hg.up h)
  down h he := (hf.down h he).add_same (hg.down h he)

lemma add_left (hf : Paid μ w f 0) (hg : Paid μ w g g₀) : Paid μ w (f + g) g₀ := by
  have h := hf.add hg
  rw [zero_add] at h; exact h

lemma add_right (hf : Paid μ w f f₀) (hg : Paid μ w g 0) : Paid μ w (f + g) f₀ := by
  rw [add_comm]; exact hg.add_left hf

lemma vert [Panel a] [Panel b] (hf : Paid μ w f f₀)
    {m : Packet a →L[𝓒] Packet b} (hm : Vert m) :
    Paid μ w (m f) (m f₀) where
  good := hm.good hf.good
  bound := hm.wOver hf.bound
  approx := by rw [← lsub]; exact hm.wOver hf.approx
  up h := hm.wPatch (hf.up h)
  down h he := hm.wPatch (hf.down h he)

lemma vert_zero [Panel a] [Panel b] (hf : Paid μ w f 0)
    {m : Packet a →L[𝓒] Packet b} (hm : Vert m) :
    Paid μ w (m f) 0 := by
  have h := hf.vert hm
  rw [lzero] at h; exact h

lemma small (hf : Paid μ w f f₀) : Small w f :=
  ⟨hf.good, hf.bound.mono (by cost_le)⟩

lemma decay (hf : Paid μ w f f₀) (z) :
    WOver f tWeight (ZPatch z) (.const (price * maskGain μ z)) := by
  have bound := (hf.bound.restrict (subset_univ (ZPatch z))).mono
    (show _ ≤ .const price by cost_le)
  unfold maskGain
  split
  · rw [mul_one]
    exact bound
  rename_i he
  rcases z_trichotomy (norm_nonneg B) z with hz | hz | hz
  · exact (hf.up hz).le (by cost_le (atoms := [zGain z]) [zGain_pos z, zGain_le z])
  · rw [zGain_eq hz, mul_one]
    exact bound
  · exact hf.down hz (Bool.eq_false_iff.mpr fun hh => he ⟨hh, hz⟩)

lemma press {f f₀ : Qpkt} (hf : Paid μ w f f₀) : Ride.PressBounds μ f where
  bound z := (hf.decay z).toP.mono (by
    cost_le (atoms := [maskGain μ z]) [maskGain_pos μ z, maskGain_le μ z])
  out z hz := ((hf.decay z).core_sansK hf.good.macro.core hz).toP.mono
    (by cost_le (atoms := [maskGain μ z]) [maskGain_pos μ z])
  up z hz := (hf.up hz).toP.mono (up_slack2 z)

end Paid

private lemma rCost_le : rCost ≤ pCost := by cost_le

lemma paid_zero (hg : Good w f) (hb : WOver f tWeight univ rCost)
    (hu : ∀ z, ZLeft ‖B‖ z → WOver f tWeight (ZPatch z) (u2 z))
    (hd : ∀ z, ZRight ‖B‖ z → μ = false →
      WOver f tWeight (ZPatch z) (.const (price * zGain z))) :
    Paid μ w f 0 :=
  ⟨hg, hb.mono rCost_le, by rw [sub_zero]; exact hb, hu _, hd _⟩

lemma feed_paid (hg : Good w f) (hb : WOver f tWeight univ (.const tol)) :
    Paid μ w f 0 := by
  refine paid_zero hg (hb.mono (by cost_le)) (fun z _ => ?_) (fun z _ _ => ?_)
  · exact (hb.restrict (subset_univ _)).le
      (by cost_le (atoms := [zGain z]) [zGain_lower z])
  · exact (hb.restrict (subset_univ _)).le
      (by cost_le (atoms := [zGain z]) [zGain_lower z])

lemma mask_false {μ} (z) (he : μ = false) : maskGain μ z = zGain z :=
  ite_eq_right fun h => Bool.false_ne_true (he.symm.trans h.1)

lemma g_paid {m : Mom} (hm : m.Box μ w) : Paid μ w m.g 0 := by
  refine paid_zero hm.good.g ?_ (fun z hz => (hm.up z hz).g) ?_
  · have le (z) : gCost μ z ≤ rCost := by
      cost_le (atoms := [maskGain μ z]) [maskGain_pos μ z, maskGain_le μ z]
    exact fun x hx _ => ((hm.g _).mono (le _)) x hx (mem_zPatch_self x)
  · intro z _ he
    rw [← mask_false z he]
    exact (hm.g z).le (mul_le_mul_of_nonneg_right (by tfast) (maskGain_pos μ z).le)

end

namespace Raw
variable (h : Raw μ w s)
include h

lemma pk_red : kp (red s.Pk) = red s.Pk := by
  rw [← red_kp, show kp s.Pk = _ from h.inp.kp]

lemma pk_paid : Paid μ w (red s.Pk) (red s.Pk) := by
  have hb : WOver (red s.Pk) tWeight univ (.onlyK (‖D‖ * ‖A‖)) := by
    rw [← h.pk_red]
    exact (h.inp.pk_le.red h.inp.Pk.macro.z).kp_only
  have hg := h.inp.Pk.red
  have hf (z) (hz : ‖B‖ < ‖z‖) : WOver (red s.Pk) tWeight (ZPatch z) 0 :=
    (hb.restrict (subset_univ _)).core_far hg.macro.core hz
  refine ⟨hg, hb.mono (by cost_le), ?_, ?_, ?_⟩
  · rw [sub_self]
    exact WOver.zero.mono (by cost_le)
  · exact fun hz => (hf _ hz.1).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · exact fun hz _ => (hf _ hz.1).le (mul_nonneg (by tfast) (zGain_pos _).le)

variable [Vacuum] [ExteriorPotential.API] [ExteriorPotential.WSharpAPI]

lemma dip_paid : Paid μ w (s.dip - kp s.dip) 0 := by
  refine paid_zero (h.dip_good.sub h.dip_good.kp) (h.dip.sub_kp.mono (by cost_le)) ?_ ?_
  · intro z hz
    have hh := h.dip_up hz
    exact hh.sub_same hh.kp
  · intro z hz he
    have hw := h.direct he
    subst w
    have hh := h.dip_down hz
    exact hh.sub_same hh.kp

lemma bore_paid : Paid μ w s.bore (red s.Pk) :=
  h.dip_paid.add_left h.pk_paid

end Raw

/-! ## Bore Law -/

public lemma mismatch_eq [Vacuum] (s : State) : s.mismatch = red s.Pk - kp s.dip := by
  rw [State.mismatch, State.bore, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]

variable [Vacuum] [ExteriorPotential.API] [ExteriorPotential.WSharpAPI]

namespace Raw

variable (h : Raw μ w s)
include h

lemma dip_small : Small w s.dip :=
  ⟨h.dip_good, h.dip.mono (by cost_le)⟩

public lemma edge : Edge w s where
  valid := h.valid
  diY := ⟨h.diY.good, h.diY.bound.mono (by cost_le)⟩
  iF := ⟨h.iF.good, h.iF.bound.mono (by cost_le)⟩
  dip := h.dip_small
  bore := h.bore_paid.small
  mismatch := ⟨h.bore_paid.good.sub h.dip_good,
    h.bore_paid.small.bound.sub_same h.dip_small.bound⟩
  kp := by rw [mismatch_eq, lsub, h.pk_red, kp_kp]

private lemma first (b) :
    Paid μ w (s.feed.dp b + liftY s.bore) (liftY (red s.Pk)) :=
  (feed_paid (h.inp.feed.good.dp b) (h.inp.feed.bounds.dp b)).add_left
    (h.bore_paid.vert vert_liftY)

private lemma group_core : Paid μ w (s.p .core) (red (aim s .core)) := by
  rw [aim, ite_eq_right (by decide), add_zero, ← vert_liftY.red]
  exact (h.first .core).add_right ((g_paid (h.rows .core)).vert_zero vert_priY)

private lemma group_spin : Paid μ w (s.p .spin - s.elastic) (red (liftY s.Pk)) := by
  rw [State.p, ←add_assoc _ _ s.elastic, add_sub_cancel_right, ← vert_liftY.red]
  exact (h.first .spin).add_right
    ((((g_paid (h.rows .core)).vert_zero (vert_intY _)).vert_zero vert_liftY).add_right
      ((g_paid (h.rows .spin)).vert_zero vert_priY))

private lemma p_small (he : Small w s.elastic) (b) : Small w (s.p b) := by
  cases b
  · exact h.group_core.small
  · rw [← sub_add_cancel (s.p .spin) s.elastic]
    exact ⟨h.group_spin.good.add he.good, h.group_spin.small.bound.add_same he.bound⟩

variable (he : Paid μ w s.elastic (kp (leading (s.rows .spin).n)))
include he

private lemma p_paid (b) : Paid μ w (s.p b) (red (aim s b)) := by
  cases b
  · exact h.group_core
  rw [← sub_add_cancel (s.p .spin) s.elastic, aim, ite_eq_left rfl, ladd,
    ← LinearMapClass.map_smul_of_tower, Elastic.pad_kp, red_kp]
  exact h.group_spin.add he

lemma face (b) : Face μ w s b :=
  have hp := h.p_paid he b
  { dY := ⟨(h.dY b).good, (h.dY b).bound.mono (by cost_le)⟩
    p := hp.small
    area := h.area b
    press := (hp.vert vert_liftQ).press
    decay := hp.decay
    approx := hp.approx }

end Raw

theorem boreLaw : BoreLaw where
  raw hd s hi hr he :=
    have h : Raw _ _ s := ⟨hd, hi, hr⟩
    ⟨h.edge, h.face he⟩
  coarse hd s hi hr he :=
    have h : Raw _ _ s := ⟨hd, hi, hr⟩
    ⟨h.edge, fun b => ⟨⟨(h.dY b).good, (h.dY b).bound.mono (by cost_le)⟩, h.p_small he b⟩⟩

end HarmonicTransfer.ElasticDrive.BoreBounds

namespace HarmonicTransfer.ElasticDrive

public theorem buildBore : WStep (ExteriorPotential.API ExteriorPotential.WSharpAPI) (: BoreLaw) := by
  filter_upwards with _
  intros
  exact BoreBounds.boreLaw

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
