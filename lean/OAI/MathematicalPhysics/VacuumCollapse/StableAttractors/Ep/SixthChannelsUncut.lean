module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsPanelBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase

-- internal

/-!
# Effective settings on the uncut metric
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Set Filter Topology Cyl

@[expose] public section
variable [Epoch]

/-- Ordinary settings in the interior cylinder; close to stock. -/
structure SetPoint (s : ℋ Frozen) : Prop where
  periodic : Ev (Periodic s.a Δ ∧ Periodic s.f Δ)
  lam : Ev (s.lam = 0)
  a_reg : Ev (COn ⊤ s.a (tube 1))
  f_reg : Ev (COn ⊤ s.f univ)
  f : (View.all K (X 4)).Null s.f
  a (x : ℋ (X 4)) : Ev (x ∈ tube 1) → ordinary.Sym ⊤ s.a x 1 1
  close (x : ℋ (X 4)) :
    K.g.Sym ⊤ (s.a - (station.frozen .inner).a) x 1 (H.val ^ (-0.55 : ℝ))
end

/-- Effective station settings on the (nice version of the) uncut metric. -/
public theorem uncutFIR :
    Usually (SetPoint ((station.law .inner).freeze (gUNiceOn tuned))) := /-impl-/ by
  filter_upwards [wedges, patchBase, uncutBook, stationFIR, station_good,
      station_period, station_settings] with _ w hp hu f g p set
  -- Uncut high estimates apply everywhere we sample.
  have region (y : ℋ (X 4)) (hy : Ev (y ∈ readPatch)) : EuMacro tuned y := by
    have ha : 1 ∈ levels := by constructor <;> norm_num
    exact ⟨w.to_uncut ha (by constructor <;> norm_num) (by norm_num)
      ((hp.wedge.and hy).mono fun h => h.1 _ ha h.2),
      ((w.off_actual y).mp (hp.off y hy)).norm⟩
  let u : ℋ TenF := gUNiceOn tuned
  have hv := (hu tuned (Ev.all tuned_norm)).nice
  let L : ℋ Law := station.law .inner
  change SetPoint (L.freeze u)
  have ef : Ev ((L.freeze u).f = - L.ic (L.C u)) := by
    evt [f.f, f.cap] with a b
    simp [L, Law.freeze, Law.pre, a, b]
  obtain ⟨d, _, seam⟩ := f.seamed
  have seam' : Ev ((station.par .inner).Seamed ⊤ readWindow d 0 station.L) :=
    (seam.and p).mono fun h => h.2.symm ▸ h.1
  -- Periodicity, exact identities and regularity first.
  constructor
  · evt [g, p, hv.u.periodic] with hg he hu
    rw [← he] at hu ⊢
    have link := (hg.bg.setup.inner.periodic.rep_link 0 hg.bg.geometry.geo.pos).freeze
      (.of_eq (funext hu))
    exact ⟨congrFun link.a.shift_eq, congrFun link.f.shift_eq⟩
  · exact g.mono fun hg => hg.bg.setup.inner.periodic.rep_lam _
  · exact (seam'.and g).mono fun h => h.1.a_reg (h.2.smooth _) _
  · evt [ef, f.ic.exact] with he h
    rw [he]
    exact fun _ _ => (h.cd _).neg.contDiffAt
  · -- f: reader applied to a constraint negligible on the patch.
    intro n b x _
    have ic : K.g.Sym ⊤ (L.ic (L.C u)) x 1 (1 * K.val ^ b) := by
      apply f.ic.sym
      intro y hy
      simp only [one_mul]
      exact Scale.bd_iff_dom.mp
        ((hv.vacuum_high (region y (hy.mono (·.1)))).vec.bound [] le_top b)
    exact (ic.neg.lower le_top).congr (ef.mono fun h => .of_eq h)
  · -- a: ordinary control from just the values of u.
    intro x hx
    have fixd : ∃ s₀ : Settings, Ev (station.par .inner = s₀) :=
      ⟨_, set.mono fun e => congrFun e _⟩
    have soft : Soft ordinary (station.par .inner).auxCh :=
      (SoftPanel.of_fixed fixd (seam.mono (·.channels)) (g.mono (·.bg.setup.inner.scale))).aux
    refine Gauge.Sym.add (base_fields_sym hx fixd (g.mono fun h =>
      ⟨h.bg.geometry.geo.pos, h.bg.setup.inner.periodic, h.smooth _⟩)).1
      (soft.scan_sym (W := univ) (seam'.mono (·.aux)) (Ev.all (fun _ => trivial)) ?_)
    intro y _
    obtain ⟨C, hc⟩ := hv.u.compact
    refine ⟨C, hc.mono fun h => ?_⟩
    rw [abs_one, mul_one, ← norm_unpack]
    refine le_trans ?_ (h y)
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by unfold Mat.lapse; positivity))
  · -- a difference: input closeness feeds the reader bound.
    intro x
    change K.g.Sym ⊤ (L.base.a + L.ia u - (L.base.a + L.ia (station.g .inner))) x 1 _
    simp only [add_sub_add_left_eq_sub]
    have sm : Samples Δ readPatch (View.all K (X 4)) (View.of K readPatch) :=
      samples (View.all K (X 4))
    refine f.ia.toFIR.sym_sub (sm.continuousOn (fun y _ => (hv.u.low y).uc.continuous) trivial)
      (sm.continuousOn ?_ trivial) ?_
    · intro y hy
      evt [(hv.host.low y).uc.continuous,
        (hv.host.high_close (region y hy)).uc.continuous] with a b
      simpa only [sub_sub_cancel] using a.sub b
    · intro y hy
      have a := (hv.host.high_close (region y (hy.mono (·.1)))).val
      have b := (hv.u.low_noise y).val
      have le : K.g.Dom (H.val ^ (-0.75 : ℝ)) (H.val ^ (-0.55 : ℝ)) :=
        Gauge.Dom.of_le (Ev.all (by
          intro
          rw [Real.norm_of_nonneg (Real.rpow_nonneg H.pos.le _)]
          exact le_trans (Real.rpow_le_rpow_of_exponent_le H.one_lt.le (by norm_num))
            (le_abs_self _)))
      simpa only [Pi.sub_apply, sub_add_sub_cancel] using (b.trans le).add a

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
