module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFExtension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Regularity of low prescriptions

Pack the low and linearized prescriptions from the extension/blur
and readings kits, and the full prescription from the readings and
the carrier baseline. For prices we use the settings estimates at
bandwidth zero (so arbitrarily many derivatives are free); for
agreement the change of baseline uses exact echoing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped Tactic.Generic
open View Fifth ER

-- begin internal

local notation "D" => (View.all K (X 4))
local notation "Ω" => (workV 55)

/-- Combine metric estimates with readings (which have no bandwidth cost). -/
lemma combine {d : View K (X 4)} {n : ℕ} {x y fee : ℝ}
    {g : ℋ TenF} {f : ℋ (X 4 → Aux ℝ × Ten ℝ)} (hd : d.Sub D) (hp : 0 ≤ fee)
    (hg : d.Band n x y g) (hf : (D).Band 0 0 (y + fee) f) :
    d.Band n x (y + fee) (fun x => (g x, f x)) := by
  have hn : (D).Band n 0 (y + fee) f := by simpa using hf.trade n
  exact (hg.grow (le_add_of_nonneg_right hp)).prod (hn.weaken hd le_rfl (by simp) le_rfl)

-- end internal

public theorem lfKit : Usually LFKit := /-impl-/ by
  generic e =>
    have hr := demand% rims
    have hn := demand% Fill.nominal
    have : LowBook := demand% lowBook
    have ext : ExtLFKit := hr.extLFKit
    have hl := demand% lawKit
    have sub : (workV 20).Sub Ω := of_sub (hr.work_mono (Ev.all (by norm_num)))
    have all : (Ω).Sub D := of_sub_all
    have rough : (0 : ℝ) ≤ 3 := by norm_num
    have sharp : (0 : ℝ) ≤ 0.000001 := by norm_num
    have widen : (1 : ℝ) ≤ 1.01 := by norm_num
    -- Baseline: both regular and very small.
    have db := LowBook.budget
    have ds : (D).Band 0 eps0 (-(0.5 * s * z)) (gStar - g0) := by
      apply all_reg.renew_bd db.cap
      refine LowBook.gap.bd.mono ?_
      have hz : 0 < z := Epoch.tiny_pos _
      have hz' : 0 ≤ s * z := by unfold s; have := κ_pos; positivity
      linarith only [hz']
    have base : Ev ((fun x => ((gStar-g0) x, 0)) = fullLF 0) := by
      evt [hl.changes.zero] with h
      change _ = (fun x => (((gStar-g0)+0) x, changes 0 x))
      rw [h, add_zero]; rfl
    have diff (v : ℋ TenF) :
        Ev ((fun x => (v x, changes v x)) = fullLF v - fullLF 0) := by
      evt [base]
      rw [← base]
      funext x
      exact Prod.ext (add_sub_cancel_left _ _).symm (sub_zero _).symm
    exact {
      toExtLFKit := ext
      frozen_eq := by
        evt [hl.changes.lam] with h
        intro u f
        simp only [frozen, atLF]
        have hh := h (gStar + f)
        generalize law.freeze (gStar + f) = r at hh
        cases r
        simp only [Frozen.mk.injEq]
        exact ⟨by ext; simp, hh.symm, by ext; simp⟩

      lowLF_zero := by
        evt [hl.changes.zero, ExtLFKit.low_smul (x := 1) Cap.zero 0] with h hh
        rw [zero_smul, zero_smul] at hh
        change (fun x => (low 0 x, changes 0 x)) = _
        rw [hh, h]; rfl
      lowLF_rough hh hy :=
        combine .refl rough (ExtLFKit.low_band hh) (hl.changes.rough (hh.widen widen) hy)
      lowLF_band hh hn hy :=
        combine .refl sharp (ExtLFKit.low_band hh) (hl.changes.band (hh.lower hn).low hy)
      lowLF_agrees hh hg he x hx ht :=
        (ExtLFKit.low_agrees hh.cap hg.cap he x hx ht).prodMk
          (hl.changes.agrees (hh.widen widen) (hg.widen widen) he x hx ht)
      lowLF_plot hh hp :=
        (ExtLFKit.low_plot (k := .arc) (fun t ht => (hh t ht).cap) hp).prodMk
          (hl.changes.plot (fun t ht => (hh t ht).widen widen) hp)
      lowLF_quadratic {y h} hh hy := by
        have hq := hl.changes.quadratic (hh.widen widen) hy
        change (D).Band _ _ _ (fun x => (low h x - low h x, changes h x - linChanges h x))
        simp only [sub_self]
        exact Band.zero.prod (hq.grow (by linarith only))

      linLowLF_rough hh :=
        combine .refl rough (ExtLFKit.low_band hh) (hl.lin.rough (hh.widen widen))
      linLowLF_band hh hn :=
        combine .refl sharp (ExtLFKit.low_band hh) (hl.lin.band (hh.lower hn).low)
      linLowLF_add {h g} hh hg := by
        evt [ExtLFKit.low_add hh hg, hl.lin.add (hh.mono widen) (hg.mono widen)] with hl hm
        change (fun x => (low (h+g) x, linChanges (h+g) x)) = _
        rw [hl, hm]; rfl
      linLowLF_smul {h} hh c := by
        evt [ExtLFKit.low_smul hh c, hl.lin.smul (hh.mono widen) c] with hl hm
        change (fun x => (low (c • h) x, linChanges (c • h) x)) = _
        rw [hl, hm]; rfl
      linLowLF_agrees hh hg he x hx ht :=
        (ExtLFKit.low_agrees hh hg he x hx ht).prodMk
          (hl.lin.agrees (hh.mono widen) (hg.mono widen) he x hx ht)
      linLowLF_plot hh hp :=
        (ExtLFKit.low_plot (k := .arc) hh hp).prodMk
          (hl.lin.plot (fun t ht => (hh t ht).mono widen) hp)

      fullLF_diff hv hx hy := by
        have hh := hl.changes.rough ((hv.restrict sub).widen (hx.trans widen)) hy
        exact (combine all rough hv hh).congr (diff _)
      fullLF_diff_band hv hn _ hy := by
        have hh := hl.changes.band ((hv.restrict sub).lower hn).low hy
        exact (combine all sharp hv hh).congr (diff _)
      fullLF_settings hv hy := hl.changes.rough ((hv.restrict sub).widen widen) hy
      fullLF_base := ((db.restrict all).prod .zero).congr base
      fullLF_base_sup := (((ds.restrict all).prod .zero).congr base).bd
      fullLF_band hv hx hx' hy hy' := by
        have hh := hl.changes.rough ((hv.restrict sub).widen (hx'.trans widen)) hy
        have dg := ((ds.restrict all).widen hx).grow hy'
        exact combine all rough (dg.add hv) hh
      fullLF_agrees {_ _ τ} hv hw he x hx ht := by
        have hh := hl.changes.agrees ((hv.restrict sub).widen widen)
          ((hw.restrict sub).widen widen) (he.mono (fun y hy => (sub y hy).1))
        have hd : τ.Agrees Ω (gStar-g0) (gStar-g0) := by
          intro y _ _
          refine Scale.Negl.zero.congr ?_
          evt [hn.actual.periodic, LowBook.periodic] with hn hm
          have h1 : gStar (y + τ.offset) = gStar y := hn.time.int_mul τ.epochs y
          have h2 : g0 (y + τ.offset) = g0 y := hm.int_mul τ.epochs y
          simp [h1, h2]
        exact (hd.add he x hx ht).prodMk (hh x trivial ht)
      fullLF_plot hv hp := by
        have hh := hl.changes.plot (fun t ht => ((hv t ht).restrict sub).widen widen)
          (hp.mono fun y hy => (sub y hy).1)
        have hd : (Ω).Plot .arc (fun _ => gStar-g0) :=
          fun x _ => .const_bd (db.bd.all_val x)
        exact (hd.add hp).prodMk (hh.mono fun _ _ => trivial)
    }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
