module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice

/-!
# Density against slice maps
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {L : P.RAb} {X Y : Ban 𝕜 P} {U : P.C} {f : L ⟶ X.obj}

open BanSlice

theorem IsForm.slice_zero [P.Saturated] (hf : IsForm f)
    (g : X.over U ⟶ Y.over U) (hg : (P.over U).map f ≫ g.hom = 0) : g = 0 := by
  have kill {V} (a : V ⟶ U) (x : L V) : g.hom a (f x) = 0 :=
    SliceR.congr_apply hg a x
  have lim := (X.gauge.compact_limit _ hf.lattice.compact).add
    (show Tendsto (raw _ _ g.hom) _ _ from g.cont)
  rw [add_zero, Subobject.part_image] at lim
  refine hom_ext (raw_sep (X := X.over U) (Y := Y.over U) (f := g.hom) fun t => ?_)
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto lim ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [raw_scaled_le_iff g.linear (r := Real.exp r * r / Real.exp t) (by positivity)]
  intro V a x _
  rw [mul_div_cancel₀ _ (Real.exp_ne_zero _)]
  refine le_trans (cost_bind _ ?_) (add_le_add
    (cost_le_h (Part.image ⊤ f + X.ball r) (Part.top_apply x)) le_rfl)
  intro W b hb
  refine le_trans (cost_mono fun c hc => by simpa using hc)
    (show (Y.ball _).cost (Y.obj.res b (g.hom a x)) ≤ _ from ?_)
  refine Part.cost_le_loc (((Part.add_apply ..).mp hb).bind ?_)
  rintro W' c ⟨x₁,x₂,h₁,h₂,e⟩
  refine ((Part.image_apply ..).mp h₁).mono ?_
  rintro W'' d ⟨y,-,ey⟩
  rw [g.hom.natural, g.hom.natural, Pre.res_comp, ← e, PreAb.res_add, ← ey, g.hom.app_add,
    kill, zero_add]
  exact cost_le_raw _ _ hr _ ((X.ball _).res d h₂)

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
