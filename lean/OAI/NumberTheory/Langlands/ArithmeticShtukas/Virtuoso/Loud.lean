module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus
import OAI.NumberTheory.Langlands.Cyc.CycloBasic
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Large rotated through gaps by shifting samples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open FundamentalCurve Cyc
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
  {d : Donor T.K} {n : ℕ} {X Y : B.R.N}

local notation "S" => T.atLevel d.joined
local notation "H" => T.atLevel (d.rung n)

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {F : TFun B.R.N (FB C)} {f : Cantata d F} {s}
variable (c : Chorus d s f)
local notation "go" => WireSys.RightAct.act (T.atLevelAct d.joined)

open Filter Topology

include c

private theorem spun (x : (S).sys.pred X) {z : K d.p} (hz : Good z)
    {g} (hg : g ∈ d.good) (a : T.Z) (t : ℝ) :
    f.cut (pow (d.chi g) z) t (go a x) = f.cut z t (go a (go (1,g⁻¹) x)) := by
  let h := a.2⁻¹ * g * a.2
  have hh : h ∈ d.good := Subgroup.Normal.conj_mem' inferInstance g hg a.2
  have pe : d.chi h = d.chi g := by
    rw [show h = _ from rfl, map_mul, map_mul, map_inv]
    rw [mul_assoc, mul_comm (d.chi g), inv_mul_cancel_left]
  have eq : a * (1,h⁻¹) = (1,g⁻¹) * a := by
    ext
    · simp
    · simp [h, mul_assoc]
  apply congrArg (genRed t)
  change f.genCut _ _ = f.genCut _ _
  rw [← pe, c.spin hz h hh, ← WireSys.RightAct.act_mul_app, eq, WireSys.RightAct.act_mul_app]

private theorem sample_shift (m : ℤ) (x : (S).sys.pred X) (t : ℝ) :
    f.cut (base d.p m) t (go ((d.F ^ m)⁻¹) x) = s.cut t ((S).incl x) := by
  apply congrArg (genRed t)
  change f.genCut _ _ = s.genCut _
  rw [c.sample, T.incl_atLevelAct, ← WireSys.RightAct.act_mul_app, inv_mul_cancel,
    WireSys.RightAct.act_one_app]

private theorem rate {z w : K d.p} (hz : Good z) (hw : Good w)
    (x y : (S).sys.pred X) (u : ℝ) :
    gap (f.cut z (u * v z) x) (f.cut z (u * v z) y) / (u * v z) =
      gap (f.cut w (u * v w) x) (f.cut w (u * v w) y) / (u * v w) := by
  have div (a b : ℝ) : a / (u * b) = (a / b) / u := by
    rw [div_eq_mul_inv a, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc]
  rw [div, div]
  congr 1
  rw [gap, gap, sub_div, sub_div]
  exact congrArg₂ _ (c.law hz hw u (.cut x)) (c.law hz hw u (.inf (.cut x) (.cut y)))

theorem loud (x : (S).sys.pred X) {g h} (hg : g ∈ d.good) (hh : h ∈ d.good)
    {r : ℝ} (hr : r < gap (go (1,g⁻¹) x) (go (1,h⁻¹) x))
    {t : ℝ} (ht : 0 < t) (R : ℝ) :
    ∃ a : T.Z, ∀ z : K d.p, Good z → v z ≤ R →
      r * t ≤ gap (f.cut (pow (d.chi g) z) t (go a x)) (f.cut (pow (d.chi h) z) t (go a x)) := by
  let y := (S).incl (go (1,g⁻¹) x)
  let w := (S).incl (go (1,h⁻¹) x)
  have he : ∀ᶠ u in atTop, r ≤ gap (s.cut u y) (s.cut u w) / u := by
    apply (tendsto_gap_genRed (s.genCut y) (s.genCut w)).eventually
    apply le_mem_nhds
    exact lt_of_lt_of_eq hr (((s.gap_app y w).trans ((S).incl.gap_app _ _)).symm)
  obtain ⟨u,hu,hd⟩ : ∃ u : ℝ, 0 ≤ u ∧ ∀ t ≥ u, r ≤ gap (s.cut t y) (s.cut t w) / t := by
    obtain ⟨u,hu⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 0))
    exact ⟨u,(hu u le_rfl).2,fun t ht => (hu t ht).1⟩
  obtain ⟨m,hm⟩ := ((tendsto_v_base d.p).eventually (eventually_ge_atTop (u * R / t))).exists
  have hv := good_base d.p m
  refine ⟨(d.F ^ m)⁻¹, fun z hz hzR => ?_⟩

  apply (le_div_iff₀ ht).mp
  rw [spun c x hz hg, spun c x hz hh, ← div_mul_cancel₀ t hz.vpos.ne', rate c hz hv,
    sample_shift c, sample_shift c]
  apply hd
  rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hz.vpos, mul_comm t]
  exact (mul_le_mul_of_nonneg_left hzR hu).trans ((div_le_iff₀ ht).mp hm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
