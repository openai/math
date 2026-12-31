module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LowTest

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SectionOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelFuse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Surface
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision
import OAI.NumberTheory.Langlands.Profile.Margin
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Diagonal characterization and transpose
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open scoped Ac

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

omit [BorelSpace G] [CompactSpace G] [T2Space G] in
private lemma thin_rect {c f : Profile G} (hc : c.Margin f) :
    ∀ᶠ g in Profile.thin G, f.Rect c g := by
  obtain ⟨δ,hδ,h⟩ := hc.uniform_right
  obtain ⟨z,_,hz⟩ := (c.hasCompactSupport.insert 1).exists_isMinOn
    (Set.insert_nonempty ..) continuous_scale.continuousOn
  have hy : ∀ᶠ y in 𝓝 (1 : TimeGroup G), 1/2 ≤ scale y⁻¹ :=
    (continuous_scale.comp continuous_inv |>.tendsto _).eventually
      (le_mem_nhds (by simp; norm_num))
  have hi : Tendsto Inv.inv (𝓝 (1 : TimeGroup G)) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : TimeGroup G)
  have hb : 0 < δ * (scale z * (1/2)) := mul_pos hδ (mul_pos (scale_pos _) (by norm_num))
  filter_upwards [Profile.eventually_thin_mem (hy.and (hi.eventually h)) hb] with g hg
  rw [Profile.thin_one] at hg
  intro x y hx hy
  have hx' : x ∈ tsupport c := subset_closure (show x ∈ Function.support c from hx.ne')
  have hxz : scale z ≤ scale x := hz (Set.mem_insert_of_mem _ hx')
  obtain ⟨hy₁,hy₂⟩ := hg.1 (show y ∈ Function.support g from hy.ne')
  refine le_trans (add_le_add le_rfl ?_) (hy₂ x hx').le
  rw [div_le_iff₀ (scale_pos _),scale_mul]
  exact (hg.2 y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hxz hy₁ (by norm_num) (scale_pos _).le) hδ.le)

namespace Good

variable [SecondCountableTopology G] {R : Arith} [Arith.Ambient R]
  {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [CoreAPI] [GermAPI] [SuccessiveAPI] [UpperAPI]
  {k l : KernelSource R G} (hk : k.Good s m) (hl : l.Good s m)
  {f : Profile G} {w v : ℝ}
include hk hl

lemma le_diag (hw : 0 ≤ w) (hv : 0 ≤ v) (hf : LowerSemicontinuous f)
    {Z : Sb ((k.T w).gen ⊗ₒ (l.T v).gen)} :
    Z ≤ k.diagonal l s w v f ↔
    ∀ a b, f.Rect a b → Z ≤ (k.ker w a).boxPlus (l.ker v b) := by
  refine ⟨fun hz a b h => hz.trans (hk.diag_rect hl hw hv
    (.of_forall fun y => .of_forall fun x => @h x y)), fun hz =>
    (hl.secLaws.le_sections hv (hk.ker_core hw f)).mpr fun ε hε => ?_⟩
  obtain ⟨c,hc,hd⟩ := Profile.exists_margin hf (div_pos hε hk.mult_pos)
  filter_upwards [thin_rect hc] with g hg z
  rw [test,hk.act_kernel hw]
  refine (gap_mono_left (hz _ _ (hg.right z)) _).trans ?_
  rw [Sb.gap_boxPlus_left, mul_comm _ ε]
  have h := hk.dist_ker_le hw (c.right z) (f.right z)
  rw [Profile.dist_right] at h
  apply mul_le_mul ((gap_le_rdist ..).trans (h.trans
    (((lt_div_iff₀' hk.mult_pos).mp hd).le))) _ _ hε.le
  · change (l.T v).rank - _ ≤ _
    rw [hl.source.rank hv]
    simpa using hl.codim_ker_le hv (g.right z)
  · exact sub_nonneg.mpr ((rk_mono le_top).trans_eq (Sb.rk_top _))

lemma diag_dual (hw : 0 ≤ w) (hv : 0 ≤ v) (hf : LowerSemicontinuous f) :
    k.diagonal l s w v f = (tBraid _ _).hom.pull (l.diagonal k s v w f.dual) := by
  let p := tBraid (k.T w).gen (l.T v).gen
  apply le_antisymm
  · rw [← Mor.push_le_iff,hl.le_diag hk hv hw (dual_lsc hf)]
    intro a b h
    rw [← Sb.braid_push_boxPlus]
    exact Mor.push_mono _ ((hk.le_diag hl hw hv hf).mp le_rfl b a (Profile.rect_dual.mp h))
  · rw [hk.le_diag hl hw hv hf]
    intro a b h
    rw [← p.hom_monic.pull_push ((k.ker w a).boxPlus _),Sb.braid_push_boxPlus]
    exact Mor.pull_mono _ ((hl.le_diag hk hv hw (dual_lsc hf)).mp le_rfl b a h.dual)

lemma surface_transpose (hf : LowerSemicontinuous f) (w v : ℝ) :
    k.surface f w v = l.surface f.dual v w := by
  rcases lt_or_ge w 0 with hw|hw
  · rw [hk.surface_zero_left f (hw.le.trans f.mass_nonneg),
      hl.surface_zero_right _ _ hw.le]
  rcases lt_or_ge v 0 with hv|hv
  · rw [hl.surface_zero_left _ (hv.le.trans f.dual.mass_nonneg),
      hk.surface_zero_right _ _ hv.le]
  rw [k.surface_rw hw,l.surface_rw hv,div_eq_div_iff hk.mult_pos.ne' hl.mult_pos.ne',
    mul_comm _ l.mult, mul_comm _ k.mult,
    ← hl.secLaws.rk_sections hv (hk.ker_core hw f),
    ← hk.secLaws.rk_sections hw (hl.ker_core hv f.dual)]
  change rk (k.diagonal ..) = rk (l.diagonal ..)
  rw [hk.diag_dual hl hw hv hf,IsoA.pull_eq_push]
  exact Length.sb_push_monic _ (IsoA.inv_monic _) _

theorem pairLaws : k.PairLaws l s where
  rectangles hw hv _ hf := by
    refine le_antisymm (le_iInf fun _ => le_iInf fun _ => le_iInf fun h =>
      (hk.le_diag hl hw hv hf).mp le_rfl _ _ h)
      ((hk.le_diag hl hw hv hf).mpr ?_)
    exact fun a b h => iInf_le_of_le a (iInf_le_of_le b (iInf_le _ h))
  diagonal_dual hw hv _ hf := hk.diag_dual hl hw hv hf
  transpose := hk.surface_transpose hl
  height_eq hf w := hk.toRankLaws.height_eq_of_surface hl.toRankLaws w fun _ =>
    (hk.surface_transpose hl hf ..).trans (hl.surface_transpose hl hf ..).symm
  diagonal_le hw hv _ _ _ h :=
    hk.diag_rect hl hw hv (.of_forall fun y => .of_forall fun x => @h x y)
  masked hw hv _ _ _ h :=
    hk.masked_rect hl hw hv (.of_forall fun y => .of_forall fun x => @h x y)
  remove hv _ _ _ hx hy _ hw := hk.remove_prior hl hv hx hy hw
  push_sections hw hv _ hp _ _ hx := hk.push_tape hl hw hv hp hx
  pull_sections hw hv _ hp _ _ hx := hk.pull_tape hl hw hv hp hx

end Good
end KernelSource

/-- Kernel proof from core, germ and test blocks. -/
theorem KernelAPI.of_tests [CoreAPI] [GermAPI] [SuccessiveAPI] [UpperAPI] :
    KernelAPI where
  laws hk := ⟨hk.secLaws,(hk.toRankLaws.surfaceLaws hk.secLaws (hk.pairLaws hk)
    (fun hf _ hw => hk.zero_capacity hw hf)).regular, fun hl => hk.pairLaws hl⟩
  jet := KernelSource.Good.jet_error

end OAI.NumberTheory.Langlands.ArithmeticIntersections
