module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Cage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SlotRank
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws

/-!
# Torsion criterion
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {R : Arith} (k : KernelSource R G) (w : ℝ) (f : Profile G) {X : R.C}

theorem slotProj_wr_epic (X : R.C) : (k.slotProj w f ▷ₐ X).Epic :=
  (R.rightExact_right X).map_epic (k.slotProj_epic w f)

theorem rk_cage_sub (S T : Sb X) :
    R.rk (k.cage w f S).obj - R.rk (k.cage w f T).obj =
      R.rk (k.slot w f).obj * (R.rk S.obj - R.rk T.obj) := by
  let D := (k.slot w f).obj
  have hp := k.slotProj_wr_epic w f X
  have e (V : Sb X) : R.rk ((tLeft (k.slot w f).obj).sub V).obj =
      R.rk (k.slot w f).obj * R.rk V.obj :=
    (R.rk_range_of_monic ((R.exact_left D).map_monic V.incl_monic)).trans (R.rk_tensor ..)
  rw [cage_slotProj, cage_slotProj, R.rk_pull_of_epic hp, R.rk_pull_of_epic hp,
    add_sub_add_left_eq_sub, e, e, mul_sub]

theorem deg_cage_sub (S T : Sb X) :
    R.deg (k.cage w f S).obj - R.deg (k.cage w f T).obj =
      R.rk (k.slot w f).obj * (R.deg S.obj - R.deg T.obj) +
      R.deg (k.slot w f).obj * (R.rk S.obj - R.rk T.obj) := by
  let D := (k.slot w f).obj
  have hp := k.slotProj_wr_epic w f X
  have e (V : Sb X) : R.deg ((tLeft (k.slot w f).obj).sub V).obj =
      R.rk (k.slot w f).obj * R.deg V.obj + R.deg (k.slot w f).obj * R.rk V.obj :=
    (R.deg_range_of_monic ((R.exact_left D).map_monic V.incl_monic)).trans (R.deg_tensor ..)
  rw [cage_slotProj, cage_slotProj, R.deg_pull_of_epic hp, R.deg_pull_of_epic hp,
    add_sub_add_left_eq_sub, e, e, mul_sub, mul_sub, sub_add_sub_comm]

variable {k w f}
  {S T : Sb X} {U V : Sb ((k.T w).obj ⊗ₒ X)}

theorem owes_tighter {ν c : ℝ} (h : R.Owes ν U (k.cage w f T) c)
    (hst : S ≤ T) (hr : R.rk S.obj = R.rk T.obj) :
    R.Owes ν U (k.cage w f S)
      (c + R.rk (k.slot w f).obj * (R.deg T.obj - R.deg S.obj)) := by
  have l := k.cage_mono w f hst
  have r : R.rk (k.cage w f S).obj = R.rk (k.cage w f T).obj := by
    rw [← sub_eq_zero, rk_cage_sub, hr, sub_self, mul_zero]
  have q := h.tighten l r
  rwa [deg_cage_sub, hr, sub_self, mul_zero, add_zero] at q

theorem owes_near (ν : ℝ) (hu : NeutralObj U.obj)
    (hst : S ≤ T) (hr : R.rk S.obj = R.rk T.obj) (hvu : V ≤ U) (hv : NeutralObj V.obj)
    (h : V ≤ k.cage w f T) :
    R.Owes ν U (k.cage w f S)
      (ν * (R.rk U.obj - R.rk V.obj) +
        R.rk (k.slot w f).obj * (R.deg T.obj - R.deg S.obj)) := by
  refine owes_tighter ?_ hst hr
  simpa only [add_zero, hu.chi, hv.chi, mul_sub] using (Owes.of_le (ν := ν) h).enlarge hvu

variable [BorelSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

theorem RankLaws.obs_near_at (hk : k.RankLaws) (hw : 0 < w)
    {z : TimeGroup G} {l : Filter (Profile G)} (hl : l ≤ k.focusing w z)
    (hx : NeutralObj X) (hu : NeutralObj U.obj) (h : k.NearCage l w S U) :
    k.Obs l w S U := by
  refine ⟨hk.source.neutral hw.le, hx, hu, fun ε he => ?_⟩
  have hp := add_pos (TimeGroup.scale_pos z) hk.mult_pos
  obtain ⟨d, hd, hb⟩ := exists_between (div_pos he hp)
  have ht := ((aims_of_le hl).moment_div_mass.add_const k.mult).mul_const d
  have tle : ∀ᶠ f in l, (f.moment / f.mass + k.mult) * d ≤ ε :=
    ht.eventually (ge_mem_nhds ((lt_div_iff₀' hp).mp hb))
  have a := aims_of_le hl
  filter_upwards [h d hd, a.mass_pos, a.moment_pos, hk.eventually_rk_slot hw hl, tle]
    with f hf hm hn hrk hle
  obtain ⟨T, V, hst, hr, hε, hvu, hv, hd', h⟩ := hf
  refine (owes_near f.moment hu hst hr hvu hv h).mono le_rfl ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left hd' hn.le)
    (mul_le_mul_of_nonneg_left hε (R.rk_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hm.le)
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hm.ne', add_mul, hrk, mul_comm k.mult]

theorem RankLaws.obs_near (hk : k.RankLaws) (hw : 0 < w)
    {l : Filter (Profile G)} (hl : l ≤ k.focusing w 1)
    (hx : NeutralObj X) (hu : NeutralObj U.obj) (h : k.NearCage l w S U) :
    k.Obs l w S U :=
  hk.obs_near_at hw hl hx hu h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
