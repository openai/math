module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Setup

/-!
# Transfer under the embedding

γ ∈ Γ maps into Γbig. Here use the arc high enough on *both* sides,
so alignment witnesses preservation of the connected component.

Conversely if arcs are related by some b ∈ Γbig commuting with the period,
it lifts to γ ∈ Γ: group lift by normalizer; then level by the cut condition
and again component by alignment.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

lemma cut_diag {g} (hr : g ∈ S.J.pts ℚ) :
    S.J.diag ⟨g,hr⟩ ∈ T.KJ.val ↔
    S.big.pure.P.diag ⟨S.i g,S.i.mem_pts hr⟩ ∈ T.KB.val := by
  rw [T.cut, S.i.af_diag]
  rfl

lemma tube_both (x y) : ∃ z, (x,z) ∈ S.tube T.k ∧ (y,z) ∈ S.tube T.k := by
  obtain ⟨a,ha⟩ := S.tube_high T.k x
  obtain ⟨b,hb⟩ := S.tube_high T.k y
  obtain ⟨t,h⟩ := exists_gt (max a b)
  exact ⟨⟨0,t⟩,ha.self_of_nhds _ (lt_of_le_of_lt (le_max_left ..) h),
    hb.self_of_nhds _ (lt_of_le_of_lt (le_max_right ..) h)⟩

lemma i_mem {g} (hg : g ∈ T.Γ) : S.i g ∈ S.big.pure.Gamma T.KB := by
  obtain ⟨h,hr,hl⟩ := (PointedDomain.mem_Gamma _).mp hg
  have hp : S.i g ∈ S.big.pure.D.plus :=
    (S.big.pure.D.rationalLift ⟨_,S.i.mem_pts hr⟩).property
  obtain ⟨z,hx,hy⟩ := T.tube_both S.jac.pt (S.jac.act g S.jac.pt)
  have ha := (S.arc_align T.k (T.m_eq hg) (S.arc_flag T.k hx)
    (S.arc_flag T.k hy)).mpr (align_act h _)
  exact (PointedDomain.mem_Gamma _).mpr ⟨(align_recognize S.big.prime.inj hp ha).1, S.i.mem_pts hr,
    (T.cut_diag hr).mp hl⟩

lemma proj_eq {b x y z} (hb : b ∈ S.big.pure.Gamma T.KB)
    (hc : Commute b (S.i (S.step T.k 1)))
    (hx : (x,z) ∈ S.tube T.k) (hy : (y,z) ∈ S.tube T.k)
    (h : S.big.pure.act b (S.arc T.k x z) = S.arc T.k y z) :
    T.π x = T.π y := by
  obtain ⟨g,rfl⟩ := S.i_normalizer (mul_ne_zero (knz _) one_ne_zero) hc.mul_inv_cancel
  have he : S.step T.k ((S.mj g:ℂ) * 1) = S.step T.k 1 := by
    apply S.i_inj
    rw [← S.conj_step,map_mul,map_mul,map_inv,hc.mul_inv_cancel]
  have hm : S.mj g = 1 := Units.ext ((mul_one _).symm.trans (S.step_inj _ he))
  obtain ⟨hi,hr,hl⟩ := (PointedDomain.mem_Gamma _).mp hb
  have hr' : g ∈ S.J.pts ℚ := QGrp.mem_pts_iff.mpr fun σ hσ =>
    S.i_inj ((S.i.gal ..).trans (QGrp.mem_pts_iff.mp hr σ hσ))
  have hp : g ∈ S.jac.D.plus := (S.jac.D.rationalLift ⟨g,hr'⟩).property
  have ha := (S.arc_align T.k hm (S.arc_flag T.k hx) (S.arc_flag T.k hy)).mp
    (by rw [← h]; exact align_act hi _)
  obtain ⟨hg,rfl⟩ := align_recognize S.jac_inj hp ha
  exact (T.π_act ((PointedDomain.mem_Gamma _).mpr ⟨hg,hr',(T.cut_diag hr').mpr hl⟩) x).symm

lemma levelOk : (S.cell T.k).LevelOk T.R T.KB where
  morph := T.morph
  proj := T.proj
  p_mem := T.p_mem
  lev_mem := T.lev_mem
  m_eq := T.m_eq
  I_mem := T.i_mem
  n_mem := T.step_mem
  proj_eq := T.proj_eq
  centralizer := S.central_Γ (DomainLaws.arithmetic S.jac T.KJ) _
  p_centralizer := S.p_central_Γ (DomainLaws.arithmetic S.jac T.KJ)

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
