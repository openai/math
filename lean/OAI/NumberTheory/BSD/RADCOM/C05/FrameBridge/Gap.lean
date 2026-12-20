module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Grade
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.GapTransfer
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Central

/-!
# Initial grading preserving gap
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy Gauss PermCharge
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

universe u
namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

open Filter Topology

namespace Data

variable (A : Data.{u})

def R := √A.n

def side : Side A.v Unit := (A.R • A.K, fun _ ↦ 1)
def prox (x : F A.L) := (A.d.side (fun _ ↦ x) A.side).opt
def P := A.prox A.X

theorem R_nonneg : 0 ≤ A.R := Real.sqrt_nonneg _
theorem R_sq : A.R^2 = A.n := Real.sq_sqrt (by positivity)
theorem side_nn : 0 ≤ A.side :=
  ⟨smul_nonneg A.R_nonneg A.K_nonneg, fun _ ↦ zero_le_one⟩

/-- Grade successful for prox at base flag. -/
def Successful (G : Grade A) (η : ℝ) : Prop :=
  Near A.d (fun _ ↦ A.X) A.side G.d G.c.gradeF η

namespace Valid

variable {A} (h : A.Valid)
include h

omit h in
theorem fd_side {L : Type u} [RankLat L] {d : Deg L (Form A.v)} {y : F L}
    (hy : d.Adm y) (x) :
    (d.side (fun _ ↦ x) A.side).fd y = A.R * A.K.dot (d.fd y) + pair x y := by
  rw [hy.fd_side]
  simp [side]

theorem dist_prox (x y) : dist (A.prox x) (A.prox y) ≤ dist x y := by
  refine ((h.good.test A.side_nn.1).dist_opt_charges_le
    (fun _ ↦ x) (fun _ ↦ y) A.side_nn.2 A.side_nn.2).trans ?_
  simp [side]

theorem support_prox (x) {y} (hy : A.d.Adm y) :
    A.R * A.K.dot (A.d.fd y) + pair x y ≤ pair (A.prox x) y := by
  rw [← fd_side hy]
  exact (h.good.side _ A.side_nn).support (hy.side ..)

theorem width_prox (x u) :
    A.width (A.prox x) u ≤ A.width x u := by
  unfold width
  linear_combination h.support_prox x (h.adm_p u)
    + h.support_prox x (h.adm_p (-u))
    + (mul_nonneg A.R_nonneg (h.add_K_p u))

theorem successful [Zoom.{u}] {η} (hη : 0 < η) :
    ∃ G : Grade A, A.Successful G η := by
  have hz := Zoom.zoom h.good
  obtain ⟨c,hc,hs⟩ := hz.grade A.side_nn (fun _ ↦ h.adm) hη
  exact ⟨⟨c,h,hc⟩,hs⟩

def error (C ε : ℝ) : ℝ := √(2 * C * ε + ε ^ 2 + 2 * ε)

variable {C γ ε : ℝ}

theorem dist_X_P (he : 0 ≤ ε) (hb : A.Bounds C γ ε) :
    dist A.X A.P ≤ error C ε * A.R := by
  have hs : size A.P ≤ size A.X + A.R * ε := by
    have hp := h.good.side (fun _ ↦ A.X) A.side_nn
    unfold P prox
    rw [hp.size_opt]
    apply (hp.sigma_le_iff (add_nonneg (size_nonneg _) (mul_nonneg A.R_nonneg he))).mpr
    intro y hy
    change A.d.FinReg y at hy
    rw [fd_side (h.good.toEBase.adm hy)]
    linear_combination (mul_le_mul_of_nonneg_left (hb.upper y hy) A.R_nonneg) +
      pair_le A.X y
  have hl : A.R * -(ε * A.R) + size A.X ^ 2 ≤ pair A.X A.P := by
    rw [pair_comm, ← pair_self]
    exact (add_le_add (mul_le_mul_of_nonneg_left hb.lower A.R_nonneg) le_rfl).trans
      (h.support_prox A.X h.adm)
  unfold error
  rw [← Real.sqrt_sq A.R_nonneg, ← Real.sqrt_mul' _ (sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  rw [dist_sq_eq]
  linear_combination 2 * hl + pow_le_pow_left₀ (size_nonneg _) hs 2 +
    2 * mul_le_mul_of_nonneg_left (show size A.X ≤ C * A.R from hb.size)
      (mul_nonneg A.R_nonneg he)

omit h in
private theorem expect_eval {S : Type} [Fintype S] [Nonempty S] (f : S → ℝ) {n} (i : Fin n) :
    𝔼 z : Fin n → S, f (z i) = 𝔼 s, f s := by
  rw [Fintype.expect_equiv (Equiv.piSplitAt i (fun _ ↦ S)) (fun z ↦ f (z i)) (fun x ↦ f x.1) (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  simp

local notation "Z" => Fin A.n → Signs (Fin A.r)

theorem lower (he : 0 ≤ ε) (hb : A.Bounds C γ ε) (hn : 0 < (A.n:ℝ)) :
    γ - 2 * error C ε ≤ 𝔼 z, A.width A.P (A.lane.sign z) := by
  let f z := A.width A.P (A.lane.sign z)
  have hw : γ * A.n ≤ 𝔼 z : Z,
      ((∑ i, f (z i)) + 2 * dist A.X A.P * ‖∑ i, A.lane.sign (z i)‖) := by
    refine hb.width.trans (Finset.expect_le_expect (fun z _ ↦ ?_))
    rw [← h.width_center, ← A.lane.sum_sign z]
    exact (h.width_dist A.X A.P _).trans (add_le_add (A.width_sum_le ..) le_rfl)
  rw [Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.mul_expect] at hw
  simp_rw [expect_eval f] at hw
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
  apply le_of_mul_le_mul_left _ hn
  change _ ≤ _ * 𝔼 z, f z
  have hs := h.lane.expect_sum_sign A.n
  change _ ≤ A.R at hs
  linear_combination hw +
    2 * (mul_le_mul_of_nonneg_left hs (dist_nonneg (x := A.X) (y := A.P))) +
    2 * (mul_le_mul_of_nonneg_right (h.dist_X_P he hb) A.R_nonneg) +
    2 * error C ε * A.R_sq

end Valid
end Data

namespace Grade
open Data.Valid (error fd_side)

variable {A : Data.{u}} (G : Grade A)
    {C γ ε η : ℝ} (hs : A.Successful G η)

private theorem centered (u s) (x : F G.L) :
    pair x (G.p u) + pair x (G.p (-u)) ≤
      pair (G.c.center s) (G.p u) + pair (G.c.center s) (G.p (-u)) +
        G.m u * dist (G.c.center s) x := by
  let z := WProd.translate (-s) x
  have hx : WProd.translate s z = x := by
    dsimp only [z]
    rw [WProd.translate_translate, neg_add_cancel, WProd.zero_translate]
  have hdist : dist (G.c.center s) x = size z := by
    conv_lhs => rw [FChain.center, ← WProd.translate_zero, ← hx, WProd.dist_translate, dist_comm]
    rfl
  have hp (y) : pair x y = pair (G.c.center s) y + pair z y := by
    conv_lhs => rw [pair_comm, ← hx, WProd.pair_translate, add_comm]
    rw [pair_comm _ y, pair_comm z y]
  rw [hdist, hp, hp (G.p (-u))]
  linear_combination G.pair_sum_le u z

include hs

theorem width (u y) (hd : dist A.X y ≤ C) (hw : A.width y u ≤ 0) :
    A.width A.P u ≤ 4 * η * ‖u‖ + (C + η) * G.m u := by
  obtain ⟨s,hs'⟩ := hs.2.1
  change dist (G.c.gradeF A.P) (G.c.center s) ≤ η at hs'
  have hg (v) : pair (G.c.center s) (G.p v) ≤ pair A.P (A.p v) + 2 * η * ‖v‖ := by
    have hp := hs.2.2 (A.p v)
    rw [G.valid.size_p] at hp
    change pair (G.c.gradeF A.P) (G.p v) ≤ pair A.P _ + η * ‖v‖ at hp
    have hl := (abs_le.mp (abs_pair_sub_left (G.c.gradeF A.P) (G.c.center s) (G.p v))).1
    rw [size_p] at hl
    linear_combination hp + hl + (mul_le_mul_of_nonneg_right hs' (norm_nonneg v))
  let x := G.c.gradeF (A.prox y)
  have hd' : dist (G.c.center s) x ≤ C + η := by
    rw [add_comm]
    refine (dist_triangle _ (G.c.gradeF A.P) _).trans ?_
    exact add_le_add ((dist_comm ..).trans_le hs')
      ((G.c.dist_gradeF_le ..).trans ((G.valid.dist_prox A.X y).trans hd))
  have hg' := hg (-u)
  rw [norm_neg] at hg'
  have hm (v) : pair (A.prox y) (A.p v) ≤ pair x (G.p v) := G.c.le_pair_gradeF ..
  have hw' := (G.valid.width_prox y u).trans hw
  unfold Data.width at hw' ⊢
  linear_combination G.centered u s x + hw' + hm u + hm (-u) +
    hg u + hg' + (mul_le_mul_of_nonneg_left hd' (G.m_nonneg u))

theorem gap_sign (hη : 0 ≤ η) (he : 0 ≤ ε) (hb : A.Bounds C γ ε)
    (hn : 0 < (A.n:ℝ)) :
    γ - 2 * error C ε ≤ 4 * η + (C + η) * 𝔼 z, G.m (A.lane.sign z) := by
  calc
    _ ≤ 𝔼 z, A.width A.P (A.lane.sign z) := G.valid.lower he hb hn
    _ ≤ 𝔼 z, (4 * η * ‖A.lane.sign z‖ + (C + η) * G.m (A.lane.sign z)) := by
      refine Finset.expect_le_expect (fun z _ ↦ ?_)
      obtain ⟨y,hd,hw⟩ := hb.clear z
      exact G.width hs _ y hd (((G.valid.width_center y _).trans hw).le)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
      exact add_le_add (mul_le_of_le_one_right (by positivity) G.valid.lane.expect_sign) le_rfl

theorem small (hη : 0 ≤ η) (he : 0 ≤ ε) (hb : A.Bounds C γ ε) (hR : 0 < A.R) :
    size (G.d.test A.K).opt ≤ η / A.R + error C ε := by
  let x' := G.c.gradeF A.X
  let P' := (G.d.side (fun _ ↦ x') A.side).opt
  have hd : dist P' x' ≤ η + error C ε * A.R := by
    refine (dist_triangle _ (G.c.gradeF A.P) _).trans (add_le_add hs.1 ?_)
    exact (G.c.dist_gradeF_le ..).trans ((dist_comm ..).trans_le (G.valid.dist_X_P he hb))
  have he' := G.good.test A.K_nonneg
  rw [he'.size_opt]
  refine (he'.sigma_le_iff (by unfold error; positivity)).mpr fun y hy ↦ ?_
  have ha := G.good.toEBase.adm (show G.d.FinReg y from hy)
  have hp := (G.good.side (fun _ ↦ x') A.side_nn).support (ha.side ..)
  rw [fd_side ha, ← ha.fd_test] at hp
  apply le_of_mul_le_mul_left _ hR
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hR.ne']
  linear_combination hp + (abs_le.mp (abs_pair_sub_left P' x' y)).2
    + (mul_le_mul_of_nonneg_right hd (size_nonneg y))

end Grade

open Data.Valid (error)

public theorem gap [Zoom.{u}] : Gap.{u} := by
  constructor
  intro l κ A h
  obtain ⟨C,γ,ε,hC,hγ,he,hb⟩ := h.bounds
  let η := γ / 16
  have hη : 0 < η := by unfold η; positivity
  choose G hs using fun n ↦ (h.valid n).successful hη
  obtain ⟨δ,hδ,hgap⟩ := Grade.transfer.{u} (show 0 < (γ/2)/(C+η) by positivity)
  have hErr : Tendsto (fun n ↦ error C (ε n)) l (𝓝 0) := by
    unfold error
    simpa using (((he.const_mul (2 * C)).add (he.pow 2)).add (he.const_mul 2)).sqrt
  have hn : Tendsto (fun n ↦ ((A n).n:ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp h.large
  refine ⟨G,δ,hδ,?_,?_⟩
  · filter_upwards [hb, hn.eventually (eventually_gt_atTop 0),
      hErr.eventually (ge_mem_nhds (show 0 < γ/8 by positivity))] with n bh nh eh
    change error C (ε n) ≤ γ/8 at eh
    apply hgap
    rw [div_le_iff₀' (by positivity)]
    have ht : η = γ/16 := rfl
    linear_combination (G n).gap_sign (hs n) hη.le bh.1 bh.2 nh + 2 * eh + 4 * ht
  · have hR : Tendsto (fun n ↦ (A n).R) l atTop := Real.tendsto_sqrt_atTop.comp hn
    have hlim := (tendsto_const_nhds.div_atTop (a := η) hR).add hErr
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ size_nonneg _) ?_
    filter_upwards [hb, hR.eventually (eventually_gt_atTop 0)] with n bh nh
    exact (G n).small (hs n) hη.le bh.1 bh.2 nh

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
