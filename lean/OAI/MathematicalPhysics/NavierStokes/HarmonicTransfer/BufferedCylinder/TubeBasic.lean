module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Geometry of the buffered cylinder

Elementary properties for `Tube`.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

lemma radSq_act (g : O2) (x : AsymptoticVector3) : radSq (g.act x) = radSq x := by
  simp [radSq]

lemma space_act (g : O2) {x : AsymptoticVector3} {T : Tube} : g.act x ∈ T.space ↔ x ∈ T.space := by
  simp [Tube.space, radSq_act]

lemma radSq_nonneg (x : AsymptoticVector3) : 0 ≤ radSq x := asymptoticVector_dot_self_nonneg _

lemma radSq_eq (x : AsymptoticVector3) : radSq x = (x 0)^2 + (x 1)^2 := by
  simp [radSq, dotProduct, Fin.sum_univ_two, pow_two]

lemma norm_radSq (x : AsymptoticVector3) : ‖radSq x‖ = ‖hor x‖^2 := norm_dotProduct_self _

lemma ni_radSq : NearlyInternal radSq := by
  simp_rw [show radSq = _ from funext radSq_eq]
  fun_prop

/-- Closed round cylinder. -/
def cylinder (r h : 𝓡) : Set AsymptoticVector3 :=
  {x | |x 2| ≤ h ∧ radSq x ≤ r^2}

lemma kSet_cylinder (r h : 𝓡) : KSet (cylinder r h) := by
  let I := Icc (-|r|) |r|
  -- Cylinder as image of a box by clamping the second coordinate.
  let d := fun x => csqrt (r^2 - x^2)
  let f := fun x : 𝓡 × 𝓡 × 𝓡 => ![x.1, max (-d x.1) (min (d x.1) x.2.1), x.2.2]
  have d2 : ∀ x ∈ I, d x ^ 2 = r^2 - x^2 :=
    fun x hx => sq_csqrt (sub_nonneg.mpr (sq_le_sq.mpr (abs_le.mpr hx)))
  have hd (x) : -d x ≤ d x := neg_le_self (csqrt_nonneg _)
  suffices cylinder r h = f '' (I ×ˢ I ×ˢ Icc (-h) h) by
    rw [this]
    apply (kSet_Icc.prod (kSet_Icc.prod kSet_Icc)).image
    apply NearlyInternalOn.pi
    intro i
    have nd := ni_csqrt.after ((NearlyInternalOn.const (S := (I ×ˢ I ×ˢ Icc (-h) h)) (r^2)).sub
      (NearlyInternalOn.id.fst.pow 2))
    fin_cases i
    · exact NearlyInternalOn.id.fst
    · exact nd.neg.max (nd.min NearlyInternalOn.id.snd.fst)
    · exact NearlyInternalOn.id.snd.snd
  apply Subset.antisymm
  · rintro x ⟨hx, he⟩
    rw [radSq_eq] at he
    have h₀ : x 0 ∈ I := abs_le.mp (sq_le_sq.mp ((le_add_of_nonneg_right (sq_nonneg _)).trans he))
    have h₁ : x 1 ∈ I := abs_le.mp (sq_le_sq.mp ((le_add_of_nonneg_left (sq_nonneg _)).trans he))
    have h' : |x 1| ≤ d (x 0) := by
      rw [← abs_of_nonneg (show 0 ≤ d (x 0) from csqrt_nonneg _), ← sq_le_sq, d2 _ h₀]
      exact le_sub_iff_add_le'.mpr he
    obtain ⟨hL, hR⟩ := abs_le.mp h'
    refine ⟨(x 0, x 1, x 2), ⟨h₀, h₁, abs_le.mp hx⟩, ?_⟩
    simp [f, min_eq_right hR, max_eq_right hL]
    funext i
    fin_cases i <;> rfl
  · rintro _ ⟨⟨x, y, z⟩, ⟨hx, _, hz⟩, rfl⟩
    refine ⟨abs_le.mpr hz, ?_⟩
    rw [radSq_eq, ← le_sub_iff_add_le']
    change max (-d x) (min (d x) y) ^ 2 ≤ r^2 - x^2
    rw [← d2 x hx]
    exact sq_le_sq.mpr ((abs_le.mpr ⟨le_max_left .., max_le (hd x) (min_le_left ..)⟩).trans
      (le_abs_self _))

lemma mem_phases_of_near {δ δ' : 𝓡} (h : δ ∈ phases) (h' : ‖δ' - δ‖ ≤ 1) :
    δ' ∈ phases := by
  change ‖δ‖ ≤ 1 at h
  change ‖δ'‖ ≤ 1
  trop [h, h']

lemma Dynamics.turn_mem [p : Params] (P : Probe) {z} (hz : ‖z‖ < 1) {δ} (hδ : δ ∈ phases) :
    P.turn z δ ∈ phases := by
  have small (r : ℝ) (hr : r ≤ 0) : dn r ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (p.B_pos _).le hr)
  apply mem_phases_of_near hδ
  cases P <;> simp [Probe.turn]
  · trop [hz, *, small (-300) (by norm_num)]
  · trop [hz, small (-1e-8) (by norm_num)]
  · trop [hz]

private theorem openRep_halo {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {f : X → 𝓡} (h : NearlyInternal f) :
    OpenRep {x | ‖f x‖ < 1} := by
  rw [show {x | ‖f x‖ < 1} = f ⁻¹' Metric.ball 0 1 from ext (fun _ => by simp)]
  exact (OpenRep.ball ..).preimage h

private theorem norm_of_halo {a b : 𝓡} (ha : 0 ≤ a) (hb : ‖b‖ ≤ 1)
    (h : ‖max (a - b) 0‖ < 1) : ‖a‖ ≤ 1 := by
  rcases le_total a b with e | e
  · exact (norm_mono ha e).trans hb
  rw [max_eq_left (sub_nonneg.mpr e)] at h
  trop [h, hb]

private theorem halo_near {a b a' : 𝓡}
    (h : ‖max (a - b) 0‖ < 1) (h' : ‖a' - a‖ < 1) :
    ‖max (a' - b) 0‖ < 1 := by
  have d : |max (a' - b) 0 - max (a - b) 0| ≤ |a' - a| := by
    simpa using abs_max_sub_max_le_max (a' - b) 0 (a - b) 0
  have nd := norm_le_norm_of_abs_le_abs d
  trop [nd, h, h']

private theorem halo_of_le {a b : 𝓡} (h : a ≤ b) :
    ‖max (a - b) 0‖ < 1 := by simp [sub_nonpos.mpr h]

lemma axial_openRep : OpenRep axial := by
  exact openRep_halo
    ((NearlyInternalOn.id.abs.sub (NearlyInternalOn.const _)).max (NearlyInternalOn.const _))

lemma mem_axial_of_abs {s : 𝓡} (h : |s| ≤ 1.5) : s ∈ axial := halo_of_le h

lemma mem_axial_of_near {s t : 𝓡} (h : s ∈ axial) (h' : ‖t - s‖ < 1) : t ∈ axial :=
  halo_near h ((norm_abs_sub_abs t s).trans_lt h')

lemma norm_of_axial {s : 𝓡} (h : s ∈ axial) : ‖s‖ ≤ 1 := by
  have hn : ‖(1.5 : 𝓡)‖ ≤ 1 := by
    rw [show (1.5 : 𝓡) = 3 / 2 by norm_num]
    trop []
  rw [← norm_abs_eq_norm]
  exact norm_of_halo (abs_nonneg _) hn h

private theorem halo_down {a a' b : 𝓡} (ha : a' ≤ a) (h : ‖max (a - b) 0‖ < 1) :
    ‖max (a' - b) 0‖ < 1 :=
  (norm_mono (le_max_right ..) (max_le_max (sub_le_sub_right ha b) le_rfl)).trans_lt h

lemma axial_ordConnected : axial.OrdConnected := by
  rw [ordConnected_def]
  rintro s hs t ht v ⟨hL, hR⟩
  rcases le_total v 0 with h | h
  · exact halo_down ((abs_of_nonpos h).le.trans ((neg_le_neg hL).trans (neg_le_abs s))) hs
  · exact halo_down ((abs_of_nonneg h).le.trans (hR.trans (le_abs_self t))) ht

lemma radSq_near {x y : AsymptoticVector3} (hx : ‖x‖ ≤ 1) (hy : ‖y - x‖ < 1) :
    ‖radSq y - radSq x‖ < 1 := by
  have e : radSq y - radSq x = hor (y - x) ⬝ᵥ hor (y + x) := by
    rw [map_sub, map_add, sub_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (hor x) (hor y)]
    unfold radSq
    abel
  rw [e]
  apply lt_of_le_of_lt (norm_dotProduct_le ..)
  trop [norm_hor_le (y - x), norm_hor_le (y + x), hx, hy]

namespace Tube
variable (T : Tube)

lemma kSet_support : KSet T.support := kSet_cylinder _ _

lemma openRep_space : OpenRep T.space :=
  (axial_openRep.preimage (f := fun x : AsymptoticVector3 => x 2) (by fun_prop)).inter
    (openRep_halo ((ni_radSq.sub (NearlyInternalOn.const _)).max (NearlyInternalOn.const _)))

lemma isOpen_space : IsOpen T.space := T.openRep_space.isOpen

lemma isOpen_dom : IsOpen T.dom := phases_open.prod T.isOpen_space

lemma mem_space {x : AsymptoticVector3} (hx : x 2 ∈ axial)
    (hr : radSq x ≤ (2 * fixed T.R)^2) : x ∈ T.space :=
  ⟨hx, halo_of_le hr⟩

lemma support_subset : T.support ⊆ T.space := by
  rintro x ⟨hz, hr⟩
  refine T.mem_space (mem_axial_of_abs (hz.trans (by norm_num))) (hr.trans ?_)
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

variable {T} {x y : AsymptoticVector3}

lemma marked_subset : T.marked ⊆ T.space := inter_subset_left.trans T.support_subset

lemma hor_le_one (hx : x ∈ T.space) : ‖hor x‖ ≤ 1 := by
  have h : ‖radSq x‖ ≤ 1 :=
    norm_of_halo (radSq_nonneg _) (by trop [norm_fixed_le T.R]) hx.2
  rw [norm_radSq] at h
  trop [h]

lemma norm_le_one (hx : x ∈ T.space) : ‖x‖ ≤ 1 := by
  rw [norm_asymptoticVector3]
  exact max_le (hor_le_one hx) (norm_of_axial hx.1)

lemma space_near (hx : x ∈ T.space) (h : ‖y - x‖ < 1) : y ∈ T.space :=
  ⟨mem_axial_of_near hx.1 ((norm_le_pi_norm (y - x) 2).trans_lt h),
   halo_near hx.2 (radSq_near (norm_le_one hx) h)⟩

lemma dom_near {p q} (hp : p ∈ T.dom) (h : ‖q - p‖ < 1) : q ∈ T.dom :=
  ⟨mem_phases_of_near hp.1 ((norm_fst_le (q - p)).trans h.le),
    space_near hp.2 ((norm_snd_le (q - p)).trans_lt h)⟩

lemma space_axis (T : Tube) {s : 𝓡} (hs : s ∈ axial) : mk3 0 s ∈ T.space := by
  refine T.mem_space hs ?_
  simp [radSq, sq_nonneg]

lemma axis_mem (hx : x ∈ T.space) : mk3 0 (x 2) ∈ T.space := T.space_axis hx.1

lemma space_add_hor {v : AsymptoticVector2} (hx : x ∈ T.space) (hv : ‖v‖ < 1) :
    x + inj2 v ∈ T.space := by
  refine space_near hx ?_
  rwa [add_sub_cancel_left, norm_inj2]

lemma space_radial (hx : x ∈ T.space) {t} (ht : t ∈ Icc (0 : 𝓡) 1) :
    mk3 (t • hor x) (x 2) ∈ T.space := by
  refine ⟨hx.1, halo_down ?_ hx.2⟩
  rw [radSq, hor_mk3, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (radSq_nonneg _) ((mul_le_of_le_one_right ht.1 ht.2).trans ht.2)

variable [Params]

namespace Ready

lemma radius_pos (h : T.Ready) (hx : x ∈ T.space) : 0 < T.radius x :=
  (Real.exp_pos _).trans_le (h.ell_lb hx.1)

lemma radius_eq (h : T.Ready) (hx : x ∈ T.space) (hne : ‖y - x‖ < 1) :
    T.radius y = T.radius x :=
  h.ell_eq hx.1 ((norm_le_pi_norm (y - x) 2).trans_lt hne)

open Filter
open scoped Topology

lemma isClosed_marked (h : T.Ready) : IsClosed T.marked := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  have hxK : x ∈ T.support := isClosed_iff_frequently.mp (kSet_support T).isClosed x
    (hx.mono fun _ hy => hy.1)
  have hxS := T.support_subset hxK
  refine ⟨hxK, hxS, ?_⟩
  have c : IsClosed {y | ‖hor y‖ = T.radius x} :=
    isClosed_eq hor.continuous.norm continuous_const
  apply isClosed_iff_frequently.mp c x
  exact (hx.and_eventually (Metric.ball_mem_nhds x zero_lt_one)).mono fun y hy =>
    hy.1.2.2.trans (h.radius_eq hxS (by rw [← dist_eq_norm]; exact hy.2))

lemma annulus_of_near (h : T.Ready) (hx : x ∈ T.annulus) (hne : ‖y - x‖ < T.radius x) :
    y ∈ T.annulus := by
  have lt := hne.trans_le (h.ell_le hx.1.1)
  refine ⟨space_near hx.1 lt, ?_⟩
  rw [h.radius_eq hx.1 lt]
  have hh : ‖hor y - hor x‖ < T.radius x := by
    rw [← map_sub]
    exact (norm_hor_le _).trans_lt hne
  trop [hx.2, hh]

end Ready
end Tube

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
