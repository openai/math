module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# Local physical estimates on the gauge corrections

Throughout this module, we work up to *bounded* factors; thus smooth
postcomposition is very simple. We can pay remaining subpower losses later
when transferring the bounds to spectral norms.

All estimates are on the physical half; we only need the strict interior.
All fields in this calculus can be extended smoothly, with **no** estimates
required on the extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Action Action.Adapter RM Ultra Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise
sb_fix_matrix

/-! ## Locality on sets invariant under finite time shifts -/

structure District where
  sees : Hy ℝ → Prop
  plus {r s : Hy ℝ} : sees r → s - r ≲ 1 → sees s

def city : District := ⟨fun _ => True, fun _ _ => trivial⟩

def Street (S : District) (p : Hy ESU) : Prop :=
  Ev (p ∈ ESU.phys) ∧ S.sees p.1

lemma M_base [Request] [Design] [Scene] {a b : ℝ} (h : b ≤ a) : M ^ a ≲ M ^ b := by price [h]

variable [Request] [Design] [Scene]
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {S S' : District} {k l : ℕ} {a b : ℝ} {f g : Hy (ESU → E)}

/-- Bounds through k derivatives, at power a, on the strict physical side in S. -/
structure Silk (S : District) (k : ℕ) (f : Hy (ESU → E)) (a : ℝ) : Prop where
  smooth : Ev (Cm ESU ∞ f)
  cost {p : Hy ESU} : Street S p → eNorm k f p ≲ M ^ a

namespace Silk

lemma narrow (h : Silk S k f a) (hS : ∀ r : Hy ℝ, S'.sees r → S.sees r) : Silk S' k f a :=
  ⟨h.smooth, fun hp => h.cost ⟨hp.1, hS _ hp.2⟩⟩

lemma there (h : Silk city k f a) (S : District) : Silk S k f a :=
  h.narrow fun _ _ => trivial

lemma pay (h : Silk S k f a) (l : b ≤ a) : Silk S k f b :=
  ⟨h.smooth, fun hp => (h.cost hp).trans (M_base l)⟩

lemma lower (h : Silk S k f a) (m : l ≤ k) : Silk S l f a :=
  ⟨h.smooth, fun hp => (Bound.of_le (.of_forall frNorm_nonneg)
    (.of_forall (frNorm_mono m))).trans (h.cost hp)⟩

lemma congr (h : Silk S k f a) (e : Ev (f = g)) : Silk S k g a where
  smooth := by filter_upwards [h.smooth, e] with _ h e; rwa [← e]
  cost hp := (Bound.of_ev_eq (e.mono fun e => congrArg (fun u => eNorm k u _) e.symm)).trans (h.cost hp)

lemma point (h : Silk S k f a) {p : Hy ESU} (hp : Street S p) : ‖f p‖ ≲ M ^ a :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_frNorm ..))).trans (h.cost hp)

lemma of_germ (h : Silk S k f a) (hg : Ev (Cm ESU ∞ g))
    (e : ∀ {p : Hy ESU}, Street S p → Ev (f =ᶠ[𝓝 p] g)) :
    Silk S k g a :=
  ⟨hg, fun hp => (Bound.of_ev_eq ((e hp).mono fun e => frNorm_congr e.symm)).trans (h.cost hp)⟩

private lemma skin (h : Silk S k f a) {p : Hy ESU} (hp : Street S p) :
    JetAt .base k (M ^ a) (f ∘ ESU.stereo.symm) (ESU.stereo p) := by
  obtain ⟨C, _, u⟩ := ESU.exists_compare_stereo k E (show (-1 : ℝ) < 0 by norm_num)
  apply JetAt.of_bound (B := C * eNorm k f p)
  · exact Budget.bound_base.mpr (Bound.const_mul _ (h.cost hp))
  filter_upwards [h.smooth, hp.1] with _ h hp
  exact ⟨cmAt_flat_iff.mp (((h.comp ESU.cd_stereo_symm) _).of_le (WithTop.coe_le_coe.mpr le_top)),
    (u p (le_of_lt hp) _ ((h p).of_le (WithTop.coe_le_coe.mpr le_top))).2⟩

private lemma of_skin (hf : Ev (Cm ESU ∞ f))
    (h : ∀ {p : Hy ESU}, Street S p → JetAt .base k (M ^ a) (f ∘ ESU.stereo.symm) (ESU.stereo p)) :
    Silk S k f a where
  smooth := hf
  cost {p} hp := by
    obtain ⟨C, _, u⟩ := ESU.exists_compare_stereo k E (show (-1 : ℝ) < 0 by norm_num)
    apply Bound.trans _ (Bound.const_mul C (Budget.bound_base.mp (h hp).bound))
    apply Bound.of_le (.of_forall frNorm_nonneg)
    filter_upwards [hf, hp.1] with _ hf hp
    exact (u p (le_of_lt hp) _ ((hf p).of_le (WithTop.coe_le_coe.mpr le_top))).1

private lemma skin_one (h : Silk S k f 0) {p : Hy ESU} (hp : Street S p) :
    JetAt .base k 1 (f ∘ ESU.stereo.symm) (ESU.stereo p) := by
  simpa only [Real.rpow_zero] using h.skin hp

lemma const {c : Hy E} (hc : ‖c‖ ≲ M ^ a) : Silk S k (fun _ => c) a :=
  of_skin (.of_forall cm_const) (fun _ => JetAt.const (Budget.bound_base.mpr hc))

lemma zero : Silk (E := E) S k 0 a :=
  of_skin (.of_forall cm_const) (fun _ => JetAt.zero)

lemma add (h : Silk S k f a) (h' : Silk S k g a) : Silk S k (f + g) a :=
  of_skin ((h.smooth.and h'.smooth).mono fun h => h.1.add h.2)
    fun hp => (h.skin hp).add (h'.skin hp)

lemma sub (h : Silk S k f a) (h' : Silk S k g a) : Silk S k (f - g) a :=
  of_skin ((h.smooth.and h'.smooth).mono fun h => h.1.sub h.2)
    fun hp => (h.skin hp).sub (h'.skin hp)

lemma prod {t : Hy (ESU → F)} (h : Silk S k f a) (h' : Silk S k t a) :
    Silk S k (fun p => (f p, t p)) a :=
  of_skin ((h.smooth.and h'.smooth).mono fun h => h.1.prodMk h.2)
    fun hp => (h.skin hp).prodMk (h'.skin hp)

lemma map (h : Silk S k f a) (L : E →L[ℝ] F) : Silk S k (L ∘ f) a :=
  of_skin (h.smooth.mono fun h => h.postcomp L.contDiff) fun hp => (h.skin hp).map L

lemma fst {t : Hy (ESU → E × F)} (h : Silk S k t a) :
    Silk S k (fun p => (t p).1) a :=
  h.map (ContinuousLinearMap.fst ..)

lemma snd {t : Hy (ESU → E × F)} (h : Silk S k t a) :
    Silk S k (fun p => (t p).2) a :=
  h.map (ContinuousLinearMap.snd ..)

lemma apply {L : Hy (ESU → E →L[ℝ] F)} (h : Silk S k L a) (g : Silk S k f b) :
    Silk S k (fun p => L p (f p)) (a+b) :=
  of_skin ((h.smooth.and g.smooth).mono fun h => h.1.clm_apply h.2)
    fun hp => ((h.skin hp).clm_apply (g.skin hp) (.const _)).mono (by price [])

lemma apply' {L : Hy (ESU → E →L[ℝ] F)} (h : Silk S k L 0) (g : Silk S k f b) :
    Silk S k (fun p => L p (f p)) b := (h.apply g).pay (by simp)

lemma smul (h : Silk S k f a) {c : Hy ℝ} (hc : c ≲ M ^ b) : Silk S k (c • f) (b+a) :=
  ((const (a := b) (c := c) (by simpa using hc.abs)).map (ContinuousLinearMap.lsmul ℝ ℝ (E := E))).apply h

section
variable [FiniteDimensional ℝ E] {q : E → F}

lemma post (h : Silk S k f 0) (hq : ContDiff ℝ ∞ q) :
    Silk S k (q ∘ f) 0 := by
  refine of_skin (h.smooth.mono fun h => h.postcomp hq) fun hp => ?_
  have hj := (PairAt.refl (A := 1) (h.skin_one hp)).map_smooth
    (hq.of_le (by exact_mod_cast (le_top : ((k+1:ℕ) : ℕ∞) ≤ _)))
  simpa only [Real.rpow_zero] using! hj.left

lemma post_sub (h : Silk S k f 0) (h' : Silk S k g 0) (hd : Silk S k (f-g) a)
    (hq : ContDiff ℝ ∞ q) : Silk S k (q ∘ f - q ∘ g) a := by
  refine of_skin ((h.post hq).sub (h'.post hq)).smooth fun hp => ?_
  exact (PairAt.map_smooth
    ⟨h.skin_one hp, h'.skin_one hp, (hd.skin hp).at_origin⟩
    (hq.of_le (by exact_mod_cast (le_top : ((k+1:ℕ) : ℕ∞) ≤ _)))).sub_jet

end

lemma still {u : ESU → E} (hu : Cm ESU ∞ u) (hs : ∀ a p, u (ESU.shift a p) = u p) :
    Silk S k u 0 where
  smooth := .of_forall hu
  cost {p} _ := by
    obtain ⟨C, _, h⟩ := ESU.isCylFrame.frNorm_bound_stationary (k := k)
      isCompact_univ (fun _ _ => (hu _).of_le (WithTop.coe_le_coe.mpr le_top)) hs
    simp only [Real.rpow_zero]
    exact (Bound.of_le (.of_forall frNorm_nonneg) (.of_forall (h p trivial))).trans (.const C)

lemma prolong (h : Silk S (k+1) f a) : Silk S k (jet f) a := by
  suffices j : Silk S k (fun p => (jet f p).2) a from (h.lower (by omega)).prod j
  refine ⟨h.smooth.mono fun h p => (jet_cmAt (h p)).snd, ?_⟩
  intro p hp
  refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) (h.cost hp)
  filter_upwards [h.smooth] with _ h
  exact ESU.isCylFrame.frame.frNorm_pi_le ((jet_cmAt (h p)).snd.of_le (WithTop.coe_le_coe.mpr le_top))
    frNorm_nonneg fun i => frNorm_frD

end Silk

lemma ruler {I : Hy Type} [∀ [UIdx], Nonempty I] (p : [UIdx] → I → Prop)
    (d : [UIdx] → I → ℝ)
    (h : ∀ i : [UIdx] → I, Ev (p i) → d i ≲ M ^ a) :
    ∃ A : Hy ℝ, A ≲ M ^ a ∧ Ev (0 ≤ A) ∧ Ev (∀ i, p i → d i ≤ A) := by
  obtain ⟨C, hC, hp, h⟩ := Budget.base.uniform p d (fun _ => M ^ a)
    fun i hi => Budget.bound_base.mpr (h i hi)
  change C ≲ 1 at hC
  refine ⟨C * M ^ a, by price [hC], hp.mono fun hp => mul_nonneg hp.le
    (Real.rpow_nonneg M_pos.le _), h.mono fun h i hi => (le_abs_self _).trans ?_⟩
  simpa only [abs_of_nonneg (Real.rpow_nonneg M_pos.le _)] using h i hi

lemma Silk.sum {I : Hy Type} [∀ [UIdx], Nonempty I] [∀ [UIdx], Fintype I]
    {u : [UIdx] → I → ESU → E}
    (hu : ∀ i : [UIdx] → I, Silk S k (u i) a)
    (hc : Nat.cast (Fintype.card I) ≲ M ^ b) :
    Silk S k (∑ i, u i) (b+a) := by
  have h : Ev (∀ i, Cm ESU ∞ (u i)) := ev_forall'.mpr fun i => (hu i).smooth
  refine ⟨h.mono fun h => ?_, fun {p} hp => ?_⟩
  · rw [show ∑ i, u i = fun p => ∑ i, u i p from funext fun _ => Finset.sum_apply ..]
    exact Cm.sum fun i _ => h i
  obtain ⟨A, hA, _, he⟩ := ruler (fun _ => True) (fun i => eNorm k (u i) p)
    (fun i _ => (hu i).cost hp)
  have hcost : Nat.cast (Fintype.card I) * A ≲ M ^ (b+a) := by price [hc, hA]
  refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) hcost
  filter_upwards [h, he] with _ h he
  rw [show ∑ i, u i = fun p => ∑ i, u i p from funext fun _ => Finset.sum_apply ..]
  refine (ESU.isCylFrame.frame.frNorm_sum
    (fun i _ => (h i p).of_le (WithTop.coe_le_coe.mpr le_top))).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i trivial)

lemma Silk.half (h : Silk S k f a) {p : Hy ESU} (hp : Ev (p ∈ ESU.half)) (hs : S.sees p.1) :
    eNorm k f p ≲ M ^ a := by
  obtain ⟨A, hA, _, he⟩ := ruler (fun q => 0 < S3.z q) (fun q => eNorm k f (p.1, q))
    (fun q hq => h.cost (p := (p.1, q)) ⟨hq, hs⟩)
  refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) hA
  filter_upwards [hp, h.smooth, he] with _ hp h he
  have hq : p.2 ∈ closure {q | 0 < S3.z q} := by rw [SlabLaw.closure_pos]; exact hp
  have hc : Continuous (eNorm k f) :=
    (h.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_frNorm ESU.isCylFrame.frame
  exact closure_minimal (t := {q | eNorm k f (p.1, q) ≤ A}) (fun _ => he _)
    (isClosed_le (hc.comp (continuous_const.prodMk continuous_id)) continuous_const) hq

/-! ## Retarded bounds on the double -/

section
open Reflection MeasureTheory

variable {H : PhysicalOp E F} {T : S3 → E → E} {d : ℕ}

section
omit [Request] [Design] [Scene]

lemma retarded_bound (hr : Retarded H) (k : ℕ) :
    ∃ C : ℝ, ∀ (u : ESU → E), PW univ u → ∀ p, ESU.z p ≠ 0 → ∀ A : ℝ, 0 ≤ A →
      (∀ q ∈ splitSlab (lagPast p), eNorm k u q ≤ A) →
      eNorm k (H u) p ≤ C * A := by
  choose C hC h using hr.sup
  obtain ⟨B, hB⟩ := ((finite_Iic k).image C).bddAbove
  refine ⟨B+B, fun u hu p hp A hA hf => frNorm_le_iff.mpr fun w hw => ?_⟩
  have e := h w.length hp hu hA (B := fun _ => A) (continuous_const.integrableOn_Icc)
    (fun _ hl q hq => frNorm_le_iff.mp (hf q hq) _ (hl.le.trans hw))
    (fun _ hl q hq => frNorm_le_iff.mp (hf q hq) _ (hl.le.trans hw)) w rfl
  simp [lagPast, measureReal_def] at e
  rw [add_mul, ← mul_add]
  exact e.trans (mul_le_mul_of_nonneg_right (hB ⟨_, hw, rfl⟩) (by positivity))

variable [ReflectionAPI] [FiniteDimensional ℝ E]

lemma pull_bound (h : Turns T d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ESU → E, Cm ESU ∞ u → ∀ p,
      eNorm k (wall.pull T u) p ≤ C * eNorm k u (wall.map p) := by
  have w : Cd ESU ESU k wall.map := (ReflectionAPI.map_smooth wall).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hC, v⟩ := ESU.isCylFrame.exists_frNorm_comp ESU.isCylFrame E isCompact_univ
    (fun q _ => w (0, q)) (fun _ _ => rfl)
  let L : ESU → (E →L[ℝ] E) := fun p => (h.lin p.2).mk'.toContinuousLinearMap
  have t : Cm ESU k L := fun p => cmAt_of_apply_CLM
    (fun x => ((h.smooth x).comp (cd_snd S3.reg) p).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨B, hB, h⟩ := ESU.isCylFrame.frNorm_bound_stationary isCompact_univ
    (fun q _ => t (0, q)) (fun _ _ => rfl)
  refine ⟨2^k * B * C, by positivity, fun u hu p => ?_⟩
  have gu : Cm ESU k u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [mul_assoc _ C]
  exact (ESU.isCylFrame.frame.frNorm_clm_apply (t p) (gu.comp w p)).trans
    (mul_le_mul (by gcongr; exact h p trivial) (v p trivial _ (gu _)) frNorm_nonneg (by positivity))

end

variable [ReflectionAPI] [FiniteDimensional ℝ E]

lemma Silk.oneSide (h : Silk S k f a) (ht : Turns T d)
    (hr : Retarded H) (hg : HalfGain (oneSide H T)) :
    Silk S k (oneSide H T f) a where
  smooth := h.smooth.mono fun h => hg.cm h
  cost {p} hp := by
    obtain ⟨B, hB, hb⟩ := pull_bound ht k
    obtain ⟨C, hc⟩ := retarded_bound hr k
    obtain ⟨A, hA, ha, e⟩ := ruler (fun q => q ∈ iSlab (lagPast p)) (eNorm k f)
      (fun q hq => h.half hq.right (S.plus hp.2 (bound_one_iff.mpr ⟨1, hq.mono fun hq =>
        abs_sub_le_iff.mpr (by constructor <;> linarith only [hq.1.1, hq.1.2])⟩)))
    refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_)
      (((hA.const_mul (1+B)).const_mul C))
    filter_upwards [hp.1, h.smooth, ha, e] with _ hp hu ha e
    rw [eNorm, frNorm_congr (f' := H (doubled T f)) ?_]
    · apply hc _ (doubled_twin ht hu).pw p (ne_of_gt hp) _ (by positivity)
      intro q hq
      rcases lt_or_gt_of_ne hq.2 with hz | hz
      · have g : doubled T f =ᶠ[𝓝 q] wall.pull T f :=
          ((ESU.cm_z (k := 0)).continuous.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ hz =>
            ite_eq_right (not_le_of_gt hz)
        rw [eNorm, frNorm_congr g]
        exact (hb f hu q).trans (mul_le_mul (by linarith) (e _ ⟨hq.1, wall_in (not_le_of_gt hz)⟩)
          frNorm_nonneg (by positivity))
      · have g : doubled T f =ᶠ[𝓝 q] f :=
          ((ESU.cm_z (k := 0)).continuous.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ hz =>
            ite_eq_left (le_of_lt hz)
        rw [eNorm, frNorm_congr g]
        exact (e _ ⟨hq.1, hz.le⟩).trans (le_mul_of_one_le_left ha (by linarith))
    · exact ((ESU.cm_z (k := 0)).continuous.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hp => halfExt_half (le_of_lt hp)

end

/-! ## Correction -/

namespace Silk

open CEFE WGeo

lemma zero_sub (h : Silk S k f a) : Silk S k (0 - f) a :=
  zero.sub h

lemma sub_zero (h : Silk S k f a) : Silk S k (f - 0) a :=
  h.sub zero

lemma jet_diff (h : Silk S (k+1) (f - g) a)
    (hf : Ev (Cm ESU ∞ f)) (hg : Ev (Cm ESU ∞ g)) :
    Silk S k (jet f - jet g) a := by
  refine h.prolong.congr ?_
  filter_upwards [hf, hg] with _ hf hg
  exact funext fun _ => jet_sub ((hf _).of_le (by decide)) ((hg _).of_le (by decide))

lemma stationaryI : Silk S k ESU.I₀ 0 := still I₀_cm fun _ _ => rfl

lemma braided {v : Hy (ESU → Rly)} (h : Silk S k v a) :
    Silk S k (braid v) a := by
  let L : ESU → Rly →L[ℝ] Frm TAlg := fun p =>
    (insert_lin (ESU.I₀ p)).mk'.toContinuousLinearMap
  have hl : Cm ESU ∞ L := fun p => cmAt_of_apply_CLM fun x => braid_cm (cm_const (y := x)) p
  exact (still hl (fun _ _ => rfl)).apply' h

variable {u v P Q : Hy Thread} {x : Hy Knot}

section
variable [Kinematics] [SplitAPI] [ChangeAPI]

lemma sew (hp : Silk S (k+1) P 0) (h : Silk S (k+1) x a) :
    Silk S k (stitch P x) a :=
  ((stationaryI.prod hp).prolong.post (needler_cd cast_cd)).apply' h.prolong

lemma resew (hp : Silk S (k+1) P 0) (hq : Silk S (k+1) Q 0)
    (hd : Silk S (k+1) (P - Q) a) (h : Silk S (k+1) x b) :
    Silk S k (stitch P x - stitch Q x) (a+b) := by
  have p : Silk S (k+1) (prior P) 0 := stationaryI.prod hp
  have q : Silk S (k+1) (prior Q) 0 := stationaryI.prod hq
  have d : Silk S (k+1) (prior P - prior Q) a := by
    refine ((zero (E := Tcr)).prod hd).congr (.of_forall ?_)
    intro
    funext y; simp [prior]
  exact (p.prolong.post_sub q.prolong (d.jet_diff p.smooth q.smooth)
    (needler_cd cast_cd)).apply h.prolong

end

variable [Primitive] [Recovery] [PrimitivePhysical] [ReflectionAPI]

lemma restore {g : Hy (ESU → Frm TAlg)} (h : Silk S k g a) :
    Silk S k (halfA₁ g) a :=
  h.oneSide turns_aw retarded_ha₁ gain_halfA₁

lemma reply (h : Silk S (k+1) u a) :
    Silk S k (response u) a := by
  have m := h.lower (show k ≤ k+1 by omega)
  have hh : Silk S k (high u) a :=
    (h.snd.snd.fst.prolong.map birdL).add m.snd.snd.snd
  have c : Silk S k (hem u) a := m.snd.snd.fst.sub (hh.oneSide turns_f retarded_hc₂ gain_halfC₂)
  exact ((m.fst.add c.braided).restore).prod c

variable [Kinematics] [SplitAPI] [ChangeAPI]

attribute [local irreducible] stitch response

lemma pattern (n : ℕ) (hp : Silk S (k+2*n) P 0) (h : Silk S (k+2*n) u a) :
    Silk S k (lace P u n) a ∧ Silk S k (weft P u n) a := by
  induction n generalizing k with
  | zero => exact ⟨h, zero⟩
  | succ n ih =>
    obtain ⟨u, w⟩ := ih (k := k+2) (hp.lower (by omega)) (h.lower (by omega))
    exact ⟨(u.lower (by omega)).sub ((hp.lower (by omega)).sew u.reply),
      (w.lower (by omega)).sub (u.reply.lower (by omega))⟩

/-- Compare two entries at two backgrounds. For the term with a
background difference, pay also the size of the second entry. -/
lemma couple (n : ℕ) (hp : Silk S (k+2*n) P 0) (hq : Silk S (k+2*n) Q 0)
    (hd : Silk S (k+2*n) (P - Q) a) (h : Silk S (k+2*n) v b)
    {s : ℝ} (he : Silk S (k+2*n) (u - v) s) (hs : s ≤ a+b) :
    Silk S k (lace P u n - lace Q v n) s ∧
      Silk S k (weft P u n - weft Q v n) s := by
  induction n generalizing k with
  | zero => exact ⟨he, zero.sub zero⟩
  | succ n ih =>
    obtain ⟨d, w⟩ := ih (k := k+2) (hp.lower (by omega)) (hq.lower (by omega))
      (hd.lower (by omega)) (h.lower (by omega)) (he.lower (by omega))
    have e := (pattern (k := k+2) n (hq.lower (by omega)) (h.lower (by omega))).1
    have sm : Ev (Cm ESU ∞ (lace P u n)) := by
      filter_upwards [d.smooth, e.smooth] with _ d e
      simpa only [Pi.sub_apply, sub_add_cancel] using d.add e
    have x : Silk S (k+1) (response (lace P u n) - response (lace Q v n)) s :=
      d.reply.congr ((sm.and e.smooth).mono fun h => response_sub h.1 h.2)
    constructor
    · have p := hp.lower (show k+1 ≤ _ by omega)
      have y := p.resew (hq.lower (by omega)) (hd.lower (by omega)) e.reply
      refine ((d.lower (by omega)).sub ((p.sew x).add (y.pay hs))).congr ?_
      filter_upwards [sm, e.smooth] with _ g i
      rw [stitch_sub (response_cm g) (response_cm i), lace, lace]
      abel
    · refine ((w.lower (by omega)).sub (x.lower (by omega))).congr (.of_forall ?_)
      intro; rw [weft, weft]; abel

lemma change_pattern (n : ℕ) (hp : Silk S (k+2*n) P 0) (hq : Silk S (k+2*n) Q 0)
    (hd : Silk S (k+2*n) (P - Q) a) (h : Silk S (k+2*n) u b) :
    Silk S k (lace P u n - lace Q u n) (a+b) :=
  (couple n hp hq hd h (by simp only [sub_self]; exact zero) le_rfl).1

variable [CovarianceAPI] [GeoExterior] [HalfTheory] [EdgeAPI] [Ray.GaugeTheory] [StabilizerAPI]

lemma gain (n : ℕ) (hp : Silk S (k+2*n+1) P a) (ha : 0 ≤ a) (h : Silk S (k+2*n+1) u b)
    (g : Ev (Background P ∧ Day P u)) :
    Silk S k (response (lace P u n)) (n*a+b) := by
  induction n generalizing k with
  | zero =>
    simpa only [lace, Nat.cast_zero, zero_mul, zero_add] using h.reply
  | succ n ih =>
    have j := ih (k := k+2) (hp.lower (by omega)) (h.lower (by omega))
    have p := hp.lower (show k+2 ≤ _ by omega)
    push_cast
    rw [show ((n:ℝ)+1)*a+b = a + (n*a+b) by ring]
    exact (resew zero (p.pay ha) p.zero_sub j).reply.congr
      (g.mono fun g => (response_lace g.1 g.2 n).symm)

end Silk

namespace Silk

lemma of_points (hf : Ev (Cm ESU ∞ f))
    (h : ∀ {p : Hy ESU}, Street S p → ‖f p‖ ≲ M ^ a) :
    Silk S 0 f a where
  smooth := hf
  cost hp := by simpa only [eNorm, frNorm_zero] using h hp

lemma map_zero [FiniteDimensional ℝ E] {q : E → F} (hq : ContDiff ℝ ∞ q) (hz : q 0 = 0)
    (h : Silk S k f a) (ha : 0 ≤ a) :
    Silk S k (q ∘ f) a := by
  refine ((h.pay ha).post_sub zero h.sub_zero hq).congr (.of_forall ?_)
  intro; funext p; simp [hz]

section
open WGeo

attribute [local irreducible] stitch fault lace weft

lemma blemish [Kinematics] [RawAPI] [ChangeAPI] [SplitAPI] [EdgeAPI] [Ray.GaugeTheory]
    {P : Hy Thread} {x : Hy Knot}
    (hg : Ev (Background P)) (hx : Ev (Hoop x))
    (hp : Silk S 1 (residual P) a) (ha : 0 ≤ a) (hc : Silk S 1 x b) :
    Silk S 0 (fault P (stitch P x)) (a+b) := by
  refine of_points ((hg.and hx).mono fun h _ =>
    fault_cmAt (h.1.smooth _) (stitch_cm h.1.smooth h.2.smooth _)) fun hp' => ?_
  refine (Bound.of_ev_eq ?_).trans
    (((hp.prolong.map_zero (needler_cd snag_cd) snag_zero ha).apply hc.prolong).point hp')
  filter_upwards [hg, hx, hp'.1] with _ g h t
  exact congrArg _ (stitch_fault g h (show 0 ≤ ESU.z _ from (show 0 < ESU.z _ from t).le))

end

/-! ## Payment -/

open MeasureTheory

omit [Request] [Design] [Scene] in
lemma unroll_vol : ∃ C : ℝ, ∀ [Period] (i : Pane), (iSlabVol (unroll i)).real univ = C := by
  let s := {q | 0 ≤ S3.z q}
  refine ⟨(ENNReal.ofReal 6 * area3 s).toReal, ?_⟩
  intro _ i
  rw [measureReal_def, iSlabVol, Measure.restrict_apply_univ]
  change ((volume (α := ℝ)).prod area3 (unroll i ×ˢ s)).toReal = _
  rw [Measure.prod_prod, unroll, Real.volume_Icc, show mark i + 3 - (mark i - 3) = 6 by ring]

variable {i : [UIdx] → Pane}

lemma unroll_cost (h : Silk S k f a) (hs : S.sees (mark i)) :
    dNorm k (iSlabVol (unroll i)) f ≲ M ^ a := by
  obtain ⟨C, hC⟩ := unroll_vol
  obtain ⟨A, hA, ha, e⟩ := ruler (· ∈ iSlab (unroll i)) (eNorm k f)
    (fun _ hq => h.half hq.right (S.plus hs (bound_one_iff.mpr ⟨3, hq.mono fun hq =>
      abs_sub_le_iff.mpr (by constructor <;> linarith only [hq.1.1, hq.1.2])⟩)))
  have hc : (frameWords k).card * (A * C ^ (2:ENNReal).toReal⁻¹) ≲ M ^ a := by price [hA]
  refine Bound.trans (Bound.of_le (.of_forall dNorm_nonneg) ?_) hc
  filter_upwards [e, ha] with _ e ha
  have s := SlabLaw.compact_half (show IsCompact (unroll i) from isCompact_Icc)
  have : IsFiniteMeasure (iSlabVol (unroll i)) :=
    ⟨by rw [iSlabVol, Measure.restrict_apply_univ]; exact s.measure_lt_top⟩
  have b : MemLp (fun _ => A) 2 (iSlabVol (unroll i)) := memLp_const _
  have j := dNorm_le_of_ae_bound b ((ae_restrict_mem s.measurableSet).mono fun _ hp => e _ hp)
  simpa only [lpNorm_const' (by norm_num : (2:ENNReal) ≠ 0) (by simp), Real.norm_of_nonneg ha,
    hC] using j

lemma doubled_cost [FiniteDimensional ℝ E] {d : ℕ} {T : S3 → E → E} (h : Silk S k f a)
    (hs : S.sees (mark i)) (ht : Turns T d) :
    dNorm k (slabVol (unroll i)) (Reflection.doubled T f) ≲ M ^ a := by
  obtain ⟨C, _, hv⟩ := dNorm_doubled k
    (fun v => (ht.smooth v).of_le (WithTop.coe_le_coe.mpr le_top)) ht.lin
  refine Bound.trans (Bound.of_le (.of_forall dNorm_nonneg) ?_) ((h.unroll_cost hs).const_mul C)
  filter_upwards [h.smooth] with _ h
  have g : DGood k (iSlabVol (unroll i)) f :=
    DGood.of_iSlab isCompact_Icc (fun p _ => (h p).of_le (WithTop.coe_le_coe.mpr le_top))
  exact (hv measurableSet_Icc g (fun _ => rfl)).2

lemma fees_bound [Primitive] [Recovery] [PrimitivePhysical] [ReflectionAPI]
    {P u : Hy Thread} (hu : Ev (Cm ESU ∞ u))
    (h : Silk S 2 (response u) a) (he : Silk S 0 (fault P u) a)
    (hs : S.sees (mark i)) :
    fees P u i ≲ M ^ a := by
  have m : Silk S 2 (halfA₁ (aw u)) a :=
    (h.fst.sub h.snd.braided.restore).congr (.of_forall (ha_rsp _).symm)
  refine (Bound.of_ev_eq ?_).trans (((m.doubled_cost hs turns_σ).add
    ((h.snd.lower (show 1 ≤ 2 by decide)).doubled_cost hs turns_c)).add (he.unroll_cost hs))
  filter_upwards [hu] with _ hu
  rw [fees, ha_aw hu, r_hem hu, dNorm_zero]
  rfl

end Silk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
