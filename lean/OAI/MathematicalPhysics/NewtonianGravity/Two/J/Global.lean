module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Winding
import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Virial
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

open Euler Triple Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

open Split

variable {E : PFrame}

/-- Slab determined by size and virial intervals (energy and angular momentum zero). -/
def slab (E : PFrame) (a b c d : ℝ) :=
  {x | OK E x ∧ regJ x = 0 ∧ site E x ∈ Icc a b ∧ v E x ∈ Icc c d}

namespace Compact

abbrev F : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

lemma converge_mem {X : Type*} [TopologicalSpace X] {s : Set X} {u : ℕ → X}
    (hs : IsCompact s) (hu : ∀ᶠ n in F, u n ∈ s) :
    ∃ x ∈ s, Tendsto u F (𝓝 x) :=
  hs.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map u) hu

lemma converge {X : Type*} [NormedAddCommGroup X] [ProperSpace X] {u : ℕ → X}
    {c : ℝ} (hu : ∀ᶠ n in F, ‖u n‖ ≤ c) : ∃ x, Tendsto u F (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := converge_mem (u := u) (isCompact_closedBall 0 c) (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu)
  exact ⟨x, hx⟩

lemma outer_bound (z : Pt 2) (hj : J z = 0) :
    ‖z.1.1‖ * ‖z.2.1‖ ≤ |pairing 2 z.1 z.2| + ‖z.1.2‖ * ‖z.2.2‖ := by
  obtain ⟨q, p⟩ := z
  obtain ⟨q, rfl⟩ := cartQ.surjective q
  obtain ⟨p, rfl⟩ := cartQ.surjective p
  have hi : (herm q p).im = 0 := by rw [← J_cartQ, hj]; rfl
  rw [pairing_cartQ, cartQ_apply, cartQ_apply]
  simp only [cart.norm_map]
  have ht := norm_sub_le ((herm q p).re : ℂ) (conj q.2 • p.2)
  rw [Complex.norm_real, Real.norm_eq_abs, smul_eq_mul,
    show ((herm q p).re : ℂ) = herm q p by vector [hi], herm, add_sub_cancel_right,
    norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at ht
  exact ht

lemma speed_bound {z : Pt 2} (hj : J z = 0) {a b c : ℝ} (ha : 0 < a)
    (hx : a ≤ ‖z.1.1‖) (hy : ‖z.1.2‖ ≤ 1) (hk : ‖z.1.2‖ * K z.2 ≤ c)
    (hb : |pairing 2 z.1 z.2| ≤ b) : ‖z.2.1‖ ≤ (b + c + 1) / a := by
  have he : ‖z.1.2‖ * ‖z.2.2‖ ≤ c + 1 := by
    unfold K at hk
    est [hy, hk, sq_nonneg (‖z.2.2‖ - 1)]
  est [outer_bound z hj, hb, he, hx, ha]

variable {z : ℕ → Pt 2}

/-- Ordinary states along a sequence, position already converging with
no triple collision. -/
structure Run (E : PFrame) (z : ℕ → Pt 2) (q : Q 2) : Prop where
  h : Frame E
  dom (n) : z n ∈ A.dom E.m
  energy (n) : A.H E.m (z n) = 0
  angular (n) : J (z n) = 0
  bound : ∃ b, ∀ᶠ n in F, |pairing 2 (z n).1 (z n).2| ≤ b
  limit : Tendsto (fun n => (z n).1) F (𝓝 q)
  nonzero : q ≠ 0

variable {q : Q 2}

namespace Run

variable (r : Run E z q)
include r

lemma ordinary (n) : z n ∈ (model E).ordinary := by
  rw [model, sys, Split.reg_ordinary]
  exact r.dom n

lemma kinetic (n) : K (z n).2 = A.U E.m (z n).1 := sub_eq_zero.mp (r.energy n)

lemma sep_limit (i) : Tendsto (fun n => (A.changeQ i E.m (z n).1).2)
    F (𝓝 (A.changeQ i E.m q).2) :=
  (A.changeQ i E.m).continuous.snd.continuousAt.tendsto.comp r.limit

lemma good (n) : OK E ((model E).ofOrd (z n)) := by
  have hx := RegSys.good_ofOrd (r.ordinary n)
  rw [show (model E).H (z n) = 0 from r.energy n] at hx
  exact hx

lemma finish {c} {w : ℕ → Pt 2} {y} (ht : Tendsto w F (𝓝 y))
    (hy : y ∈ (model E).chartDom c)
    (he : ∀ᶠ n in F, (model E).write c (w n) = (model E).ofOrd (z n)) :
    ∃ x, OK E x ∧ Tendsto (fun n => (model E).ofOrd (z n)) F (𝓝 x) := by
  have hv := r.h.valid
  refine ⟨_, RegSys.good_write hy ?_,
    ((hv.analyticAt_write hy).continuousAt.tendsto.comp ht).congr' he⟩
  apply tendsto_nhds_unique ((hv.analyticAt_K 0 hy).continuousAt.tendsto.comp ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [he, ht.eventually ((hv.isOpen_chartDom _).mem_nhds hy)] with n he hd
  have hx := r.good n
  rw [← he] at hx
  have hz := hx.zero hv (hv.has_write hd)
  rw [hv.read_write hd] at hz
  exact hz.symm

lemma regular (hq : q ∈ A.domQ E.m) :
    ∃ x, OK E x ∧ Tendsto (fun n => (model E).ofOrd (z n)) F (𝓝 x) := by
  have hk : Tendsto (fun n => K (z n).2) F (𝓝 (A.U E.m q)) := by
    simp only [r.kinetic, Split.U]
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.div (r.sep_limit i).norm (norm_ne_zero_iff.mpr (hq i))
  obtain ⟨p, hp⟩ : ∃ p, Tendsto (fun n => (z n).2) F (𝓝 p) := by
    let c := A.U E.m q + 1
    have hc : A.U E.m q < c := lt_add_one _
    apply converge (c := 2 * c + 1)
    filter_upwards [hk.eventually (gt_mem_nhds hc)] with n hn
    unfold K at hn
    rw [Prod.norm_def]
    est [hn, sq_nonneg (‖(z n).2.1‖ - 1), sq_nonneg (‖(z n).2.2‖ - 1)]
  apply r.finish (c := none) (r.limit.prodMk_nhds hp)
  · change (q, p) ∈ (A.reg E.m 2).ordinary
    rw [Split.reg_ordinary]
    exact hq
  · exact Eventually.of_forall fun _ => rfl

/-! ### Position tends to binary contact at i -/

variable {i : Split}

local notation "zs" => fun n => A.change i E.m (z n)
local notation "qs" => A.changeQ i E.m q

lemma outer_tendsto (i : Split) :
    Tendsto (fun n => (A.change i E.m (z n)).1.1) F (𝓝 (A.changeQ i E.m q).1) :=
  (A.changeQ i E.m).continuous.fst.continuousAt.tendsto.comp r.limit

variable (hi : (A.changeQ i E.m q).2 = 0)
include hi

lemma outer_ne : (qs).1 ≠ 0 := by
  intro hn
  apply r.nonzero
  rw [← A.changeQ_self r.h.pos q, ← A.changeQ_changeQ i A r.h.pos q,
    show qs = 0 from Prod.ext hn hi, map_zero]

lemma other_ne (j) (hj : j ≠ i) : (A.changeQ j E.m q).2 ≠ 0 := by
  rw [← A.changeQ_changeQ i j r.h.pos q, ← Prod.eta (qs), hi]
  exact i.changeQ_snd_ne_zero r.h.pos hj (r.outer_ne hi)

lemma y_tendsto : Tendsto (fun n => ‖(zs n).1.2‖) F (𝓝 0) := by
  simpa only [hi, norm_zero] using! (r.sep_limit i).norm

lemma scaled :
    Tendsto (fun n => ‖(zs n).1.2‖ * K (zs n).2) F (𝓝 (i.k E.m)) := by
  simp only [Split.change_apply, Split.K_changeQ _ _ r.h.pos, r.kinetic,
    Split.U, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum]
  let s := Finset.univ.erase i
  conv_rhs =>
    rw [show i.k E.m = i.k E.m + ∑ _j ∈ s, (0 : ℝ) by rw [Finset.sum_const_zero, add_zero]]
  apply Tendsto.add
  · apply tendsto_const_nhds.congr
    intro n
    exact (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (r.dom n i))).symm
  · apply tendsto_finsetSum
    intro j hj
    have ht := (r.y_tendsto hi).mul ((tendsto_const_nhds (x := j.k E.m)).div
      (r.sep_limit j).norm (norm_ne_zero_iff.mpr (r.other_ne hi j (Finset.mem_erase.mp hj).1)))
    rw [zero_mul] at ht
    exact ht

lemma outer_v :
    ∃ v, Tendsto (fun n => (zs n).2.1) F (𝓝 v) := by
  obtain ⟨b, hb⟩ := r.bound
  obtain ⟨a, ha, hx⟩ := exists_between (norm_pos_iff.mpr (r.outer_ne hi))
  apply converge (c := (b + (i.k E.m + 1) + 1) / a)
  filter_upwards [hb, (r.outer_tendsto i).norm.eventually (lt_mem_nhds hx),
    (r.y_tendsto hi).eventually (gt_mem_nhds zero_lt_one),
    (r.scaled hi).eventually (gt_mem_nhds (lt_add_one _))] with n hn hx' hy hk
  apply speed_bound (by rw [Split.J_change _ _ r.h.pos, r.angular])
    ha hx'.le hy.le hk.le
  rw [Split.change_apply, Split.pairing_changeQ _ _ r.h.pos]
  exact hn

lemma inv_norm :
    Tendsto (fun n => ‖(zs n).2.2‖ ^ 2 * ‖(zs n).1.2‖) F (𝓝 (2 * i.k E.m)) := by
  obtain ⟨v, hv⟩ := r.outer_v hi
  have ht := ((r.scaled hi).const_mul 2).sub ((r.y_tendsto hi).mul (hv.norm.pow 2))
  rw [zero_mul, sub_zero] at ht
  apply ht.congr
  intro n
  unfold K
  vector

lemma large : ∀ᶠ n in F, 1 < ‖(zs n).2.2‖ := by
  have hl : 0 < i.k E.m := i.k_pos r.h.pos
  have h2 : i.k E.m < 2 * i.k E.m := by est [hl]
  filter_upwards [(r.inv_norm hi).eventually (lt_mem_nhds h2),
    (r.y_tendsto hi).eventually (gt_mem_nhds hl)] with n hn hn'
  est [hn, hn']

lemma inv_pair :
    ∃ u, Tendsto (fun n => Kepler.invert ((model E).proj i (z n))) F (𝓝 u) := by
  let k := 2 * i.k E.m
  apply converge (c := max (k + 1) 1)
  filter_upwards [(r.inv_norm hi).eventually (gt_mem_nhds (lt_add_one k)), r.large hi]
    with n hn hn'
  rw [Prod.norm_def, Kepler.norm_invert_fst, Kepler.norm_invert_snd]
  exact max_le_max hn.le (inv_le_one_of_one_le₀ hn'.le)

lemma inverted :
    ∃ y, Tendsto (fun n => (model E).invert i (z n)) F (𝓝 y) := by
  obtain ⟨v, hv⟩ := r.outer_v hi
  obtain ⟨u, hu⟩ := r.inv_pair hi
  have ht : Tendsto (fun n => A.change i E.m ((model E).invert i (z n)))
      F (𝓝 (((qs).1, u.1), (v, u.2))) := by
    simp only [RegSys.invert, change_put r.h.pos]
    exact ((r.outer_tendsto i).prodMk_nhds hu.fst_nhds).prodMk_nhds (hv.prodMk_nhds hu.snd_nhds)
  refine ⟨_, ((i.change A E.m).continuous.continuousAt.tendsto.comp ht).congr ?_⟩
  intro n
  rw [Function.comp_apply, Split.change_change _ _ _ r.h.pos, Split.change_self _ r.h.pos]

lemma collision : ∃ x, OK E x ∧ Tendsto (fun n => (model E).ofOrd (z n)) F (𝓝 x) := by
  obtain ⟨y, hy⟩ := r.inverted hi
  have hp : ∀ᶠ n in F, (model E).p i (z n) ≠ 0 := by
    filter_upwards [r.large hi] with n hn
    exact norm_pos_iff.mp (lt_trans zero_lt_one hn)
  have hv := r.h.valid
  apply r.finish (c := some i) hy _ (hp.mono (fun _ hn => hv.write_invert hn))
  have hc (j) : Continuous ((model E).q j) := ((model E).proj j).continuous.fst
  refine ⟨?_, trivial, ?_⟩
  · have he : ‖(model E).q i y‖ = 2 * i.k E.m := by
      apply tendsto_nhds_unique (((hc i).continuousAt.tendsto.comp hy).norm)
      apply (r.inv_norm hi).congr
      intro n
      rw [Function.comp_apply, RegSys.q, hv.proj_invert, Kepler.norm_invert_fst]
      rfl
    exact norm_pos_iff.mp (he.symm ▸ mul_pos zero_lt_two (i.k_pos r.h.pos))
  · intro j hj
    have he : (model E).q j ((model E).base i y) = (A.changeQ j E.m q).2 := by
      apply tendsto_nhds_unique ((hc j).continuousAt.tendsto.comp
        (((model E).analyticAt_base i y).continuousAt.tendsto.comp hy))
      apply (r.sep_limit j).congr'
      filter_upwards [hp] with n hn
      rw [Function.comp_apply, Function.comp_apply, ← hv.q_invert, hv.invert_invert hn]
      rfl
    exact he.symm ▸ r.other_ne hi j hj

omit hi in
lemma limit_good : ∃ x, OK E x ∧ Tendsto (fun n => (model E).ofOrd (z n)) F (𝓝 x) := by
  by_cases h : q ∈ A.domQ E.m
  · exact r.regular h
  · simp only [Split.domQ, mem_ofPred_eq, ne_eq, not_forall, not_not] at h
    obtain ⟨j, hj⟩ := h
    exact r.collision hj

end Run

/-! #### Compactness of slabs -/

variable {a b c d : ℝ} {u : ℕ → State}

lemma rho_four (x) : ρ E x ^ 4 = inertia (config E x) := by
  unfold ρ
  est [inertia_nonneg (config E x)]

lemma config_limit (ha : 0 < a) (hs : ∀ n, site E (u n) ∈ Icc a b) :
    ∃ q ≠ 0, Tendsto (fun n => config E (u n)) F (𝓝 q) := by
  obtain ⟨q, hq⟩ : ∃ q, Tendsto (fun n => config E (u n)) F (𝓝 q) := by
    apply converge (c := b + 1)
    apply Eventually.of_forall
    intro n
    have hf := (rho_four (E := E) (u n)).symm
    rw [inertia_eq] at hf
    have h1 : a ≤ ρ E (u n) ^ 3 := (hs n).1
    have h2 : ρ E (u n) ^ 3 ≤ b := (hs n).2
    have hb : ρ E (u n) ^ 2 ≤ b + 1 := by
      rcases le_total (ρ E (u n)) 1 with he|he <;> est [ha, h1, h2, he]
    rw [Prod.norm_def]
    est [hb, hf]
  refine ⟨q, ?_, hq⟩
  have hm : (√√(inertia q)) ^ 3 ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto
      ((((analytic_inertia q).continuousAt.tendsto.comp hq).sqrt).sqrt.pow 3)
      (Eventually.of_forall hs)
  rintro rfl
  rw [inertia_zero] at hm
  est [ha, hm.1]

lemma bound (h : Frame E) {x : State} (hx : x ∈ slab E a b c d) :
    |pairing 2 ((model E).phys x).1 ((model E).phys x).2| ≤ max (-c) d * (b + 1) := by
  have hv : |v E x| ≤ max (-c) d := by est [hx.2.2.2.1, hx.2.2.2.2]
  have hp := h.ρ_pos hx.1
  have hb : ρ E x ≤ b + 1 := by
    have ht : ρ E x ^ 3 ≤ b := hx.2.2.1.2
    rcases le_total (ρ E x) 1 with hn|hn <;> est [hp, ht, hn]
  rw [v_eq, ← h.pairing, config, vel, h.un.push_pull, h.un.push_pull, abs_div, abs_of_pos hp] at hv
  est [hp, hb, hv]

lemma ordinary (h : Frame E) (ha : 0 < a) (hu : ∀ n, u n ∈ slab E a b c d)
    (ho : ∀ n, (u n).Ordinary) :
    ∃ x, OK E x ∧ Tendsto u F (𝓝 x) := by
  obtain ⟨q, hq, ht⟩ := config_limit ha (fun n => (hu n).2.2.1)
  have hg (n) := (hu n).1
  let z (n) := (model E).phys (u n)
  have hz (n) : z n = (u n).read none := (model E).phys_of_ordinary (ho n)
  suffices r : Run E z (E.push q) by
    obtain ⟨x, hx, ht⟩ := r.limit_good
    refine ⟨x, hx, ht.congr fun n => ?_⟩
    rw [hz, (hg n).ofOrd_read h.valid (ho n)]
  refine ⟨h, ?_, ?_, ?_, ⟨_, Eventually.of_forall (fun n => bound h (hu n))⟩, ?_, ?_⟩
  · intro n
    rw [hz, ← Split.reg_ordinary]
    exact (hg n).mem_ordinary h.valid (ho n)
  · intro n
    rw [hz]
    exact (hg n).energy h.valid (ho n)
  · intro n
    exact (regJ_eq_phys h.pos (hg n)).symm.trans (hu n).2.1
  · exact (E.push.continuous.continuousAt.tendsto.comp ht).congr (fun _ => h.un.push_pull _)
  · exact fun he => hq (h.un.push_injective (he.trans (map_zero _).symm))

lemma approx (h : Frame E) (ha : 0 < a) {x : State} (hx : x ∈ slab E a b c d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ slab E (a / 2) (b + 1) (c - 1) (d + 1), y.Ordinary ∧ dist y x < ε := by
  have ho := time_zero hx.1
  have ht := h.tendsto_orbit ho
  rw [h.orbit_zero hx.1] at ht
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), orbit E x t ∈ slab E (a / 2) (b + 1) (c - 1) (d + 1) ∧
      orbit E x t ∈ Metric.ball x ε := by
    obtain ⟨hg, hj, ⟨hs, hs'⟩, hv, hv'⟩ := hx
    filter_upwards [h.times_mem ho, ((h.continuous_site x hg).tendsto.comp ht)
      (Icc_mem_nhds (lt_of_lt_of_le (half_lt_self ha) hs) (hs'.trans_lt (lt_add_one _))),
      ((h.continuous_v x hg).tendsto.comp ht)
      (Icc_mem_nhds (lt_of_lt_of_le (sub_one_lt _) hv) (hv'.trans_lt (lt_add_one _))),
      ht (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε))]
      with t ht hs hv hd
    exact ⟨⟨orbit_ok ht, ((orbit_pass ht).angular h.pos).trans hj, hs, hv⟩, hd⟩
  obtain ⟨t, hor, hmem, hd⟩ :=
    ((h.isolated ho).and (eventually_nhdsWithin_of_eventually_nhds hm)).exists
  exact ⟨_, hmem, hor, hd⟩

lemma compact (h : Frame E) (ha : 0 < a) : IsCompact (slab E a b c d) := by
  apply IsSeqCompact.isCompact
  intro u hu
  obtain ⟨ε, -, hpos, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y hm ho hd using fun n => approx h ha (hu n) (hpos n)
  obtain ⟨x, hg, ht⟩ := ordinary h (half_pos ha) hm ho
  have hf : F ≤ atTop := Ultrafilter.of_le _
  have hlim : Tendsto u F (𝓝 x) := ht.congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) (hε.mono_left hf))
  have hw : Tendsto u F (𝓝[world E] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hu n).1⟩
  refine ⟨x, ⟨hg, ?_, isClosed_Icc.mem_of_tendsto ((h.continuous_site x hg).tendsto.comp hw)
    (Eventually.of_forall fun n => (hu n).2.2.1),
    isClosed_Icc.mem_of_tendsto ((h.continuous_v x hg).tendsto.comp hw)
    (Eventually.of_forall fun n => (hu n).2.2.2)⟩,
    (hlim.mapClusterPt.mono hf).tendsto_subseq⟩
  exact tendsto_nhds_unique
    ((ncAt_regJ h.pos hg).analyticAt.continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr fun n => (hu n).2.1.symm)

end Compact

theorem Frame.compact (h : Frame E) {a b c d : ℝ} (ha : 0 < a) :
    IsCompact (slab E a b c d) :=
  Compact.compact h ha

end OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

open Euler Triple Set Filter Topology

variable {L E : PFrame} {x y : State} {t : ℝ}

lemma tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hc : IsCompact K) {P : X → Y → Prop} {y : Y}
    (hp : ∀ x ∈ K, ∀ᶠ p in 𝓝 (x, y), P p.1 p.2) : ∀ᶠ z in 𝓝 y, ∀ x ∈ K, P x z := by
  have hi : K ×ˢ {y} ⊆ interior {p : X × Y | P p.1 p.2} := by
    rintro ⟨x, _⟩ ⟨hx, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hp x hx)
  obtain ⟨_, _, _, hv, hu, hy, h⟩ :=
    generalized_tube_lemma hc isCompact_singleton isOpen_interior hi
  filter_upwards [hv.mem_nhds (hy rfl)] with z hz x hx
  exact interior_subset (a := (x, z)) (h (a := (x, z)) ⟨hu hx, hz⟩)

lemma Frame.joint (h : Frame E) (ht : t ∈ times E x)
    {I : Type*} {l : Filter I} {f : I → State} {g : I → ℝ}
    (hf : Tendsto f l (𝓝[world E] x)) (hg : Tendsto g l (𝓝 t)) :
    (∀ᶠ i in l, g i ∈ times E (f i)) ∧
      Tendsto (fun i => orbit E (f i) (g i)) l (𝓝[world E] (orbit E x t)) := by
  obtain ⟨hf', hw⟩ := tendsto_nhdsWithin_iff.mp hf
  have hp : Tendsto (fun i => ((0 : ℝ), g i, f i)) l (𝓝 (0, t, x)) :=
    tendsto_const_nhds.prodMk_nhds (hg.prodMk_nhds hf')
  have he : ∀ᶠ i in l, g i ∈ times E (f i) := by
    filter_upwards [hp.eventually (h.valid.eventually_times ht), hw] with i hd hw'
    exact hd hw'
  refine ⟨he, tendsto_nhdsWithin_iff.mpr ⟨?_, he.mono fun _ hi => orbit_ok hi⟩⟩
  exact (h.valid.continuousWithinAt_flow ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp, hw⟩)

/-- The evolution for a short time stays close, uniformly. -/
def Short (L E : PFrame) (x : State) (t : ℝ) :=
  t ∈ times E x ∧
  v E (orbit E x t) < v E x + 1 ∧
  angle L E (orbit E x t) / angle L E x ∈ Complex.slitPlane

lemma Frame.short (h : Frame E) {K : Set State} (hc : IsCompact K)
    (hw : K ⊆ world E) (hn : ∀ x ∈ K, angle L E x ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ t ∈ Icc 0 δ, Short L E x t := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, x ∈ world E → Short L E x t := by
    apply tube hc
    intro x hx
    let S := {p : State × ℝ | p.1 ∈ world E}
    apply (eventually_nhdsWithin_iff (s := S)).mp
    have hf : Tendsto Prod.fst (𝓝[S] (x, 0)) (𝓝[world E] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_fst.continuousWithinAt, self_mem_nhdsWithin⟩
    obtain ⟨ht, hy⟩ := h.joint (time_zero (hw hx)) hf continuous_snd.continuousWithinAt
    rw [h.orbit_zero (hw hx)] at hy
    have hv := (h.continuous_v _ (hw hx)).tendsto
    have hg := (h.continuous_angle L _ (hw hx)).tendsto
    have hlt := (hv.comp hy).eventually_lt ((hv.comp hf).add_const 1) (lt_add_one _)
    have hd := (hg.comp hy).div (hg.comp hf) (hn x hx)
    rw [div_self (hn x hx)] at hd
    exact ht.and (hlt.and
      (hd.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)))
  obtain ⟨δ, hd, he'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds he)
  exact ⟨δ, hd, fun x hx t ht => he' ht x hx (hw hx)⟩

/-! ## Compact dynamics -/

def lower (L : PFrame) := min (1 / 2 : ℝ) L.b
def cap (E : PFrame) := E.b + 4
def box (L E : PFrame) (c) := slab E (lower L) (2 * cap E) c (cap E)

lemma Duo.lower_pos (d : Duo L E) : 0 < lower L := lt_min (by norm_num) d.lag.b_pos

def timeStep (E : PFrame) (δ : ℝ) (x) :=
  δ * max 0 (min 1 (cap E - 1 - v E x))

def root (a : ℝ) := a ^ (1 / (3 : ℝ))

def scaleStep (t) := (root (1 + t))⁻¹

def step (E : PFrame) (δ : ℝ) (x) :=
  let t := timeStep E δ x
  dil E (scaleStep t) (orbit E x t)

lemma root_pos {a} (ha : 0 < a) : 0 < root a := Real.rpow_pos_of_pos ha _

lemma root_pow {a} (ha : 0 ≤ a) : root a ^ 3 = a := by
  rw [root, ← Real.rpow_mul_natCast ha]
  norm_num

lemma scale_pos (ht : 0 ≤ t) : 0 < scaleStep t :=
  inv_pos.mpr (root_pos (add_pos_of_pos_of_nonneg one_pos ht))

lemma scale_cube (ht : 0 ≤ t) : scaleStep t ^ 3 = (1 + t)⁻¹ := by
  rw [scaleStep, inv_pow, root_pow (add_nonneg zero_le_one ht)]

lemma scale_cont (ht : 0 ≤ t) : ContinuousAt scaleStep t :=
  (((continuousAt_const.add continuousAt_id).rpow continuousAt_const
    (Or.inl (add_pos_of_pos_of_nonneg one_pos ht).ne')).inv₀
    (root_pos (add_pos_of_pos_of_nonneg one_pos ht)).ne')

structure Scheme (L E : PFrame) (c δ : ℝ) : Prop where
  duo : Duo L E
  clt : L.b < c
  pos : 0 < δ
  short : ∀ x ∈ box L E c, ∀ t ∈ Icc 0 δ, Short L E x t

variable {c δ : ℝ}

lemma time_bounds (hp : 0 < δ) (E : PFrame) (x) : timeStep E δ x ∈ Icc 0 δ := by
  unfold timeStep
  constructor <;> est [hp]

lemma time_eq (δ : ℝ) (hv : v E x < E.b + 2) : timeStep E δ x = δ := by
  unfold timeStep cap
  rw [min_eq_left (by est [hv]), max_eq_right zero_le_one, mul_one]

namespace Scheme

variable (s : Scheme L E c δ)
include s

lemma frame : Frame E := s.duo.frame

lemma leg (hx : x ∈ box L E c) : Leg E x (timeStep E δ x) :=
  let ht := time_bounds s.pos E x
  ⟨s.frame, ht.1, (s.short _ hx _ ht).1⟩

lemma v_step (x) : v E (step E δ x) = v E (orbit E x (timeStep E δ x)) :=
  s.frame.v_dil (scale_pos (time_bounds s.pos E x).1) _

lemma mono (hx : x ∈ box L E c) : v E x ≤ v E (step E δ x) := by
  rw [s.v_step]
  exact (s.leg hx).v_le

lemma maps (hx : x ∈ box L E c) : step E δ x ∈ box L E c := by
  let t := timeStep E δ x
  have ht := time_bounds s.pos E x
  have hs := scale_pos ht.1
  have hp := orbit_pass (s.leg hx).end_mem
  have hv : v E (orbit E x t) ≤ cap E := by
    rcases le_total (v E x) (cap E - 1) with he|he
    · exact (s.short x hx t ht).2.1.le.trans (by est [he])
    · have hz : t = 0 := by unfold t timeStep; est [he]
      rw [hz, s.frame.orbit_zero hx.1]
      exact hx.2.2.2.2
  refine ⟨s.frame.dil_ok hs hp.good_right, s.frame.dil_J hs hp.good_right
    ((hp.angular s.frame.pos).trans hx.2.1), ?_, hx.2.2.2.1.trans (s.mono hx),
    (s.v_step _).trans_le hv⟩
  change site E (dil E (scaleStep t) (orbit E x t)) ∈ _
  rw [s.frame.site_dil hs, scale_cube ht.1]
  obtain ⟨hl, hr⟩ := (s.leg hx).site_bounds
  have hlower : lower L ≤ v E x :=
    (min_le_right _ _ : lower L ≤ L.b).trans (s.clt.le.trans hx.2.2.2.1)
  have ht' := add_pos_of_pos_of_nonneg one_pos ht.1
  rw [mem_Icc, le_inv_mul_iff₀ ht', inv_mul_le_iff₀ ht']
  constructor
  · est +zeta [hl, ht.1, hx.2.2.1.1, hlower, s.duo.lower_pos]
  · est +zeta [hr, ht.1, hx.2.2.1.2, hv, show 0 < cap E by unfold cap; est [s.frame.toGood.b_pos]]

lemma continuous_v : ContinuousOn (v E) (box L E c) :=
  s.frame.continuous_v.mono (fun _ hx => hx.1)

lemma evolves : Evolves (box L E c) (step E δ) := by
  refine ⟨s.frame.compact s.duo.lower_pos, ?_, fun _ => s.maps⟩
  have tc : ContinuousOn (timeStep E δ) (box L E c) :=
    continuousOn_const.mul (continuousOn_const.sup
      (continuousOn_const.inf (continuousOn_const.sub s.continuous_v)))
  intro x hx
  have ht := (tc x hx).tendsto
  have hlim : Tendsto id (𝓝[box L E c] x) (𝓝[world E] x) :=
    tendsto_id.mono_right (nhdsWithin_mono _ (fun _ hx => hx.1))
  have hm := (s.frame.joint (s.leg hx).end_mem hlim ht).2
  exact ContinuousWithinAt.clm_apply
    ((s.frame.continuous_dil (scale_pos (s.leg hx).nonneg)).tendsto.comp
      ((scale_cont (s.leg hx).nonneg).tendsto.comp ht))
      (hm.mono_right nhdsWithin_le_nhds)

lemma spins : Spins (box L E c) (step E δ) (angle L E) := by
  refine ⟨(s.frame.continuous_angle L).mono (fun _ hx => hx.1),
    fun x hx => s.duo.angle_ne hx.1 (s.clt.trans_le hx.2.2.2.1), fun x hx => ?_⟩
  have ht := time_bounds s.pos E x
  simp only [step, s.frame.angle_dil L (scale_pos ht.1)]
  exact (s.short x hx _ ht).2.2

lemma iterate (n : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ (n ≠ 0 → 0 < t) ∧ ∃ a > (0 : ℝ), ∀ x ∈ box L E c,
      v E ((step E δ)^[n] x) < E.b + 1 →
      Pass E.m 0 (dil E a x) ((step E δ)^[n] x) t := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun hn => absurd rfl hn, 1, one_pos, fun x hx _ => ?_⟩
    rw [s.frame.dil_one hx.1, Function.iterate_zero_apply]
    exact Pass.refl hx.1
  | succ n ih =>
    obtain ⟨t, ht, -, a, ha, hp⟩ := ih
    let b := scaleStep δ
    have hb : 0 < b := scale_pos s.pos.le
    have hpos := mul_pos (pow_pos hb 3) (add_pos_of_nonneg_of_pos ht s.pos)
    refine ⟨_, hpos.le, fun _ => hpos, _, mul_pos hb ha, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply', s.frame.dil_mul hb ha hx.1]
    intro hv
    let y := (step E δ)^[n] x
    have hy : y ∈ box L E c := s.evolves.maps.iterate n hx
    have hlow := lt_of_le_of_lt (s.mono hy) hv
    have he := time_eq (E := E) δ (x := y) (by est [hlow])
    have hy' := orbit_pass (s.leg hy).end_mem
    rw [he] at hy'
    simp only [show (step E δ)^[n] x = y from rfl, step, he]
    exact s.frame.pass_dil hb ((hp x hx hlow).trans hy' s.frame.pos)

/-! ## In the core below cutoff, the motion is collinear -/

lemma invariant (hx : x ∈ box L E c) (hc : Collinear x) : Collinear (step E δ x) := by
  obtain ⟨μ, hμ, hl⟩ := hc
  exact ⟨μ, hμ, (s.frame.line_dil (scale_pos (s.leg hx).nonneg)).mpr
    (s.frame.line_pass hμ (orbit_pass (s.leg hx).end_mem) hl)⟩

lemma leg_low (hx : x ∈ box L E c) (hv : v E x < E.b + 2) :
    Leg E x δ ∧ step E δ x = dil E (scaleStep δ) (orbit E x δ) := by
  have hl := s.leg hx
  rw [time_eq δ hv] at hl
  exact ⟨hl, by simp only [step, time_eq δ hv]⟩

lemma collinear : ∀ x ∈ tailCore (box L E c) (step E δ), v E x ≤ E.b + 1 → Collinear x := by
  apply s.evolves.core_constraint (d := lyap E) s.continuous_v
    (fun _ => s.mono) (fun _ => s.invariant)
  intro x hx hv he
  obtain ⟨l, step_eq⟩ := s.leg_low hx (by est [hv])
  rw [step_eq, s.frame.v_dil (scale_pos s.pos.le)] at he
  have hs t (ht : t ∈ Icc 0 δ) :=
    s.duo.strong (l.rest s.pos he ht)
      ((s.clt.trans_le hx.2.2.2.1).trans_le (l.v_interval ht).1)
  have h0 := hs 0 (left_mem_Icc.mpr s.pos.le)
  rw [l.zero] at h0
  refine ⟨h0.2, (s.frame.continuous_lyap hx.1 h0.1.1).mono (fun _ hy => hy.1), ?_⟩
  have hevent : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 δ,
      y ∈ world E → Strong E (orbit E y t) := by
    apply tube isCompact_Icc
    intro t ht
    apply (eventually_nhdsWithin_iff (s := {p : ℝ × State | p.2 ∈ world E})).mp
    have hf : Tendsto Prod.snd (𝓝[{p : ℝ × State | p.2 ∈ world E}] (t, x)) (𝓝[world E] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousWithinAt, self_mem_nhdsWithin⟩
    exact (s.frame.joint (l.times ht) hf continuous_fst.continuousWithinAt).2.eventually
        ((hs t ht).1.eventually s.frame (l.ok ht))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hevent] with y hy hyt
  have hsy := hyt 0 (left_mem_Icc.mpr s.pos.le) hy.1
  rw [s.frame.orbit_zero hy.1] at hsy
  refine ⟨?_, fun hd => by_contradiction fun hn =>
    (s.frame.lyap_pos hy.1 hy.2.1 hsy hn).not_ge hd⟩
  simp only [step, s.frame.lyap_dil (scale_pos (s.leg hy).nonneg)]
  exact (s.leg hy).drop hy.2.1 fun t ht =>
    hyt t ⟨ht.1, ht.2.trans (time_bounds s.pos E y).2⟩ hy.1

/-! ## The gate -/

/-- A state in the core aligned with the Euler ordering has v at least b_E.
At equality, size is prescribed too. -/
lemma rigid {u : ℂ} (hu : ‖u‖ = 1) (hx : x ∈ tailCore (box L E c) (step E δ))
    (ha : Aligned E u x) (hv : v E x ≤ E.b) :
    v E x = E.b ∧ site E x = 3 * E.b / 2 := by
  let A := {y ∈ tailCore (box L E c) (step E δ) | Aligned E u y}
  let B := A ∩ v E ⁻¹' Iic E.b
  have hA : A ⊆ box L E c := fun _ hy => tailCore_subset hy.1
  have hB : B ⊆ box L E c := fun _ hy => hA hy.1
  have hb {y} (hy : y ∈ B) : v E y ≤ E.b := hy.2
  have hxB : x ∈ B := ⟨⟨hx, ha⟩, hv⟩
  have hc : IsCompact B := by
    have h : IsCompact A := s.frame.compact_aligned s.evolves.compact_core
      (fun _ hy => (tailCore_subset hy).1) u
    exact h.of_isClosed_subset
      ((s.continuous_v.mono hA).preimage_isClosed_of_isClosed h.isClosed isClosed_Iic)
      inter_subset_left
  have pred {y} (hy : y ∈ B) : ∃ z ∈ B, step E δ z = y := by
    obtain ⟨z, hz, rfl⟩ := s.evolves.pred hy.1.1
    have l := s.leg (tailCore_subset hz)
    have he := s.frame.aligned_unscale hu (orbit_ok l.end_mem)
      (scale_pos l.nonneg) hy.1.2
    exact ⟨z, ⟨⟨hz, s.frame.aligned_pass hu l he⟩,
      (s.mono (tailCore_subset hz)).trans (hb hy)⟩, rfl⟩
  have low {y} (hy : y ∈ B) := s.leg_low (hB hy)
    ((hb hy).trans_lt (lt_add_of_pos_right _ zero_lt_two))
  have heq {w} (hw : w ∈ B) : v E w = E.b := by
    obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn ⟨x, hxB⟩ (s.continuous_v.mono hB)
    obtain ⟨z, hz, rfl⟩ := pred hy
    have he := (s.mono (hB hz)).antisymm (hm hz)
    apply (hb hw).antisymm
    apply le_trans _ (hm hw)
    rw [← he]
    obtain ⟨l, step_eq⟩ := low hz
    rw [step_eq, s.frame.v_dil (scale_pos s.pos.le)] at he
    have hr := l.rest s.pos he (left_mem_Icc.mpr s.pos.le)
    rw [l.zero] at hr
    have hp := s.frame.aligned_min hu hz.1.2 hr.ok hr.ord
    have hvz := s.clt.trans_le (hB hz).2.2.2.1
    est [hr.v_sq s.frame, hp, hvz, s.duo.lag.b_pos, s.frame.toGood.b_sq]
  refine ⟨heq hxB, ?_⟩
  let C := 3 * E.b / 2
  have hd : ContinuousOn (fun y => |site E y - C|) B :=
    ((s.frame.continuous_site.mono (fun _ hy => (hB hy).1)).sub continuousOn_const).abs
  obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn ⟨x, hxB⟩ hd
  obtain ⟨z, hz, rfl⟩ := pred hy
  have hw : site E z - C = (1 + δ) * (site E (step E δ z) - C) := by
    obtain ⟨l, step_eq⟩ := low hz
    have he := heq hy
    rw [step_eq, s.frame.v_dil (scale_pos s.pos.le)] at he
    have hl := l.site_bounds
    rw [heq hz, he, Icc_self, mem_singleton_iff] at hl
    rw [step_eq, s.frame.site_dil (scale_pos s.pos.le), scale_cube s.pos.le]
    unfold C
    vector [hl, add_pos one_pos s.pos]
  have hn : |site E z - C| ≤ |site E (step E δ z) - C| := hm hz
  rw [hw, abs_mul, abs_of_pos (add_pos one_pos s.pos)] at hn
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact (hm hxB).trans (by est [hn, s.pos])

lemma gate (hx : x ∈ tailCore (box L E c) (step E δ)) (he : angle L E x = ‖angle L E x‖) :
    ∃ θ, x = obs E (root (3 * E.b / 2)) 0 θ := by
  have hg := (tailCore_subset hx).1
  obtain ⟨ho, hv, hc⟩ := s.duo.angle_gate hg he
  have hl := s.collinear _ hx (hv.trans (lt_add_one _).le)
  obtain ⟨u, hu, hq⟩ := hc hl
  obtain ⟨hv', hs⟩ := s.rigid hu hx (s.frame.aligned_axis hg hl hu hq) hv
  apply s.frame.axis_obs hg ho hu hq hv'
  rw [hs, root_pow (by est [s.frame.toGood.b_pos])]

lemma near_gate : ∀ᶠ z in 𝓝 (0 : W), ∀ {r}, E.On r 0 0 z → ∀ θ,
    obs E r z θ ∈ tailCore (box L E c) (step E δ) → E.b ≤ vr E z ∧ z.1 = 0 := by
  filter_upwards [s.frame.near_obs] with z hn r hz θ hx
  have he := s.frame.v_obs s.frame.toGood rfl hz θ
  have hc := s.collinear _ hx (he.trans_le hn.1.le)
  obtain ⟨ha, hz⟩ := hn.2 hz θ (tailCore_subset hx).1 hc
  refine ⟨?_, hz⟩
  rw [← he]
  apply le_of_not_gt
  intro hlt
  exact hlt.ne (s.rigid (norm_phase θ) hx ha hlt.le).1

end Scheme

/-! ## Departure and assembly -/

def depart (L E : PFrame) : Set W :=
  {z | ∀ {c : ℝ}, c ≤ vr L z → slice L 1 z ∈ box L E c}

lemma Duo.depart_mem (d : Duo L E) : depart L E ∈ 𝓝 0 := by
  have ht : Tendsto (fun z => factor z ^ 3) (𝓝 0) (𝓝 1) := by
    simpa only [factor_zero, one_pow] using
      (continuous_factor.continuousAt (x := 0)).tendsto.pow 3
  have hl : lower L < 1 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have hr : 1 < 2 * cap E := by unfold cap; est [d.frame.toGood.b_pos]
  have hb : L.b < cap E := d.b_le.trans_lt (lt_add_of_pos_right _ (by norm_num))
  filter_upwards [Frame.near_slice d.lag, ht (Icc_mem_nhds hl hr),
    (vr_tendsto d.lag).eventually (gt_mem_nhds hb)] with z hz hs hv c hc
  have hi := d.frame.slice_info d.lag d.mass hz
  refine ⟨hi.ok, hi.spin, ?_, ?_⟩
  · rw [site, hi.radius, one_mul]
    exact hs
  · rw [hi.v_eq]
    exact ⟨hc, hv.le⟩

lemma Scheme.system (s : Scheme L E c δ) :
    System L E (v E) (angle L E) (depart L E) (root (3 * E.b / 2)) c (box L E c) (step E δ) where
  evolves := s.evolves
  spins := s.spins
  start hz hc := hz hc
  good hx := hx.1
  regJ hx := hx.2.1
  continuous_v := s.continuous_v
  gate := s.gate
  near_gate := s.near_gate
  passage n hn := by
    obtain ⟨t, -, ht, h⟩ := s.iterate n
    exact ⟨t, ht hn, h⟩

def Duo.witness (d : Duo L E) : Witness L E where
  v := v E
  g := angle L E
  gL := lagTest L E
  gE := fun w => test L E (1, w)
  hop := d.frame.hop L
  atL hz θ := ⟨d.frame.v_obs d.lag d.mass hz θ, d.frame.angle_obs L d.lag d.mass hz θ⟩
  atE hz θ := ⟨d.frame.v_obs d.frame.toGood rfl hz θ,
    by rw [d.frame.angle_obs L d.frame.toGood rfl hz θ, d.frame.un.pull_push]⟩
  gL_zero := d.lagTest_zero
  analytic_gL := d.lagTest_reg.1
  iso_gL := d.lagTest_reg.2
  analytic_gE := (analytic_test L E
    (ne_of_eq_of_ne d.frame.center.1.unit one_ne_zero)).comp (f := fun w => (1, w))
      (analyticAt_const.prod analyticAt_id)
  sign_gE := d.sign_test
  dynamics := by
    refine ⟨_, d.depart_mem, root (3 * E.b / 2), root_pos (by est [d.frame.toGood.b_pos]),
      fun c hc => ?_⟩
    obtain ⟨δ, hδ, hs⟩ := d.frame.short (K := box L E c) (d.frame.compact d.lower_pos)
      (fun _ hx => hx.1) (fun _ hx => d.angle_ne hx.1 (lt_of_lt_of_le hc hx.2.2.2.1))
    exact ⟨_, _, Scheme.system ⟨d, hc, hδ, hs⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J

public theorem globalSpec : GlobalSpec :=
  fun hl he hm hn hr => ⟨Global.Duo.witness ⟨hl, ⟨he, hr⟩, hm, hn⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
