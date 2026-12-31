module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Convergence, density, compactness for AF spaces

We work mostly at high order, so we can freely multiply. The key to
approximation is a dominated convergence criterion for the dyadic
square sum norm.

* `RTiny` and `WTiny`: convergence to zero in norm.
  `LTiny`: similarly on an ordinary neighborhood.
* Approximation by compact fields uses expanding cutoffs with
  uniform symbol estimates. Then ordinary local smoothing. In
  `approx_local` we also allow extra regularity on a compact set.
* Compactness: suppose bounded with a pointwise limit. Then local
  norm convergence in one less order by Rellich. So recover the
  limit sequentially (locally uniformly) and hence it belongs at
  the original order and weight by the Fatou lemma in `Weight`.
  Convergence also in weighted norm at lower order and looser weight
  by dominated convergence. This gives the ultrapower compactness
  criterion used in the Fredholm argument.
* Finally continuity under dilation at full order; for smooth
  compactly supported fields it's a consequence of this embedding,
  then approximate.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter Gauge AFWeight
open scoped ContDiff Topology

/-! ## Tiny fields -/

section

variable {X Y : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
  {S : ℋ (RawSpace X)} {T : ℋ (RawSpace Y)}
  {x y : ℋ X} {a : ℋ ℝ}

/-- Field going to zero in the given space. -/
structure RTiny (S : ℋ (RawSpace X)) (x : ℋ X) : Prop where
  has : Ev (S.Has x)
  cv : Cv (S.size x) 0

theorem RDom.tiny (h : RDom S x a) (ha : Cv a 0) : RTiny S x :=
  ⟨h.has, h.dom.cv_zero ha⟩

theorem Cv.join_zero {b : ℋ ℝ} (ha : Cv a 0) (hb : Cv b 0) :
    ∃ c : ℋ ℝ, Cv c 0 ∧ ordinary.Dom a c ∧ ordinary.Dom b c := by
  refine ⟨max |a| |b|, by simpa using ha.abs.max hb.abs,
    Dom.of_le (Ev.all ?_), Dom.of_le (Ev.all ?_)⟩
  · exact (le_max_left ..).trans (le_abs_self _)
  · exact (le_max_right ..).trans (le_abs_self _)

namespace RTiny

theorem rate (hx : RTiny S x) : ∃ a : ℋ ℝ, Cv a 0 ∧ RDom S x a :=
  ⟨_, hx.cv, RDom.self hx.has⟩

theorem join {z : ℋ Y} (hx : RTiny S x) (hz : RTiny T z) :
    ∃ a : ℋ ℝ, Cv a 0 ∧ RDom S x a ∧ RDom T z a := by
  obtain ⟨a, ha, h1, h2⟩ := hx.cv.join_zero hz.cv
  exact ⟨_, ha, ⟨hx.has, h1⟩, ⟨hz.has, h2⟩⟩

theorem lift {z : ℋ Y} (hx : RTiny S x)
    (h : ∀ a : ℋ ℝ, Cv a 0 → RDom S x a → RDom T z a) : RTiny T z :=
  (h _ hx.cv (RDom.self hx.has)).tiny hx.cv

theorem one (hx : RTiny S x) : RDom S x 1 := ⟨hx.has, hx.cv.dom⟩

theorem zero : RTiny S 0 := RDom.zero.tiny cv_const

theorem congr (hx : RTiny S x) (h : Ev (x = y)) : RTiny S y :=
  hx.lift fun _ _ hx => hx.congr h

theorem neg (hx : RTiny S x) : RTiny S (-x) :=
  hx.lift fun _ _ hx => hx.neg

theorem add (hx : RTiny S x) (hy : RTiny S y) : RTiny S (x + y) := by
  obtain ⟨_, ha, hx', hy'⟩ := hx.join hy
  exact (hx'.add hy').tiny ha

theorem sub (hx : RTiny S x) (hy : RTiny S y) : RTiny S (x - y) :=
  (hx.add hy.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

theorem trans {z : ℋ X} (h : RTiny S (x - y)) (h' : RTiny S (y - z)) :
    RTiny S (x - z) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem symm (h : RTiny S (x - y)) : RTiny S (y - x) :=
  h.neg.congr (Ev.all (neg_sub ..))

theorem prod {z : ℋ Y} (hx : RTiny S x) (hz : RTiny T z) :
    RTiny (S.prod T) (x, z) := by
  obtain ⟨_, ha, hx', hz'⟩ := hx.join hz
  exact (hx'.prod hz').tiny ha

variable {z : ℋ (X × Y)}

theorem fst (h : RTiny (S.prod T) z) : RTiny S z.1 :=
  h.lift fun _ _ h => h.fst

theorem snd (h : RTiny (S.prod T) z) : RTiny T z.2 :=
  h.lift fun _ _ h => h.snd

theorem el_iff {S : RawSpace X} {x : ℋ S.El} :
    RTiny S x.val ↔ Cv x 0 := by
  rw [show Cv x 0 ↔ Cv ‖x‖ 0 from tendsto_zero_iff_norm_tendsto_zero]
  exact ⟨fun h => h.cv, fun h => ⟨Ev.all x.2, h⟩⟩

theorem bd (hx : RTiny S x) {ε : ℝ} (hε : 0 < ε) : Ev (S.Bd ε x) := by
  evt [hx.has, hx.cv.ev (eventually_lt_nhds hε)] with h1 h2
  exact ⟨h1, h2.le⟩

end RTiny

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : Mode} {j : ℕ} {δ : ℝ} {f g : ℋ (X 3 → E)} {x : X 3} {a : ℋ ℝ}

/-- Vanishing Sobolev norm on an ordinary neighborhood. -/
def LTiny (j : ℕ) (f : ℋ (X 3 → E)) (x : X 3) : Prop :=
  ∃ a : ℋ ℝ, Cv a 0 ∧ LDom j f x a

theorem LDom.tiny (h : LDom j f x a) (ha : Cv a 0) : LTiny j f x := ⟨a, ha, h⟩

namespace LTiny

theorem zero : LTiny j (0 : ℋ (X 3 → E)) x := LDom.zero.tiny cv_const

theorem congr_cv (h : LTiny j f x)
    (he : ∀ y : ℋ (X 3), Cv y x → Ev (f y = g y)) : LTiny j g x := by
  obtain ⟨_, ha, h⟩ := h
  exact (h.congr_cv he).tiny ha

theorem trans {g' : ℋ (X 3 → E)} (h : LTiny j (f - g) x) (h' : LTiny j (g - g') x) :
    LTiny j (f - g') x := by
  obtain ⟨_, ha, h⟩ := h
  obtain ⟨_, hb, h'⟩ := h'
  obtain ⟨_, hc, h1, h2⟩ := ha.join_zero hb
  exact (((h.trans h1).add (h'.trans h2)).congr (Ev.all (sub_add_sub_cancel ..))).tiny hc

theorem rate {K : Set (X 3)} (hk : IsCompact K) (h : ∀ x ∈ K, LTiny j f x) :
    ∃ a : ℋ ℝ, Cv a 0 ∧ ∀ x ∈ K, LDom j f x a := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, cv_const, fun _ hx => hx.elim⟩
  · rintro _ _ hs ⟨a, ha, hh⟩
    exact ⟨a, ha, fun x hx => hh x (hs hx)⟩
  · rintro _ _ ⟨_, ha, h⟩ ⟨_, hb, h'⟩
    obtain ⟨c, hc, h1, h2⟩ := ha.join_zero hb
    exact ⟨c, hc, fun x hx =>
      Or.elim hx (fun hy => (h x hy).trans h1) (fun hy => (h' x hy).trans h2)⟩
  · intro x hx
    obtain ⟨a, ha, s, hs, hf⟩ := h x hx
    exact ⟨interior s, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hs), a, ha,
      fun _ hy => hf.toLocal (mem_interior_iff_mem_nhds.mp hy)⟩

theorem compact {K : Set (X 3)} (hk : IsCompact K) (h : ∀ x ∈ K, LTiny j f x) :
    RTiny (hOnSpace j K E) f := by
  obtain ⟨_, ha, h⟩ := rate hk h
  exact (LDom.compact hk h).tiny ha

end LTiny

abbrev WTiny (j : ℕ) (δ : ℝ) (f : ℋ (X 3 → E)) :=
  RTiny (space .l2 j δ E) f

theorem RTiny.wloc (h : WTiny j δ f) (x) : LTiny j f x := by
  obtain ⟨_, ha, h⟩ := h.rate
  exact (h.wloc x).tiny ha

/-- Dominated convergence for AF spaces. -/
theorem WTiny.of_charts {p : ℕ → ℝ} (hp : Env .l2 p 1)
    (h : ∀ (i : ℋ ℕ) x, GoodPt (radius i) x →
      LDom j (fun y => f (radius i • y)) x (p i * radius i ^ δ))
    (hf : ∀ x, LTiny j f x) : WTiny j δ f := by
  refine ⟨(WDom.of_charts hp h).has, ?_⟩
  have hcv (i : ℕ) : Cv (pieceNorm j δ f i) 0 := by
    have hl (x) : LTiny j (piece δ f i) x := by
      obtain ⟨a, ha, hf'⟩ := hf (radius i • x)
      exact ((hf'.dilate cv_const (radius_pos i).ne').smul_one
        (Cv.dom (cv_const (a := radius i ^ (-δ))))).tiny ha
    obtain ⟨_, ha, ht⟩ := (LTiny.compact (bounded_zone i).isCompact_closure
      (fun x _ => hl x)).rate
    exact ((ht.hMono (Ev.all (fun hy => subset_closure hy))).tiny ha).cv
  obtain ⟨C, _, hC⟩ := RDom.uniform (fun i => hOnSpace j (zone i) E)
    (piece δ f) p (fun _ => True) (fun i _ => piece_of_charts (h i))
  obtain ⟨_, _, hp'⟩ := hp
  have hs := Ev.const_iff.mp hp'
  have ht : Cv (∑' i, pieceNorm j δ f i ^ 2) (∑' _ : ℕ, (0 : ℝ) ^ 2) := by
    refine tendsto_tsum_of_dominated_convergence (hs.summable.mul_left (C^2))
      (fun i => (hcv i).pow 2) ?_
    evt [hC]
    intro i
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    apply pow_le_pow_left₀ (pieceNorm_nonneg ..)
    exact abs_of_nonneg (hs.nn i) ▸ (hC i trivial).2
  have hlim := ht.sqrt
  simp only [zero_pow (by decide : 2 ≠ 0), tsum_zero, Real.sqrt_zero] at hlim
  exact hlim

theorem WTiny.loosen {δ' : ℝ} (h : WDom m j δ f 1) (hd : δ < δ')
    (hf : ∀ x, LTiny j f x) : WTiny j δ' f := by
  refine WTiny.of_charts (p := fun i => |1| * radius i ^ (δ - δ'))
    (Env.geometric _ 1 (sub_neg.mpr hd)) (fun i x hx => ?_) hf
  apply (h.wdyad hx).congr_right
  evt []
  rw [abs_one, mul_assoc, ← Real.rpow_add (radius_pos _), sub_add_cancel]

/-! ## Compact support -/

namespace AFWeight

theorem escapes_smul {r : ℋ ℝ} {y : ℋ (X 3)} (hr : ¬ ordinary.Dom r 1)
    (hy : Cv y x) (hx : x ≠ 0) : ¬ ordinary.Dom (r • y) 1 := by
  intro hd
  apply hr
  have h := (hd.norm.mul (Cv.dom (hy.norm.inv₀ (norm_ne_zero_iff.mpr hx)))).congr_right
    (Ev.all (one_mul _))
  apply (Dom.of_le ?_).trans h
  evt [hy.ev (eventually_ne_nhds hx)] with hn
  rw [norm_smul, mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hn), abs_norm]

theorem escapes_avoid {y : ℋ (X 3)} (hy : ¬ ordinary.Dom y 1)
    {K : Set (X 3)} (hk : IsCompact K) : Ev (y ∉ K) :=
  Ev.not_iff.mpr fun he =>
    let ⟨_, _, hc⟩ := exists_cv_mem hk he
    hy hc.dom

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem zero_escapes {f : X 3 → E} (hf : HasCompactSupport f)
    {y : ℋ (X 3)} (hy : ¬ ordinary.Dom y 1) : Ev (f y = 0) :=
  (escapes_avoid hy hf).mono fun h => image_eq_zero_of_notMem_tsupport h

end AFWeight

theorem WDom.of_support
    (hs : ∀ y : ℋ (X 3), ¬ ordinary.Dom y 1 → Ev (f y = 0))
    (hf : ∀ x, LDom j f x a) : WDom m j δ f a := by
  obtain ⟨d, hd⟩ := exists_lt δ
  refine RDom.wloosen (WDom.of_sup fun i x hx => ?_) hd
  by_cases hr : ordinary.Dom (radius i) 1
  · obtain ⟨c, hc⟩ := hr.exists_cv
    have hp : 0 < c := zero_lt_one.trans_le
      (hc.mem_closed isClosed_Ici (Ev.all (radius_ge _)))
    have hv : Cv (radius i ^ d) (c ^ d) := hc.rpow_const (Or.inl hp.ne')
    exact ((hf _).dilate hc hp.ne').trans
      (((Cv.lower_dom hv (Real.rpow_pos_of_pos hp _).ne').mul_left a).congr (Ev.all (mul_one _)))
  · exact LDom.zero.congr_cv fun y hy =>
      (hs _ (escapes_smul hr hy (hx.resolve_right hr))).mono fun he => he.symm

namespace AFWeight

theorem has_of_support {f : X 3 → E} (hs : HasCompactSupport f)
    (hf : ∀ x, HAt j f x) : (space m j δ E).Has f :=
  (WDom.of_support (fun _ hy => zero_escapes hs hy) (fun x => LDom.const (hf x))).has_std

theorem local_smooth {f : X 3 → E} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x) :
    HAt j f x :=
  CAt.hAt ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem smooth_has {f : X 3 → E} (hs : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    (space m j δ E).Has f :=
  has_of_support hs (local_smooth hf j)

end AFWeight

/-! A compact localization is bounded by the local norm. -/

theorem LDom.mul_field (h : LDom j f x a) {c : ℋ (X 3 → ℝ)} (hc : LDom j c x 1)
    (hj : 12 ≤ j) : LDom j (fun y => c y • f y) x a :=
  (hc.bil h (by omega) (ContinuousLinearMap.lsmul ℝ ℝ)).congr_right
    (Ev.all (one_mul _))

theorem WDom.cutoff (hj : 12 ≤ j) {c : X 3 → ℝ} (hc : ContDiff ℝ ∞ c)
    (hs : HasCompactSupport c) (h : ∀ x ∈ tsupport c, LDom j f x a) :
    WDom m j δ (fun y => c y • f y) a := by
  refine of_support (fun _ hy => (zero_escapes hs hy).mono fun hz => by rw [hz, zero_smul])
    fun x => ?_
  by_cases hx : x ∈ tsupport c
  · exact (h x hx).mul_field (LDom.const (local_smooth hc j x)) hj
  · refine LDom.zero.congr_cv fun y hy => ?_
    evt [hy.ev ((isClosed_tsupport c).isOpen_compl.mem_nhds hx)] with hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, Pi.zero_apply]

namespace AFWeight

/-! ## Approximation -/

variable {U : Set (X 3)} {ε : ℝ}

/-- A dilate of a smooth compact profile is controlled in every chart,
uniformly even as the dilating factor tends to zero (expanding cutoff). -/
theorem dilated_compact {c : X 3 → E} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (hj : 12 ≤ j) (ha : ordinary.Dom a 1) :
    WDom .sup j 0 (fun x => c (a • x)) 1 := by
  refine WDom.of_sup_zero fun i x hx => ?_
  simp only [smul_smul]
  by_cases hb : ordinary.Dom (a * radius i) 1
  · obtain ⟨_, hb⟩ := hb.exists_cv
    apply LDom.param (p := fun z => c (z.1 • z.2)) (by omega) hb
    exact ((hc.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_fst.smul contDiff_snd)).contDiffAt
  · have hn := hx.resolve_right fun hd =>
      hb ((ha.mul hd).congr_right (Ev.all (one_mul _)))
    exact LDom.zero.congr_cv fun _ hy =>
      (zero_escapes hs (escapes_smul hb hy hn)).mono fun he => he.symm

private theorem approx_compact (hj : 12 ≤ j) {f : X 3 → E}
    (hf : (space .l2 j δ E).Has f) (he : 0 < ε) :
    ∃ g, HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      (space .l2 j δ E).Bd ε (g - f) := by
  obtain ⟨c, hc, hs, _, heq, -⟩ := cutoff_compact (isCompact_singleton (x := (0 : X 3)))
    isOpen_univ (subset_univ _)
  obtain ⟨a, ha, hp⟩ := exists_pos_cv_zero
  let g : ℋ (X 3 → E) := fun x => c (a • x) • f x
  obtain ⟨p, henv, h⟩ := charts_const hf
  have ht : WTiny j δ (g - f) := by
    refine WTiny.of_charts henv (fun i x hx => ?_) (fun x => ?_)
    · have hl := h i x hx
      exact (hl.mul_field ((dilated_compact hc hs hj ha.dom).wdyad_zero hx) hj).sub hl
    · refine LTiny.zero.congr_cv fun y hy => ?_
      have hv : Cv (a • y) 0 := zero_smul ℝ x ▸ ha.smul hy
      evt [hv.ev (heq 0 rfl)] with h1
      simp only [g, Pi.sub_apply, h1, one_smul, sub_self, Pi.zero_apply]
  apply Ev.const_iff.mp
  evt [hp, ht.bd he] with hn hb
  exact ⟨g, (hs.comp_homeomorph (Homeomorph.smulOfNeZero a hn.ne')).smul_right,
    tsupport_smul_subset_right _ _, hb⟩

private theorem approx_support {f : X 3 → E} (hf : (space .l2 j δ E).Has f)
    (hs : HasCompactSupport f) (hu : IsOpen U) (h : tsupport f ⊆ U) (he : 0 < ε) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (space .l2 j δ E).Bd ε (g - f) := by
  obtain ⟨K, hk, hi, hs'⟩ := exists_compact_between hs hu h
  have hf' := hOn_of_compactSupport hs (space_hAt hf)
  obtain ⟨u, hub, ht⟩ := hf'.mem.approx_support hs isOpen_interior hi
  have hl : RTiny (hOnSpace j univ E) (u Cur.n - f) :=
    ⟨Ev.all ((hub Cur.n).2.2.2.sub hf'), ht.comp follows_n⟩
  have hw : WTiny j δ (u Cur.n - f) := by
    refine hl.lift fun _ _ hd => WDom.of_support (fun y hy => ?_)
      (fun _ => hd.toLocal univ_mem)
    evt [escapes_avoid hy hk] with hy'
    have hn : y ∉ interior K := fun h => hy' (interior_subset h)
    exact sub_eq_zero.mpr ((image_eq_zero_of_notMem_tsupport
      (fun h => hn ((hub Cur.n).2.2.1 h))).trans
      (image_eq_zero_of_notMem_tsupport (fun h => hn (hi h))).symm)
  apply Ev.const_iff.mp
  evt [hw.bd he] with hb
  exact ⟨_, (hub _).1, (hub _).2.1, (hub _).2.2.1.trans (interior_subset.trans hs'), hb⟩

theorem approx_in (hj : 12 ≤ j) {f : X 3 → E} (hf : (space .l2 j δ E).Has f)
    (hu : IsOpen U) (h : tsupport f ⊆ U) (he : 0 < ε) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (space .l2 j δ E).Bd ε (g - f) := by
  obtain ⟨u, hs, hsub, hb⟩ := approx_compact hj hf (half_pos he)
  have hmem := (space .l2 j δ E).add hb.1 hf
  rw [sub_add_cancel] at hmem
  obtain ⟨g, h1, h2, h3, h4⟩ := approx_support hmem hs hu (hsub.trans h) (half_pos he)
  exact ⟨g, h1, h2, h3, by simpa only [add_halves, sub_add_sub_cancel] using h4.add hb⟩

theorem approx (hj : 12 ≤ j) {f : X 3 → E} (hf : (space .l2 j δ E).Has f)
    (he : 0 < ε) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (space .l2 j δ E).Bd ε (g - f) :=
  let ⟨g, h1, h2, _, hb⟩ := approx_in hj hf isOpen_univ (subset_univ _) he
  ⟨g, h1, h2, hb⟩

private theorem approx_rate (hj : 12 ≤ j) {f : X 3 → E} (hf : (space .l2 j δ E).Has f)
    (hu : IsOpen U) (h : tsupport f ⊆ U) (ha : Ev (0 < a)) :
    ∃ g : ℋ (X 3 → E), Ev (ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U) ∧
      WDom .l2 j δ (g - f) a := by
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp (ha.mono fun hp => approx_in hj hf hu h hp)
  exact ⟨g, hg.mono (fun h => ⟨h.1, h.2.1, h.2.2.1⟩), RDom.of_bd (hg.mono fun h => h.2.2.2)⟩

/-- Approximate at a prescribed rate, also at higher order locally. -/
theorem approx_local (hj : 12 ≤ j) {f : X 3 → E} (hf : (space .l2 j δ E).Has f)
    {J : ℕ} (hJ : j ≤ J) (hu : IsOpen U) (hl : ∀ x ∈ U, HAt J f x)
    {K : Set (X 3)} (hk : IsCompact K) (hs : K ⊆ U) (ha : Ev (0 < a)) :
    ∃ g : ℋ (X 3 → E), Ev (ContDiff ℝ ∞ g ∧ HasCompactSupport g) ∧
      WDom .l2 j δ (g - f) a ∧ ∀ x ∈ K, LDom J (g - f) x a := by
  obtain ⟨L, hL, hi, hs'⟩ := exists_compact_between hk hu hs
  obtain ⟨c, hc, hsupp, hts, he, -⟩ := cutoff_compact hL hu hs'
  let u x := c x • f x
  have hu' : WDom .l2 J δ u 1 :=
    WDom.cutoff (hj.trans hJ) hc hsupp fun x hx => LDom.const (hl x (hts hx))
  have hv := ((RDom.const hf).sub (hu'.wmono hJ le_rfl)).has_std
  have hv' : tsupport (f - u) ⊆ Lᶜ := by
    intro x hx hmem
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [he x hmem] with y hy
    simp only [Pi.sub_apply, u, hy, one_smul, sub_self, Pi.zero_apply]
  obtain ⟨p, hp, hdp⟩ := approx_rate (hj.trans hJ) hu'.has_std isOpen_univ (subset_univ _) ha
  obtain ⟨q, hq, hdq⟩ := approx_rate hj hv hL.isClosed.isOpen_compl hv' ha
  refine ⟨p + q, ?_, ((hdp.wmono hJ le_rfl).add hdq).congr (Ev.all ?_), ?_⟩
  · evt [hp, hq]
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1⟩
  · intro; rw [sub_add_sub_comm, add_sub_cancel]
  · intro x hx
    refine (hdp.wloc x).congr_cv fun y hy => ?_
    evt [hq, hy.ev (mem_interior_iff_mem_nhds.mp (hi hx))] with hq hy
    have hz : q y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq.2.2 h hy)
    simp only [u, (he y hy).self_of_nhds, Pi.sub_apply, Pi.add_apply, hz, add_zero, one_smul]

end AFWeight

/-! ## Compactness -/

theorem cv_of_diff {E : Type*} [SeminormedAddCommGroup E] {f : ℋ E} {x : E}
    (h : Cv (f - x) 0) : Cv f x :=
  zero_add x ▸ Cv.congr_ev (h.add_const x) (Ev.all (sub_add_cancel ..))

variable {k : ℕ}

namespace AFWeight

/-- Local compactness in one less order, identifying by pointwise limit. -/
private theorem rellich {u : X 3 → E} (hk : 6 ≤ k) (hj : k < j)
    {s : Set (X 3)} {L : ℝ} (hs : IsOpen s) (hg : HGeom s L)
    (h : HDom j f s 1) (hv : ∀ y ∈ s, Cv (f y) (u y)) :
    RTiny (hOnSpace k s E) (f - u) := by
  let S := hOnSpace j s E
  let T := hOnSpace k s E
  obtain ⟨C, _, hC⟩ := h.exists_const
  rw [abs_one, mul_one] at hC
  have hc : IsCompact {v : T.El | S.Bd C v.val} := by
    rw [isCompact_iff_isSeqCompact]
    intro z hz
    change ∀ i, S.Bd C (z i).val at hz
    obtain ⟨v, hm, hb, p, hp, ht⟩ := hOn_compact hg (by omega) hj
      (fun i => (hz i).1) (fun i => (hz i).2)
    refine ⟨⟨v, hm.of_le hj.le⟩, ⟨hm, hb⟩, p, hp, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simp only [dist_eq_norm]
    exact ht
  obtain ⟨z, hz⟩ : ∃ z : ℋ T.El, Ev (f = z.val) := by
    apply (Ev.exists_iff (r := fun z : T.El => f = z.val)).mp
    exact (h.hLower hj.le).has.mono fun hf => ⟨⟨_, hf⟩, rfl⟩
  obtain ⟨v, _, ht⟩ := exists_cv_mem (x := z) hc
    ((hC.and hz).mono fun ⟨hb, he⟩ => show S.Bd C z.val from he ▸ hb)
  have ht' : RTiny T (f - v.val) :=
    (RTiny.el_iff.mpr (show Cv (z - v) 0 from (sub_self v) ▸ ht.sub_const v)).congr
      (hz.mono fun he => he ▸ rfl)
  obtain ⟨_, ha, hd⟩ := ht'.rate
  have he (y) (hy : y ∈ s) : v.val y = u y :=
    tendsto_nhds_unique (cv_of_diff (((hd.toLocal (hs.mem_nhds hy)).eval cv_const
      (by omega)).cv_zero ha)) (hv y hy)
  apply RDom.tiny (hd.hEq ?_) ha
  evt []
  intro y hy
  rw [Pi.sub_apply, Pi.sub_apply, he y hy]

end AFWeight

theorem LDom.rellich {u : X 3 → E} (h : LDom j f x 1) (hk : 6 ≤ k) (hj : k < j)
    (hv : ∀ y, Cv (f y) (u y)) : LTiny k (f - u) x := by
  obtain ⟨_, hs, _, hopen, hg, hd⟩ := h.geom
  obtain ⟨_, ha, hd⟩ := (AFWeight.rellich hk hj hopen hg hd (fun y _ => hv y)).rate
  exact (hd.toLocal hs).tiny ha

namespace AFWeight

theorem fatou_cur (hj : 7 ≤ j) {u : X 3 → E} {C : ℝ}
    (h : Ev ((space m j δ E).Bd C f)) (hv : ∀ y, Cv (f y) (u y)) :
    (space m j δ E).Bd C u := by
  have hd := (RDom.of_bd h).trans (Cv.dom cv_const)
  have ht (x) := (hd.wloc x).rellich (le_refl 6) hj hv
  have he (n : ℕ) : ∃ v, (space m j δ E).Bd C v ∧
      ∀ y ∈ Metric.closedBall 0 (n : ℝ), dist (v y) (u y) < 1 / (n + 1 : ℝ) := by
    have ha : Ev (∀ y ∈ Metric.closedBall 0 (n : ℝ), dist (f y) (u y) < 1 / (n + 1 : ℝ)) := by
      rw [Ev.forall_iff]
      intro y
      rw [Ev.imp_iff]
      intro hy
      obtain ⟨x, _, hc⟩ := exists_cv_mem (isCompact_closedBall ..) hy
      obtain ⟨_, ha, hd⟩ := ht x
      have ha' :=
        (Metric.tendsto_nhds.mp ((hd.eval hc (by decide)).cv_zero ha)
          (1 / (n + 1 : ℝ)) (by positivity))
      simp only [dist_eq_norm, sub_zero] at ha' ⊢
      exact ha'
    exact Ev.const_iff.mp ((h.and ha).mono fun he => ⟨_, he⟩)
  choose v hm hb using he
  refine fatou (by omega) hm fun y => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist y 0)),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hε)] with n hn he
  exact (hb n y hn).trans he

end AFWeight

theorem RDom.wrellich {δ' : ℝ} {u : X 3 → E} (h : WDom m j δ f 1)
    (hk : 6 ≤ k) (hj : k < j) (hd : δ < δ') (hv : ∀ x, Cv (f x) (u x)) :
    (space m j δ E).Has u ∧ WTiny k δ' (f - u) := by
  obtain ⟨_, _, hb⟩ := h.exists_const
  have hu := (fatou_cur (by omega) hb hv).has
  exact ⟨hu, WTiny.loosen ((h.sub (RDom.const hu)).wmono hj.le le_rfl) hd
    (fun x => (h.wloc x).rellich hk hj hv)⟩

/-- Near-standard after a loss in both order and weight. -/
theorem RDom.wcompact {δ' : ℝ} (h : WDom m j δ f 1)
    (hk : 6 ≤ k) (hj : k < j) (hd : δ < δ') :
    ∃ u, (space m j δ E).Has u ∧ WTiny k δ' (f - u) := by
  choose u hv using fun x => ((h.wloc x).eval cv_const (by omega)).exists_cv
  exact ⟨u, h.wrellich hk hj hd hv⟩

/-! ## Dilation continuity -/

variable {u : X 3 → E} {c : ℋ ℝ} {c₀ : ℝ}

theorem RDom.wdilate (h : WDom m j δ f a) (hc : Cv c c₀) (hn : c₀ ≠ 0) :
    WDom m j δ (fun x => f (c • x)) a := by
  obtain ⟨_, hp, _, hh⟩ := h.charts
  refine WDom.of_charts hp fun i x hx => ?_
  refine ((hh i (c₀ • x) (hx.imp_left (smul_ne_zero hn))).dilate hc hn).congr ?_
  evt []
  funext y
  rw [smul_comm]

private theorem dilate_diff (h : WTiny j δ (f - g)) (hc : Cv c c₀) (hn : c₀ ≠ 0) :
    WTiny j δ ((fun x => f (c • x)) - (fun x => g (c • x))) :=
  h.lift fun _ _ h => h.wdilate hc hn

theorem RTiny.dilate_cont (hj : 12 ≤ j) (h : WTiny j δ (f - u))
    (hu : (space .l2 j δ E).Has u) (hc : Cv c c₀) (hn : c₀ ≠ 0) :
    WTiny j δ ((fun x => f (c • x)) - (fun x => u (c₀ • x))) := by
  let S := space .l2 j δ E
  have he (ε : ℝ) (hε : 0 < ε) : Ev (∃ v, S.Bd ε (v - u) ∧
      S.Bd ε ((fun x => v (c • x)) - (fun x => v (c₀ • x)))) := by
    obtain ⟨v, hv, hs, hb⟩ := approx hj hu hε
    obtain ⟨d, hd⟩ := exists_lt δ
    have hh : WDom .l2 (j+1) d v 1 := RDom.const (smooth_has hs hv)
    have ht := ((hh.wdilate hc hn).wrellich (k := j) (by omega) (by omega) hd
      (fun x => Cv.post (hc.smul cv_const) hv.continuous.continuousAt)).2
    exact (ht.bd hε).mono fun hb' => ⟨v, hb, hb'⟩
  obtain ⟨a, ha, he'⟩ := Spillover.tiny (fun ε => ∃ v, S.Bd ε (v - u) ∧
    S.Bd ε ((fun x => v (c • x)) - (fun x => v (c₀ • x)))) he
  obtain ⟨v, he''⟩ := Ev.exists_iff.mp he'
  obtain ⟨h1, h2⟩ := Ev.and_iff.mp he''
  have hv := (RDom.of_bd h1).tiny ha
  exact (dilate_diff (h.trans hv.symm) hc hn).trans
    (((RDom.of_bd h2).tiny ha).trans (dilate_diff hv cv_const hn))

theorem LTiny.dilate_cont (hj : 12 ≤ j) (h : LTiny j (f - u) (c₀ • x))
    (hu : HAt j u (c₀ • x)) (hc : Cv c c₀) (hn : c₀ ≠ 0) :
    LTiny j ((fun y => f (c • y)) - (fun y => u (c₀ • y))) x := by
  apply LTiny.trans (g := fun y => u (c • y))
  · obtain ⟨_, ha, hd⟩ := h
    exact (hd.dilate hc hn).tiny ha
  obtain ⟨s, hs, hopen, hx⟩ := mem_nhds_iff.mp hu.eventually
  obtain ⟨b, hb, hsupp, ht, he, -⟩ :=
    cutoff_compact isCompact_singleton hopen (singleton_subset_iff.mpr hx)
  let v y := b y • u y
  have hv : WDom .l2 j 0 v 1 :=
    WDom.cutoff hj hb hsupp fun _ hy => LDom.const (hs (ht hy))
  have h0 : WTiny j 0 (v - v) := RTiny.zero.congr (Ev.all (sub_self _).symm)
  refine ((h0.dilate_cont hj hv.has_std hc hn).wloc x).congr_cv fun y hy => ?_
  evt [Cv.ev (hc.smul hy) (he _ rfl), Cv.ev (hy.const_smul c₀) (he _ rfl)] with h1 h2
  simp only [Pi.sub_apply, v, h1, h2, one_smul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
