module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Film.FilmMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Pool
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kernel rank estimates for thin limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_inf map_sup map_bot map_top
open _root_.Topology _root_.MeasureTheory


lemma le_of_rank_limit {L : Type} [Lattice L] [Ranked L] {x y : L}
    (z : ℝ → L) (h : Tendsto (fun t => rk (z t)) (𝓝[>] 0) (𝓝 (rk x)))
    (hz : ∀ t, 0 < t → z t ≤ x ∧ z t ≤ y) :
    x ≤ y := by
  have le : rk x ≤ rk (x ⊓ y) := by
    refine le_of_tendsto h ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact rk_mono (le_inf (hz t ht).1 (hz t ht).2)
  exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left le)

namespace Light

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]

lemma integral_trim {F : Light K} {μ : Measure (TimeGroup K)} (h : Integrable F μ) :
    Tendsto (fun t => ∫ z, F.trim t z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, F z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence F
    (.of_forall fun _ => (F.trim _).pr.measurable.aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun z => ?_) h (.of_forall fun z => ?_)
  · rw [Real.norm_of_nonneg ((F.trim t).nonneg _)]
    exact F.trim_le t z
  · change Tendsto (fun t => F.pr.trim t z) _ _
    have hc : Continuous (fun t => F.pr.trim t z) := by simp_rw [Profile.trim_apply]; fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma Away.trim [Group K] {F : Light K} (h : F.Away) (t) : (F.trim t).Away :=
  fun hz => h (closure_mono (Light.support_mono (F.trim_le t)) hz)

lemma Under.back [BorelSpace K] [Group K] [IsTopologicalGroup K] {F G : Light K}
    (h : F.Under G) : F.back.Under G.back := by
  intro z hz
  have s : z⁻¹ ∈ tsupport F := by
    refine closure_minimal (t := (·⁻¹) ⁻¹' tsupport F) ?_
      ((isClosed_tsupport _).preimage continuous_inv) hz
    intro x hx
    apply subset_closure
    exact right_ne_zero_of_mul (by rwa [← back_apply])
  rw [back_apply,back_apply]
  exact mul_lt_mul_of_pos_left (h _ s) (TimeGroup.scale_pos _)

end Light

variable {ι : Type} {U : UFrame ι}
variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] {S : Site K}
    {I : Type} [Fintype I] {V : ι → Tray K I}

structure Receipt (T : Tray K I) (i j : I) (r : Ray K) (o : Option T.D)
    (a : Glimmer K) (d : T.D) : Prop where
  val : o = some d
  src : T.deck.i d = i
  tgt : T.deck.j d = j
  A : T.deck.A d = a.val.right r.foot
  F : T.deck.F d = r.tip

/-- A particular test along a thin limit of trays. -/
structure Signal (U : UFrame ι) (V : ι → Tray K I) (i j : I) (r : Ray K) where
  idx (n : ι) : Option (V n).D
  dot : ι → Glimmer K
  thin : Tendsto dot U.f (dim K)
  entries : ∀ᶠ n in U.f, ∃ d, Receipt (V n) i j r (idx n) (dot n) d

/-- Tests chosen throughout. -/
abbrev Catalog (U : UFrame ι) (V : ι → Tray K I) :=
  ∀ i j r, Signal U V i j r

def Pool.Layout.catalog {P : Pool K} (M : P.Layout) (I : Type) [Fintype I] :
    Catalog P.U (M.tray I ·) := fun i j r =>
  ⟨M.idx i j r,P.dot,P.thin, (M.entries i j r).mono fun _ ⟨d,e⟩ =>
    ⟨d,e.val,e.src,e.tgt,e.A,e.F⟩⟩

namespace Film

variable {w : Shape I} {R : ∀ n, Rack (V n) w}
   {i j : I} {r : Ray K}
  (X : Film U R) (h : ∀ n, (R n).Counts w (V n).v S)

def act (s : Signal U V i j r) := X.step s.idx

def kernel (s : Signal U V i j r) := (X.act s).pre ⊥

include h
variable [T2Space K]

lemma kernel_upper (s : Signal U V i j r) (hr : i = j → r.val.Away) :
    rk (X.kernel s) ≤ w.vol / w i * S.cost i j r.val := by
  have b : (rk (X.kernel s) / w.vol) * w i ≤ S.cost i j r.val := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    have he : ∀ᶠ A in dim K, i = j →
        Disjoint (tsupport (A.val.right r.foot)) (tsupport r.tip) := by
      by_cases hi : i = j
      · exact (r.disjoint (hr hi)).mono fun _ e _ => e
      · simp [hi]
    rw [← le_div_iff₀ (w.pos i), kernel,act,X.ker]
    refine le_of_tendsto (X.frac _) ?_
    filter_upwards [s.entries, s.thin.eventually he,
      s.thin.eventually (r.query_eventually S hr ht)] with n entry hd up
    obtain ⟨d,e⟩ := entry
    rw [e.val]
    apply ((R n).upper (h n) d (by rw [e.src,e.tgt,e.A,e.F]; exact hd)).trans
    rw [e.src,e.tgt,e.A,e.F]
    exact div_le_div_of_nonneg_right up (w.pos i).le
  rwa [div_mul_eq_mul_div, div_le_iff₀' w.vol_pos, ← le_div_iff₀ (w.pos i),
    ← div_mul_eq_mul_div] at b

lemma kernel_self (s : Signal U V i i r) (hr : r.val.Away) :
    X.kernel s = X.axis i (S.depth r.val) := by
  have rank (d) : rk (X.axis i d) = w.vol / w i * min (max d 0) (w i) :=
    X.frame.rk_axis ..
  symm
  refine eq_of_le_of_rk_ge ?_ ?_
  · refine le_of_rank_limit (fun t => X.axis i (S.depth (r.val.trim t))) ?_ (fun t ht => ⟨?_,?_⟩)
    · simp only [rank]
      have lim : Tendsto (fun t => S.depth (r.val.trim t)) (𝓝[>] 0) (𝓝 (S.depth r.val)) :=
        Light.integral_trim (S.lam_int hr)
      exact ((lim.max tendsto_const_nhds).min tendsto_const_nhds).const_mul _
    · exact X.frame.mono i (S.depth_mono (hr.trim t) hr (S.on_of_le (r.val.trim_le t)))
    · rw [kernel,act,X.ker]
      apply X.mono
      filter_upwards [s.entries,s.thin.eventually (r.clears (r.val.trim_under ht))]
        with n entry cl
      obtain ⟨d,e⟩ := entry
      rw [e.val]
      exact e.src ▸ (R n).self_kill (h n) d (e.src.trans e.tgt.symm)
        (by rw [e.A,e.F]; exact cl) (hr.trim t)
  · rcases le_total (w i) (S.depth r.val) with le|le
    · have : X.axis i (S.depth r.val) = ⊤ := X.frame.axis_top i le
      rw [this]; exact rk_mono le_top
    · rw [rank,max_eq_left (S.depth_nonneg _), min_eq_left le]
      simpa using X.kernel_upper h s (fun _ => hr)

end Film

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
