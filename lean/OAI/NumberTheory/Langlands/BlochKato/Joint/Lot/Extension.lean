module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Lot
public import OAI.NumberTheory.Langlands.RankedDegree
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Relative extension on the current interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Lot

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {S : House L} (A : Lot S)

/-- Relaxation of bills from the good domain. -/
structure Extension (D : Degree L) : Prop where
  le {z} : S.good z → ↑(A.bill z) ≤ D z
  total : D.total = A.bill ⊤
  approx {z} : D z ≠ ⊥ → ∀ {ε : ℝ}, 0 < ε →
    ∃ y, S.good y ∧ rdist y z < ε ∧ (D z).toReal - ε < A.bill y

private def boost (t : ℝ) (x : L) :=
  sSup ((fun z => A.bill z - t * rdist z x) '' {z | S.good z})

private lemma bill_le {z} (h : S.good z) : A.bill z ≤ A.call.A 0 := by
  simpa [ask] using A.test 0 h

private lemma boost_test {t} (p : 0 ≤ t) (x) {z} (h : S.good z) :
    A.bill z - t * rdist z x ≤ A.boost t x :=
  le_csSup ⟨_,Set.forall_mem_image.mpr fun _ g =>
    (sub_le_self _ (mul_nonneg p (rdist_nonneg ..))).trans (A.bill_le g)⟩ ⟨z,h,rfl⟩

omit [CutOK L] in
private lemma boost_le {t x c} (h : ∀ z, S.good z → A.bill z - t * rdist z x ≤ c) :
    A.boost t x ≤ c :=
  csSup_le ⟨_,_,S.bot,rfl⟩ (Set.forall_mem_image.mpr h)

private lemma boost_super {t} (p : 0 ≤ t) : Supermodular (A.boost t) := by
  intro x y
  rw [← le_sub_iff_add_le]
  refine A.boost_le fun a ha => ?_
  rw [le_sub_comm]
  refine A.boost_le fun b hb => ?_
  linarith only [A.boost_test p (x ⊔ y) (S.sup ha hb), A.boost_test p (x ⊓ y) (S.inf ha hb),
    A.super ha hb,mul_le_mul_of_nonneg_left (rdist_sup_add_rdist_inf a b x y) p]

private lemma boost_cont {t} (p : 0 ≤ t) :
    letI := Ranked.metricSpace L; Continuous (A.boost t) := by
  have h x y : A.boost t x - A.boost t y ≤ t * rdist x y := by
    rw [sub_le_iff_le_add]
    exact A.boost_le fun z hz => by
      linarith only [A.boost_test p y hz, mul_le_mul_of_nonneg_left (rdist_triangle z x y) p]
  let := Ranked.metricSpace L
  refine LipschitzWith.continuous (K := ⟨t,p⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨h x y,by rw [dist_comm]; exact h y x⟩

private def release (x : L) : EReal := ⨅ t : Set.Ici (0 : ℝ), ↑(A.boost t.val x)

omit [CutOK L] in
private lemma upper {t} (p : 0 ≤ t) (x) : A.release x ≤ ↑(A.boost t x) :=
  iInf_le (fun t : Set.Ici (0:ℝ) => (A.boost t.val x : EReal)) ⟨t,p⟩

private lemma lower {z} (h : S.good z) : ↑(A.bill z) ≤ A.release z :=
  le_iInf fun t => EReal.coe_le_coe_iff.mpr (by simpa using A.boost_test t.property z h)

omit [CutOK L] in
private lemma rare (x) : A.release x ≠ ⊤ :=
  ((A.upper (le_refl 0) x).trans_lt (EReal.coe_lt_top _)).ne

private lemma released : Supermodular A.release := by
  have lim x : Tendsto (fun t : Set.Ici (0:ℝ) => (A.boost t.val x : EReal)) atTop
      (𝓝 (A.release x)) :=
    tendsto_atTop_iInf fun t s h => EReal.coe_le_coe_iff.mpr <| A.boost_le fun z g =>
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (show t.val ≤ s.val from h) (rdist_nonneg ..)) _).trans
        (A.boost_test t.property _ g)
  intro x y
  have f := (EReal.continuousAt_add (.inl (A.rare _)) (.inr (A.rare _))).tendsto.comp
    ((lim (x ⊔ y)).prodMk_nhds (lim (x ⊓ y)))
  refine ge_of_tendsto' f fun t =>
    (add_le_add (A.upper t.property x) (A.upper t.property y)).trans ?_
  dsimp
  rw [← EReal.coe_add, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr (A.boost_super t.property x y)


private lemma usc : letI := Ranked.metricSpace L; UpperSemicontinuous A.release := by
  let := Ranked.metricSpace L
  intro x v h
  obtain ⟨t,k⟩ := iInf_lt_iff.mp h
  have c := EReal.tendsto_coe.mpr ((A.boost_cont t.property).tendsto x)
  exact (c.eventually (gt_mem_nhds k)).mono fun y hy => (A.upper t.property y).trans_lt hy

private lemma cap (x) (s : ℝ) :
    A.release x ≤ ↑(A.call.A s - s*rk x) := by
  refine (A.upper (abs_nonneg s) _).trans (EReal.coe_le_coe_iff.mpr
    (A.boost_le fun z g => ?_))
  have d : s * (rk x - rk z) ≤ |s| * rdist z x := by
    rw [rdist_comm]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_rk_sub_le_rdist ..) (abs_nonneg _)
  have := A.test s g
  unfold ask at *
  linarith only [d,this]

theorem lift (left : Tendsto A.call.A atBot (𝓝 0)) :
    ∃ D, A.Extension D := by
  have top : A.release ⊤ = ↑(A.bill ⊤) := by
    have lim := A.call.L_lim.add_const A.call.total
    rw [zero_add] at lim
    refine le_antisymm (ge_of_tendsto' (EReal.tendsto_coe.mpr lim) fun t => ?_)
      (A.lower S.top)
    refine (A.cap ⊤ t).trans (EReal.coe_le_coe_iff.mpr ?_)
    unfold Call.L
    linarith only
  have bot : A.release ⊥ = 0 := by
    refine le_antisymm ?_ (by simpa [A.zero] using A.lower S.bot)
    rw [← EReal.coe_zero]
    exact ge_of_tendsto' (EReal.tendsto_coe.mpr left)
      (fun t => by simpa using A.cap ⊥ t)
  let D : Degree L :=
    { toFun := A.release
      bot := bot
      top_ne_bot := by simp [top]
      bounded := ⟨A.call.A 0,fun x => by simpa using A.cap x 0⟩
      supermod := A.released
      usc := A.usc }
  refine ⟨D, fun g => A.lower g, ?_, ?_⟩
  · exact (congrArg EReal.toReal top).trans (EReal.toReal_coe _)
  intro x h ε e
  let b := (D x).toReal - ε
  obtain ⟨t,p,k⟩ : ∃ t : ℝ, 0 ≤ t ∧ A.call.A 0 - b ≤ t*ε :=
    ⟨max 0 ((A.call.A 0 - b) / ε), le_max_left .., (div_le_iff₀ e).mp (le_max_right ..)⟩
  have v : ↑b < D x := by
    exact (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ e)).trans_eq (EReal.coe_toReal (D.ne_top _) h)
  by_contra no
  refine (EReal.coe_lt_coe_iff.mp (v.trans_le (A.upper p x))).not_ge
    (A.boost_le fun y g => ?_)
  by_cases d : rdist y x < ε
  · exact (sub_le_self _ (mul_nonneg p (rdist_nonneg ..))).trans
      (le_of_not_gt fun u => no ⟨y,g,d,u⟩)
  · linarith only [A.bill_le g,k,mul_le_mul_of_nonneg_left (le_of_not_gt d) p]

variable {A} {D E : Degree L}

omit [CutOK L]

lemma Extension.le_of_extension (h : A.Extension D) (k : A.Extension E) (x) : D x ≤ E x := by
  let := Ranked.metricSpace L
  by_contra! n
  obtain ⟨a,p,q⟩ := EReal.exists_between_coe_real n
  obtain ⟨δ,d,v⟩ := Metric.eventually_nhds_iff.mp (E.upperSemicontinuous x _ p)
  have e : 0 < (D x).toReal - a := sub_pos.mpr
    (EReal.coe_lt_coe_iff.mp (q.trans_eq (EReal.coe_toReal (D.ne_top _) (ne_bot_of_gt n)).symm))
  obtain ⟨y,g,r,b⟩ := h.approx (ne_bot_of_gt n) (lt_min d e)
  exact (not_lt_of_ge ((le_sub_comm.mp (min_le_right ..)).trans b.le))
    (EReal.coe_lt_coe_iff.mp ((k.le g).trans_lt (v (r.trans_le (min_le_left ..)))))

lemma Extension.unique (h : A.Extension D) (k : A.Extension E) : D = E :=
  Degree.ext (fun x => (h.le_of_extension k x).antisymm (k.le_of_extension h x))

end Lot

end OAI.NumberTheory.Langlands.BlochKato.Joint
