module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Ops

/-!
# Colocated bundle helpers

When the input bundle is all colocated, and similarly the output bundle,
a tactic that is often useful is to attach a small-leg index to each
encoding an arbitrary finite coloring of the corresponding rows and
move scores to it. We prove price comparisons by attaching cheap
instantaneous diagonal matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal


open OC Filter

variable {s : Scale}

namespace Bundle

variable (A : Bundle s)

open Classical in
/-- Joint coordinates of all slots of a bundle. -/
abbrev joint : Space s where
  grade := A.grade
  basis := A.Row
  fintype := fun k => Fintype.ofFinite _
  bound := by
    let := Fintype.ofFinite A.Slot
    choose n hn using (fun i => (A.wire i).bound)
    refine ⟨∏ i, n i, ((eventually_all.mpr hn).mono fun k h => ?_)⟩
    let := Fintype.ofFinite (A.Row k)
    rw [Fintype.card_congr (A.tuple k), Fintype.card_pi]
    apply (Finset.prod_le_prod (fun i _ => h i)).trans
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, grade, finsum_eq_sum_of_fintype]

abbrev jointScores : Scores A.joint where
  val := A.score
  bound := by
    let := Fintype.ofFinite A.Slot
    choose n hn using (fun i => (A.scores i).bound)
    refine ⟨∑ i, n i, (eventually_all.mpr hn).mono fun k h a => ?_⟩
    rw [score, finsum_eq_sum_of_fintype]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => h i _))

abbrev join (t : ℝ) := leaf A.joint t A.jointScores

@[simp] lemma grade_join (t : ℝ) : (A.join t).grade = A.grade := grade_leaf ..

@[simp] lemma score_join (t : ℝ) (k a) :
    (A.join t).score k a = A.score k a := score_leaf ..

end Bundle

variable {F N L : Type} [CommRing F] {p : Budget s F}
variable {D : ProbeData.{1}} {r : Reader s F N D}
variable {A B A' B' C : Bundle s} {T U : Tag N}

namespace Reader.Law

variable (h : r.Law p)
include h

theorem constant (f : T.Val → Block F A B)
    (hf : Valid p A B T (fun _ : Unit => f)) (L : Type) [Finite L] :
    r.read A B T (fun _ : L => f) = Probe.scalar (r.price A B T f) := by
  refine (h.pull (fun _ : L => ()) hf).trans ?_
  exact (congrArg (Probe.pull _) (Probe.scalar_unit_price _).symm).trans (Probe.pull_scalar ..)

variable [Finite L] {f : Entries F L A B T}

/-- Other opposite convention in sequence composition. -/
theorem seqOpp {g : Entries F L C A.opp U} (hg : Valid p C A.opp U g) (hf : Valid p A B T f) :
    let m : Entries F L C B (U ⊗ₜₛ T) := fun l t k b c => ∑ᶠ a, f l t.2 k b a * g l t.1 k a c
    Valid p C B (U ⊗ₜₛ T) m ∧
    r.read C B (U ⊗ₜₛ T) m ≤ r.read C A.opp U g * r.read A B T f := by
  obtain ⟨vf,le⟩ := h.squeeze_route hf (A' := A.opp.opp) (Route.rescore A _) (.refl B)
    (g := f) (fun _ _ => .of_forall fun _ _ _ => rfl)
    (fun _ _ => .of_forall fun _ _ _ _ => by simp; exact le_rfl)
  exact ⟨hg.seq vf,(h.seq hg vf).trans (mul_le_mul' le_rfl le)⟩

open Classical

theorem instant_cheap {t : ℝ} (ha : A.At t) (hb : B.At t) (hg : A.grade = B.grade)
    {I : Type} [Finite I] (v : I → ℝ) (m : I → Block F A B)
    (bool : ∀ i k b a, m i k b a = 0 ∨ m i k b a = 1)
    (score : ∀ᶠ k in s.U, ∀ i b a, m i k b a ≠ 0 →
      A.score k a + B.score k b + v i ≤ 0)
    (L : Type) [Finite L] :
    Valid (N := N) p A B (.single (0,t) v) (fun _ : L => m) ∧
    r.read A B (.single (0,t) v) (fun _ : L => m) ≤ 1 := by
  have al (i) : Allowed p A B (m i) := .of_bool hg (bool i)
  have mv : Valid p A B (N := N) (.single (0,t) v) (fun _ : Unit => m) :=
    .forward hg (fun i j => by rw [ha i, hb j]) fun _ => al
  refine ⟨mv.pull (fun _ => ()), ?_⟩
  rw [h.constant _ mv L, ← Probe.scalar_zero]
  apply Probe.scalar_mono
  suffices r.price A B (.single (0,t) v) m ≤ ↑(0 : ℝ) by simpa
  refine h.instant _ v m (fun i => by rw [ha i]) (fun i => by rw [hb i]) hg al 0 ?_
  intro c hc i
  filter_upwards [score] with k s b a
  by_cases e : m i k b a = 0
  · rw [e]; exact p.le_zero ..
  rw [(bool ..).resolve_left e]
  exact p.le_mono (p.le_one _) (sub_nonneg.mpr ((s i b a e).trans hc.le))

variable {ta tb : ℝ}

/-- Attach input and output row markers by instantaneous matrices, changing
to any bundles at those times. -/
theorem dress {I J : Type} [Finite I] [Finite J]
    (ha : A.At ta) (hb : B.At tb) (ha' : A'.At ta) (hb' : B'.At tb)
    (ga : A'.grade = A.grade) (gb : B'.grade = B.grade)
    (va : I → ℝ) (vb : J → ℝ)
    (ca : ∀ k, A'.Row k → I) (cb : ∀ k, B'.Row k → J)
    (ma : ∀ k, A'.Row k → A.Row k) (mb : ∀ k, B'.Row k → B.Row k)
    (sa : ∀ᶠ k in s.U, ∀ a, A'.score k a + va (ca k a) ≤ A.score k (ma k a))
    (sb : ∀ᶠ k in s.U, ∀ b, B'.score k b + vb (cb k b) ≤ B.score k (mb k b))
    (hf : Valid p A B T f) :
    let T' := (.single (0,ta) va ⊗ₜₛ T) ⊗ₜₛ .single (0,tb) vb
    let f' : Entries F L A' B' T' := fun l x k b a =>
      if x.1.1 = ca k a ∧ x.2 = cb k b then f l x.1.2 k (mb k b) (ma k a) else 0
    Valid p A' B' T' f' ∧ r.read A' B' T' f' ≤ r.read A B T f := by
  intro T' f'
  let qa : I → Block F A' A.opp :=
    fun i k a a' => if a = ma k a' ∧ i = ca k a' then 1 else 0
  let qb : J → Block F B.opp B' :=
    fun j k b' b => if b = mb k b' ∧ j = cb k b' then 1 else 0
  obtain ⟨x,hx⟩ := h.instant_cheap (B := A.opp) ha' ha ga va qa (by
    intros; unfold qa; split; exact .inr rfl; exact .inl rfl) (by
    filter_upwards [sa] with k s i a a' hn
    obtain ⟨rfl,rfl⟩ := show a = ma k a' ∧ i = ca k a' from
      of_not_not fun e => hn (ite_eq_right e)
    rw [Bundle.score_opp]
    linarith [s a']) L
  obtain ⟨y,hy⟩ := h.instant_cheap (A := B.opp) hb hb' gb.symm vb qb (by
    intros; unfold qb; split; exact .inr rfl; exact .inl rfl) (by
    filter_upwards [sb] with k s j b' b hn
    obtain ⟨rfl,rfl⟩ := show b = mb k b' ∧ j = cb k b' from
      of_not_not fun e => hn (ite_eq_right e)
    rw [Bundle.score_opp]
    linarith [s b']) L
  obtain ⟨v,e⟩ := h.seqOpp x hf
  have v' := v.seq y
  have e' := (h.seq v y).trans (mul_le_mul' (e.trans (mul_le_mul' hx le_rfl)) hy)
  rw [one_mul,mul_one] at e'
  have eq : f' = fun l x k b' a' =>
      ∑ᶠ b, qb x.2 k b' b * ∑ᶠ a, f l x.1.2 k b a * qa x.1.1 k a a' := by
    funext l x k b' a'
    rw [finsum_eq_single _ (mb k b'), finsum_eq_single _ (ma k a')]
    · by_cases ha : x.1.1 = ca k a' <;> by_cases hb : x.2 = cb k b' <;> simp [qa,qb,f',ha,hb]
    · intro a h; simp [qa,h]
    · intro b h; simp [qb,h]
  rw [eq]
  exact ⟨v',e'⟩

theorem pullSame (ha : A.At ta) (hb : B.At tb) (ha' : A'.At ta) (hb' : B'.At tb)
    (ga : A'.grade = A.grade) (gb : B'.grade = B.grade)
    (ma : ∀ k, A'.Row k → A.Row k) (mb : ∀ k, B'.Row k → B.Row k)
    (sa : ∀ᶠ k in s.U, ∀ a, A'.score k a ≤ A.score k (ma k a))
    (sb : ∀ᶠ k in s.U, ∀ b, B'.score k b ≤ B.score k (mb k b))
    (hf : Valid p A B T f) :
    let f' := fun l t k b a => f l t k (mb k b) (ma k a)
    Valid p A' B' T f' ∧ r.read A' B' T f' ≤ r.read A B T f := by
  intro f'
  obtain ⟨v,e⟩ := h.dress ha hb ha' hb' ga gb (fun _ : Unit => 0) (fun _ : Unit => 0)
    (fun _ _ => ()) (fun _ _ => ()) ma mb (by simpa) (by simpa) hf
  let E : T.Val ≃ (Unit × T.Val) × Unit :=
    ⟨fun t => (((),t),()), fun x => x.1.2, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨v',e'⟩ := h.squeeze_equiv v (.refl _) (.refl _) (g := f') (U := T) E
    (fun _ _ _ e => e.1.2)
    (fun _ _ => .of_forall fun _ _ _ => by rw [ite_eq_left ⟨rfl,rfl⟩]; rfl)
    (by
      intro l t
      exact .of_forall fun _ _ _ _ => add_le_add le_rfl (by
        change T.score t ≤ 0 + _ + 0
        simp; exact le_rfl))
  exact ⟨v',e'.trans e⟩

/-- Collapse each colocated bundle to a singleton. -/
theorem join (ha : A.At ta) (hb : B.At tb) (hf : Valid p A B T f) :
    Valid p (A.join ta) (B.join tb) T f ∧
    r.read (A.join ta) (B.join tb) T f = r.read A B T f := by
  obtain ⟨v,e⟩ := h.pullSame (A' := A.join ta) (B' := B.join tb) ha hb
    (fun _ => rfl) (fun _ => rfl) (by simp) (by simp)
    (fun _ a => a) (fun _ b => b) (by simp) (by simp) hf
  exact ⟨v, le_antisymm e (h.pullSame (A := A.join ta) (B := B.join tb)
    (fun _ => rfl) (fun _ => rfl) ha hb (by simp) (by simp)
    (fun _ a => a) (fun _ b => b) (by simp) (by simp) v).2⟩

end Reader.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
