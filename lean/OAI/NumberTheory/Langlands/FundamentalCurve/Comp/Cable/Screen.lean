module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable

/-! Compatible cuts on a tape, and imposing them as substring conditions. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


abbrev Screen := ∀ w, (t.T w).Cut

structure Law {t} (H : @Screen B L t) : Prop where
  pre {u w} : 0 ≤ u → u ≤ w → (t.head u w).push (H w) = H u
  post {u w} : 0 ≤ u → u ≤ w → (t.tail u w).push (H w) ≤ H u



variable [Coherent B.R] {t} {H J : t.Screen} {s a u v e w : ℝ}

/-- Tests all substrings of length at most s. -/
def test (H : t.Screen) (s : ℝ) : t.Screen := fun w =>
  ⨅ u, ⨅ e, ⨅ (_ : 0 ≤ u ∧ u ≤ e ∧ e ≤ w ∧ u ≤ s), (t.block u e w).pull (H u)

lemma le_test {x} :
    x ≤ test H s w ↔ ∀ ⦃u e⦄, 0 ≤ u → u ≤ e → e ≤ w → u ≤ s →
      (t.block u e w).push x ≤ H u := by
  simp only [test,le_iInf_iff,and_imp,Mor.push_le_iff]

lemma in_test (H : t.Screen) (hu : 0 ≤ u) (h : u ≤ e) (k : e ≤ w) (j : u ≤ s) :
    (t.block u e w).push (test H s w) ≤ H u := le_test.mp le_rfl hu h k j

lemma head_test (H : t.Screen) (k : v ≤ w) :
    (t.head v w).push (test H s w) ≤ test H s v :=
  le_test.mpr fun _ _ hu h i j => by rw [←Mor.seq_push,t.hb (hu.trans h) i k]; exact in_test H hu h (i.trans k) j

lemma tail_test (H : t.Screen) (k : v ≤ w) :
    (t.tail v w).push (test H s w) ≤ test H s v :=
  le_test.mpr fun _ _ hu h i j => by
    rw [←Mor.seq_push,t.tb hu h i k rfl]
    exact in_test H hu (by linarith) (by linarith) j

lemma glue (H : t.Screen) (i : u ≤ w) (k : v ≤ w) (o : s+w ≤ u+v) :
    test H s w = (t.head u w).pull (test H s u) ⊓ (t.tail v w).pull (test H s v) := by
  refine le_antisymm (le_inf (Mor.push_le_iff.mp (head_test H i))
    (Mor.push_le_iff.mp (tail_test H k))) (le_test.mpr ?_)
  intro a e ha h b j
  by_cases e' : e ≤ u
  · rw [←t.hb (ha.trans h) e' i, Mor.seq_push]
    exact (Mor.push_mono _ (Mor.push_le_iff.mpr inf_le_left)).trans (in_test H ha h e' j)
  · have av : a ≤ e+v-w := by linarith
    have ev : e+v-w ≤ v := by linarith
    rw [←t.tb ha av ev k (by ring), Mor.seq_push]
    exact (Mor.push_mono _ (Mor.push_le_iff.mpr inf_le_right)).trans (in_test H ha av ev j)

lemma test_anti (H : t.Screen) (e : s ≤ a) : test H a w ≤ test H s w :=
  le_test.mpr fun _ _ hi h b j => in_test H hi h b (j.trans e)

lemma test_mono (h : ∀ u, 0 ≤ u → H u ≤ J u) : test H s w ≤ test J s w :=
  le_test.mpr fun _ _ hi r b j => (in_test H hi r b j).trans (h _ hi)


namespace Law
variable (f : Law H)
include f

lemma raw : H w ≤ test H s w :=
  le_test.mpr fun _ _ hu h k _ => by
    rw [cut, Mor.seq_push,f.pre (hu.trans h) k]
    exact f.post hu h

lemma short (hw : 0 ≤ w) (h : w ≤ s) : test H s w = H w := by
  have := in_test H hw le_rfl le_rfl h
  rw [cut,t.hi hw,t.ti hw,Mor.seq_aid,Mor.aid_push] at this
  exact le_antisymm this f.raw

lemma tested (hs : 0 ≤ s) : Law (test H s) where
  post _ k := tail_test H k
  pre {u w} hu k := by
    apply le_antisymm (head_test H k)
    by_cases h : u ≤ s
    · rw [f.short hu h,←f.pre hu k]
      exact Mor.push_mono _ f.raw
    · have su : s ≤ u := by linarith
      let v := s+w-u
      have ve : u+v = s+w := add_sub_cancel ..
      have sv : s ≤ v := by linarith
      rw [glue H k (show v ≤ w by linarith) ve.ge, inf_comm ((t.head u w).pull _), Mor.push_inf_pull, inf_comm,
          t.splice hs su sv ve]
      apply le_inf le_rfl
      have a := tail_test (s:=s) H su
      rw [f.short hs le_rfl,←f.pre hs sv] at a
      exact Mor.push_le_iff.mp (a.trans (Mor.push_mono _ f.raw))

end Law

/-- Tails after zeros. -/
def tailcode (H : t.Screen) (s : ℝ) : t.Screen := fun v =>
  (t.late v (s+v)).pull (test H s (s+v))

lemma tail_eq (H : t.Screen) (hs : 0 ≤ s) (hv : 0 ≤ v) (h : s+v ≤ w) :
    tailcode H s v = (t.late v w).pull (test H s w) := by
  rw [glue H (show w-v ≤ w by linarith) h (by linarith), Mor.pull_inf,
      ←Mor.seq_pull,t.lh hv (by linarith) (by linarith),Mor.zero_pull,top_inf_eq,←Mor.seq_pull,
      t.trimL hv (by linarith) h]
  rfl

lemma tail_anti (H : t.Screen) (hv : 0 ≤ v) (hs : 0 ≤ s) (h : s ≤ a) :
    tailcode H a v ≤ tailcode H s v := by
  rw [tail_eq H hs hv (show s+v ≤ a+v by linarith)]
  exact Mor.pull_mono _ (test_anti H h)


lemma tail_push (H : t.Screen) (hs : 0 ≤ s) (hv : 0 ≤ v) (h : s ≤ u) (r : u+v=w) :
    (t.late v w).push (tailcode H s v) = test H s w ⊓ (t.head u w).ker := by
  rw [tail_eq H hs hv (show s+v ≤ w by linarith),Mor.push_pull,t.ranL hv (hs.trans h)
    (by linarith)]

lemma Law.add_tail (f : Law H) (hs : 0 ≤ s) (hv : 0 ≤ v) (h : s ≤ u) (r : u+v=w) :
    rk (test H s w) = rk (test H s u) + rk (tailcode H s v) := by
  have e := weight (t.head u w) (test H s w)
  rw [(f.tested hs).pre (hs.trans h) (by linarith),←tail_push H hs hv h r,
    kept (t.lm hv (by linarith))] at e
  exact e.symm

lemma Law.decomp (f : Law H) (hs : 0 ≤ s) (hv : 0 ≤ v) (r : s+v=w) :
    test H s w = H w ⊔ (t.late v w).push (tailcode H s v) := by
  rw [tail_push H hs hv le_rfl r, inf_comm, ←sup_inf_assoc_of_le _ f.raw, ←Mor.pull_push]
  apply (inf_eq_right.mpr _).symm
  rw [f.pre hs (by linarith), Mor.push_le_iff.symm,(f.tested hs).pre hs (by linarith),
      f.short hs le_rfl]


/-- Last-v tails at width w. -/
def tip (H : t.Screen) (w : ℝ) : t.Screen := fun v => (t.late v w).pull (H w)

omit [Coherent B.R] in
lemma Law.tip_size (f : Law H) (hu : 0 ≤ u) (hv : 0 ≤ v) (r : u+v=w) :
    rk (tip H w v) = rk (H w) - rk (H u) := by
  have e := weight (t.head u w) (H w)
  rw [f.pre hu (by linarith)] at e
  rw [←kept (t.lm hv (show v ≤ w by linarith)),tip,Mor.push_pull,t.ranL hv hu
    (show v+u=w by linarith)]
  linarith

lemma Law.tip_upper (f : Law H) (hs : 0 ≤ s) (hv : 0 ≤ v) (h : s+v ≤ w) :
    tip H w v ≤ tailcode H s v := by
  rw [tail_eq H hs hv h]
  exact Mor.pull_mono _ f.raw

lemma Law.tip_lower (f : Law H) (hv : 0 ≤ v) (k : v ≤ w) (h : w ≤ s) :
    tailcode H s v ≤ tip H w v := by
  unfold tip tailcode
  rw [←t.trimL hv k (show w ≤ s+v by linarith),Mor.seq_pull]
  apply Mor.pull_mono
  rw [←f.short (hv.trans k) h]
  exact Mor.push_le_iff.mp (tail_test H (by linarith))

lemma zero_rank (x : (t.T 0).Cut) : rk x = 0 :=
  le_antisymm ((rk_mono le_top).trans (by rw [t.full le_rfl,mul_zero])) (rk_nonneg _)

lemma test_zero (H : t.Screen) (w) : test H 0 w = ⊤ := by
  apply top_unique
  apply le_test.mpr
  intro u _ hu _ _ us
  obtain rfl := le_antisymm us hu
  rw [eq_of_le_of_rk_ge (x:=H 0) le_top (by rw [zero_rank,zero_rank])]
  exact le_top

lemma tail_zero (H : t.Screen) (v) : tailcode H 0 v = ⊤ := by
  rw [tailcode,test_zero,Mor.pull_top]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
