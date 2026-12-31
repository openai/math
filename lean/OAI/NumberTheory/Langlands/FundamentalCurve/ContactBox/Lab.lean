module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Site
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street.Compare
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ShapeBounds

/-!
# A lab of edge tests

We give the outer part of the box construction first. The lab uses many
test positions (**rays**); their value is the profile actually being
tested, which depends on where the entry is centered.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup _root_.Topology
open Street Profile

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K]
    {S : Site K} {I : Type} [Fintype I]

/-- Laws after working with full-width slits, before triangle. -/
structure Lab (S : Site K) (I : Type) [Fintype I] where
  B : Street I
  act (i j : I) : Ray K → B.Action
  commute (i j p k l q) : Commute (act i j p) (act k l q)
  upper (i j p) (hp : i = j → (Ray.val p).Away) (w : Shape I) :
    rk ((act i j p).ker w) ≤ w.vol / w i * S.cost i j p.val
  same (i p) (hp : (Ray.val p).Away) :
    (act i i p).kerMark = B.axis i (S.depth p.val)
  rank {i j} (ne : i ≠ j) (w : Shape I) (p)
      (h : S.Covers (w i) (w j) (Ray.val p)) :
    rk ((act i j p).ker w) = w.vol / w i * S.toll p.val
  mono {i j} (ne : i ≠ j) (w : Shape I) (p q)
      (hp : S.Covers (w i) (w j) (Ray.val p))
      (hq : S.Covers (w i) (w j) (Ray.val q))
      (le : S.On p.val q.val) :
    (act i j p).ker w ≤ (act i j q).ker w
  press {i j} (ne : i ≠ j) (w : Shape I) (p q) (Y : Light K)
      (hp : S.Covers (w i) (w j) (Ray.val p))
      (hq : S.Covers (w i) (w j) (Ray.val q))
      (hY : Y.Away) (hc : p.val.Clears q.val Y) (hd : w j ≤ S.depth Y) :
    (act i j p).ker w ≤ (act i j q).ker w
  slide {i j} (ne : i ≠ j) (w : Shape I) (F G : Light K)
      (h : S.Covers (w i) (w j) (F+G)) :
    ((act i j G.ray).act w).img ((act i j (F+G).ray).ker w) ≤ (act i j F.ray).ker w
  flip {i j} (ne : i ≠ j) (w : Shape I) (F : Light K)
      (h : S.Covers (w i) (w j) F) :
    (act i j F.ray).ker w ≤ (act j i F.back.ray).ker w

lemma Street.Mark.le_eventually {B : Street I} (x y : B.Mark) (i : I)
    (h : ∀ w : Shape I, ∀ᶠ s in atTop, ∀ hs, x.val (w.set i s hs) ≤ y.val (w.set i s hs)) :
    x ≤ y := by
  intro w
  obtain ⟨s,hs,e⟩ := ((eventually_ge_atTop (w i)).and (h w)).exists
  exact x.le_widen y i _ hs (e _)

namespace Lab

variable (L : Lab S I)
    {i j : I} {p q : Ray K} {F G : Light K}

lemma ker_le [SecondCountableTopology K] (hp : i = j → p.val.Away)
    (hq : i = j → q.val.Away) (h : S.On p.val q.val) :
    (L.act i j p).kerMark ≤ (L.act i j q).kerMark := by
  rcases eq_or_ne i j with rfl|ne
  · rw [L.same _ _ (hp rfl), L.same _ _ (hq rfl)]
    exact fun w => (L.B.b w).mono i (S.depth_mono (hp rfl) (hq rfl) h)
  refine Mark.le_eventually _ _ i fun w => ?_
  filter_upwards [S.eventually_covers (w j) p.val, S.eventually_covers (w j) q.val]
    with s h₁ h₂ hs
  exact L.mono ne _ _ _ (by rwa [Shape.set_self, Shape.set_other _ _ _ ne.symm])
    (by rwa [Shape.set_self, Shape.set_other _ _ _ ne.symm]) h

lemma ker_congr [SecondCountableTopology K] (hp : i = j → p.val.Away)
    (hq : i = j → q.val.Away) (h : ∀ z ∈ S.D, p.val z = q.val z) :
    (L.act i j p).kerMark = (L.act i j q).kerMark :=
  le_antisymm (L.ker_le hp hq fun z hz => (h z hz).le)
    (L.ker_le hq hp fun z hz => (h z hz).ge)

/-- Canonical ray from ambient profile. -/
def test (i j : I) (F : Light K) := L.act i j F.ray

lemma tests_commute (i j k l) (F G) : Commute (L.test i j F) (L.test k l G) := L.commute ..

lemma test_self (i) (h : F.Away) :
    (L.test i i F).kerMark = L.B.axis i (S.depth F) := by
  simpa [test] using L.same i F.ray (by simpa)

lemma test_rev (h : i = j → F.Away) :
    (L.test i j F).kerMark = (L.test j i F.back).kerMark := by
  rcases eq_or_ne i j with rfl|ne
  · rw [L.test_self _ (h rfl), L.test_self _ (h rfl).back, S.depth_back (h rfl)]
  have one {i j} (ne : i ≠ j) (F) :
      (L.test i j F).kerMark ≤ (L.test j i F.back).kerMark := by
    refine Mark.le_eventually _ _ i fun w => ?_
    filter_upwards [S.eventually_covers (w j) F] with s h₁ hs
    exact L.flip ne _ _ (by rwa [Shape.set_self, Shape.set_other _ _ _ ne.symm])
  exact le_antisymm (one ne F) (by simpa using one ne.symm F.back)

lemma test_upper (h : i = j → F.Away) (w : Shape I) :
    rk ((L.test i j F).ker w) ≤ w.vol / w i * S.cost i j F := by
  simpa [test] using L.upper i j F.ray (by simpa) w

lemma test_rank (ne : i ≠ j) (w : Shape I) (hc : S.Covers (w i) (w j) F) :
    rk ((L.test i j F).ker w) = w.vol / w i * S.cost i j F := by
  rw [S.cost_ne ne]
  simpa [test] using L.rank ne w F.ray (by simpa)

lemma test_add (hf : i = j → F.Away) (hg : i = j → G.Away) :
    (L.test i j (F+G)).kerMark = (L.test i j F * L.test i j G).kerMark := by
  rcases eq_or_ne i j with rfl|ne
  · rw [L.test_self _ ((hf rfl).add (hg rfl)), S.depth_add (hf rfl) (hg rfl)]
    exact (Action.ker_mul_self _ _ (S.depth_nonneg _) (S.depth_nonneg _)
      (L.test_self _ (hf rfl)) (L.test_self _ (hg rfl))).symm
  have e (w : Shape I) (hc : S.Covers (w i) (w j) (F+G)) :
      (L.test i j (F+G)).ker w = (L.test i j F * L.test i j G).ker w := by
    refine eq_of_le_of_rk_ge ?_ ?_
    · exact (((L.test i j G).act w).gc _ _).mp (L.slide ne w F G hc)
    · rw [L.test_rank ne w hc, S.cost_add hf hg, mul_add]
      exact (Action.rk_mul_ker_le ..).trans (add_le_add (L.test_upper hf _) (L.test_upper hg _))
  apply le_antisymm <;> refine Mark.le_eventually _ _ i fun w => ?_
    <;> filter_upwards [S.eventually_covers (w j) (F+G)] with s h hs
  · exact (e _ (by rwa [Shape.set_self, Shape.set_other _ _ _ ne.symm])).le
  · exact (e _ (by rwa [Shape.set_self, Shape.set_other _ _ _ ne.symm])).ge

lemma test_zero (i j) :
    (L.test i j 0).kerMark = (1 : L.B.Action).kerMark := by
  ext w
  rw [Action.kerMark_val, Action.kerMark_val, Action.one_ker]
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [rk_bot]
  have hz : S.cost i j 0 = 0 := integral_zero _ _
  simpa [hz] using L.test_upper (i := i) (j := j) (fun _ => Light.away_zero) w

lemma test_nsmul (h : i = j → F.Away) (n : ℕ) :
    (L.test i j (n • F)).kerMark = (L.test i j F ^ n).kerMark := by
  induction n with
  | zero => rw [zero_smul, L.test_zero, pow_zero]
  | succ n ih =>
    rw [succ_nsmul, L.test_add (fun he => (h he).nsmul n) h, pow_succ]
    exact le_antisymm (Action.ker_mul_right ih.le _) (Action.ker_mul_right ih.ge _)

lemma shorter (ne : i ≠ j) (Y : Light K) (hY : Y.Away) (h : p.val.Clears q.val Y)
    {c : ℝ} (hc : 0 < c) (hd : c ≤ S.depth Y) (w : Shape I) :
    (L.act i j p).ker w ⊓ (L.B.b w).axis j c ≤ (L.act i j q).ker w := by
  have small (u : Shape I) (hu : u j ≤ c) : (L.act i j p).ker u ≤ (L.act i j q).ker u := by
    obtain ⟨s,h₁,h₂,hs⟩ :=
      ((S.eventually_covers (u j) p.val).and ((S.eventually_covers (u j) q.val).and
        (eventually_ge_atTop (u i)))).exists
    apply Mark.le_widen (L.act i j p).kerMark (L.act i j q).kerMark i s hs
    refine L.press ne _ _ _ Y
      (by rwa [Shape.set_self,Shape.set_other _ _ _ ne.symm])
      (by rwa [Shape.set_self,Shape.set_other _ _ _ ne.symm]) hY h ?_
    rw [Shape.set_other _ _ _ ne.symm]; exact hu.trans hd
  rcases le_total (w j) c with he|he
  · exact inf_le_left.trans (small w he)
  let A := Shape.Slice.ofInterval w j 0 c le_rfl he hc
  have hl := (L.B.lift_le_iff A _ _).mpr (small _ (by simp))
  rw [Action.lift_ker _ _ rfl, Action.lift_ker _ _ rfl] at hl
  rw [inf_comm]
  exact hl.trans inf_le_right

lemma test_eventually (F : Light K) (h : i = j → F.Away) (w : Shape I) :
    ∀ᶠ s in atTop, ∀ hs, let u := w.set i s hs
      rk ((L.test i j F).ker u) = u.vol / u i * S.cost i j F := by
  rcases eq_or_ne i j with rfl | ne
  · filter_upwards [eventually_ge_atTop (S.depth F)] with s le hs
    intro u
    have e : (L.test i i F).ker u = (L.B.b u).axis i (S.depth F) :=
      congrArg (·.val u) (L.test_self _ (h rfl))
    rw [e, Frame.rk_axis, max_eq_left (S.depth_nonneg _), S.cost_diag,
      min_eq_left (by simpa [u])]
  · filter_upwards [S.eventually_covers (w j) F] with s le hs
    exact L.test_rank ne _ (by rwa [Shape.set_self, Shape.set_other _ _ _ ne.symm])

end Lab

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
