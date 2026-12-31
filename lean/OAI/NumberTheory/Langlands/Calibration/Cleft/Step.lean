module

public import OAI.NumberTheory.Langlands.Calibration.Cleft.Turn
import OAI.NumberTheory.Langlands.Calibration.CleftLemmas
import OAI.NumberTheory.Langlands.Calibration.Cuts
import OAI.NumberTheory.Langlands.Calibration.Floor
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Buffered gluing via ultrafilter limit

Compare `../Sway`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration.Cleft

open LatticeModifications

open Price Filter Topology

variable {C : TriCat.{0}} {P Q : Price C}

private lemma narrow (e : P.Close Q (1/16)) (q : ℝ) {p K X J}
    (t : C.ext K X J) (u : P.Ioc (p - 1/10) (p + 1/10) K)
    (v : P.Ioc (p - 1/10) (p + 1/10) J) :
    Q.r q K + Q.r q J ≤ 4 * P.mass X := by
  have le : Real.exp (1/16) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num)).trans (by norm_num)
  have cos : 1 / 2 ≤ Real.cos (Real.pi * (1/10)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have side {X} (h : P.Ioc (p - 1/10) (p + 1/10) X) :
      Q.r q X ≤ 4 * turnRe p (P.Z X) := by
    have x := (Q.r_le_mass q X).trans ((e.mass X).trans
      (mul_le_mul_of_nonneg_right le (P.mass_nonneg X)))
    have y := (mul_le_mul_of_nonneg_right cos (P.mass_nonneg X)).trans
      (P.cos_mul_mass_le_narrow (by norm_num) (by norm_num) h)
    linarith
  refine (add_le_add (side u) (side v)).trans ?_
  rw [← mul_add, ← turnRe_add, ← P.add t, turnRe]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Complex.re_le_norm _).trans ?_
  simpa [norm_mul] using P.norm_Z_le_mass X

private def Away (P : Price C) (q : ℝ) (X : C) :=
  P.Low (q - 1/5) X ∨ P.High (q + 1 + 1/5) X

private lemma vanish (e : P.Close Q (1/16)) {p q : ℝ} {X : C}
    (h : P.Ioc p (p + 1/100) X) (a : Away P q X) :
    P.mass X = 0 ∨
      ∀ K, P.Ioc (p - 1/10) (p + 1/10) K → Q.r q K = 0 := by
  rcases a with a | a
  · rcases le_total (q - 1/5) p with le | le
    · exact .inl (P.mass_of_isZero (P.isZero h.1 (P.low_mono a le)))
    · exact .inr (fun _ i ↦ Q.r_low (Q.low_mono (e.disp.low i.2) (by linarith)))
  · rcases le_total (p + 1/100) (q + 1 + 1/5) with le | le
    · exact .inl (P.mass_of_isZero (P.isZero a (P.low_mono h.2 le)))
    · exact .inr (fun _ i ↦ Q.r_ge (Q.high_ge (Q.high_mono (e.disp.high i.1) (by linarith))))

private lemma away_cut {p q X Y Z} (t : P.IsCut p X Y Z) (a : Away P q Y) :
    Away P q X ∧ Away P q Z := by
  rcases a with a | a
  · exact ⟨.inl (t.low_of_low a).1, .inl (t.low_of_low a).2⟩
  · exact ⟨.inr (t.high_of_high a).1, .inr (t.high_of_high a).2⟩

private lemma selfDisp : P.Disp P (1/8) := (Disp.refl _).mono (by norm_num)

private abbrev F : Ultrafilter ℝ := Ultrafilter.of atTop

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Law.Calc]
  {S : ActionA C.ac A} {r s u l t : Region S} {q : ℝ}

private lemma limit (e : P.Close Q (1/16)) (pad : Pad P r s) (cl : Cleave P l t s u)
    {w : ℝ → C → ℝ} (h : ∀ i, u.Gains (w i))
    (eq : ∀ X, u X → (l X ∨ t X) → ∀ᶠ i in F, w i X = Q.r q X) :
    ∃ v, r.Gains v ∧ Supported P v (q - 1/5) (q + 1 + 1/5) ∧ Bound P v 4 ∧
      ∀ X, r X → (l X ∨ t X) → v X = Q.r q X := by
  have b : ∀ X, r X → ∀ᶠ i in F, w i X ≤ 4 * P.mass X ∧ (Away P q X → w i X ≤ 0) := by
    refine pad.induction selfDisp (show (0:ℝ) < 1/100 by norm_num) ?_ ?_
    · intro p X k x
      obtain ⟨K, J, a, x, y, xl, yt, g, d⟩ := cl.narrow k x
      filter_upwards [eq _ x (.inl xl), eq _ y (.inr yt)] with i l t
      have m := (h i).triangle_mem a x y
      rw [l, t] at m
      have n := m.trans (narrow e q a g d)
      refine ⟨n, fun o ↦ ?_⟩
      rcases vanish e k o with z | z
      · simpa [z] using n
      · simpa [z _ g, z _ d] using m
    · intro p X Y Z k x z a b
      filter_upwards [a, b] with i a b
      have m := (h i).triangle_mem k.ext (cl.le _ x) (cl.le _ z)
      rw [P.mass_split k, mul_add]
      refine ⟨m.trans (add_le_add a.1 b.1), fun o ↦ m.trans ?_⟩
      exact add_nonpos (a.2 (away_cut k o).1) (b.2 (away_cut k o).2)
  have le := pad.le.trans cl.le
  have lim (X) : ∃ z, z ∈ Set.Icc 0 (4 * P.mass X) ∧ (Away P q X → z = 0) ∧
      (r X → Tendsto (fun i ↦ w i X) F (𝓝 z)) := by
    by_cases x : r X
    · obtain ⟨z, hz, c⟩ : ∃ z, z ∈ Set.Icc 0 (4 * P.mass X) ∧
          Tendsto (fun i ↦ w i X) F (𝓝 z) :=
        isCompact_Icc.ultrafilter_le_nhds' (F.map fun i ↦ w i X)
          ((b X x).mono fun i d ↦ ⟨(h i).nonneg_mem (le _ x), d.1⟩)
      exact ⟨z, hz, fun a ↦ (le_of_tendsto c ((b X x).mono fun _ d ↦ d.2 a)).antisymm hz.1,
        fun _ ↦ c⟩
    · exact ⟨0, ⟨le_rfl, mul_nonneg (by norm_num) (P.mass_nonneg X)⟩, fun _ ↦ rfl,
        fun a ↦ (x a).elim⟩
  choose v hv zero c using lim
  have sv : Supported P v (q - 1/5) (q + 1 + 1/5) :=
    ⟨fun _ a ↦ zero _ (.inl a), fun _ a ↦ zero _ (.inr a)⟩
  refine ⟨v, Probe.limit (fun i ↦ (h i).mono le) ?_ (fun X ↦ c _ X.property),
    sv, fun X ↦ (abs_of_nonneg (hv X).1).le.trans (hv X).2, fun X x a ↦
    tendsto_nhds_unique_of_eventuallyEq (c _ x) tendsto_const_nhds (eq _ (le _ x) a)⟩
  intro X
  apply (sv.bounded X.obj).subset
  intro n hn z
  have y := (r.cat.shift X n).property
  exact hn ((tendsto_nhds_unique_of_eventuallyEq (c _ y) (c _ (r.shift X.property n))
    (.of_forall fun i ↦ (h i).iso_mem (r.exact_ι.shift X n).some (le _ y))).trans z)

variable [Law.EnvelopeAPI] [Lifting.DeformationAPI]

public theorem api (join : Law.JoinPrinciple A) : CleftAPI A where
  step {C} {S} {P Q} {r l t} {q} reg e sp left right := by
    obtain ⟨s, u, z, y, p, c, p', c', swings⟩ := sp
    choose d cov tail using swings
    choose w g m using fun i ↦ turn (cov i) join reg left right
    have stab (X) (x : y X) (a : l X ∨ t X) : ∀ᶠ i in F, w i X = Q.r q X := by
      obtain ⟨_, b, _, _, lo⟩ := P.bounded_lt X
      apply Ultrafilter.of_le
      filter_upwards [eventually_ge_atTop (b + 1 - q)] with i hi
      rw [m i _ x a, Q.r_low (Q.low_mono (e.disp.low (tail i _ _ x lo)) (by linarith)),
        add_zero]
    obtain ⟨v, gain, supp, bound, eq⟩ := limit e p' c' g stab
    have side (X) (x : u X) (a : l X ∨ t X) : chi v X = turnIm q (Q.Z X) := by
      rw [← chi_r]
      apply finsum_congr
      intro n
      rw [eq _ (u.shift x n) (a.imp (fun b ↦ l.shift b n) (fun b ↦ t.shift b n))]
    refine ⟨v, gain.mono (p.le.trans c.le), supp, bound, ?_⟩
    refine p.induction selfDisp (show (0:ℝ) < 1/100 by norm_num) ?_ ?_
    · intro a X h x
      obtain ⟨_, _, k, b, j, bl, jt, _⟩ := c.narrow h x
      rw [gain.charge_mem k b j, Q.add k, turnIm_add, side _ b (.inl bl), side _ j (.inr jt)]
    · intro _ _ _ _ k x z a b
      rw [gain.charge_mem k.ext (c.le _ x) (c.le _ z), Q.add k.ext, turnIm_add, a, b]

end OAI.NumberTheory.Langlands.Calibration.Cleft
