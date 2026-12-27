module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Slant

/-!
# Demand, and propagating the count estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open Page FP Filter Topology

def look (a j X N : ℕ) (c : List ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), comb j i * forecast N a i X c

def err (a j X : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), |comb j i| * error a i X

def Good (a j k X : ℕ) : Prop :=
  a = 0 ∨ (0 < X ∧ (j : ℝ) < ((a:ℝ)+1/2) * Real.log X ∧ err a j X < ulp (k+1))

section
variable {α : Type} [Code α] {a j X N k : α → ℕ} {c : α → List ℕ}

@[fun_prop] lemma look_CR (ha : R a) (hj : R j) (h : R X) (hn : R N) (hc : R c) :
    CR (fun x => look (a x) (j x) (X x) (N x) (c x)) := by
  unfold look
  with_reducible_and_instances fun_prop

@[fun_prop] lemma good_RE (ha : R a) (hj : R j) (hk : R k) (h : R X) :
    RE (fun x => Good (a x) (j x) (k x) (X x)) := by
  unfold Good err
  with_reducible_and_instances fun_prop (maxTransitionDepth := 2)
end

lemma good_exists (a j k : ℕ) : ∃ X, Good a j k X := by
  rcases a.eq_zero_or_pos with h|h
  · exact ⟨0,Or.inl h⟩
  have l : Tendsto (fun X : ℕ => ((a:ℝ)+1/2) * Real.log X) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have e : Tendsto (err a j) atTop (𝓝 0) := by
    unfold err
    simpa using tendsto_finsetSum (Finset.range (j+1))
      (fun i _ => (error_zero h i).const_mul |comb j i|)
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_gt_atTop 0,l.eventually (eventually_gt_atTop (j:ℝ)),
    e.eventually (gt_mem_nhds (ulp_pos (k+1)))] with X p q r
  exact Or.inr ⟨p,q,r⟩

lemma look_bound (T : Result)
    {W : WeierstrassCurve ℤ} {P : Page} (hp : Records (W.baseChange ℚ) P)
    (hm : Elliptic.Minimal (W.baseChange ℚ))
    {a j k X} (ha : 0 < a) (ok : Good a j k X)
    {c : List ℕ} (hc : Counts W c X) :
    |P.g a j - look a j X P.N c| ≤ ulp (k+1) := by
  obtain ⟨p,l,e⟩ := ok.resolve_left ha.ne'
  have t := (T.arithmetic _ P hp).bounds hm W rfl
  rw [← apply_comb (T.moments _ ⟨_,hp⟩ a ha),look,← Finset.sum_sub_distrib]
  refine le_trans (le_trans (Finset.abs_sum_le_sum_abs ..) (Finset.sum_le_sum (fun i hi => ?_))) e.le
  rw [← mul_sub,abs_mul,forecast_eq P hp.positive a _ X hc]
  have ij : i ≤ j := Finset.mem_range.mp hi |> Nat.le_of_lt_succ
  exact mul_le_mul_of_nonneg_left
    (t _ _ _ ha p ((Nat.cast_le.mpr ij).trans l.le)) (abs_nonneg _)

abbrev Triple := ℕ × ℕ × ℕ

structure Gear where
  D : Triple → ℕ
  A : Triple × ℕ × List ℕ → ℚ
  d : R D
  alg : R A
  close : ∀ {W : WeierstrassCurve ℤ} {P : Page}, Records (W.baseChange ℚ) P →
    Elliptic.Minimal (W.baseChange ℚ) →
    ∀ {a j k c}, 0 < a → Counts W c (D (a,j,k)) →
    |(A ((a,j,k),P.N,c) : ℝ) - P.g a j| ≤ ulp k

lemma gear (T : Result) : Nonempty Gear := by
  obtain ⟨d,hd,h⟩ := RE.skolemCR (p:=fun x : Triple => Good x.1 x.2.1 x.2.2)
    (by fun_prop) (fun _ => good_exists ..)
  have f : CR (fun x : Triple × ℕ × List ℕ =>
      look x.1.1 x.1.2.1 (d x.1) x.2.1 x.2.2) := by fun_prop
  obtain ⟨u,hu,eu⟩ := f
  refine ⟨⟨d, fun x => u (x, x.1.2.2+1), hd, by with_reducible_and_instances fun_prop,?_⟩⟩
  intro W P hp hm a j k c ha hc
  have e := look_bound T hp hm ha (h (a,j,k)) hc
  rw [abs_sub_comm] at e
  exact (abs_sub_le ..).trans
    ((add_le_add (eu ((a,j,k),P.N,c) (k+1)) e).trans_eq (ulp_split k))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
