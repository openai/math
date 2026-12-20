module

public import OAI.NumberTheory.RankCircuits.Virtual.Mesh
import OAI.NumberTheory.RankCircuits.Virtual.Charge

/-!
# Horizontal test mesh

Partly adapting RankCircuits/Virtual/Mesh. Forcing an affine valuation
target via constant tests on a disjoint family of bands. The family is
fine enough so that the charge estimate reads off the integral of an affine
increase.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Courier

open RankCircuits Spectrum Virtual Set MeasureTheory Momentum
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {F : Frame S} {i : Band} {δ : ℝ}

/-- A mesh with disjoint slabs. -/
structure Bands (F : Frame S) (i : Band) (δ : ℝ) where
  t : Finset Band
  mesh : Mesh F i t δ
  disjoint : (t : Set Band).PairwiseDisjoint F.slab

private lemma exists_mesh (F : Frame S) (i : Band) {ε : ℝ} (he : 0 < ε) :
    ∃ t, Mesh F i t ε ∧ (t : Set Band).PairwiseDisjoint F.slab := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((i.b - i.a) / ε) (by norm_num : (1:ℝ) < 2)
  have h := (div_lt_iff₀ he).mp hn
  clear hn
  induction n generalizing i with
  | zero =>
    refine ⟨{i}, ⟨?_, ?_⟩, by simp [PairwiseDisjoint]⟩
    · simpa using h
    intro P _ U hu hs a
    exact a i (by simp) U hu subset_rfl hs
  | succ n ih =>
    let m := (i.a + i.b)/2
    have mp : 0 < m := by cash [i.pos, i.lt]
    obtain ⟨t, ht, td⟩ := ih ⟨i.a, m, i.pos, by cash [i.lt]⟩ (by change m - i.a < _; cash)
    obtain ⟨s, hs, sd⟩ := ih ⟨m, i.b, mp, by cash [i.lt]⟩ (by change i.b - m < _; cash)
    have d : ((t ∪ s : Finset Band) : Set Band).PairwiseDisjoint F.slab := by
      rw [Finset.coe_union]
      apply td.union sd
      intro u hu v hv _
      have le : u.b ≤ v.a := (ht.tiny u hu).2.1.trans (hs.tiny v hv).1
      exact disjoint_left.mpr fun q l r => le.not_gt (r.1.trans l.2)
    refine ⟨t ∪ s, ⟨?_, ?_⟩, d⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with h|h
      · obtain ⟨a, b, c⟩ := ht.tiny j h
        exact ⟨a, b.trans (show m ≤ _ by cash [i.lt]), c⟩
      · obtain ⟨a, b, c⟩ := hs.tiny j h
        exact ⟨(show i.a ≤ m by cash [i.lt]).trans a, b, c⟩
    intro P g U hu hb a
    have cut : IsCut U F.H m := ⟨hu, F.H_ne_zero, fun _ => mp.ne'⟩
    refine g cut (ht.use g cut.left ?_ ?_) (hs.use g cut.flip.left ?_ ?_)
    · exact fun k hk => ⟨(hb hk.1).1, by simpa only [mem_half, F.inner_H] using hk.2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_left _ h) V g (hv.trans inter_subset_left)
    · exact fun k hk =>
        ⟨by simpa only [mem_half, inner_neg_left, F.inner_H, neg_lt_neg_iff] using hk.2, (hb hk.1).2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_right _ h) V g (hv.trans inter_subset_left)

namespace Bands

/-- A sequence with mesh going to zero. -/
def seq (F : Frame S) (i : Band) (n : ℕ) : Bands F i (1 / (n+1:ℝ)) :=
  let r := exists_mesh F i (by positivity : 0 < 1 / (n+1:ℝ))
  ⟨r.choose, r.choose_spec.1, r.choose_spec.2⟩

end Bands

/-- Conservative local upper estimate of an affine profile h+d*r. -/
@[expose]
def topTest (δ h d : ℝ) (j : Band) : ℝ :=
  h + d*j.a + |d| * δ

/-- Local lower estimate. -/
@[expose]
def baseTest (δ h d : ℝ) (j : Band) : ℝ :=
  h + d*j.a - |d| * δ

lemma topTest_mix (hδ : 0 ≤ δ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h d h' d' : ℝ) (j : Band) :
    topTest δ ((1-s)*h+s*h') ((1-s)*d+s*d') j ≤
      (1-s)*topTest δ h d j + s*topTest δ h' d' j := by
  have l := abs_add_le ((1-s)*d) (s*d')
  rw [abs_mul (1-s), abs_mul s, abs_of_nonneg (sub_nonneg.mpr hs.2),
    abs_of_nonneg hs.1] at l
  unfold topTest
  linarith [mul_le_mul_of_nonneg_right l hδ]

variable {U : Set F.M}

namespace Bands

variable (b : Bands F i δ) {j : Band} {q : F.M}
include b

private lemma osc (hj : j ∈ b.t) (hq : q ∈ F.slab j) (d : ℝ) :
    |d*(q.fst - j.a)| ≤ |d| * δ := by
  rw [abs_mul, abs_of_pos (sub_pos.mpr hq.1)]
  gcongr
  linarith [(b.mesh.tiny j hj).2.2, hq.2]

lemma top_ge (h d : ℝ) (hj : j ∈ b.t) (hq : q ∈ F.slab j) :
    h + d*q.fst ≤ topTest δ h d j := by
  cash only [b.osc hj hq d] unfold [topTest]

lemma base_le (h d : ℝ) (hj : j ∈ b.t) (hq : q ∈ F.slab j) :
    baseTest δ h d j ≤ h + d*q.fst := by
  cash only [b.osc hj hq d] unfold [baseTest]

/-- Charge for a local increase from a lower affine profile. -/
lemma charge_le (hδ : 0 ≤ δ) (w : F.Window U) (h d a c : ℝ)
    (nn : ∀ q ∈ U, 0 ≤ a+c*q.fst) :
    (∑ j ∈ b.t, F.mass (U ∩ F.slab j) *
      max (topTest δ h d j - baseTest δ (h-a) (d-c) j) 0) ≤
      F.mass U * a + F.moment U * c + (2 * (|d| + |d-c|) * F.mass U) * δ := by
  let r := a + 2*(|d| + |d-c|)*δ
  let g := charge F U r c
  obtain ⟨gi, eq⟩ := charge_info w r c
  have z q (hq : q ∈ U) : 0 ≤ r+c*q.fst := by cash only [nn q hq, hδ] unfold [r]
  have gn q : 0 ≤ g q := charge_nn z q
  let m j := U ∩ F.slab j
  have mm j : MeasurableSet (m j) :=
    (w.cell.inter (F.slab_cell j)).isOpen.measurableSet
  have disj : (b.t : Set Band).PairwiseDisjoint m := by
    intro j hj k hk ne
    exact (b.disjoint hj hk ne).mono inter_subset_right inter_subset_right
  calc
    _ ≤ ∑ j ∈ b.t, ∫ q in m j, g q ∂Λ F.M := by
      refine Finset.sum_le_sum fun j hj => ?_
      dsimp [Frame.mass]
      rw [← smul_eq_mul, ← setIntegral_const]
      have fm : Λ F.M (m j) < ⊤ :=
        (measure_mono inter_subset_right).trans_lt (by
          rw [F.measure_slab]
          exact ENNReal.ofReal_lt_top)
      refine setIntegral_mono_on (integrableOn_const fm.ne) gi.integrableOn (mm j) ?_
      intro q hq
      rw [show g q = r+c*q.fst from indicator_of_mem hq.1 _]
      refine max_le ?_ (z q hq.1)
      cash only [b.osc hj hq.2 d, b.osc hj hq.2 (d-c)] unfold [topTest, baseTest, r]
    _ ≤ ∫ q, g q ∂Λ F.M := by
      rw [← integral_biUnion_finset b.t (fun j _ => mm j) disj (fun _ _ => gi.integrableOn)]
      exact setIntegral_le_integral gi (.of_forall gn)
    _ = _ := eq.trans (by unfold fee r; ring)

end Bands

variable {L : Type} [NormedField L]

/-- Meet an affine threshold on every cell. -/
@[expose]
def Clears (M : Model.{1} S L) (F : Frame S) (U : Set F.M) (h d : ℝ) (z : M.A) : Prop :=
  ∀ V : Set F.M, V ⊆ U → IsCell V → ∀ r, (∀ q ∈ V, r ≤ h + d*q.fst) →
    ‖M.act.e F V z‖ ≤ exp (-r)

variable {M : Model.{1} S L} {h d : ℝ} {z : M.A}

/-- Via mesh with upper tests. Cf. RankCircuits/Virtual/Mesh. -/
lemma Bands.clears (b : Bands F i δ) (hU : IsCell U) (hi : U ⊆ F.slab i)
    (hb : ∀ j ∈ b.t, ‖M.act.e F (U ∩ F.slab j) z‖ ≤ exp (-topTest δ h d j)) :
    Clears M F U h d z := by
  intro V sub v a ha
  refine b.mesh.use (glue M.act F z (exp (-a))) v (sub.trans hi) ?_
  intro j hj Z hZ zv zj
  rcases Z.eq_empty_or_nonempty with e | ⟨k,hk⟩
  · rw [e, M.act.empty, norm_zero]; exact Real.exp_nonneg _
  have zh : Z ⊆ U ∩ F.slab j := subset_inter (zv.trans sub) zj
  have le := (ha k (zv hk)).trans (b.top_ge h d hj (zj hk))
  have g := M.contraction F hZ (M.act.e F (U ∩ F.slab j) z)
  rw [M.act.inter F hZ (hU.inter (F.slab_cell j)), inter_eq_left.mpr zh] at g
  exact g.trans ((hb j hj).trans (Real.exp_le_exp.mpr (neg_le_neg le)))

lemma Clears.exists_lower (M : Model.{1} S L) (F : Frame S) {U : Set F.M}
    (hU : F.Window U) (h d : ℝ) (z : M.A) :
    ∃ a : ℝ, 0 ≤ a ∧ Clears M F U (h-a) d z := by
  obtain ⟨i, hi⟩ := hU.bounded
  refine ⟨|h| + |d| * i.b + ‖z‖, ?_, ?_⟩
  · have := i.pos'; positivity
  intro V sub v r hr
  rcases V.eq_empty_or_nonempty with e | ⟨k,hk⟩
  · rw [e, M.act.empty, norm_zero]; exact Real.exp_nonneg _
  have rsmall : ‖z‖ ≤ -r := by
    obtain ⟨l, u⟩ := hi (sub hk)
    have : d*k.fst ≤ |d| * i.b := mul_le_mul (le_abs_self _) u.le
      (i.pos.trans l).le (abs_nonneg _)
    linarith [hr k hk, le_abs_self h]
  exact (M.contraction F v z).trans (by linarith [Real.add_one_le_exp (-r)])

end OAI.NumberTheory.BSD.C02.Courier
