module

public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
import OAI.CategoryTheory.Langlands.Witness.Haar
import OAI.CategoryTheory.Langlands.Witness.Correct
import OAI.CategoryTheory.Langlands.Witness.Sample

import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Meter.Extend
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-!
# The witness theorem

Take a limit of iterated corrections. For countably many tests choose
summable errors. Build the successive tensor factors as prefixes inside
one wire, then each test sees a Cauchy sequence. Exact Haar laws allow
extension by density. See also Paper 2.
-/

open MeasureTheory Filter
open scoped Topology symmDiff

namespace OAI.CategoryTheory.Langlands.Witness

open MeasureTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (r : S.RightAct G)

/-- Cauchy sequence and decay of defects on each test. -/
def Converging {X : C} (k : ℕ → S.Label X G) (D : Set G) : Prop :=
  CauchySeq (fun n => (k n).cell D) ∧
    ∀ g, Tendsto (fun n => dist (slice r (k n) D g) ((k n).cell D)) atTop (𝓝 0)

section
variable [T2Space G] [SecondCountableTopology G]
    [S.Independent] [S.Complete] [S.HasTransverse]

theorem sequence (tails : Transverse.Tails S.mass)
    (hc : r.IsContinuous) (hi : Function.Injective r.act)
    (T : ℕ → Set G) (hT : ∀ i, MeasurableSet (T i)) :
    ∃ X, S.mass X = 1 ∧
    ∃ k : ℕ → S.Label X G, (∀ n, (k n).measure = haarProb G) ∧
      ∀ i, Converging r k (T i) := by
  have : PolishSpace G := by
    let := TopologicalSpace.metrizableSpaceMetric G
    infer_instance
  obtain ⟨X₀, hX₀, m₀, hm₀⟩ := sample (S := S) tails
    (S.exists_mass _ (by norm_num)) (haarProb G)
  let ε (n : ℕ) : ℝ := (1 / 2)^n
  have hε : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  -- Recursively correct Haar labels.
  let St := Σ X, {m : S.Label X G // S.mass X = 1 ∧ m.measure = haarProb G}
  choose step hmass corr hlaw hdef hclose using fun (n : ℕ) (s : St) =>
    correct r hc hi s.2.2.1 s.2.2.2 (fun i : Fin n => T i) (fun i => hT i)
      (ε (n+1)) (by unfold ε; positivity)
  let st : ℕ → St := Nat.rec ⟨X₀, m₀, hX₀, hm₀⟩ (fun n s =>
    ⟨_, corr n s, by rw [S.mass_tensor, hmass, mul_one, s.2.2.1], hlaw n s⟩)
  let X n := (st n).1
  let m (n) : S.Label (X n) G := (st n).2.1
  let A n := step n (st n)
  -- Use tails to realize all labels coherently on one wire.
  obtain ⟨B, hB, he⟩ := tails A (fun n => hmass n _)
  let Z := X 0 ⊗ₒ B 0
  let e n := (he n).some.symm
  let f : (n : ℕ) → IsoA (X n ⊗ₒ B n) Z :=
    Nat.rec (.refl _) fun n g =>
      (tAssoc (X n) (A n) _).trans (((IsoA.refl _).tensor (e n)).trans g)
  let F n := (S.rankIso (f n)).comp (S.rankCyl (B n))
  have hscale n : (F n).scale = 1 := by simp [F, hB]
  have isom n (p q : S.pred (X n)) : dist (F n p) (F n q) = dist p q := by
    rw [dist_eq_rdist, RankHom.rdist_apply, hscale, one_mul, dist_eq_rdist p]
  have coh n (p : S.pred (X n)) : F (n+1) (S.ten.cyl (A n) p) = F n p := by
    change S.map ((tAssoc (X n) (A n) (B (n+1))).hom ≫ₐ
      (X n ◁ₐ (e n).hom) ≫ₐ (f n).hom) (S.ten.cyl _ (S.ten.cyl _ p)) = _
    rw [S.map_seq, S.ten.cyl_assoc, S.map_seq, S.ten.cyl_iso]
    rfl
  let k n := (m n).push (F n)
  refine ⟨Z, ?_, k, ?_, fun i => ?_⟩
  · change S.mass (X₀ ⊗ₒ B 0) = 1
    rw [S.mass_tensor, hB, hX₀, mul_one]
  · intro n
    have hm : (m n).measure = haarProb G := (st n).2.2.2
    simp [k, Meter.measure_push, hscale, hm]
  -- For this test the estimates apply from step i+2 onward.
  have hevent : ∀ᶠ n in atTop, ∀ g,
      dist (slice r (m n) (T i) g) ((m n).cell (T i)) ≤ ε n := by
    filter_upwards [eventually_gt_atTop (i+1)] with n hn
    cases n with
    | zero => omega
    | succ n => exact hdef n (st n) ⟨i, by omega⟩
  constructor
  · refine cauchySeq_of_dist_le_of_summable _ (fun _ => le_refl _)
      (hε.of_norm_bounded_eventually_nat ?_)
    filter_upwards [hevent] with n hn
    change ‖dist (F n ((m n).cell (T i))) (F (n+1) _)‖ ≤ _
    rw [Real.norm_of_nonneg dist_nonneg, ← coh n, dist_comm]
    refine (isom (n+1) _ _).trans_le ?_
    exact hclose n (st n) _ (hT i) _ hn
  · intro g
    refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ hε.tendsto_atTop_zero
    filter_upwards [hevent] with n hn
    have eq : slice r (k n) (T i) g = F n (slice r (m n) (T i) g) := by
      simp [k, slice, F, Meter.cell_push, (r.act g).app_map]
    rw [eq, show (k n).cell (T i) = F n _ from rfl, isom]
    exact hn g

end

theorem extend_seq {X : C} (k : ℕ → S.Label X G) (hk : ∀ n, (k n).measure = haarProb G)
    {D} (hD : MeasurableSet D)
    (hd : ∀ ε : ℝ, 0 < ε →
      ∃ E, MeasurableSet E ∧ Converging r k E ∧ (haarProb G).real (D ∆ E) < ε) :
    Converging r k D := by
  have eq n {U V} (hU : MeasurableSet U) (hV : MeasurableSet V) :
      dist ((k n).cell U) ((k n).cell V) = (haarProb G).real (U ∆ V) := by
    rw [dist_eq_rdist, Meter.rdist_cell _ hU hV, hk]
  constructor
  · refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨E, hE, h, h'⟩ := hd (ε/3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h.1 (ε/3) (by positivity)
    refine ⟨N, fun i hi j hj =>
      (dist_triangle4 _ ((k i).cell E) ((k j).cell E) _).trans_lt ?_⟩
    rw [eq _ hD hE, dist_comm ((k j).cell E) _, eq _ hD hE]
    linarith only [h', hN i hi j hj]
  · intro g
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨E, hE, h, h'⟩ := hd (ε/3) (by positivity)
    filter_upwards [(h.2 g).eventually_lt_const (show 0 < ε/3 by positivity)] with n hn
    have hs : dist (slice r (k n) D g) (slice r (k n) E g) =
        (haarProb G).real (D ∆ E) := by
      rw [slice, slice, WireSys.Emb.dist_app,
        eq n (hD.preimage (measurable_mul_const g)) (hE.preimage (measurable_mul_const g))]
      exact congrArg ENNReal.toReal (measure_preimage_mul_right (haarProb G) g (D ∆ E))
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
    refine (dist_triangle4 _ (slice r (k n) E g) ((k n).cell E) _).trans_lt ?_
    rw [hs, dist_comm ((k n).cell E) _, eq _ hD hE]
    linarith only [h', hn]

variable [T2Space G] [SecondCountableTopology G]
    [S.Independent] [S.Complete] [S.HasTransverse]

public theorem regular (tails : Transverse.Tails S.mass)
    (hc : r.IsContinuous) (hi : Function.Injective r.act) :
    ∃ X, S.mass X = 1 ∧ ∃ m : S.Label X G, m.measure = haarProb G ∧
      ∀ g D, r.act g (m.cell D) = m.cell ((· * g⁻¹) ⁻¹' D) := by
  obtain ⟨T, hT, hd⟩ := exists_dense (G := G)
  obtain ⟨X, hX, k, hk, ht⟩ := sequence r tails hc hi T hT
  have hv D (hD : MeasurableSet D) : Converging r k D :=
    extend_seq r k hk hD fun ε he => by
      obtain ⟨i, h⟩ := hd D hD ε he
      exact ⟨_, hT i, ht i, h⟩
  choose! c hc using fun D hD => cauchySeq_tendsto_of_complete (hv D hD).1
  have dz : c ∅ = ⊥ := tendsto_nhds_unique (hc ∅ .empty) (by simp)
  have du : c Set.univ = ⊤ := tendsto_nhds_unique (hc _ .univ) (by simp)
  have de D E (hD : MeasurableSet D) (hE : MeasurableSet E) :
      dist (c D) (c E) = (haarProb G).real (D ∆ E) := by
    apply tendsto_nhds_unique ((hc D hD).dist (hc E hE))
    simp [dist_eq_rdist, Meter.rdist_cell _ hD hE, hk]
  obtain ⟨m, hm, hm'⟩ := Meter.exists_of_rdist (haarProb G) c dz du de
  refine ⟨_, hX, m, hm, fun g D => ?_⟩
  let E := (· * g⁻¹) ⁻¹' D
  by_cases hD : MeasurableSet D
  · have hE : MeasurableSet E := hD.preimage (measurable_mul_const _)
    have eq : r.act g⁻¹ (c E) = c D :=
      dist_eq_zero.mp (tendsto_nhds_unique
        ((((r.act g⁻¹).continuous.tendsto _).comp (hc E hE)).dist (hc D hD))
        ((hv D hD).2 g⁻¹))
    change _ = m.cell E
    rw [hm' D hD, hm' E hE, ← eq, r.act_act_inv]
  · have hE : ¬MeasurableSet E := fun h =>
      hD ((MeasurableEquiv.mulRight g⁻¹).measurableSet_preimage.mp h)
    change _ = m.cell E
    rw [m.cell_not_meas hD, m.cell_not_meas hE, (r.act g).app_bot]

end OAI.CategoryTheory.Langlands.Witness

namespace OAI.CategoryTheory.Langlands

public theorem witnessAPI : WitnessAPI where
  regular tails r hc hi := Witness.regular r tails hc hi

end OAI.CategoryTheory.Langlands
