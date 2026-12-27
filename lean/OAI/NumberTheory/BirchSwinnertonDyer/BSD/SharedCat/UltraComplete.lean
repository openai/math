module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w}

namespace CountablyIncomplete

lemma of_le_atTop {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) :
    CountablyIncomplete u :=
  ⟨id, tendsto_id.mono_left hu⟩

instance : CountablyIncomplete (Ultrafilter.of (atTop : Filter ℕ)) :=
  of_le_atTop (Ultrafilter.of_le _)

lemma of_countable [Countable I] {u : Ultrafilter I} (hu : (u : Filter I) ≤ cofinite) :
    CountablyIncomplete u := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat I
  exact ⟨f, (Nat.cofinite_eq_atTop ▸ hf.tendsto_cofinite.mono_left hu)⟩

instance [Infinite I] [Countable I] : CountablyIncomplete (hyperfilter I) :=
  of_countable hyperfilter_le_cofinite

variable {u : Ultrafilter I}

lemma of_sets (s : ℕ → Set I) (hs : ∀ n, s n ∈ u) (h : ⋂ n, s n = ∅) :
    CountablyIncomplete u := by
  have hx (i) : ∃ n, i ∉ s n := by
    by_contra! k
    have : i ∈ ⋂ n, s n := Set.mem_iInter.mpr k
    rw [h] at this
    exact this
  choose k hk using hx
  refine ⟨k, tendsto_atTop.mpr fun n => ?_⟩
  have : ∀ᶠ i in u, ∀ m ∈ Set.Iio n, i ∈ s m :=
    (eventually_all_finite (Set.finite_Iio n)).mpr fun m _ => hs m
  exact this.mono fun i hi => not_lt.mp (fun hlt => hk i (hi _ hlt))

variable (u) [CountablyIncomplete u]

lemma exists_antitone :
    ∃ s : ℕ → Set I, Antitone s ∧ (∀ n, s n ∈ u) ∧ ⋂ n, s n = ∅ := by
  obtain ⟨k, hk⟩ := exists_tendsto (u := u)
  refine ⟨(fun n => {i | n ≤ k i}), (fun _ _ h _ hi => h.trans hi),
    (fun n => tendsto_atTop.mp hk n), Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro i hi
  exact Nat.not_succ_le_self _ (Set.mem_iInter.mp hi (k i + 1))

lemma of_tendsto {J : Type*} {v : Ultrafilter J} {f : J → I} (h : Tendsto f v u) :
    CountablyIncomplete v := by
  obtain ⟨k, hk⟩ := exists_tendsto (u := u)
  exact ⟨_, hk.comp h⟩

lemma diagonal (p : I → ℕ → Prop) (hp : ∀ n, ∀ᶠ i in u, p i n) :
    ∃ k : I → ℕ, Tendsto k u atTop ∧ ∀ᶠ i in u, p i (k i) := by
  classical
  obtain ⟨k, hk⟩ := exists_tendsto (u := u)
  refine ⟨fun i => Nat.findGreatest (p i) (k i), tendsto_atTop.mpr fun n => ?_, ?_⟩
  · filter_upwards [hp n, tendsto_atTop.mp hk n] with i hi ki
    exact Nat.le_findGreatest ki hi
  · filter_upwards [hp 0] with i hi
    exact Nat.findGreatest_spec (Nat.zero_le _) hi

lemma diagonal_upto (p : I → ℕ → Prop) (hp : ∀ n, ∀ᶠ i in u, p i n) :
    ∃ k : I → ℕ, Tendsto k u atTop ∧ ∀ᶠ i in u, ∀ m ≤ k i, p i m :=
  diagonal u (fun i n => ∀ m ≤ n, p i m) fun n =>
    (eventually_all_finite (Set.finite_Iic n)).mpr fun m _ => hp m

lemma realize {A : I → Type*} [∀ i, Nonempty (A i)] (p : ℕ → (i : I) → A i → Prop)
    (hp : ∀ n, ∀ᶠ i in u, ∃ x, ∀ m ≤ n, p m i x) :
    ∃ x : ∀ i, A i, ∀ n, ∀ᶠ i in u, p n i (x i) := by
  obtain ⟨k, hk, h⟩ := diagonal u (fun i n => ∃ x, ∀ m ≤ n, p m i x) hp
  classical
  let x (i) := if h : ∃ x, ∀ m ≤ k i, p m i x then h.choose else Classical.ofNonempty
  refine ⟨x, fun n => ?_⟩
  filter_upwards [h, tendsto_atTop.mp hk n] with i hi ki
  rw [show x i = hi.choose from _root_.dite_eq_left hi]
  exact hi.choose_spec n ki

/-- Completeness from a presentation of distances as ultralimits. -/
lemma complete_of_edist {A : I → Type*} {B : Type*} [PseudoEMetricSpace B]
    (q : (∀ i, A i) → B) (hq : Function.Surjective q)
    (d : ∀ i, A i → A i → ℝ≥0∞)
    (hd : ∀ x y, Tendsto (fun i => d i (x i) (y i)) u (𝓝 (edist (q x) (q y)))) :
    CompleteSpace B := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro f hf
  choose x hx using fun n => hq (f n)
  obtain ⟨ε, _, hε, h0⟩ := exists_seq_strictAnti_tendsto' (show 0 < (∞ : ℝ≥0∞) from bot_lt_top)
  -- Diagonal compare to initial segment.
  obtain ⟨k, hk, h⟩ := diagonal u
    (fun i n => ∀ m ≤ n, d i (x m i) (x n i) ≤ edist (f m) (f n) + ε n) (by
      intro n
      apply (eventually_all_finite (Set.finite_Iic n)).mpr
      intro m _
      by_cases h : edist (f m) (f n) = ∞
      · simp [h]
      have ht := hd (x m) (x n)
      rw [hx, hx] at ht
      exact ht.eventually (ge_mem_nhds (ENNReal.lt_add_right h (hε n).1.ne')))
  let y (i) := x (k i) i
  refine ⟨q y, EMetric.tendsto_nhds.mpr (fun δ hδ => ?_)⟩
  obtain ⟨δ', hδ', hlt⟩ := exists_between hδ
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hf δ' hδ'
  filter_upwards [eventually_ge_atTop N] with m hm
  refine lt_of_le_of_lt ?_ hlt
  have ht : Tendsto (fun i => δ' + ε (k i)) u (𝓝 δ') := by
    simpa only [add_zero, Function.comp_apply] using (h0.comp hk).const_add δ'
  rw [← hx m]
  refine le_of_tendsto_of_tendsto (hd (x m) y) ht ?_
  filter_upwards [h, tendsto_atTop.mp hk m] with i hi ki
  exact (hi m ki).trans (add_le_add (hN m hm _ (hm.trans ki)).le le_rfl)

end CountablyIncomplete

namespace Ultra

variable {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

instance [CountablyIncomplete U.u] : Length.Complete U.UL :=
  .of_completeSpace fun X =>
    CountablyIncomplete.complete_of_edist U.u _ (U.cut_surjective X)
      (fun i S T => (U.L i).defect S T + (U.L i).defect T S)
      (fun S T => by rw [edist_dist]; exact U.tendsto_dist X S T)

open scoped ERankMetric

lemma tendsto_raw_edist (X : U.Raw) (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => (U.L i).defect (S i) (T i) + (U.L i).defect (T i) (S i)) U.u
      (𝓝 (edist (U.rawCut X S) (U.rawCut X T))) := by
  rw [edist_eq_edefect_add]
  exact (U.tendsto_edefect X S T).add (U.tendsto_edefect X T S)

instance [CountablyIncomplete U.u] (X : U.Raw) : CompleteSpace (Subobject X) :=
  CountablyIncomplete.complete_of_edist U.u _ (U.rawCut_surjective X)
    (fun i S T => (U.L i).defect S T + (U.L i).defect T S)
    (U.tendsto_raw_edist X)

end Ultra

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
