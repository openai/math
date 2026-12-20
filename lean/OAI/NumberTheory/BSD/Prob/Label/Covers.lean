module

public import OAI.NumberTheory.BSD.Prob.Label.Map
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Coverage

`x.Covers y`: all cells of `y` visible in `x`. For standard Borel
`y` with nonempty state space, equivalently `y = x.map f` for a
measurable `f`.

The cell range is closed; thus coverage can be checked on generators.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]

/-- Countably complete sublattices in a rank lattice are closed. -/
lemma rank_isClosed_of_countable {S : Set L}
    (hsup : ∀ u : ℕ → L, (∀ n, u n ∈ S) → (⨆ n, u n) ∈ S)
    (hinf : ∀ u : ℕ → L, (∀ n, u n ∈ S) → (⨅ n, u n) ∈ S) :
    IsClosed S := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨ε, he, hepos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a ha hdist using fun n : ℕ =>
    Metric.mem_closure_iff.mp hx (ε n - ε (n+1)) (sub_pos.mpr (he (Nat.lt_succ_self n)))
  have hat : Tendsto a atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).trans_le ((hdist n).le.trans (sub_le_self _ (hepos _).le))) ht
  let b (n : ℕ) := ⨆ k : ℕ, a (k+n)
  have xle (n) : x ≤ b n := le_of_tendsto'
    (hat.comp (tendsto_add_atTop_nat n)) fun k => le_iSup (fun k => a (k+n)) k
  have ga (n) : gap (a n) x ≤ ε n - ε (n+1) := by
    specialize hdist n
    rw [dist_comm, dist_eq_d1] at hdist
    exact (gap_le_d1 ..).trans hdist.le
  have gb (n) : gap (b n) x ≤ ε n := by
    let c (m : ℕ) := (Finset.range m).sup fun k => a (k+n)
    have cm : Monotone c := fun _ _ h => Finset.sup_mono (Finset.range_mono h)
    have cb : b n = ⨆ m, c m := by
      apply le_antisymm
      · refine iSup_le fun k => le_iSup_of_le (k+1) (Finset.le_sup (f := fun k => a (k+n)) (by simp))
      · exact iSup_le fun _ => Finset.sup_le fun k _ => le_iSup (fun k => a (k+n)) k
    rw [cb]
    apply le_of_tendsto' ((tendsto_atTop_iSup cm).gap tendsto_const_nhds)
    intro m
    refine le_trans ?_ (sub_le_self _ (hepos (m+n)).le)
    induction m with
    | zero => simp [c, gap_of_le bot_le]
    | succ m ih =>
      have ce : c (m+1) = a (m+n) ⊔ c m := by simp [c, Finset.range_add_one]
      rw [ce, Nat.succ_add]
      have h := gap_sup_le (a (m+n)) (c m) x x
      rw [sup_idem] at h
      linarith [ga (m+n)]
  have heq : x = ⨅ n, b n :=
    le_antisymm (le_iInf xle) (le_of_gap (ge_of_tendsto' ht fun n =>
      (gap_mono_left (iInf_le b n) x).trans (gb n)))
  rw [heq]
  exact hinf b fun n => hsup _ fun _ => ha _

namespace Label

variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

lemma isClosed_range_ev (x : Label L α) : IsClosed (range x.ev) := by
  apply rank_isClosed_of_countable
  · intro u hu
    choose s hs using hu
    exact ⟨⋃ n, s n, by simp only [ev_iUnion, hs]⟩
  · intro u hu
    choose s hs using hu
    exact ⟨⋂ n, toMeasurable x.mass (s n), by
      rw [x.ev_iInter (fun _ => measurableSet_toMeasurable ..)]
      simp only [ev_toMeasurable, hs]⟩

lemma isClosed_range_cell (x : Label L α) : IsClosed (range x.cell) := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨s, hs⟩ := (x.isClosed_range_ev.preimage Cell.continuous_yes).closure_subset
    (closure_mono (show range x.cell ⊆ Cell.yes ⁻¹' range x.ev from by
      rintro _ ⟨s,rfl⟩; exact ⟨s,rfl⟩) hp)
  have hc : p.Comm (x.cell s) := (Cell.closed_comm _).isClosed.closure_subset
    (closure_mono (show range x.cell ⊆ {q | Cell.Comm q (x.cell s)} from by
      rintro _ ⟨_,rfl⟩; exact x.cell_comm ..) hp)
  exact ⟨s, hc.symm.eq_of_yes hs⟩

lemma closed_range_cell (x : Label L α) : Cell.Closed (· ∈ range x.cell) where
  top := ⟨_,x.cell_univ⟩
  compl := by
    rintro _ ⟨s,rfl⟩
    rw [← x.cell_toMeasurable s, ← x.cell_compl (measurableSet_toMeasurable ..)]
    exact mem_range_self _
  meet := by
    rintro _ _ - ⟨s,rfl⟩ ⟨t,rfl⟩
    rw [← x.cell_toMeasurable t, ← x.cell_inter (measurableSet_toMeasurable ..)]
    exact mem_range_self _
  isClosed := x.isClosed_range_cell

/-- All events of `y` are visible in `x`. -/
def Covers (x : Label L α) (y : Label L β) : Prop :=
  range y.cell ⊆ range x.cell

variable {x : Label L α} {y : Label L β} {z : Label L γ}

@[refl, simp] lemma covers_self (x : Label L α) : x.Covers x := Subset.rfl
lemma Covers.trans (h : x.Covers y) (k : y.Covers z) : x.Covers z := Subset.trans k h

lemma covers_iff_all : x.Covers y ↔ y.All (· ∈ range x.cell) :=
  range_subset_iff

lemma Covers.all (h : x.Covers y) {P : Cell L → Prop} (hx : x.All P) : y.All P := by
  intro s
  obtain ⟨t,ht⟩ := h (mem_range_self s)
  rw [← ht]
  exact hx t

lemma Covers.preserves (h : x.Covers y) {u : L} (hx : x.Preserves u) : y.Preserves u :=
  h.all (P := fun p => p.Preserves u) hx

lemma Covers.comm_left (h : x.Covers y) (hx : x.Comm z) : y.Comm z :=
  h.all (P := fun p => ∀ s, p.Comm (z.cell s)) hx

lemma Covers.comm (h : x.Covers y) : x.Comm y :=
  (h.comm_left x.comm_self).symm

lemma mem_range_cell_iff (p : Cell L) :
    p ∈ range x.cell ↔ p.yes ∈ range x.ev ∧ p.no ∈ range x.ev := by
  constructor
  · intro hp
    have hn := x.closed_range_cell.compl hp
    exact ⟨hp.imp fun _ => congrArg Cell.yes, hn.imp fun _ => congrArg Cell.yes⟩
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    have hc : (x.cell s).Comm p := by
      rw [Cell.Comm, ← hs, ← ht]
      exact ⟨x.cell_preserves .., x.cell_preserves ..⟩
    exact ⟨s,hc.eq_of_yes hs⟩

lemma covers_iff_ev : x.Covers y ↔ range y.ev ⊆ range x.ev := by
  constructor
  · rintro h _ ⟨s,rfl⟩
    exact ((mem_range_cell_iff _).mp (h (mem_range_self s))).1
  · intro h p hp
    obtain ⟨hy,hn⟩ := (mem_range_cell_iff _).mp hp
    exact (mem_range_cell_iff _).mpr ⟨h hy,h hn⟩

lemma Covers.exists_cell (h : x.Covers y) (s : Set β) :
    ∃ t, MeasurableSet t ∧ x.cell t = y.cell s := by
  obtain ⟨t,ht⟩ := h (mem_range_self s)
  exact ⟨_, measurableSet_toMeasurable x.mass t, (x.cell_toMeasurable t).trans ht⟩

lemma covers_of_generateFrom {D : Set (Set β)}
    (hD : ‹MeasurableSpace β› = MeasurableSpace.generateFrom D)
    (h : ∀ s ∈ D, y.cell s ∈ range x.cell) : x.Covers y :=
  covers_iff_all.mpr (all_of_generateFrom hD x.closed_range_cell h)

lemma covers_map' (x : Label L α) {f : α → β} (hf : AEMeasurable f x.mass) :
    x.Covers (x.map f) :=
  covers_iff_all.mpr (All.map' (fun s => mem_range_self s) hf)

lemma covers_map (x : Label L α) {f : α → β} (hf : Measurable f) : x.Covers (x.map f) :=
  x.covers_map' hf.aemeasurable

private lemma factor_bits {ι : Type*} {y : Label L (ι → Bool)} (h : x.Covers y) :
    ∃ f : α → (ι → Bool), Measurable f ∧ x.map f = y := by
  classical
  let E (i : ι) : Set (ι → Bool) := {a | a i = true}
  have hE (i) : MeasurableSet (E i) :=
    (show Measurable (fun a : ι → Bool => a i) from measurable_pi_apply i) (measurableSet_singleton true)
  choose t ht he using fun i => h.exists_cell (E i)
  let f (a : α) (i : ι) := if a ∈ t i then true else false
  have hf : Measurable f :=
    measurable_pi_iff.mpr fun i => .ite (ht i) measurable_const measurable_const
  refine ⟨f,hf, ext_generateFrom (C := range E) ?_ ?_⟩
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · let : MeasurableSpace (ι → Bool) := .generateFrom (range E)
      exact (@measurable_pi_iff (ι → Bool) ι (fun _ => Bool) inferInstance _ id).mpr (by
        intro i
        have eq : (fun x : ι → Bool => id x i) =
            fun x => if x ∈ E i then true else false := by ext; simp [E]
        rw [eq]
        exact .ite (MeasurableSpace.measurableSet_generateFrom (mem_range_self i))
          measurable_const measurable_const)
    · rintro _ ⟨i,rfl⟩; exact hE i
  · rintro _ ⟨i,rfl⟩
    have eq : f ⁻¹' E i = t i := by ext; simp [f,E]
    rw [cell_map _ hf (hE i), eq, he]

lemma Covers.factor [StandardBorelSpace β] [Nonempty β] (h : x.Covers y) :
    ∃ f : α → β, Measurable f ∧ x.map f = y := by
  obtain ⟨e,he,hi⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated β
  obtain ⟨r,hr,hre⟩ :=
    (he.measurableEmbedding hi).exists_measurable_extend measurable_id (fun _ => inferInstance)
  obtain ⟨g,hg,eq⟩ := factor_bits (h.trans (y.covers_map he))
  exact ⟨r ∘ g, hr.comp hg, by rw [← map_map _ hr hg, eq, map_map _ hr he, hre, map_id]⟩

open scoped Classical in
/-- Recover a label as a function of another, when covered in a standard Borel target. -/
def read (x : Label L α) (y : Label L β) [Nonempty β] : α → β :=
  if h : ∃ f : α → β, Measurable f ∧ x.map f = y then h.choose
  else fun _ => Classical.ofNonempty

@[fun_prop] lemma measurable_read (x : Label L α) (y : Label L β) [Nonempty β] :
    Measurable (x.read y) := by
  unfold read; split
  · rename_i h; exact h.choose_spec.1
  · exact measurable_const

lemma Covers.map_read [StandardBorelSpace β] [Nonempty β] (h : x.Covers y) :
    x.map (x.read y) = y := by
  rw [read, dite_eq_left h.factor]
  exact h.factor.choose_spec.2

end Label
end OAI.NumberTheory.BSD
