module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Extension
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Existence of joint labels from commuting marginals

First realize a label from any family of pairwise commuting idempotents, as
Bits on a Boolean cube. The event projector assignment on a cylinder algebra
will be characterized by action on simultaneous eigenspaces in the ring itself.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

open scoped RankedRing symmDiff

namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]


open MeasurableSpace
variable {ι : Type*}

/-- Coordinate event in a Boolean cube. -/
def bit (i : ι) : Set (ι → Bool) := {x | x i = true}

@[simp, measurability] lemma measurableSet_bit (i : ι) : MeasurableSet (bit i) :=
  measurable_pi_apply (X := fun _ => Bool) i (measurableSet_singleton true)

lemma gen_bit : generateFrom (range (bit (ι := ι))) = .pi := by
  apply le_antisymm
  · exact generateFrom_le (by rintro _ ⟨i,rfl⟩; exact measurableSet_bit i)
  · let m := generateFrom (range (bit (ι := ι)))
    refine iSup_le fun i ↦ measurable_iff_comap_le.mp (measurable_to_countable' ?_)
    have h : MeasurableSet (bit i) := GenerateMeasurable.basic _ (mem_range_self i)
    rintro (_|_)
    · convert h.compl using 1; ext x; simp [bit]
    · exact h

lemma ext_bit [RankedRing R] {A B : Label R (ι → Bool)}
    (h : ∀ i, A.event (bit i) = B.event (bit i)) : A = B :=
  ext_of_generateFrom gen_bit (by rintro _ ⟨i,rfl⟩; exact h i)

namespace Bits
section
omit [MetricSpace R]
variable (p : ι → R)

private def Sim (a : Finset ι) (x : ι → Bool) (z : R) : Prop :=
  ∀ i ∈ a, p i * z = if x i then z else 0

variable (hi : ∀ i, IsIdempotentElem (p i))
  (hc : Pairwise (fun i j ↦ Commute (p i) (p j)))

include hi hc in
private lemma eq_of_mul_sim (a : Finset ι) (b c : R)
    (h : ∀ x z, Sim p a x z → b * z = c * z) : b = c := by
  induction a using Finset.induction_on with
  | empty => simpa using h (fun _ ↦ false) 1 (fun _ hi ↦ by simp at hi)
  | @insert i a him ih =>
    apply ih
    intro x z hx
    have hs (j) (hj : j ∈ a) : p j * (p i * z) = if x j then p i * z else 0 := by
      rw [(hc (ne_of_mem_of_not_mem hj him)).left_comm, hx j hj]
      split <;> simp
    have h₁ : Sim p (insert i a) (Function.update x i true) (p i * z) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← mul_assoc, hi _, Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj him), hs j hj]
    have h₀ : Sim p (insert i a) (Function.update x i false) (z - p i * z) := by
      intro j hj
      rw [mul_sub]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← mul_assoc, hi _, sub_self, Function.update_self]; simp
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj him), hs j hj, hx j hj]
        split <;> simp
    rw [← sub_add_cancel z (p i * z), mul_add, mul_add c, h _ _ h₁, h _ _ h₀]

private def Rep (s : Set (ι → Bool)) (b : R) : Prop :=
  ∃ a, ∀ x z, Sim p a x z → b * z = if x ∈ s then z else 0

variable {p} {s t : Set (ι → Bool)} {b c : R}

include hi hc in
private lemma Rep.eq (hb : Rep p s b) (hc' : Rep p s c) : b = c := by
  obtain ⟨a,h⟩ := hb
  obtain ⟨a',h'⟩ := hc'
  exact eq_of_mul_sim p hi hc (a ∪ a') b c fun x z hx ↦
    (h x z fun i hi ↦ hx i (Finset.mem_union_left _ hi)).trans
      (h' x z fun i hi ↦ hx i (Finset.mem_union_right _ hi)).symm

private lemma rep_bit (p : ι → R) (i) : Rep p (bit i) (p i) :=
  ⟨{i}, fun x z hx ↦ by rw [hx i (by simp)]; simp [bit]⟩

private lemma rep_univ (p : ι → R) : Rep p univ 1 :=
  ⟨∅, fun _ _ _ ↦ by simp⟩

private lemma Rep.compl (hb : Rep p s b) : Rep p sᶜ (1-b) := by
  obtain ⟨a,h⟩ := hb
  refine ⟨a, fun x z hx ↦ ?_⟩
  rw [sub_mul, one_mul, h x z hx]
  by_cases x ∈ s <;> simp [*]

private lemma Rep.inter (hb : Rep p s b) (hc' : Rep p t c) : Rep p (s ∩ t) (b * c) := by
  obtain ⟨a,h⟩ := hb
  obtain ⟨a',h'⟩ := hc'
  refine ⟨a ∪ a', fun x z hx ↦ ?_⟩
  rw [mul_assoc, h' x z fun i hi ↦ hx i (Finset.mem_union_right _ hi)]
  by_cases ht : x ∈ t
  · simpa [ht] using h x z fun i hi ↦ hx i (Finset.mem_union_left _ hi)
  simp [ht]

variable (p)
private def alg : Set (Set (ι → Bool)) :=
  {s | MeasurableSet s ∧ IsClopen s ∧ ∃ b, Rep p s b}

private lemma bit_mem (i) : bit i ∈ alg p :=
  ⟨measurableSet_bit _, (isClopen_discrete {true}).preimage (continuous_apply i),
   _, rep_bit _ _⟩

private lemma isAlg : IsSetAlgebra (alg p) := by
  have c {s} (hs : s ∈ alg p) : sᶜ ∈ alg p := by
    obtain ⟨h,k,b,l⟩ := hs
    exact ⟨h.compl, k.compl, _, l.compl⟩
  refine ⟨?_, fun _ h ↦ c h, ?_⟩
  · rw [← compl_univ]
    exact c ⟨.univ, isClopen_univ, _, rep_univ p⟩
  intro s t hs ht
  obtain ⟨h,k,b,l⟩ := c hs
  obtain ⟨h',k',b',l'⟩ := c ht
  rw [← compl_compl (s ∪ t), compl_union]
  exact c ⟨h.inter h', k.inter k', _, l.inter l'⟩

private lemma gen : generateFrom (alg p) = .pi :=
  le_antisymm (generateFrom_le fun _ h ↦ h.1) <|
    gen_bit.symm.trans_le <| generateFrom_mono (range_subset_iff.mpr (bit_mem p))

end
end Bits

open Bits in
lemma exists_bit [RankedRing R] [CompleteSpace R]
    (p : ι → R) (hi : ∀ i, IsIdempotentElem (p i))
    (hc : Pairwise (fun i j ↦ Commute (p i) (p j))) :
    ∃ B : Label R (ι → Bool), ∀ i, B.event (bit i) = p i := by
  choose! e he using (fun s (h : s ∈ alg p) ↦ h.2.2)
  have ha := isAlg p
  have g : OnGen (alg p) e :=
    ⟨ha, gen p,
     (he _ ha.univ_mem).eq hi hc (rep_univ _),
     fun hs ↦ (he _ (ha.compl_mem hs)).eq hi hc (he _ hs).compl,
     fun hs ht ↦ (he _ (ha.inter_mem hs ht)).eq hi hc ((he _ hs).inter (he _ ht))⟩
  refine Exists.elim (g.exists_of_cont ?_) (fun B hB ↦ ⟨B, fun i ↦ (hB _ (bit_mem p i)).trans
    ((he _ (bit_mem p i)).eq hi hc (rep_bit p i))⟩)
  intro s hs ha h0
  have : ∃ i, s i = ∅ := by
    by_contra! hn
    have hC i := (hs i).2.1.isClosed
    exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
      (fun i ↦ ha (Nat.le_succ _)) hn
      (hC 0).isCompact hC).ne_empty h0
  obtain ⟨i,hi⟩ := this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  have hj : s j = ∅ := subset_empty_iff.mp ((ha hj).trans hi.subset)
  exact (hj ▸ g.bot).symm

variable [RankedRing R] [CompleteSpace R]
  [StandardBorelSpace α] [StandardBorelSpace β]

private def bits (L : Label R α) (n : ℕ) :=
  L.event (mapNatBool α ⁻¹' bit n)

omit [CompleteSpace R] in
private lemma extract (hr : Nontrivial R) (L : Label R α)
    (B : Label R (ι → Bool)) (h : ∀ n, ∃ i, B.event (bit i) = bits L n) :
    ∃ f, Measurable f ∧ B.map f = L := by
  choose i hi using h
  let g (x : ι → Bool) (n) := x (i n)
  have hg : Measurable g := Measurable.of_eval fun n ↦ measurable_pi_apply _
  have he : MeasurableEmbedding (mapNatBool α) :=
    (measurable_mapNatBool _).measurableEmbedding (injective_mapNatBool _)
  have hB : B.map g = L.map (mapNatBool α) := by
    refine ext_bit fun n ↦ ?_
    rw [event_map _ hg (measurableSet_bit _), event_map _ he.measurable (measurableSet_bit _)]
    exact hi n
  obtain ⟨d,hd,hd'⟩ := he.exists_measurable_extend measurable_id
    fun _ ↦ L.nonempty_of_nontrivial hr
  exact ⟨d ∘ g, hd.comp hg, by rw [← map_map _ hd hg, hB, map_map _ hd he.measurable, hd', map_id]⟩

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]

lemma coord_pi {M : ∀ i, Label R (X i)} (h : Pairwise fun i j ↦ (M i).Commutes (M j)) (i) :
    (pi M).coord i = M i := by
  rcases subsingleton_or_nontrivial R with hr | hr
  · exact Subsingleton.elim _ _
  have hc : ∀ i j, (M i).Commutes (M j) := by
    intro i j
    by_cases hij : i = j
    · subst j; exact .refl _
    exact h hij
  obtain ⟨B,hB⟩ := exists_bit (fun z : ι × ℕ ↦ bits (M z.1) z.2)
    (fun z ↦ (M z.1).event_idem _) (fun _ _ _ ↦ hc _ _ _ _)
  choose f hf e using (fun i ↦ extract hr (M i) B fun n ↦ ⟨_, hB (i,n)⟩)
  have h' : ∀ i, (B.map fun x i ↦ f i x).coord i = M i :=
    fun i ↦ (B.map_map (measurable_pi_apply (X := X) i) (Measurable.of_eval hf)).trans (e i)
  rw [pi_eq h']
  exact h' i

variable {L : Label R α} {M : Label R β}

private lemma pair_spec (h : L.Commutes M) :
    (L.pair M).fst = L ∧ (L.pair M).snd = M := by
  rcases subsingleton_or_nontrivial R with hr | hr
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let p := Sum.elim (bits L) (bits M)
  have hi : ∀ i, IsIdempotentElem (p i)
    | .inl _ => L.event_idem _
    | .inr _ => M.event_idem _
  have hc : ∀ i j, Commute (p i) (p j)
    | .inl _, .inl _ => L.event_commute _ _
    | .inr _, .inr _ => M.event_commute _ _
    | .inl _, .inr _ => h _ _
    | .inr _, .inl _ => h.symm _ _
  obtain ⟨B,hB⟩ := exists_bit p hi (fun i j _ ↦ hc i j)
  obtain ⟨f,hf,ef⟩ := extract hr L B fun n ↦ ⟨_, hB (.inl n)⟩
  obtain ⟨g,hg,eg⟩ := extract hr M B fun n ↦ ⟨_, hB (.inr n)⟩
  let J := B.map fun x ↦ (f x, g x)
  have hf' : J.fst = L := (B.map_map measurable_fst (hf.prodMk hg)).trans ef
  have hg' : J.snd = M := (B.map_map measurable_snd (hf.prodMk hg)).trans eg
  rw [pair_eq hf' hg']
  exact ⟨hf', hg'⟩

lemma fst_pair (h : L.Commutes M) : (L.pair M).fst = L := (pair_spec h).1
lemma snd_pair (h : L.Commutes M) : (L.pair M).snd = M := (pair_spec h).2

lemma event_pair_prod (h : L.Commutes M)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.pair M).event (s ×ˢ t) = L.event s * M.event t := by
  rw [event_prod _ hs ht, fst_pair h, snd_pair h]

lemma commutes_pair {N : Label R γ} (h : L.Commutes M)
    (hl : N.Commutes L) (hm : N.Commutes M) : N.Commutes (L.pair M) :=
  commutes_prod (by rwa [fst_pair h]) (by rwa [snd_pair h])

lemma map_fst_pair (h : L.Commutes M) : (L.pair M).map Prod.fst = L := fst_pair h
lemma map_snd_pair (h : L.Commutes M) : (L.pair M).map Prod.snd = M := snd_pair h

lemma map_swap_pair (h : L.Commutes M) :
    (L.pair M).map Prod.swap = M.pair L :=
  (pair_eq ((map_map _ measurable_fst measurable_swap).trans (snd_pair h))
    ((map_map _ measurable_snd measurable_swap).trans (fst_pair h))).symm

lemma map_prodMap_pair {δ : Type*} [MeasurableSpace δ]
    (h : L.Commutes M) {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (L.pair M).map (Prod.map f g) = (L.map f).pair (M.map g) := by
  refine ((L.pair M).pair_map_map (hf.comp measurable_fst) (hg.comp measurable_snd)).symm.trans ?_
  rw [← map_map _ hf measurable_fst, ← map_map _ hg measurable_snd, map_fst_pair h, map_snd_pair h]

end Label
end OAI.NumberTheory.BSD.RADCOM
