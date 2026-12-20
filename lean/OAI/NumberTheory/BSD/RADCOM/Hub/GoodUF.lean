module
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Good ultrafilters for saturating external ultralimits.

GoodUF.solve: finitely satisfiable families of constraints.
GoodUF.diag: choose diagonal through given sets in product ultrafilter.
GoodUF.mono: restrict constraint index K by injection.
GoodUF.incomplete: countable incompleteness if K infinite.
exists_goodUF: good ultrafilter on an infinite type (for that many constraints).

Construction:
- independent partitions z p, p ranging over 2^|I| names,
  labeled by finite sets.
- Chain of filters, consuming finitely many partitions each step.
  Maintain independence mod filter on remaining partitions.
- Each task P:Finset I → Set I can either reject some P t
  or add refinement constraints using a fresh partition.
- Transfinite recursion through all tasks; extend final
  filter to ultrafilter.
 -/
open Set Filter
universe u

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι K J α : Type*}

@[expose] public def GoodUF (U : Ultrafilter ι) (K : Type*) : Prop :=
  ∀ P : Finset K → Set ι, Antitone P → (∀ s, P s ∈ U) →
    ∃ r : ι → Finset K,
      (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i))

namespace GoodUF
variable {U : Ultrafilter ι}

public theorem solve (hU : GoodUF U K) (R : K → ι → α → Prop)
    (h : ∀ s : Finset K, ∀ᶠ i in U, ∃ a, ∀ k ∈ s, R k i a) :
    ∃ x : ι → α, ∀ k, ∀ᶠ i in U, R k i (x i) := by
  classical
  obtain ⟨_, a, _⟩ := (h ∅).exists
  let P (s : Finset K) := {i | ∃ a, ∀ k ∈ s, R k i a}
  have hm : Antitone P := by
    rintro s t hst i ⟨x, hx⟩
    exact ⟨x, fun k hk => hx k (hst hk)⟩
  obtain ⟨r, hall, hr⟩ := hU P hm h
  let x (i : ι) := if h : i ∈ P (r i) then h.choose else a
  refine ⟨x, fun k => (hr.and (hall k)).mono ?_⟩
  rintro i ⟨hi, hk⟩
  simp only [x, dite_eq_left hi]
  exact hi.choose_spec k hk

public theorem diag (hU : GoodUF U K) (V : Ultrafilter J) (R : K → J → ι → Prop)
    (h : ∀ k, ∀ᶠ j in V, ∀ᶠ i in U, R k j i) :
    ∃ f : ι → J, ∀ k, ∀ᶠ i in U, R k (f i) i := by
  apply hU.solve (fun k i j => R k j i)
  intro s
  obtain ⟨j, hj⟩ := (s.finite_toSet.eventually_all.2 (fun k _ => h k)).exists
  exact (s.finite_toSet.eventually_all.2 hj).mono fun _ hi => ⟨j, hi⟩

public theorem mono (hU : GoodUF U K) (f : α → K) (hf : Function.Injective f) :
    GoodUF U α := by
  intro P hP h
  let q := fun t : Finset K => t.preimage f hf.injOn
  have hm : Monotone q := by
    intro s t h a
    simpa [q] using fun ha : f a ∈ s => h ha
  obtain ⟨r, hall, hr⟩ := hU (P <| q ·) (hP.comp_monotone hm) (fun t => h _)
  refine ⟨q ∘ r, fun a => ?_, hr⟩
  simpa [q] using hall (f a)

public theorem incomplete (hU : GoodUF U K) [Infinite K] :
    ∃ f : ι → ℕ, Tendsto f (U : Filter ι) atTop := by
  let e := Infinite.natEmbedding K
  obtain ⟨r, hall, _⟩ := hU.mono e e.injective (fun _ => Set.univ)
    antitone_const (fun _ => univ_mem)
  exact ⟨fun i => (r i).sup id, tendsto_atTop.2 fun n =>
    (hall n).mono fun _ hn => Finset.le_sup (f := id) hn⟩

end GoodUF

open Cardinal

namespace GoodConstruct

variable {I : Type u}

lemma partitions [Infinite I] :
    ∃ z : Set I → I → Finset I, ∀ (d : Finset (Set I)) (a : Set I → Finset I),
      ∃ i, ∀ p ∈ d, z p i = a p := by
  classical
  let C := Finset I × Finset I
  let sat (c : C) (p : Set I) := (∀ i ∈ c.1, i ∈ p) ∧ (∀ i ∈ c.2, i ∉ p)
  have hcard : #(Finset (C × Finset I)) = #I := by
    dsimp [C]
    rw [mk_finset_of_infinite]
    simp only [mk_prod, lift_id, mk_finset_of_infinite, mul_eq_self (aleph0_le_mk I)]
  obtain ⟨e⟩ : Nonempty (I ≃ Finset (C × Finset I)) := Cardinal.eq.mp hcard.symm
  refine ⟨fun p i => ((e i).filter fun r => sat r.1 p).biUnion Prod.snd, ?_⟩
  intro d a
  have sep (p : Set I) : ∃ c, sat c p ∧ ∀ q ∈ d, sat c q → q = p := by
    choose f hf using show ∀ q : Set I, ∃ i, (i ∈ p ↔ i ∈ q) → q = p from by
      intro q
      by_contra! hn
      exact (hn (Classical.ofNonempty : I)).2 (Set.ext fun i => (hn i).1.symm)
    let s := d.image f
    refine ⟨(s.filter (· ∈ p), s.filter (· ∉ p)), ⟨?_, ?_⟩, ?_⟩
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    · exact fun i hi => (Finset.mem_filter.mp hi).2

    · intro q hq hmatch
      have hs : f q ∈ s := Finset.mem_image_of_mem _ hq
      exact hf q ⟨fun hp => hmatch.1 _ (Finset.mem_filter.mpr ⟨hs,hp⟩), not_imp_not.mp fun hp =>
        hmatch.2 _ (Finset.mem_filter.mpr ⟨hs,hp⟩)⟩
  choose c hc using sep
  obtain ⟨i, hi⟩ := e.surjective (d.image fun p => (c p, a p))
  refine ⟨i, fun p hp => ?_⟩
  have hflt : ((e i).filter fun r => sat r.1 p) = {(c p, a p)} := by
    ext r
    rw [hi, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hm⟩
      rw [(hc q).2 p hp hm]
    · rintro rfl
      exact ⟨⟨p, hp, rfl⟩,(hc p).1⟩
  simp [hflt]

variable (z : Set I → I → Finset I)

def Independent (F : Filter I) (spent : Set (Set I)) : Prop :=
  ∀ (d : Finset (Set I)), (∀ p ∈ d, p ∉ spent) →
  ∀ a : Set I → Finset I, ∃ᶠ i in F, ∀ p ∈ d, z p i = a p

lemma Independent.mono {z : Set I → I → Finset I} {F : Filter I} {s t : Set (Set I)}
    (h : Independent z F s) (hst : s ⊆ t) : Independent z F t :=
  fun d hd => h d (fun p hp h => hd p hp (hst h))

lemma Independent.neBot {z : Set I → I → Finset I} {F : Filter I} {s : Set (Set I)}
    (h : Independent z F s) : F.NeBot := by
  simpa using h ∅ (by simp) (fun _ => ∅)

lemma independent_iInf {J : Type*} [Nonempty J] {F : J → Filter I}
    (hd : Directed (· ≥ ·) F) {s : Set (Set I)}
    (h : ∀ j, Independent z (F j) s) : Independent z (⨅ j, F j) s := by
  intro d hs a hn
  obtain ⟨j, hj⟩ := (mem_iInf_of_directed hd _).mp hn
  exact h j d hs a hj

def Solved (F : Filter I) (P : Finset I → Set I) : Prop :=
    (∃ s, (P s)ᶜ ∈ F) ∨
      ∃ r : I → Finset I, (∀ k, ∀ᶠ i in F, k ∈ r i) ∧ (∀ᶠ i in F, i ∈ P (r i))

lemma step (F : Filter I) (s : Set (Set I)) (hs : ∃ p, p ∉ s)
    (h : Independent z F s) (P : Finset I → Set I) :
    ∃ G ≤ F, ∃ c : Finset (Set I), Solved G P ∧ Independent z G (s ∪ c) := by
  classical
  by_cases hh : ∀ t, Independent z (F ⊓ principal (P t)) s
  · obtain ⟨p,hp⟩ := hs
    let g (t : Finset I) := F ⊓ principal {i | t ⊆ z p i ∧ i ∈ P (z p i)}
    have gm : Antitone g := fun _ _ le => inf_le_inf le_rfl
      (principal_mono.mpr fun _ hi => ⟨Finset.Subset.trans le hi.1, hi.2⟩)
    let G := ⨅ t, g t
    have gt (t : Finset I) : ∀ᶠ i in G, t ⊆ z p i ∧ i ∈ P (z p i) :=
      le_principal_iff.mp ((iInf_le g t).trans inf_le_right)
    refine ⟨G, (iInf_le g ∅).trans inf_le_left, {p},
      Or.inr ⟨z p, fun k => (gt {k}).mono fun i h => h.1 (Finset.mem_singleton_self k),
        (gt ∅).mono fun i h => h.2⟩, independent_iInf z gm.directed_ge ?_⟩
    intro t d hd a
    dsimp only [g]
    rw [frequently_inf_principal]
    let a' q := if q = p then t else a q
    have hi := frequently_inf_principal.mp
      (hh t (insert p d) (by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact hp
        · exact fun h => hd q hq (Or.inl h)) a')

    refine hi.mono ?_
    rintro i ⟨hi, hz⟩
    have hzpi : z p i = t := by simpa [a'] using hz p (Finset.mem_insert_self ..)
    refine ⟨by simpa [hzpi] using hi, ?_⟩
    intro q hq
    have hqp : q ≠ p := by
      rintro rfl
      exact hd q hq (Or.inr (Finset.mem_singleton_self q))
    simpa [a', hqp] using hz q (Finset.mem_insert_of_mem hq)
  · unfold Independent at hh
    push Not at hh
    obtain ⟨t, c, hc, b, hfail⟩ := hh
    let B := {i | ∀ p ∈ c, z p i = b p}
    refine ⟨F ⊓ principal B, inf_le_left, c, Or.inl ⟨t, ?_⟩, ?_⟩
    · rw [mem_inf_principal]
      rw [eventually_inf_principal] at hfail
      refine mem_of_superset hfail ?_
      intro i hi hb ht
      obtain ⟨p,hp,hne⟩ := hi ht
      exact hne (hb p hp)
    intro d hd a
    rw [frequently_inf_principal]
    refine (h (c ∪ d) (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp|hp
      · exact hc p hp
      · exact fun h => hd p hp (Or.inl h)) (fun p => if p ∈ c then b p else a p)).mono ?_
    intro i hi
    constructor
    · intro p hp
      simpa [hp] using hi p (Finset.mem_union_left _ hp)
    · intro p hp
      have hn : p ∉ c := fun h => hd p hp (Or.inr h)
      simpa [hn] using hi p (Finset.mem_union_right _ hp)

-- transfinite steps
lemma chain {J : Type u} [LinearOrder J] [WellFoundedLT J] [Infinite I]
    (hJ : ∀ j : J, #(Iio j) < #(Set I))
    (hz : Independent z ⊤ ∅)
    (P : J → Finset I → Set I) :
    ∃ H : Filter I, H.NeBot ∧ ∀ j, Solved H (P j) := by
  classical
  let A := Filter I × Finset (Set I)
  let Next (f : Filter I) (s : Set (Set I)) (j : J) (x : A) :=
    x.1 ≤ f ∧ Solved x.1 (P j) ∧ Independent z x.1 (s ∪ x.2)
  let x : J → A := wellFounded_lt.fix fun j y => Classical.epsilon <|
    Next (⨅ k : Iio j, (y k k.2).1) (⋃ k : Iio j, ((y k k.2).2 : Set (Set I))) j
  let F j := (x j).1
  let c j := (x j).2
  have post (j : J) : Next (⨅ k : Iio j, F k) (⋃ k : Iio j, (c k : Set (Set I))) j (x j) := by
    induction j using WellFoundedLT.induction with | ind j ih =>
    let G := ⨅ k : Iio j, F k
    let s := ⋃ k : Iio j, (c k : Set (Set I))
    have hs : #s < #(Set I) := by

      have hI : #I < #(Set I) := mk_set.symm ▸ cantor _
      have hi : ℵ₀ < #(Set I) := (aleph0_le_mk I).trans_lt hI
      apply (mk_iUnion_le _).trans_lt
      apply Cardinal.mul_lt_of_lt hi.le (hJ j)
      refine lt_of_le_of_lt (ciSup_le' fun k => ?_) hi
      exact (finset_card_lt_aleph0 _).le
    have hs' : ∃ p, p ∉ s := by
      by_contra! hall
      rw [eq_univ_of_forall hall, mk_univ] at hs
      exact lt_irrefl _ hs
    have h : Independent z G s := by
      rcases isEmpty_or_nonempty (Iio j) with he|hn
      · simpa [G, s, iInf_of_empty] using hz
      have hm : Antitone (fun k : Iio j => F k) := antitone_iff_forall_lt.mpr
        fun k l hkl => (ih l l.2).1.trans (iInf_le (fun i : Iio (l:J) => F i) ⟨k, hkl⟩)
      refine independent_iInf z hm.directed_ge fun k => (ih k k.2).2.2.mono ?_
      exact union_subset
        (iUnion_subset fun l => subset_iUnion (fun k : Iio j => (c k : Set (Set I)))
          ⟨l, lt_trans l.2 k.2⟩)
        (subset_iUnion (fun k : Iio j => (c k : Set (Set I))) k)
    obtain ⟨H, hH, c', hsol, hi⟩ := step z G s hs' h (P j)
    have hx : x j = Classical.epsilon (Next G s j) := wellFounded_lt.fix_eq _ j
    rw [hx]
    exact Classical.epsilon_spec (p := Next G s j) ⟨(H,c'), hH,hsol,hi⟩

  rcases isEmpty_or_nonempty J with he|hn
  · exact ⟨⊤, hz.neBot, isEmptyElim⟩
  refine ⟨⨅ j, F j, ?_, ?_⟩
  · have hm : Antitone F := antitone_iff_forall_lt.mpr
      fun i j h => (post j).1.trans (iInf_le (fun i : Iio j => F i) ⟨i, h⟩)
    exact (independent_iInf z hm.directed_ge fun j =>
      (post j).2.2.mono (subset_univ _)).neBot
  · intro j
    rcases (post j).2.1 with ⟨t,ht⟩|⟨r,hr,h⟩
    · exact Or.inl ⟨t, (iInf_le F j) ht⟩
    · exact Or.inr ⟨r, fun k => (hr k).filter_mono (iInf_le F j), h.filter_mono (iInf_le F j)⟩

end GoodConstruct

open GoodConstruct in
public theorem exists_goodUF (I : Type*) [Infinite I] :
    ∃ U : Ultrafilter I, GoodUF U I := by
  obtain ⟨z,hz⟩ := partitions (I := I)
  have hi : Independent z ⊤ ∅ := by
    intro d _ a
    obtain ⟨i, h⟩ := hz d a
    simpa using (show ∃ i, ∀ p ∈ d, z p i = a p from ⟨i, h⟩)
  let O := (#(Set I)).ord
  have hO (j : O.ToType) : #(Iio j) < #(Set I) := by
    have h := Ordinal.typein_lt_type LT.lt j
    rw [Ordinal.type_toType] at h
    have h' := lt_ord.mp h
    rwa [Ordinal.card_typein] at h'
  obtain ⟨P⟩ : Nonempty (O.ToType ≃ (Finset I → Set I)) := by
    apply Cardinal.eq.mp
    dsimp [O]
    rw [mk_toType, card_ord, mk_arrow, lift_id, lift_id,
      mk_finset_of_infinite, mk_set, ← power_mul, mul_eq_self (aleph0_le_mk I)]
  obtain ⟨H, hH, hs⟩ := chain z hO hi P
  let U := Ultrafilter.of H
  have hu : (U : Filter I) ≤ H := Ultrafilter.of_le _
  refine ⟨U, ?_⟩
  intro Q _ hQ
  obtain ⟨j,rfl⟩ := P.surjective Q
  rcases hs j with ⟨s,h⟩|⟨r,hr,h⟩
  · exact (Filter.compl_notMem (f := (U : Filter I)) (hQ s) (hu h)).elim
  · exact ⟨r, fun i => (hr i).filter_mono hu, h.filter_mono hu⟩

end OAI.NumberTheory.BSD.RADCOM
