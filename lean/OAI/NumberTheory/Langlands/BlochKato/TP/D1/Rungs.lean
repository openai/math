module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette

/-!
# A countable directed family of rectangular twists

For Tate synchronization one first chooses a family of twists to test,
then avoids exceptional cutoff values, *then* chooses depths as needed
for the finite criteria; hence the family must be chosen independently
of the depths. Close under sums and suprema and include arbitrary
integer multiples of unit markers. This leaves room for all in-between
twists used for high-width recovery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (K) in
structure Rungs (y : ℕ) where
  widths : AddSubgroup (Paint K)
  countable : (widths : Set (Paint K)).Countable
  join {d e} : d ∈ widths → e ∈ widths → ∃ f ∈ widths, d ≤ f ∧ e ≤ f
  flat {d} : d ∈ widths → d.2 = 0
  blank {d} : d ∈ widths → d.1 y = 0
  pin {i} : i ≠ y → ∀ v, mark i (Pole.pin K (Pin.base v)) ∈ widths

namespace Rungs

private theorem hull {D : Type} (f g : D → D → D) {A : Set D}
    (h : A.Countable) :
    ∃ W : Set D, W.Countable ∧ A ⊆ W ∧
      ∀ d ∈ W, ∀ e ∈ W, f d e ∈ W ∧ g d e ∈ W := by
  let next (S : Set D) := S ∪ (Set.image2 f S S ∪ Set.image2 g S S)
  let step : ℕ → Set D := Nat.rec A (fun _ => next)
  have mono : Monotone step := monotone_nat_of_le_succ (fun _ => Set.subset_union_left)
  refine ⟨⋃ n, step n, Set.countable_iUnion ?_, Set.subset_iUnion step 0, ?_⟩
  · intro n
    induction n with
    | zero => exact h
    | succ n ih => exact ih.union ((ih.image2 ih f).union (ih.image2 ih g))
  · intro d hd e he
    obtain ⟨m,hd⟩ := Set.mem_iUnion.mp hd
    obtain ⟨n,he⟩ := Set.mem_iUnion.mp he
    have i := Set.subset_iUnion step ((max m n)+1)
    have hd' := mono (le_max_left m n) hd
    have he' := mono (le_max_right m n) he
    exact ⟨i (.inr (.inl (Set.mem_image2_of_mem hd' he'))),
      i (.inr (.inr (Set.mem_image2_of_mem hd' he')))⟩

theorem extend (y : ℕ) {A : Set (Paint K)} (h : A.Countable) :
    ∃ R : Rungs K y, ∀ d ∈ A, d.2 = 0 → d.1 y = 0 → d ∈ R.widths := by
  let join (d e : Paint K) : Paint K := (d.1 ⊔ e.1,0)
  let peg (x : ℕ × Place ℚ) : Paint K := mark x.1 (Pole.pin K (Pin.base x.2))
  obtain ⟨W,count,sub,both⟩ :=
    hull (· - ·) join ((h.union (Set.countable_range peg)).insert 0)
  let S := {d ∈ W | d.2 = 0 ∧ d.1 y = 0}
  have z : 0 ∈ S := ⟨sub (.inl rfl),rfl,rfl⟩
  have diff : ∀ {d e}, d ∈ S → e ∈ S → d - e ∈ S := by
    rintro d e ⟨a,b,c⟩ ⟨p,q,r⟩
    exact ⟨(both _ a _ p).1, by simp [b,q], by simp [c,r]⟩
  have neg : ∀ {d}, d ∈ S → -d ∈ S := fun {d} hd => by simpa using diff z hd
  let group : AddSubgroup (Paint K) :=
    { carrier := S
      zero_mem' := z
      neg_mem' := neg
      add_mem' := fun hd he => by simpa using diff hd (neg he) }
  have j : ∀ {d e}, d ∈ group → e ∈ group → ∃ f ∈ group, d ≤ f ∧ e ≤ f := by
    rintro d e ⟨a,b,c⟩ ⟨p,q,r⟩
    exact ⟨join d e, ⟨(both _ a _ p).2, rfl, by simp [join,c,r]⟩,
      ⟨le_sup_left, b.le⟩, le_sup_right, q.le⟩
  have pin : ∀ {i}, i ≠ y → ∀ v, peg (i,v) ∈ group := by
    intro i ne v
    refine ⟨sub (.inr (.inr (Set.mem_range_self _))), rfl, ?_⟩
    simp [peg,ne]
  refine ⟨⟨group, count.mono (fun _ a => a.1), j, fun a => a.2.1, fun a => a.2.2, pin⟩,
    fun d hd e b => ⟨sub (.inr (.inl hd)), e, b⟩⟩

variable {y : ℕ} (R : Rungs K y)

/-- Pay a target net width, not including the baseline. -/
def Pays (t : ℕ → ℝ) (d : Paint K) : Prop :=
  ∀ i, t i ≤ Pole.width (d.1 i)

lemma Pays.mono {t} {d e : Paint K} (h : Pays t d) (le : d ≤ e) : Pays t e :=
  fun i => (h i).trans (Pole.width_mono (le.1 i))

variable (K) in
def post (i : ℕ) (n : ℕ) (v : Place ℚ) : Paint K :=
  n • mark i (Pole.pin K (Pin.base v))

lemma post_mem {i} (h : i ≠ y) (n v) : post K i n v ∈ R.widths :=
  R.widths.nsmul_mem (R.pin h v) _

lemma post_nonneg (i n v) : 0 ≤ post K i n v :=
  nsmul_nonneg (mark_nonneg.mpr ((Pole.pin_nonneg _).mpr (Pin.base_nonneg _))) _

lemma post_width (i n v) : Pole.width ((post K i n v).1 i) = n := by
  simp [post]

structure Target (y : ℕ) (t : ℕ → ℝ) : Prop where
  blank : t y ≤ 0
  sparse : Set.Finite {i | 0 < t i}

theorem descend (v w : Place ℚ) {t : ℕ → ℝ} (h : Target y t)
    (P : Paint K → Prop)
    (base : ∀ d ∈ R.widths, Pays t d → P d)
    (step : ∀ d ∈ R.widths, ∀ i, i ≠ y → ∀ n,
      P (d + post K i n v) → P (d + post K i n w) →
      P (d + post K i n v + post K i n w) → P d) :
    ∀ d ∈ R.widths, P d := by
  classical
  let good (d : Paint K) (i : ℕ) := t i ≤ Pole.width (d.1 i)
  have mono {d e : Paint K} (le : d ≤ e) {i} (a : good d i) : good e i :=
    a.trans (Pole.width_mono (le.1 i))
  suffices core : ∀ (s : Finset ℕ), ∀ d ∈ R.widths, (∀ i ∉ s, good d i) → P d by
    intro d hd
    apply core (h.sparse.toFinset ∪ d.1.support) d hd
    intro i hi
    simp at hi
    simpa [good,hi.2] using hi.1
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun d hd g => base d hd (fun i => g _ (Finset.notMem_empty i))
  | @insert i s _ ih =>
    intro d hd g
    have away (j) (ne : j ≠ i) (hj : j ∉ s) : good d j :=
      g j (by simp [ne,hj])
    by_cases hy : i = y
    · apply ih d hd
      intro j hj
      by_cases e : j = i
      · simpa [good,e,hy,R.blank hd] using h.blank
      · exact away _ e hj
    obtain ⟨n,hn⟩ := exists_nat_ge (t i - Pole.width (d.1 i))
    have fix (u : Place ℚ) (j) (hj : j ∉ s) : good (d + post K i n u) j := by
      by_cases e : j = i
      · subst j
        simpa [good,post_width] using (sub_le_iff_le_add'.mp hn)
      · exact mono (le_add_of_nonneg_right (post_nonneg ..)) (away _ e hj)
    exact step d hd i hy n
      (ih _ (R.widths.add_mem hd (R.post_mem hy n v)) (fix v))
      (ih _ (R.widths.add_mem hd (R.post_mem hy n w)) (fix w))
      (ih _ (R.widths.add_mem (R.widths.add_mem hd (R.post_mem hy n v)) (R.post_mem hy n w))
        (fun _ hj => mono (le_add_of_nonneg_right (post_nonneg ..)) (fix v _ hj)))

theorem cofinal {t} (h : Target y t) :
    ∀ d ∈ R.widths, ∃ e ∈ R.widths, Pays t e ∧ d ≤ e := by
  refine R.descend (.infinite default) (.infinite default) h _
    (fun d hd p => ⟨d,hd,p,le_rfl⟩) ?_
  rintro d _ i _ n ⟨e,he,p,le⟩ _ _
  exact ⟨e,he,p,(le_add_of_nonneg_right (post_nonneg ..)).trans le⟩

end Rungs

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
