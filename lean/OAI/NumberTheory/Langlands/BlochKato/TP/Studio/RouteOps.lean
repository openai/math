module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Route
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed

/-!
# Support of twists, operations on routes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {P S B : Type}

section

variable [AddCommGroup P] [AddCommGroup S]

namespace Twist

def axes (d : Twist P S) : Finset ℕ :=
  d.1.support ∪ d.2.support.biUnion Pair.ends

theorem mem_axes {d : Twist P S} {i : ℕ} :
    i ∈ d.axes ↔ d.1 i ≠ 0 ∨ ∃ r, d.2 r ≠ 0 ∧ i ∈ r.ends := by simp [axes]

theorem axes_subset {d : Twist P S} {U : Finset ℕ} :
    d.axes ⊆ U ↔ (∀ i ∉ U, d.1 i = 0) ∧ (∀ r ∉ Pair.within U, d.2 r = 0) := by
  constructor
  · intro h
    constructor
    · intro i hi
      by_contra e
      exact hi (h (mem_axes.mpr (.inl e)))
    · intro r hr
      by_contra e
      apply hr
      exact ⟨h (mem_axes.mpr (.inr ⟨r,e,by simp⟩)), h (mem_axes.mpr (.inr ⟨r,e,by simp⟩))⟩
  · rintro ⟨h1,h2⟩ i hi
    rcases mem_axes.mp hi with hi | ⟨r,hr,hi⟩
    · by_contra hn
      exact hi (h1 i hn)
    · have : r ∈ Pair.within U := by
        by_contra hn
        exact hr (h2 r hn)
      rcases (r.mem_ends i).mp hi with rfl | rfl
      · exact this.1
      · exact this.2

@[simp] theorem axes_zero : axes (0 : Twist P S) = ∅ := by simp [axes]

@[simp] theorem axes_rect (f : ℕ →₀ P) : (rect (S := S) f).axes = f.support := by
  simp [axes]

@[simp] theorem axes_neg (d : Twist P S) : axes (-d) = d.axes := by simp [axes]

theorem axes_add_subset {d e : Twist P S} {U : Finset ℕ}
    (hd : d.axes ⊆ U) (he : e.axes ⊆ U) : axes (d+e) ⊆ U := by
  rw [axes_subset] at *
  exact ⟨fun i hi => by simp [hd.1 i hi, he.1 i hi],
    fun r hr => by simp [hd.2 r hr, he.2 r hr]⟩

theorem axes_sub_subset {d e : Twist P S} {U : Finset ℕ}
    (hd : d.axes ⊆ U) (he : e.axes ⊆ U) : axes (d-e) ⊆ U := by
  rw [sub_eq_add_neg]
  exact axes_add_subset hd (by rwa [axes_neg])

theorem axes_sum_subset {ι : Type*} {s : Finset ι} {f : ι → Twist P S} {U : Finset ℕ}
    (hf : ∀ i ∈ s, (f i).axes ⊆ U) : axes (∑ i ∈ s, f i) ⊆ U :=
  Finset.sum_induction _ (fun d => axes d ⊆ U) (fun _ _ => axes_add_subset) (by simp) hf

theorem axes_mark {p : P} (i : ℕ) (hp : p ≠ 0) :
    (mark (S := S) i p).axes = {i} := by
  classical
  simp [← rect_single, Finsupp.support_single _ hp]

theorem axes_stitch (r : Pair) {x : S} (hx : x ≠ 0) :
    (stitch (P := P) r x).axes = r.ends := by
  classical
  simp [axes, Finsupp.support_single _ hx]

theorem axes_seam [PartialOrder S] [Turn S] {i j : ℕ} (h : i ≠ j) {x : S} (hx : x ≠ 0) :
    (seam (P := P) i j x).axes = {i, j} := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [seam_of_lt h, axes_stitch _ hx]; rfl
  · have ht : turn x ≠ 0 := fun e => hx (by simpa using congrArg turn e)
    simp [seam_of_gt h, axes_stitch _ ht, Pair.ends, Finset.pair_comm]

end Twist

/-! ### Fees away from the axes -/

end

section

variable [AddCommGroup B]

theorem Bills.total_congr {σ τ : Bills B} {i : ℕ}
    (h : ∀ r, i ∈ r.ends → σ r = τ r) : Bills.total σ i = Bills.total τ i := by
  classical
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub]
  simp only [Bills.total, Finsupp.liftAddHom_apply, Finsupp.sum_apply]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hi : i ∈ r.ends
  · simp [h r hi]
  · simp only [Pair.mem_ends, not_or] at hi
    simp [Bills.post, Ne.symm hi.1, Ne.symm hi.2]

variable [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [Turn S]

theorem Bed.shift_of_notMem (t : Bed P S B) {d : Twist P S} {i : ℕ} (hi : i ∉ d.axes) :
    t.shift d i = 0 := by
  simp only [Twist.mem_axes, not_or, not_not, not_exists, not_and] at hi
  change t.pole (d.1 i) + Bills.total (d.2.mapRange t.charges (map_zero _)) i = 0
  simp only [hi.1, map_zero, zero_add]
  rw [Bills.total_congr (τ := 0)]
  · simp
  intro r hr
  have : d.2 r = 0 := by
    by_contra hn
    exact hi.2 r hn hr
  simp [this]

end

/-! ### Job supports -/

section

variable [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [Turn S]

theorem Job.axes_val {c : Job P S} (h : c.val ≠ 0) : c.val.axes = c.used := by
  cases c with
  | tag i p =>
    exact Twist.axes_mark i (fun hp => h (by simp [hp]))
  | edge i j x =>
    have hij : i ≠ j := fun hij => h (by simp [hij])
    exact Twist.axes_seam hij (fun hx => h (by simp [hx]))

theorem Job.axes_subset (c : Job P S) : c.val.axes ⊆ c.used := by
  by_cases h : c.val = 0
  · simp [h]
  · simp [Job.axes_val h]

theorem Route.axes_subset {l : Route P S} {c} (hc : c ∈ l.cuts) : c.axes ⊆ l.used := by
  induction l with
  | nil => simp at hc
  | cons c l ih =>
    rcases hc with rfl | hc
    · exact c.axes_subset.trans Finset.subset_union_left
    · exact (ih hc).trans Finset.subset_union_right

theorem Job.notMem_cuts {c : Job P S} (h : c.val ≠ 0)
    {l : Route P S} (hc : c.payer ∉ l.used) : c.val ∉ l.cuts :=
  fun hn => hc <| Route.axes_subset hn <| by rw [Job.axes_val h]; exact c.payer_mem_used

end

/-! ### Combining routes -/

namespace Route

def append : Route P S → Route P S → Route P S
  | .nil, k => k
  | .cons c l, k => .cons c (append l k)

@[simp] theorem nil_append (k : Route P S) : nil.append k = k := rfl

@[simp] theorem cons_append (c : Job P S) (l k) :
    (cons c l).append k = cons c (l.append k) := rfl

@[simp] theorem jobs_append (l k : Route P S) :
    (l.append k).jobs = l.jobs ++ k.jobs := by
  induction l <;> simp [*]

@[simp] theorem pay_append (l k : Route P S) :
    (l.append k).pay = l.pay ∪ k.pay := by
  induction l <;> simp [*, Finset.insert_union]

@[simp] theorem used_append (l k : Route P S) :
    (l.append k).used = l.used ∪ k.used := by
  induction l <;> simp [*, Finset.union_assoc]

theorem mem_pay {i : ℕ} {l : Route P S} :
    i ∈ l.pay ↔ ∃ c ∈ l.jobs, c.payer = i := by
  induction l <;> simp [*, eq_comm (a := i)]

theorem pay_mono {l k : Route P S} (h : l.jobs ⊆ k.jobs) : l.pay ⊆ k.pay := by
  intro i hi
  obtain ⟨c,hc,rfl⟩ := mem_pay.mp hi
  exact mem_pay.mpr ⟨c,h hc,rfl⟩

variable [AddCommGroup P] [AddCommGroup S] [PartialOrder S]

@[simp] theorem cuts_append [Turn S] (l k : Route P S) :
    (l.append k).cuts = l.cuts ∪ k.cuts := by
  induction l <;> simp [*, Set.insert_union]

variable [PartialOrder P] {l k : Route P S} {a : Roads S}

theorem Legal.append (hl : l.Legal a) (hk : k.Legal a)
    (h : Disjoint l.pay k.used) : (l.append k).Legal a := by
  induction l with
  | nil => exact hk
  | cons c l ih =>
    rw [pay, Finset.disjoint_insert_left] at h
    exact ⟨hl.1, by simp [hl.2.1,h.1], ih hl.2.2 h.2⟩

theorem Legal.exists_filter (hl : l.Legal a) (p : Job P S → Prop) :
    ∃ k : Route P S, k.Legal a ∧ ∀ c, c ∈ k.jobs ↔ c ∈ l.jobs ∧ p c := by
  induction l with
  | nil => exact ⟨.nil, trivial, by simp⟩
  | cons c l ih =>
    obtain ⟨k,hk,h⟩ := ih hl.2.2
    by_cases hc : p c
    · have hk' : k.used ⊆ l.used := used_mono (fun _ hx => ((h _).mp hx).1)
      refine ⟨.cons c k, ⟨hl.1, fun hx => hl.2.1 (hk' hx), hk⟩, fun d => ?_⟩
      by_cases hd : d = c
      · simp [hd,hc]
      · simp [hd,h]
    · refine ⟨k,hk,fun d => ?_⟩
      by_cases hd : d = c
      · simp [hd,h,hc]
      · simp [hd,h]

theorem Legal.payer_inj (hl : l.Legal a) {c c' : Job P S}
    (hc : c ∈ l.jobs) (hc' : c' ∈ l.jobs) (e : c.payer = c'.payer) : c = c' := by
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    rcases List.mem_cons.mp hc with rfl | hcl <;> rcases List.mem_cons.mp hc' with rfl | hc'
    · rfl
    · exact (hl.2.1 (l.pay_sub_used (mem_pay.mpr ⟨c',hc',e.symm⟩))).elim
    · exact (hl.2.1 (l.pay_sub_used (mem_pay.mpr ⟨c,hcl,e⟩))).elim
    · exact ih hl.2.2 hcl hc'

variable [Turn S]

theorem Legal.exists_subset (hl : l.Legal a) {K} (hK : K ⊆ l.cuts) :
    ∃ k : Route P S, k.Legal a ∧ k.jobs ⊆ l.jobs ∧ k.cuts = K := by
  obtain ⟨k,hk,h⟩ := hl.exists_filter (fun c => c.val ∈ K)
  refine ⟨k, hk, fun _ hx => ((h _).mp hx).1, ?_⟩
  ext x
  rw [mem_cuts]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ((h _).mp hc).2
  · intro hx
    obtain ⟨c,hc,rfl⟩ := mem_cuts.mp (hK hx)
    exact ⟨c,(h _).mpr ⟨hc,hx⟩,rfl⟩


theorem Legal.forest (hl : l.Legal a) : Forest a l.cuts := ⟨l,hl,rfl⟩

theorem Legal.forest_insert_mark (hl : l.Legal a) {i : ℕ} (hi : i ∉ l.pay)
    {p : P} (hp : 0 ≤ p) : Forest a (insert (mark i p) l.cuts) := by
  let k : Route P S := .cons (.tag i p) .nil
  have h : k.Legal a := by simp [k,hp]
  have hl' := (hl.append h (by simp [k,hi])).forest
  simpa only [cuts_append, k, cuts, Job.val_tag, Set.union_insert, Set.union_empty] using hl'

omit [PartialOrder P] in
theorem notMem_mark {i : ℕ} (hi : i ∉ l.pay) {p : P}
    (hp : mark (S := S) i p ≠ 0) : mark i p ∉ l.cuts := by
  rw [mem_cuts]
  rintro ⟨c,hc,h⟩
  have hp' : p ≠ 0 := fun e => hp (by simp [e])
  have ax : c.used = {i} := by
    rw [← Job.axes_val (h ▸ hp), h, Twist.axes_mark i hp']
  have : c.payer = i := Finset.mem_singleton.mp <| ax ▸ c.payer_mem_used
  exact hi (mem_pay.mpr ⟨c,hc,this⟩)

/-- If `i` pays, removing one cut frees `i`. -/
theorem Legal.exists_unpay (hl : l.Legal a) {i : ℕ} (hi : i ∈ l.pay) :
    ∃ k : Route P S, k.Legal a ∧ i ∉ k.pay ∧
      ∃ c ∈ l.cuts, k.cuts = l.cuts \ {c} := by
  obtain ⟨c,hc,e⟩ := mem_pay.mp hi
  obtain ⟨k,hk,hj,he⟩ := hl.exists_subset (K := l.cuts \ {c.val}) Set.sdiff_subset
  refine ⟨k,hk,?_,c.val,mem_cuts.mpr ⟨c,hc,rfl⟩,he⟩
  intro hip
  obtain ⟨d,hd,e'⟩ := mem_pay.mp hip
  obtain rfl := hl.payer_inj hc (hj hd) (e.trans e'.symm)
  have : c.val ∈ l.cuts \ {c.val} := he ▸ mem_cuts.mpr ⟨c,hd,rfl⟩
  exact this.2 rfl

end Route

variable [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [Turn S] [PartialOrder P]

theorem Forest.subset {a : Roads S} {K L : Set (Twist P S)} (h : Forest a K) (hs : L ⊆ K) :
    Forest a L := by
  obtain ⟨l,hl,rfl⟩ := h
  obtain ⟨k,hk,-,rfl⟩ := hl.exists_subset hs
  exact hk.forest

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
