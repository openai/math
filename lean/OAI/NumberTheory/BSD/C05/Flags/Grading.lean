module

public import OAI.NumberTheory.BSD.C05.Flags.Push

/-!
# The lattice of a finite grading

On lattice cuts: ordinary to graded lattice (`grade`), and back on ordered
tuples (`concat`). These identify `Aligned` (cuts compatible with the grading
chain) with `Ordered` (initial-segment tuples). Taking meets or joins with a
compatible cut commutes with grading.

A grading allows repeats and even the empty index (on a trivial lattice).
No choices of predecessor/successor are needed; the `tele` identity suffices.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

namespace LatPi

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]

lemma len_eq (x : LatPi M) : len x = ∑ i, len (x i) := by simp [WProd.len_eq]

lemma gap_eq (x y : LatPi M) : gap x y = ∑ i, gap (x i) (y i) := by simp [WProd.gap_eq]

lemma dist_eq (x y : LatPi M) : dist x y = ∑ i, dist (x i) (y i) := by simp [WProd.dist_eq]

lemma total_eq : total (LatPi M) = ∑ i, total (M i) := by simp [WProd.total_eq]

end LatPi

namespace Grading

variable {L : Type*} [RankLat L] (g : Grading L) {x y : L}

lemma mono_hi : Monotone g.hi := by
  intro i j h
  obtain h | rfl := h.lt_or_eq
  · exact (g.before h).trans (g.le j)
  exact le_rfl

lemma mono_lo : Monotone g.lo := by
  intro i j h
  obtain h | rfl := h.lt_or_eq
  · exact (g.le i).trans (g.before h)
  exact le_rfl

lemma before_cell {i j : g.I} (h : i < j) (u : g.Cell i) (v : g.Cell j) :
    (u : L) ≤ (v : L) :=
  u.2.2.trans ((g.before h).trans v.2.1)

lemma exists_cross (p : L → Prop) (h₀ : ¬ p ⊥) (h₁ : p ⊤) :
    ∃ i, ¬ p (g.lo i) ∧ p (g.hi i) := by
  classical
  by_contra! h
  let f x : ℝ := if p x then 1 else 0
  have hlt : 0 < f ⊤ - f ⊥ := by simp [f, h₀, h₁]
  rw [← g.tele f] at hlt
  refine (not_le.mpr hlt) (Finset.sum_nonpos fun i _ => ?_)
  by_cases H : p (g.lo i)
  · simp only [f, ite_eq_left H]
    split <;> norm_num
  · simp [f, H, h i H]

lemma exists_prev (i : g.I) (hne : g.lo i ≠ ⊥) :
    ∃ j < i, g.hi j = g.lo i := by
  obtain ⟨j, h, h'⟩ := g.exists_cross (fun x => g.lo i ≤ x) (by simpa) le_top
  have hji := lt_of_not_ge (fun hij => h (g.mono_lo hij))
  exact ⟨j, hji, (g.before hji).antisymm h'⟩

lemma exists_next (i : g.I) (hne : g.hi i ≠ ⊤) :
    ∃ j, i < j ∧ g.lo j = g.hi i := by
  obtain ⟨j, h, h'⟩ := g.exists_cross (fun x => ¬ x ≤ g.hi i) (by simp) (by simpa)
  have hij := lt_of_not_ge (fun hji => h' (g.mono_hi hji))
  exact ⟨j, hij, (not_not.mp h).antisymm (g.before hij)⟩

lemma hi_eq_lo {i j : g.I} (hij : i ⋖ j) : g.hi i = g.lo j := by
  refine le_antisymm (g.before hij.lt) ?_
  by_cases h : g.lo j = ⊥
  · rw [h]; exact bot_le
  obtain ⟨k, hk, e⟩ := g.exists_prev j h
  rw [← e]
  exact g.mono_hi (le_of_not_gt fun hik => hij.2 hik hk)

lemma tele_lt (f : L → ℝ) (i : g.I) :
    ∑ j with j < i, (f (g.hi j) - f (g.lo j)) = f (g.lo i) - f ⊥ := by
  have h := g.tele (fun x => f (x ⊓ g.lo i))
  rw [top_inf_eq, bot_inf_eq] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · next hji => rw [inf_eq_left.mpr (g.before hji), inf_eq_left.mpr (g.mono_lo hji.le)]
  · next hji =>
      have le := g.mono_lo (not_lt.mp hji)
      rw [inf_eq_right.mpr (le.trans (g.le _)), inf_eq_right.mpr le, sub_self]

lemma tele_le (f : L → ℝ) (i : g.I) :
    ∑ j with j ≤ i, (f (g.hi j) - f (g.lo j)) = f (g.hi i) - f ⊥ := by
  rw [show Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) by
        ext; simp [le_iff_eq_or_lt],
    Finset.sum_insert (by simp), tele_lt, sub_add_sub_cancel]

lemma vertex_bot : g.Vertex ⊥ := .inl rfl

lemma vertex_hi (i : g.I) : g.Vertex (g.hi i) := .inr ⟨i, rfl⟩

lemma vertex_top : g.Vertex ⊤ := by
  by_cases h : (⊥ : L) = ⊤
  · exact .inl h.symm
  obtain ⟨i, -, e⟩ := g.exists_cross (· = ⊤) h rfl
  exact .inr ⟨i, e.symm⟩

lemma vertex_lo (i : g.I) : g.Vertex (g.lo i) := by
  by_cases h : g.lo i = ⊥
  · exact .inl h
  obtain ⟨j, -, e⟩ := g.exists_prev i h
  exact .inr ⟨j, e.symm⟩

lemma finite_vertex : Set.Finite {x | g.Vertex x} := by
  apply ((Set.finite_range g.hi).insert ⊥).subset
  rintro x (rfl | ⟨i, rfl⟩) <;> simp

lemma Vertex.outside {g : Grading L} (hx : g.Vertex x) (i : g.I) :
    x ≤ g.lo i ∨ g.hi i ≤ x := by
  rcases hx with rfl | ⟨j, rfl⟩
  · exact .inl bot_le
  rcases lt_or_ge j i with h|h
  · exact .inl (g.before h)
  · exact .inr (g.mono_hi h)

lemma Vertex.aligned {g : Grading L} (hx : g.Vertex x) : g.Aligned x :=
  fun i => (hx.outside i).imp_left (·.trans (g.le i))

lemma aligned_bot : g.Aligned ⊥ := g.vertex_bot.aligned

lemma aligned_top : g.Aligned ⊤ := g.vertex_top.aligned

lemma aligned_val {i : g.I} (u : g.Cell i) : g.Aligned u := by
  intro j
  rcases lt_or_ge j i with h|h
  · exact .inr ((g.before h).trans u.2.1)
  · exact .inl (u.2.2.trans (g.mono_hi h))

lemma isClosed_aligned : IsClosed {x | g.Aligned x} := by
  simp only [Aligned, Set.ofPred_forall, Set.ofPred_or]
  exact isClosed_iInter fun i => isClosed_Iic.union isClosed_Ici

namespace Aligned

variable {g}

lemma total (hx : g.Aligned x) (hy : g.Vertex y) : x ≤ y ∨ y ≤ x := by
  rcases hy with rfl | ⟨i, rfl⟩
  · exact .inr bot_le
  exact hx i

lemma total_lo (hx : g.Aligned x) (i : g.I) : x ≤ g.lo i ∨ g.lo i ≤ x :=
  hx.total (g.vertex_lo i)

lemma exists_cell (hx : g.Aligned x) (hne : x ≠ ⊥) :
    ∃ i, g.lo i < x ∧ x ≤ g.hi i := by
  obtain ⟨i, h, h'⟩ := g.exists_cross (fun y => x ≤ y) (by simpa) le_top
  exact ⟨i, lt_of_le_not_ge ((hx.total_lo i).resolve_left h) h, h'⟩

lemma inf (hx : g.Aligned x) (hy : g.Aligned y) : g.Aligned (x ⊓ y) := by
  intro i
  rcases hx i with h|h
  · exact .inl (inf_le_left.trans h)
  rcases hy i with k|k
  · exact .inl (inf_le_right.trans k)
  · exact .inr (le_inf h k)

lemma sup (hx : g.Aligned x) (hy : g.Aligned y) : g.Aligned (x ⊔ y) := by
  intro i
  rcases hx i with h|h
  · rcases hy i with k|k
    · exact .inl (sup_le h k)
    · exact .inr (k.trans le_sup_right)
  · exact .inr (h.trans le_sup_left)

end Aligned

def alignedLattice : CompleteSublattice L :=
  .ofClosed {x | g.Aligned x} g.aligned_bot g.aligned_top
    (fun {_ _} => Aligned.sup) (fun {_ _} => Aligned.inf) g.isClosed_aligned

lemma mem_alignedLattice : x ∈ g.alignedLattice ↔ g.Aligned x := Iff.rfl

lemma grade_apply (x : L) (i : g.I) :
    (g.grade x i : L) = g.lo i ⊔ (g.hi i ⊓ x) := rfl

lemma grade_apply' (x : L) (i : g.I) :
    (g.grade x i : L) = g.hi i ⊓ (x ⊔ g.lo i) := by
  rw [grade_apply, ← inf_sup_assoc_of_le x (g.le i), sup_comm]

lemma grade_mono : Monotone g.grade :=
  fun _ _ h _ => sup_le_sup_left (inf_le_inf_left _ h) _

lemma grade_of_le {i : g.I} (h : x ≤ g.lo i) : g.grade x i = ⊥ :=
  bot_unique (sup_le le_rfl (inf_le_right.trans h))

lemma grade_of_ge {i : g.I} (h : g.hi i ≤ x) : g.grade x i = ⊤ :=
  top_unique ((le_inf le_rfl h).trans le_sup_right)

@[simp]
lemma grade_val {i : g.I} (u : g.Cell i) : g.grade (u : L) i = u := by
  apply Subtype.ext
  rw [grade_apply, inf_eq_right.mpr u.2.2, sup_eq_right.mpr u.2.1]

lemma grade_val_of_lt {i j : g.I} (u : g.Cell i) (h : j < i) :
    g.grade u j = ⊤ :=
  g.grade_of_ge ((g.before h).trans u.2.1)

lemma grade_val_of_gt {i j : g.I} (u : g.Cell i) (h : i < j) :
    g.grade u j = ⊥ :=
  g.grade_of_le (u.2.2.trans (g.before h))

@[simp]
lemma grade_bot : g.grade ⊥ = ⊥ :=
  WProd.ext fun _ => g.grade_of_le bot_le

@[simp]
lemma grade_top : g.grade ⊤ = ⊤ :=
  WProd.ext fun _ => g.grade_of_ge le_top

lemma grade_inf_cell (x : L) {i : g.I} (u : g.Cell i) :
    ((g.grade x i ⊓ u : g.Cell i) : L) = g.lo i ⊔ (x ⊓ (u : L)) := by
  change (g.grade x i : L) ⊓ _ = _
  rw [grade_apply, sup_inf_assoc_of_le _ u.2.1, inf_comm (g.hi i), inf_assoc,
    inf_eq_right.mpr u.2.2]

lemma len_grade_inf_cell (x : L) {i : g.I} (u : g.Cell i) :
    len (g.grade x i ⊓ u) = len (x ⊓ (u : L)) - len (x ⊓ g.lo i) := by
  rw [len_Icc, grade_inf_cell]
  have h := len_val (g.lo i) (x ⊓ (u : L))
  rw [inf_left_comm (g.lo i) x, inf_eq_left.mpr u.2.1] at h
  linarith only [h]

lemma len_grade_apply (x : L) (i : g.I) :
    len (g.grade x i) = len (x ⊓ g.hi i) - len (x ⊓ g.lo i) := by
  simpa only [inf_top_eq] using! g.len_grade_inf_cell x (⊤ : g.Cell i)

@[simp]
lemma len_grade (x : L) : len (g.grade x) = len x := by
  simp_rw [LatPi.len_eq, len_grade_apply]
  simpa using g.tele (fun y => len (x ⊓ y))

lemma grade_grade : Grade 1 g.grade where
  nonneg := zero_le_one
  top := g.grade_top
  mono := g.grade_mono
  len_eq _ := by simp

lemma push_grade : Push 1 g.grade := g.grade_grade.toPush

@[simp]
lemma total_gr : total g.Gr = total L := by simpa using g.grade_grade.total_eq

lemma grade_inf (x : L) (hy : g.Aligned y) :
    g.grade (x ⊓ y) = g.grade x ⊓ g.grade y := by
  refine WProd.ext fun i => ?_
  rw [WProd.inf_apply]
  rcases hy.total_lo i with h|h
  · rw [g.grade_of_le h, g.grade_of_le (inf_le_right.trans h), inf_bot_eq]
  apply Subtype.ext
  rw [grade_inf_cell, grade_apply, grade_apply,
    sup_eq_right.mpr (le_inf (g.le i) h), inf_left_comm]

lemma grade_sup (x : L) (hy : g.Aligned y) :
    g.grade (x ⊔ y) = g.grade x ⊔ g.grade y := by
  symm
  refine eq_of_len_eq (sup_le (g.grade_mono le_sup_left) (g.grade_mono le_sup_right)) ?_
  have h := len_val (g.grade x) (g.grade y)
  rw [← g.grade_inf x hy, g.len_grade, g.len_grade, g.len_grade] at h
  rw [g.len_grade]
  exact add_left_cancel (h.trans (len_val x y).symm)

lemma gap_grade (x : L) (hy : g.Aligned y) : gap (g.grade x) (g.grade y) = gap x y := by
  rw [gap, gap, ← g.grade_inf x hy, len_grade, len_grade]

lemma gap_grade_left (hx : g.Aligned x) (y : L) :
    gap (g.grade x) (g.grade y) = gap x y := by
  rw [gap, gap, inf_comm _ (g.grade y), ← g.grade_inf y hx, len_grade, len_grade,
    inf_comm y x]

lemma dist_grade (x : L) (hy : g.Aligned y) :
    dist (g.grade x) (g.grade y) = dist x y := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, g.gap_grade x hy, g.gap_grade_left hy x]

lemma grade_eq_iff (hy : g.Aligned y) :
    g.grade x = g.grade y ↔ x = y := by
  rw [← dist_eq_zero, g.dist_grade x hy, dist_eq_zero]

lemma ordered_grade (hx : g.Aligned x) : g.Ordered (g.grade x) := by
  intro i j h
  rcases hx i with h'|h'
  · exact .inr (g.grade_of_le (h'.trans (g.before h)))
  · exact .inl (g.grade_of_ge h')

lemma ordered_bot : g.Ordered ⊥ := fun _ _ _ => .inr rfl

lemma ordered_top : g.Ordered ⊤ := fun _ _ _ => .inl rfl

variable {u v : g.Gr}

lemma aligned_concat (u : g.Gr) : g.Aligned (g.concat u) :=
  g.alignedLattice.iSup_mem fun _ => g.alignedLattice.iSup_mem fun _ => g.aligned_val _

lemma le_concat {i : g.I} (h : u i ≠ ⊥) : (u i : L) ≤ g.concat u :=
  le_iSup₂_of_le i h le_rfl

lemma concat_mono : Monotone g.concat := by
  intro u v h
  refine iSup₂_le fun i hi => ?_
  have hvi : v i ≠ ⊥ := ne_bot_of_le_ne_bot hi (h i)
  exact le_trans (show (u i : L) ≤ v i from h i) (g.le_concat hvi)

lemma concat_le (hu : g.Ordered u) {i : g.I} (hne : u i ≠ ⊤) :
    g.concat u ≤ (u i : L) := by
  refine iSup₂_le fun j hj => ?_
  rcases lt_trichotomy j i with h|rfl|h
  · exact g.before_cell h _ _
  · exact le_rfl
  · exact (hj ((hu h).resolve_left hne)).elim

lemma le_grade_concat (u : g.Gr) : u ≤ g.grade (g.concat u) := by
  intro i
  by_cases h : u i = ⊥
  · rw [h]; exact bot_le
  exact (g.grade_val (u i)).ge.trans (g.grade_mono (g.le_concat h) i)

lemma grade_concat (hu : g.Ordered u) : g.grade (g.concat u) = u := by
  refine le_antisymm ?_ (g.le_grade_concat u)
  intro i
  by_cases h : u i = ⊤
  · rw [h]; exact le_top
  exact (g.grade_mono (g.concat_le hu h) i).trans_eq (g.grade_val _)

lemma ordered_iff : g.Ordered u ↔ g.grade (g.concat u) = u :=
  ⟨g.grade_concat, fun h => h ▸ g.ordered_grade (g.aligned_concat u)⟩

lemma concat_grade_of_ordered (h : g.Ordered (g.grade x)) : g.concat (g.grade x) = x :=
  ((g.grade_eq_iff (g.aligned_concat _)).mp (g.grade_concat h).symm).symm

lemma concat_grade (hx : g.Aligned x) : g.concat (g.grade x) = x :=
  g.concat_grade_of_ordered (g.ordered_grade hx)

lemma ordered_grade_iff : g.Ordered (g.grade x) ↔ g.Aligned x :=
  ⟨fun h => by rw [← g.concat_grade_of_ordered h]; exact g.aligned_concat _, g.ordered_grade⟩

lemma le_concat_grade (x : L) : x ≤ g.concat (g.grade x) := by
  rw [← gap_eq_zero, ← g.gap_grade x (g.aligned_concat _), gap_eq_zero]
  exact g.le_grade_concat _

@[simp]
lemma concat_bot : g.concat ⊥ = ⊥ := by
  simpa using g.concat_grade g.aligned_bot

@[simp]
lemma concat_top : g.concat ⊤ = ⊤ := by
  simpa using g.concat_grade g.aligned_top

lemma len_concat (hu : g.Ordered u) : len (g.concat u) = len u := by
  rw [← g.len_grade, g.grade_concat hu]

lemma dist_concat (hu : g.Ordered u) (hv : g.Ordered v) :
    dist (g.concat u) (g.concat v) = dist u v := by
  rw [← g.dist_grade _ (g.aligned_concat v), g.grade_concat hu, g.grade_concat hv]

lemma isClosed_ordered : IsClosed {u | g.Ordered u} := by
  simp only [Ordered, Set.ofPred_forall, Set.ofPred_or]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_eq (WProd.uniformContinuous_apply i).continuous continuous_const).union
      (isClosed_eq (WProd.uniformContinuous_apply j).continuous continuous_const)

lemma Ordered.inf {g : Grading L} {u v : g.Gr}
    (hu : g.Ordered u) (hv : g.Ordered v) : g.Ordered (u ⊓ v) := by
  rw [← g.grade_concat hu, ← g.grade_concat hv, ← g.grade_inf _ (g.aligned_concat _)]
  exact g.ordered_grade ((g.aligned_concat _).inf (g.aligned_concat _))

lemma Ordered.sup {g : Grading L} {u v : g.Gr}
    (hu : g.Ordered u) (hv : g.Ordered v) : g.Ordered (u ⊔ v) := by
  rw [← g.grade_concat hu, ← g.grade_concat hv, ← g.grade_sup _ (g.aligned_concat _)]
  exact g.ordered_grade ((g.aligned_concat _).sup (g.aligned_concat _))

def orderedLattice : CompleteSublattice g.Gr :=
  .ofClosed {u | g.Ordered u} g.ordered_bot g.ordered_top
    (fun {_ _} => Ordered.sup) (fun {_ _} => Ordered.inf) g.isClosed_ordered

lemma mem_orderedLattice : u ∈ g.orderedLattice ↔ g.Ordered u := Iff.rfl

def alignedIso : RIso g.alignedLattice g.orderedLattice where
  toOrderIso := {
    toFun x := ⟨g.grade x, g.ordered_grade x.2⟩
    invFun y := ⟨g.concat y, g.aligned_concat _⟩
    left_inv x := Subtype.ext (g.concat_grade x.2)
    right_inv y := Subtype.ext (g.grade_concat y.2)
    map_rel_iff' := by
      intro x y
      change g.grade x ≤ g.grade y ↔ (x : L) ≤ y
      rw [← gap_eq_zero, g.gap_grade x y.2, gap_eq_zero]
  }
  len_eq x := g.len_grade _

def vertexLattice : CompleteSublattice L :=
  .ofClosed {x | g.Vertex x} g.vertex_bot g.vertex_top
    (by
      intro x y (hx : g.Vertex x) (hy : g.Vertex y)
      rcases hx.aligned.total hy with h|h
      · rwa [sup_eq_right.mpr h]
      · rwa [sup_eq_left.mpr h])
    (by
      intro x y (hx : g.Vertex x) (hy : g.Vertex y)
      rcases hx.aligned.total hy with h|h
      · rwa [inf_eq_left.mpr h]
      · rwa [inf_eq_right.mpr h])
    g.finite_vertex.isClosed

lemma mem_vertexLattice : x ∈ g.vertexLattice ↔ g.Vertex x := Iff.rfl

lemma isChain_vertex : IsChain (· ≤ ·) {x | g.Vertex x} :=
  fun _ (hx : g.Vertex _) _ hy _ => hx.aligned.total hy

/-! ## Basic constructors -/

/-- The one-step grading. -/
def single (L : Type*) [RankLat L] : Grading L where
  I := Unit
  lo _ := ⊥
  hi _ := ⊤
  le _ := bot_le
  before := by simp
  tele _ := by simp

instance : Unique (single L).I := inferInstanceAs (Unique Unit)

lemma aligned_single (x : L) : (single L).Aligned x :=
  fun _ => .inl le_top

lemma ordered_single (u : (single L).Gr) : (single L).Ordered u := by
  intro i j h
  exact (h.ne (Subsingleton.elim _ _)).elim

def singleIso (L : Type*) [RankLat L] : RIso L (single L).Gr where
  toOrderIso := {
    toFun := (single L).grade
    invFun := (single L).concat
    left_inv x := (single L).concat_grade (aligned_single x)
    right_inv y := (single L).grade_concat (ordered_single y)
    map_rel_iff' := by
      intro x y
      change (single L).grade x ≤ (single L).grade y ↔ _
      rw [← gap_eq_zero, (single L).gap_grade x (aligned_single y), gap_eq_zero]
  }
  len_eq := (single L).len_grade

lemma singleIso_apply (x : L) : singleIso L x = (single L).grade x := rfl

lemma singleIso_symm_apply (u : (single L).Gr) : (singleIso L).symm u = (single L).concat u :=
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma coe_grade_single (x : L) (i : (single L).I) : ((single L).grade x i : L) = x := by
  simp [grade_apply, single]

lemma concat_single (u : (single L).Gr) : (single L).concat u = (u () : L) := by
  rw [← coe_grade_single ((single L).concat u) (), (single L).grade_concat (ordered_single u)]

variable {n : ℕ}

/-- Grading given all vertices. -/
def ofVertices (c : Fin (n+1) → L) (hc : Monotone c)
    (h₀ : c 0 = ⊥) (h₁ : c (Fin.last n) = ⊤) : Grading L where
  I := Fin n
  lo i := c i.castSucc
  hi i := c i.succ
  le := Fin.monotone_iff_le_succ.mp hc
  before := fun {_ _} h => hc h
  tele f := by
    have h := (Fin.sum_univ_succ (fun i => f (c i))).symm.trans
      (Fin.sum_univ_castSucc _)
    rw [h₀, h₁] at h
    rw [Finset.sum_sub_distrib]
    linarith

lemma vertex_ofVertices (c : Fin (n+1) → L) (hc : Monotone c)
    (h₀ : c 0 = ⊥) (h₁ : c (Fin.last n) = ⊤) :
    (ofVertices c hc h₀ h₁).Vertex x ↔ x ∈ Set.range c := by
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨_, h₀⟩
    · exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact .inl h₀
    | succ i => exact .inr ⟨i, rfl⟩

/-- Grading given vertices, padding by bottom and top. -/
def ofFin (c : Fin n → L) (hc : Monotone c) : Grading L where
  I := Fin (n+1)
  lo := Fin.cons ⊥ c
  hi := Fin.snoc c ⊤
  le i := by
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.cons_succ]
      generalize e : i.succ = j
      cases j using Fin.lastCases with
      | last => simp
      | cast j =>
        rw [Fin.snoc_castSucc]
        have h : i < j := (congrArg Fin.val e).le
        exact hc h.le
  before := by
    intro i j h
    cases i using Fin.lastCases with
    | last => exact (h.not_ge (Fin.le_last _)).elim
    | cast i =>
      cases j using Fin.cases with
      | zero => exact (h.not_ge (Fin.zero_le _)).elim
      | succ j =>
        rw [Fin.snoc_castSucc, Fin.cons_succ]
        exact hc (Nat.le_of_lt_succ h)
  tele f := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := n)]
    simp
    ring

variable (c : Fin n → L) (hc : Monotone c)

@[simp]
lemma ofFin_lo_zero : (ofFin c hc).lo (0 : Fin (n+1)) = ⊥ := by
  simp [ofFin]

@[simp]
lemma ofFin_lo_succ (i : Fin n) : (ofFin c hc).lo i.succ = c i := by
  simp [ofFin]

@[simp]
lemma ofFin_hi_last : (ofFin c hc).hi (Fin.last n) = ⊤ := by
  simp [ofFin]

@[simp]
lemma ofFin_hi_castSucc (i : Fin n) : (ofFin c hc).hi i.castSucc = c i := by
  simp [ofFin]

lemma vertex_ofFin : (ofFin c hc).Vertex x ↔ x = ⊥ ∨ x = ⊤ ∨ x ∈ Set.range c := by
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact .inl rfl
    change Fin (n+1) at i
    cases i using Fin.lastCases <;> simp
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact vertex_bot _
    · exact vertex_top _
    · exact .inr ⟨i.castSucc, (ofFin_hi_castSucc c hc i).symm⟩

end Grading

end OAI.NumberTheory.BSD
