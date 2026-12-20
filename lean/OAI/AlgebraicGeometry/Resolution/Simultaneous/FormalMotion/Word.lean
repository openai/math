module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.PNat.Defs
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic

/-!
# Reduced words of motion indices

We index a composite Taylor coefficient by a sequence of pairs (letter, **positive**
order). Order zero acts by the identity, so can always be skipped; keeping only
positive orders means a degree cutoff makes for a finite set of indices.

Given a family `s` of formal motions, `w.taylor s` composes their coefficient
operators, with the rightmost one acting first. Repeated letters correspond
to distinct formal parameters. Adding the cost of the word to the value of
this coefficient gives `w.weightedValue`. Contractivity of the individual
motions bounds every such weighted value.

Use `nil`, `single i j`, `w.pre i j`, `w.post i j`, `u ++ w`, allowing order zero
(skipped automatically). Induct using `recPre` (cons) or `recPost` (snoc).
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

/-- A sequence of letters with positive orders. -/
@[ext] structure Word (ι : Type*) where
  toList : List (ι × ℕ+)
  deriving DecidableEq

namespace Word

variable {ι κ ρ Γ Δ : Type*}

/-- The empty sequence. -/
def nil : Word ι := ⟨[]⟩

instance : Inhabited (Word ι) := ⟨nil⟩

instance : Append (Word ι) := ⟨fun u v => ⟨u.toList ++ v.toList⟩⟩

/-- Use a letter once (drops it if order zero). -/
def single (i : ι) (j : ℕ) : Word ι := if h : 0 < j then ⟨[(i, ⟨j, h⟩)]⟩ else nil

/-- Prepend one letter (drops it if order zero). -/
def pre (i : ι) (j : ℕ) (w : Word ι) : Word ι := single i j ++ w

/-- Append one letter (drops it if order zero). -/
def post (w : Word ι) (i : ι) (j : ℕ) : Word ι := w ++ single i j

variable (i : ι) (j : ℕ) (u v w : Word ι)

@[simp] lemma toList_nil : (nil : Word ι).toList = [] := rfl
@[simp] lemma toList_append : (u ++ v).toList = u.toList ++ v.toList := rfl

lemma toList_single {j} (hj : 0 < j) : (single i j).toList = [(i, ⟨j, hj⟩)] := by
  simp [single, hj]

lemma toList_pre {j} (hj : 0 < j) : (w.pre i j).toList = (i, ⟨j, hj⟩) :: w.toList := by
  simp [pre, toList_single i hj]

lemma toList_post {j} (hj : 0 < j) :
    (w.post i j).toList = w.toList ++ [(i, ⟨j, hj⟩)] := by
  simp [post, toList_single i hj]

@[simp] lemma nil_append : nil ++ w = w := rfl
@[simp] lemma append_nil : w ++ nil = w := by ext; simp
lemma append_assoc : u ++ v ++ w = u ++ (v ++ w) := by ext; simp
@[simp] lemma single_zero : single i 0 = nil := rfl
@[simp] lemma pre_zero : w.pre i 0 = w := rfl
@[simp] lemma post_zero : w.post i 0 = w := append_nil _
@[simp] lemma pre_nil : nil.pre i j = single i j := append_nil _
@[simp] lemma post_nil : nil.post i j = single i j := rfl

/-- Induct by prepending letters of positive order. -/
@[elab_as_elim] def recPre {motive : Word ι → Sort*} (nil : motive nil)
    (pre : ∀ i j w, 0 < j → motive w → motive (w.pre i j)) (w : Word ι) : motive w := by
  cases w with
  | mk l =>
    induction l with
    | nil => exact nil
    | cons p l ih =>
      have h := pre p.1 p.2 ⟨l⟩ p.2.2 ih
      have e : Word.pre p.1 p.2 ⟨l⟩ = mk (p :: l) := Word.ext (toList_pre _ _ p.2.2)
      exact e ▸ h

/-- Induct by appending letters of positive order. -/
@[elab_as_elim] noncomputable def recPost {motive : Word ι → Sort*} (nil : motive nil)
    (post : ∀ w i j, 0 < j → motive w → motive (w.post i j)) (w : Word ι) : motive w := by
  cases w with
  | mk l =>
    induction l using List.reverseRecOn with
    | nil => exact nil
    | append_singleton l p ih =>
      have h := post ⟨l⟩ p.1 p.2 p.2.2 ih
      have e : Word.post ⟨l⟩ p.1 p.2 = mk (l ++ [p]) := Word.ext (toList_post _ _ p.2.2)
      exact e ▸ h

/-! ## Letters appearing -/

/-- Forget the orders. -/
def labels (w : Word ι) : List ι := w.toList.map Prod.fst

instance : Membership ι (Word ι) := ⟨fun w i => i ∈ w.labels⟩

lemma mem_def : i ∈ w ↔ i ∈ w.labels := Iff.rfl

@[simp] lemma labels_nil : (nil : Word ι).labels = [] := rfl
@[simp] lemma labels_append : (u ++ v).labels = u.labels ++ v.labels := List.map_append

lemma labels_single {j} (hj : 0 < j) : (single i j).labels = [i] := by
  simp [labels, toList_single i hj]

@[simp] lemma notMem_nil : i ∉ (nil : Word ι) := List.not_mem_nil
@[simp] lemma mem_append : i ∈ u ++ v ↔ i ∈ u ∨ i ∈ v := by
  simp [mem_def]

@[simp] lemma mem_single (i' : ι) : i' ∈ single i j ↔ 0 < j ∧ i' = i := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  simp [mem_def, labels_single i h, h]

@[simp] lemma mem_pre (i' : ι) : i' ∈ w.pre i j ↔ (0 < j ∧ i' = i) ∨ i' ∈ w := by
  simp [pre]

@[simp] lemma mem_post (i' : ι) : i' ∈ w.post i j ↔ i' ∈ w ∨ (0 < j ∧ i' = i) := by
  simp [post]

/-! ## Cost and degree -/

/-- Word cost, the sum of letter costs with multiplicity their orders. -/
def cost [AddCommMonoid Γ] (w : Word ι) (c : ι → Γ) : Γ :=
  (w.toList.map (fun p => (p.2 : ℕ) • c p.1)).sum

section
variable [AddCommMonoid Γ] (c c' : ι → Γ)

@[simp] lemma cost_nil : nil.cost c = 0 := rfl
@[simp] lemma cost_append : (u ++ v).cost c = u.cost c + v.cost c := by simp [cost]

@[simp] lemma cost_single : (single i j).cost c = j • c i := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  simp [cost, toList_single i h]

@[simp] lemma cost_pre : (w.pre i j).cost c = j • c i + w.cost c := by simp [pre]
@[simp] lemma cost_post : (w.post i j).cost c = w.cost c + j • c i := by simp [post]

lemma cost_add : w.cost (fun i => c i + c' i) = w.cost c + w.cost c' := by
  induction w using recPre with
  | nil => simp
  | pre i j w _ ih =>
    rw [cost_pre, cost_pre, cost_pre, ih, nsmul_add, add_add_add_comm]

lemma cost_map [AddCommMonoid Δ] {F : Type*} [FunLike F Γ Δ] [AddMonoidHomClass F Γ Δ]
    (f : F) : w.cost (fun i => f (c i)) = f (w.cost c) := by
  induction w using recPre <;> simp [*, map_nsmul]

lemma cost_congr {c c' : ι → Γ} (h : ∀ i ∈ w, c i = c' i) : w.cost c = w.cost c' := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [cost_pre, cost_pre, h i (by simp [hj]), ih]
    exact fun k hk => h k (by simp [hk])

variable [Preorder Γ] [IsOrderedAddMonoid Γ]

lemma cost_le_cost {c c' : ι → Γ} (h : ∀ i ∈ w, c i ≤ c' i) : w.cost c ≤ w.cost c' := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [cost_pre, cost_pre]
    exact add_le_add (nsmul_le_nsmul_right (h i (by simp [hj])) j)
      (ih fun k hk => h k (by simp [hk]))

lemma cost_mono {c c' : ι → Γ} (h : ∀ i, c i ≤ c' i) : w.cost c ≤ w.cost c' :=
  w.cost_le_cost (fun i _ => h i)

end

lemma cost_sub [AddCommGroup Γ] (c c' : ι → Γ) :
    w.cost (fun i => c i - c' i) = w.cost c - w.cost c' := by
  apply eq_sub_of_add_eq
  rw [← cost_add]
  simp

/-- Word degree, the sum of orders. -/
def degree (w : Word ι) : ℕ := w.cost fun _ => 1

@[simp] lemma degree_nil : (nil : Word ι).degree = 0 := rfl
@[simp] lemma degree_append : (u ++ v).degree = u.degree + v.degree := cost_append ..
@[simp] lemma degree_single : (single i j).degree = j := by simp [degree]
@[simp] lemma degree_pre : (w.pre i j).degree = j + w.degree := by simp [pre]
@[simp] lemma degree_post : (w.post i j).degree = w.degree + j := by simp [post]

@[simp] lemma degree_eq_zero : w.degree = 0 ↔ w = nil := by
  constructor
  · induction w using recPre with
    | nil => simp
    | pre i j w hj => simp [hj.ne']
  · rintro rfl; rfl

lemma degree_pos : 0 < w.degree ↔ w ≠ nil := Nat.pos_iff_ne_zero.trans (degree_eq_zero _).not

lemma cost_const [AddCommMonoid Γ] (b : Γ) : w.cost (fun _ => b) = w.degree • b := by
  induction w using recPre <;> simp [*, add_nsmul]

lemma cost_add_const [AddCommMonoid Γ] (c : ι → Γ) (b : Γ) :
    w.cost (fun i => c i + b) = w.cost c + w.degree • b := by rw [cost_add, cost_const]

lemma cost_sub_const [AddCommGroup Γ] (c : ι → Γ) (b : Γ) :
    w.cost (fun i => c i - b) = w.cost c - w.degree • b := by rw [cost_sub, cost_const]

/-- Over a finite alphabet there are only finitely many sequences of bounded degree. -/
lemma finite_degree_le [Finite ι] (d : ℕ) : Set.Finite {w : Word ι | w.degree ≤ d} := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (((Set.finite_univ.prod (Set.finite_le_nat (d + 1))).prod ih).image
      (fun t => t.2.pre t.1.1 t.1.2) |>.insert nil).subset ?_
    intro w
    induction w using recPre with
    | nil => simp
    | pre i j w hj =>
      intro h
      have h' : j + w.degree ≤ d + 1 := by simpa using h
      have hj' : j ≤ d + 1 := by omega
      have hw : w.degree ≤ d := by omega
      exact Set.mem_insert_of_mem _ ⟨((i, j), w), ⟨⟨Set.mem_univ _, hj'⟩, hw⟩, rfl⟩

/-! ## Length and counting letters -/

/-- Number of letters, ignoring orders. -/
def length (w : Word ι) : ℕ := w.toList.length

@[simp] lemma length_nil : (nil : Word ι).length = 0 := rfl
@[simp] lemma length_append : (u ++ v).length = u.length + v.length := by simp [length]

lemma length_single {j} (hj : 0 < j) : (single i j).length = 1 := by
  simp [length, toList_single i hj]

lemma length_pre {j} (hj : 0 < j) : (w.pre i j).length = w.length + 1 := by
  simp [pre, length_single i hj, add_comm]

lemma length_post {j} (hj : 0 < j) : (w.post i j).length = w.length + 1 := by
  simp [post, length_single i hj]

lemma length_le_degree : w.length ≤ w.degree := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [length_pre i w hj, degree_pre]
    omega

section

open scoped Classical

/-- Number of letters satisfying a predicate, ignoring orders. -/
noncomputable def countP (w : Word ι) (p : ι → Prop) : ℕ :=
  w.labels.countP (fun i => decide (p i))

/-- Total order of the letters satisfying a predicate. -/
noncomputable def degreeP (w : Word ι) (p : ι → Prop) : ℕ :=
  w.cost fun i => if p i then 1 else 0

variable (p : ι → Prop)

@[simp] lemma countP_nil : nil.countP p = 0 := rfl

@[simp] lemma countP_append : (u ++ v).countP p = u.countP p + v.countP p := by
  simp [countP]

@[simp] lemma countP_single :
    (single i j).countP p = if 0 < j ∧ p i then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  simp [countP, labels_single i h, h]

@[simp] lemma countP_pre :
    (w.pre i j).countP p = (if 0 < j ∧ p i then 1 else 0) + w.countP p := by
  simp [pre]

@[simp] lemma countP_post :
    (w.post i j).countP p = w.countP p + if 0 < j ∧ p i then 1 else 0 := by
  simp [post]

@[simp] lemma degreeP_nil : nil.degreeP p = 0 := rfl

@[simp] lemma degreeP_append :
    (u ++ v).degreeP p = u.degreeP p + v.degreeP p := cost_append ..

@[simp] lemma degreeP_single : (single i j).degreeP p = if p i then j else 0 := by
  by_cases h : p i <;> simp [degreeP, h]

@[simp] lemma degreeP_pre :
    (w.pre i j).degreeP p = (if p i then j else 0) + w.degreeP p := by
  simp [pre]

@[simp] lemma degreeP_post :
    (w.post i j).degreeP p = w.degreeP p + if p i then j else 0 := by
  simp [post]

lemma degreeP_le_degree : w.degreeP p ≤ w.degree :=
  w.cost_mono (fun i => by split <;> simp)

lemma countP_le_degreeP : w.countP p ≤ w.degreeP p := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [countP_pre, degreeP_pre]
    by_cases h : p i <;> simp [hj, h] <;> omega

lemma countP_pos : 0 < w.countP p ↔ ∃ i ∈ w, p i := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    by_cases h : p i <;> simp [hj, h, or_and_right, exists_or, ih]

lemma degreeP_pos : 0 < w.degreeP p ↔ ∃ i ∈ w, p i := by
  constructor
  · contrapose!
    intro h
    have he : w.degreeP p = w.cost (fun _ => 0) :=
      w.cost_congr (fun i hi => by simp [h i hi])
    simp [he, cost_const]
  · exact fun h => ((w.countP_pos p).mpr h).trans_le (w.countP_le_degreeP p)

/-- Cost for an increment applied just to certain letters, e.g. the new ones. -/
lemma cost_ite [AddCommMonoid Γ] [DecidablePred p] (b : Γ) :
    w.cost (fun i => if p i then b else 0) = w.degreeP p • b := by
  induction w using recPre with
  | nil => simp
  | pre i j w hj ih =>
    rw [cost_pre, degreeP_pre, ih, add_nsmul]
    by_cases h : p i <;> simp [h]

end

/-! ## Reindexing the alphabet -/

/-- Change the alphabet by mapping each letter, leaving the order positive. -/
def reindex (w : Word ι) (f : ι → κ) : Word κ :=
  ⟨w.toList.map fun p => (f p.1, p.2)⟩

variable (f : ι → κ)

@[simp] lemma reindex_nil : nil.reindex f = nil := rfl

@[simp] lemma reindex_append :
    (u ++ v).reindex f = u.reindex f ++ v.reindex f := Word.ext List.map_append

@[simp] lemma reindex_single : (single i j).reindex f = single (f i) j := by
  unfold single
  split <;> rfl

@[simp] lemma reindex_pre :
    (w.pre i j).reindex f = (w.reindex f).pre (f i) j := by simp [pre]

@[simp] lemma reindex_post :
    (w.post i j).reindex f = (w.reindex f).post (f i) j := by simp [post]

@[simp] lemma reindex_id : w.reindex id = w := by
  induction w using recPre <;> simp [*]

lemma reindex_reindex (g : κ → ρ) :
    (w.reindex f).reindex g = w.reindex (g ∘ f) := by
  induction w using recPre <;> simp [*]

@[simp] lemma labels_reindex : (w.reindex f).labels = w.labels.map f := by
  simp [labels, reindex, Function.comp_def]

lemma mem_reindex (k : κ) : k ∈ w.reindex f ↔ ∃ i ∈ w, f i = k := by simp [mem_def]

lemma cost_reindex [AddCommMonoid Γ] (c : κ → Γ) :
    (w.reindex f).cost c = w.cost (fun i => c (f i)) := by
  induction w using recPre <;> simp [*]

@[simp] lemma degree_reindex : (w.reindex f).degree = w.degree := cost_reindex ..

lemma exists_reindex {g : κ → ι} (h : ∀ i ∈ w, i ∈ Set.range g) :
    ∃ t : Word κ, t.reindex g = w := by
  induction w using recPre with
  | nil => exact ⟨nil, rfl⟩
  | pre i j w hj ih =>
    obtain ⟨i, rfl⟩ := h i (by simp [hj])
    obtain ⟨t, rfl⟩ := ih (fun k hk => h k (by simp [hk]))
    exact ⟨t.pre i j, reindex_pre ..⟩

end Word

/-! ## Word coefficients -/

namespace Word

noncomputable section

open OAI.RingTheory

variable {k K ι κ Γ Δ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

variable {A : Subalgebra k K}

/-- Compose Taylor coefficient operators. Rightmost acts first. -/
def taylor (w : Word ι) (s : ι → FormalMotion A) : K →ₗ[k] K :=
  w.toList.foldr (fun p d => ((s p.1).taylor p.2).comp d) LinearMap.id

variable (u v w : Word ι) (s : ι → FormalMotion A) (i : ι) (j : ℕ)

@[simp] lemma taylor_nil (x : K) : nil.taylor s x = x := rfl

@[simp] lemma taylor_pre (x : K) :
    (w.pre i j).taylor s x = (s i).taylor j (w.taylor s x) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  simp [taylor, toList_pre _ _ hj]

@[simp] lemma taylor_append (x : K) :
    (u ++ v).taylor s x = u.taylor s (v.taylor s x) := by
  induction u using recPre with
  | nil => rfl
  | pre i j u hj ih =>
    have e : u.pre i j ++ v = (u ++ v).pre i j := append_assoc _ _ _
    rw [e, taylor_pre, taylor_pre, ih]

@[simp] lemma taylor_single (x : K) :
    (single i j).taylor s x = (s i).taylor j x := by
  rw [← pre_nil, taylor_pre, taylor_nil]

@[simp] lemma taylor_post (x : K) :
    (w.post i j).taylor s x = w.taylor s ((s i).taylor j x) := by
  simp [post]

lemma taylor_reindex (g : ι → κ) (t : κ → FormalMotion A) (x : K) :
    (w.reindex g).taylor t x = w.taylor (fun i => t (g i)) x := by
  induction w using recPre <;> simp [*]

lemma taylor_mem {x : K} (hx : x ∈ A) : w.taylor s x ∈ A := by
  induction w using recPre with
  | nil => exact hx
  | pre i j w hj ih =>
    rw [taylor_pre]
    exact (s i).taylor_mem j ih

lemma taylor_algebraMap (hw : w ≠ nil) (a : k) : w.taylor s (algebraMap k K a) = 0 := by
  induction w using recPost with
  | nil => contradiction
  | post w i j hj => simp [FormalMotion.taylor_algebraMap, hj.ne']

lemma taylor_one (hw : w ≠ nil) : w.taylor s 1 = 0 := by
  simpa using taylor_algebraMap w s hw 1

/-- Contribution of a word coefficient to a Gauss maximum. -/
def weightedValue (w : Word ι) (s : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ)
    (x : K) : WithBot Γ :=
  m (w.taylor s x) + ↑(w.cost c)

variable (m : LogValuation K Γ) (c : ι → Γ)

@[simp] lemma weightedValue_nil (x : K) : nil.weightedValue s m c x = m x := by
  simp [weightedValue]

@[simp] lemma weightedValue_zero : w.weightedValue s m c 0 = ⊥ := by
  simp [weightedValue]

@[simp] lemma weightedValue_neg (x : K) : w.weightedValue s m c (-x) = w.weightedValue s m c x := by
  simp [weightedValue]

lemma weightedValue_append (x : K) :
    (u ++ v).weightedValue s m c x = u.weightedValue s m c (v.taylor s x) + ↑(v.cost c) := by
  simp [weightedValue, add_assoc]

@[simp] lemma weightedValue_single (x : K) :
    (single i j).weightedValue s m c x = m ((s i).taylor j x) + ↑(j • c i) := by
  simp [weightedValue]

lemma weightedValue_post (x : K) :
    (w.post i j).weightedValue s m c x = w.weightedValue s m c ((s i).taylor j x) + ↑(j • c i) := by
  simp [post, weightedValue_append]

lemma weightedValue_eq_bot_iff (x : K) :
    w.weightedValue s m c x = ⊥ ↔ w.taylor s x = 0 := by
  simp [weightedValue]

lemma weightedValue_eq_value {x : K} (hx : w.taylor s x ≠ 0) :
    w.weightedValue s m c x = ↑(m.value (w.taylor s x) + w.cost c) := by
  rw [weightedValue, m.eq_value hx, WithBot.coe_add]

lemma weightedValue_add (x y : K) :
    w.weightedValue s m c (x + y) ≤
      max (w.weightedValue s m c x) (w.weightedValue s m c y) := by
  unfold weightedValue
  rw [map_add, max_add_add_right]
  exact add_le_add (m.map_add _ _) le_rfl

lemma weightedValue_sub (x y : K) :
    w.weightedValue s m c (x - y) ≤
      max (w.weightedValue s m c x) (w.weightedValue s m c y) := by
  simpa [sub_eq_add_neg] using w.weightedValue_add s m c x (-y)

lemma weightedValue_add_cost (d : ι → Γ) (x : K) :
    w.weightedValue s m (fun i => c i + d i) x = w.weightedValue s m c x + ↑(w.cost d) := by
  rw [weightedValue, weightedValue, cost_add, WithBot.coe_add, add_assoc]

lemma weightedValue_add_const (b : Γ) (x : K) :
    w.weightedValue s m (fun i => c i + b) x = w.weightedValue s m c x + ↑(w.degree • b) := by
  rw [weightedValue_add_cost, cost_const]

lemma weightedValue_sub_cost_add (d : ι → Γ) (x : K) :
    w.weightedValue s m (fun i => c i - d i) x + ↑(w.cost d) = w.weightedValue s m c x := by
  rw [← weightedValue_add_cost]
  simp

lemma weightedValue_sub_const_add (b : Γ) (x : K) :
    w.weightedValue s m (fun i => c i - b) x + ↑(w.degree • b) = w.weightedValue s m c x := by
  rw [← cost_const, weightedValue_sub_cost_add]

lemma weightedValue_mono {c d : ι → Γ} (h : ∀ i, c i ≤ d i) (x : K) :
    w.weightedValue s m c x ≤ w.weightedValue s m d x :=
  add_le_add le_rfl (WithBot.coe_le_coe.mpr (w.cost_mono h))

lemma weightedValue_map (g : Γ →+o Δ) (x : K) :
    w.weightedValue s (m.map g) (fun i => g (c i)) x = WithBot.map g (w.weightedValue s m c x) := by
  rw [weightedValue, weightedValue, cost_map, WithBot.map_add, WithBot.map_coe, LogValuation.map_apply]

lemma weightedValue_reindex (g : ι → κ) (t : κ → FormalMotion A) (d : κ → Γ) (x : K) :
    (w.reindex g).weightedValue t m d x = w.weightedValue (fun i => t (g i)) m (fun i => d (g i)) x := by
  rw [weightedValue, weightedValue, taylor_reindex, cost_reindex]

/-! ## Contraction along words -/

variable {s m c}

lemma weightedValue_le_of_contractsOn (h : ∀ i ∈ w, (s i).Contracts m (c i)) (x : K) :
    w.weightedValue s m c x ≤ m x := by
  induction w using recPost generalizing x with
  | nil => simp
  | post w i j hj ih =>
    rw [weightedValue_post]
    exact le_trans
      (add_le_add (ih (fun a ha => h a (by simp [ha])) _) le_rfl)
      (h i (by simp [hj]) j x)

lemma weightedValue_le_of_contracts (h : ∀ i, (s i).Contracts m (c i)) (x : K) :
    w.weightedValue s m c x ≤ m x :=
  w.weightedValue_le_of_contractsOn (fun i _ => h i) x

/-- If all letters contract and one occurring letter contracts strictly,
its loss propagates to the whole word. -/
lemma weightedValue_lt_of_strict (h : ∀ i, (s i).Contracts m (c i)) {i : ι}
    (hi : i ∈ w) (hs : (s i).StrictlyContracts m (c i)) {x : K} (hx : x ≠ 0) :
    w.weightedValue s m c x < m x := by
  induction w using recPost generalizing x with
  | nil => simp at hi
  | post w a j hj ih =>
    rw [weightedValue_post]
    rw [mem_post] at hi
    rcases hi with hi | ⟨_, rfl⟩
    · by_cases h0 : (s a).taylor j x = 0
      · rw [h0, weightedValue_zero, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr (m.ne_bot hx)
      exact lt_of_lt_of_le (WithBot.add_lt_add_right WithBot.coe_ne_bot (ih hi h0)) (h a j x)
    · exact lt_of_le_of_lt (add_le_add (w.weightedValue_le_of_contracts h _) le_rfl) (hs j hj x hx)

end

end Word

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
