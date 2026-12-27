module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Basic

/-!
# Positive-budget Dynkin diagrams

Only classifies as far as needed: paths (type A), local motifs giving signed axes,
or the five exceptional diagrams.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

structure Diagram (J : Type*) [Fintype J] where
  edge : J → J → ℕ
  sym : ∀ ⦃x y⦄, 0 < edge x y → 0 < edge y x
  conn : ∀ P : J → Prop, (∃ x, P x) →
    (∀ x y, P x → 0 < edge x y → P y) → ∀ x, P x
  loop : ∀ x, edge x x = 0
  d : J → ℝ
  pos : ∀ x, 0 < d x
  budget : ∀ x, ∑ y, edge x y * d y < 2 * d x

namespace Diagram

open Finset

variable {J : Type*} [Fintype J] (D : Diagram J)
variable {x y z : J}

def Leaf (x y : J) : Prop := ∀ z, 0 < D.edge x z → z = y

def Simple : Prop := ∀ x y, D.edge x y ≤ 1

/-- Degree ≤2, simply laced. -/
def Path : Prop := D.Simple ∧ ∀ x, ∑ y, D.edge x y ≤ 2

/-- A terminal double edge. -/
def Double : Prop :=
  ∃ x y, D.edge x y = 2 ∧ D.edge y x = 1 ∧ (D.Leaf x y ∨ D.Leaf y x)

/-- Simply laced with two leaves at a vertex. -/
def Fork : Prop :=
  D.Simple ∧ ∃ x y z, y ≠ z ∧ 0 < D.edge x y ∧ 0 < D.edge x z ∧ D.Leaf y x ∧ D.Leaf z x

def ExRank (n : ℕ) : Prop := n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8

def Special : Prop :=
  ∃ n, ExRank n ∧ ∃ a : Fin n → J, Function.Bijective a ∧
    ∀ i j, D.edge (a i) (a j) = excEdge n i j

/-! ### Certifying the exceptional shapes by neighbor lists -/

def row (x : J) (f : ℕ → J → ℕ) : ℕ :=
  ∑ y, if 0 < D.edge x y then f (D.edge x y) y else 0

lemma exc_sym {n : ℕ} (hn : ExRank n) :
    ∀ i j : Fin n, 0 < excEdge n i j → 0 < excEdge n j i := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide

lemma exc_degree {n : ℕ} (hn : ExRank n) :
    ∃ i : Fin n, ∀ k : Fin n, ∑ j : Fin n, excEdge n k j = 3 ↔ k = i := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide

lemma special {n : ℕ} (a : Fin n → J) (hn : ExRank n)
    (h : ∀ i f, D.row (a i) f =
      ∑ j : Fin n, if 0 < excEdge n i j.val then f (excEdge n i j.val) (a j) else 0) : D.Special := by
  classical
  have count (i : Fin n) (y : J) :
      #{j : Fin n | 0 < excEdge n i j ∧ a j = y} =
        if 0 < D.edge (a i) y then 1 else 0 := by
    have e := h i (fun _ z => if z = y then 1 else 0)
    unfold row at e
    rw [sum_eq_single y (by intro z _ hz; simp [hz]) (by simp)] at e
    simpa [← ite_and] using e.symm
  have lift (i : Fin n) (y : J) (hy : 0 < D.edge (a i) y) :
      ∃! j : Fin n, 0 < excEdge n i j ∧ a j = y := by
    have e := count i y
    rw [_root_.ite_eq_left hy, card_eq_one] at e
    obtain ⟨j, e⟩ := e
    have eq (k : Fin n) : 0 < excEdge n i k ∧ a k = y ↔ k = j := by
      simpa using SetLike.ext_iff.mp e k
    exact ⟨j, (eq j).mpr rfl, fun k => (eq k).mp⟩
  have uniq : ∀ x : J, ∃! i, a i = x := by
    apply D.conn
    · obtain ⟨i, hi⟩ := exc_degree hn
      have E (k : Fin n) : ∑ j : Fin n, excEdge n k j = D.row (a k) (fun m _ => m) := by
        rw [h]
        exact sum_congr rfl (by intros; split <;> omega)
      refine ⟨a i, i, rfl, fun k (hk : a k = a i) => (hi k).mp ?_⟩
      rw [E, hk, ← E]
      exact (hi i).mpr rfl
    · rintro x y ⟨i, (rfl : a _ = _), hi⟩ hy
      obtain ⟨j, ⟨_, rfl⟩, hj⟩ := lift i y hy
      refine ⟨j, rfl, fun k (hk : a k = a j) => ?_⟩
      obtain ⟨l, ⟨hl, el⟩, _⟩ := lift k (a i) (by rw [hk]; exact D.sym hy)
      obtain rfl := hi _ el
      exact hj k ⟨exc_sym hn _ _ hl, hk⟩
  have inj : Function.Injective a := fun _ _ e => (uniq _).unique e rfl
  refine ⟨n, hn, a, ⟨inj, fun x => (uniq x).exists⟩, fun i j => ?_⟩
  have e := h i (fun m z => if z = a j then m else 0)
  unfold row at e
  rw [sum_eq_single (a j) (by intro z _ hz; simp [hz]) (by simp),
    sum_eq_single j (by intro k _ hk; simp [inj.ne hk]) (by simp)] at e
  simp only [↓reduceIte] at e
  split_ifs at e <;> omega

/-! ### Local consequences of the budget -/

lemma subcost (x : J) (s : Finset J) :
    ∑ y ∈ s, D.edge x y * D.d y < 2 * D.d x :=
  lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (D.pos y).le)) (D.budget _)

lemma step (x y : J) : D.edge x y * D.d y < 2 * D.d x := by
  simpa using D.subcost x {y}

lemma cost (k : ℕ) (h : k ≤ D.edge x y) :
    (k : ℝ) * D.d y ≤ D.edge x y * D.d y :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (D.pos y).le

lemma cost_one (h : 0 < D.edge x y) : D.d y ≤ D.edge x y * D.d y := by
  simpa using D.cost 1 h

lemma half (h : 0 < D.edge x y) : D.d x < 2 * D.d y := by
  simpa using lt_of_le_of_lt (D.cost 1 (D.sym h)) (D.step _ _)

lemma exhausted (s : Finset J)
    (h : 3 * D.d x ≤ 2 * ∑ y ∈ s, D.edge x y * D.d y)
    (z : J) (hz : 0 < D.edge x z) : z ∈ s := by
  classical
  by_contra hn
  have q := D.subcost x (insert z s)
  rw [sum_insert hn] at q
  linarith only [q, h, D.cost_one hz, D.half hz]

lemma row_of (s : Finset J) (h : ∀ z, 0 < D.edge x z → z ∈ s) (f : ℕ → J → ℕ) :
    D.row x f = ∑ y ∈ s, if 0 < D.edge x y then f (D.edge x y) y else 0 :=
  (sum_subset (subset_univ _) (fun z _ hz => _root_.ite_eq_right (mt (h z) hz))).symm

lemma row_leaf {k : ℕ} (h : D.Leaf x y) (e : D.edge x y = k) (hk : 0 < k)
    (f : ℕ → J → ℕ) : D.row x f = f k y := by
  rw [D.row_of {y} (fun z hz => mem_singleton.mpr (h z hz))]
  simp [e, hk]

lemma leaf {k : ℕ} (e : D.edge x y = k)
    (h : 3 * D.d x ≤ 2 * (k * D.d y)) : D.Leaf x y := by
  intro z hz
  exact mem_singleton.mp (D.exhausted {y} (by simpa [e]) z hz)

lemma leaf_one (e : D.edge x y = 1) (h : 3 * D.d x ≤ 2 * D.d y) : D.Leaf x y :=
  D.leaf e (by simpa)

lemma no_heavy (h : 0 < D.edge x y) (h' : D.d x ≤ D.d y) : D.edge x y = 1 := by
  by_contra hn
  have h'' := lt_of_le_of_lt (D.cost 2 (by omega)) (D.step x y)
  norm_num at h''
  linarith

lemma grow {k : ℕ} (h : ¬ D.Leaf x y) (e : D.edge x y = k) (hk : 0 < k)
    (hcost : D.d x ≤ k * D.d y) :
    ∃ z, D.edge z x = 1 ∧
      D.d x < 2 * D.d z ∧ k * D.d y + D.d z < 2 * D.d x ∧
      ∀ f, D.row x f = f k y + f 1 z := by
  classical
  unfold Leaf at h
  push Not at h
  obtain ⟨z, hz, ne⟩ := h
  have q : k * D.d y + D.edge x z * D.d z < 2 * D.d x := by
    simpa [ne.symm, e] using D.subcost x {y, z}
  have c := D.cost_one hz
  have t := D.half hz
  refine ⟨z, D.no_heavy (D.sym hz) (by linarith), t, by linarith, fun f => ?_⟩
  have ez : D.edge x z = 1 := by
    by_contra hn
    have g : 2 * D.d z ≤ D.edge x z * D.d z := by
      simpa using D.cost (x := x) (y := z) 2 (by omega)
    linarith
  rw [D.row_of {y, z} (D.exhausted _ _)]
  · simp [ne.symm, e, ez, hk]
  · rw [sum_insert (by simp [ne.symm]), sum_singleton, e]
    linarith

lemma grow_one (h : ¬ D.Leaf x y) (e : D.edge x y = 1) (hcost : D.d x ≤ D.d y) :
    ∃ z, D.edge z x = 1 ∧
      D.d x < 2 * D.d z ∧ D.d y + D.d z < 2 * D.d x ∧
      ∀ f, D.row x f = f 1 y + f 1 z := by
  simpa using D.grow h e (by decide) (by simpa)

/-! ### Multiple edges -/

-- A computational form of a sum over the neighbors among finitely many vertices.
lemma scan {n : ℕ} (w f : Fin n → ℕ) :
    (∑ j, if 0 < w j then f j else 0) =
    Fin.foldr n (fun j t => if 0 < w j then f j + t else t) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.foldr_succ, ih (fun j => w j.succ) (fun j => f j.succ)]
    split <;> simp

lemma multiple (hn : ¬ D.Double) (hm : 2 ≤ D.edge x y) : D.Special := by
  have h : 0 < D.edge x y := by omega
  have t := D.half h
  have c := D.step x y
  have less : D.d y < D.d x := by
    have q := lt_of_le_of_lt (D.cost 2 hm) c
    norm_num at q
    linarith
  have e' := D.no_heavy (D.sym h) less.le
  have cap : D.edge x y < 4 := by
    by_contra! hc
    have q := lt_of_le_of_lt (D.cost 4 hc) c
    norm_num at q
    linarith
  rcases show D.edge x y = 3 ∨ D.edge x y = 2 from by omega with e | e
  · rw [e] at c
    norm_num at c
    have rx := D.row_leaf (D.leaf e (by push_cast; linarith)) e (by decide)
    have ry := D.row_leaf (D.leaf_one e' (by linarith)) e' (by decide)
    apply D.special ![x, y] (Or.inl rfl)
    intro i f
    rw [scan]
    fin_cases i
    · exact rx f
    · exact ry f
  · have hnl : ¬ (D.Leaf x y ∨ D.Leaf y x) := fun hl => hn ⟨x, y, e, e', hl⟩
    obtain ⟨nx, ny⟩ := not_or.mp hnl
    obtain ⟨w, ew, tw, cw, rx⟩ := D.grow nx e (by decide) (by push_cast; exact t.le)
    push_cast at cw
    obtain ⟨z, ez, tz, cz, ry⟩ := D.grow_one ny e' less.le
    have rw' := D.row_leaf (D.leaf_one ew (by linarith)) ew (by decide)
    have rz := D.row_leaf (D.leaf_one ez (by linarith)) ez (by decide)
    apply D.special ![w, x, y, z] (Or.inr <| Or.inl rfl)
    intro i f
    rw [scan]
    fin_cases i
    · exact rw' f
    · exact (rx f).trans (add_comm _ _)
    · exact ry f
    · exact rz f

/-! ### Simply laced branch -/

lemma arm {u b x a c v : J}
    (ru : ∀ f, D.row u f = f 1 b)
    (rb : ∀ f, D.row b f = f 1 x + f 1 u)
    (rx : ∀ f, D.row x f = f 1 b + (f 1 c + f 1 a))
    (ra : ∀ f, D.row a f = f 1 x)
    (rc : ∀ f, D.row c f = f 1 x + f 1 v)
    (ev : D.edge v c = 1) (hv : 5 * D.d v < 4 * D.d c) : D.Special := by
  by_cases h : D.Leaf v c
  · have rv₀ := D.row_leaf h ev (by decide)
    apply D.special ![u, b, x, c, v, a] (by unfold ExRank; decide)
    intro i f
    rw [scan]
    fin_cases i
    · exact ru f
    · exact (rb f).trans (add_comm _ _)
    · exact rx f
    · exact rc f
    · exact rv₀ f
    · exact ra f
  obtain ⟨w, ew, _, cw, rv₀⟩ := D.grow_one h ev (by linarith [D.pos c])
  by_cases h : D.Leaf w v
  · have rw₀ := D.row_leaf h ew (by decide)
    apply D.special ![u, b, x, c, v, w, a] (by unfold ExRank; decide)
    intro i f
    rw [scan]
    fin_cases i
    · exact ru f
    · exact (rb f).trans (add_comm _ _)
    · exact rx f
    · exact rc f
    · exact rv₀ f
    · exact rw₀ f
    · exact ra f
  obtain ⟨r, er, _, cr, rw₀⟩ := D.grow_one h ew (by linarith [D.pos c])
  have rr₀ := D.row_leaf (D.leaf_one er (by linarith)) er (by decide)
  apply D.special ![u, b, x, c, v, w, r, a] (by unfold ExRank; decide)
  intro i f
  rw [scan]
  fin_cases i
  · exact ru f
  · exact (rb f).trans (add_comm _ _)
  · exact rx f
  · exact rc f
  · exact rv₀ f
  · exact rw₀ f
  · exact rr₀ f
  · exact ra f

lemma branch {a b c : J} (hs : D.Simple) (hn : ¬ D.Fork)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (dab : D.d a ≤ D.d b) (dbc : D.d b ≤ D.d c)
    (ea : D.edge x a = 1) (eb : D.edge x b = 1) (ec : D.edge x c = 1) :
    D.Special := by
  classical
  have ha : 0 < D.edge x a := by omega
  have hb : 0 < D.edge x b := by omega
  have hc : 0 < D.edge x c := by omega
  have ta := D.half ha
  have q : D.d a + D.d b + D.d c < 2 * D.d x := by
    simpa [ab, ac, bc, ea, eb, ec, add_assoc] using D.subcost x {a, b, c}
  have ax := le_antisymm (hs a x) (D.sym ha)
  have la := D.leaf_one ax (by linarith)
  have lb : ¬ D.Leaf b x := fun l => hn ⟨hs, x, a, b, ab, ha, hb, la, l⟩
  have lc : ¬ D.Leaf c x := fun l => hn ⟨hs, x, a, c, ac, ha, hc, la, l⟩
  obtain ⟨u, eu, tu, cu, rb⟩ := D.grow_one lb (le_antisymm (hs b x) (D.sym hb))
    (by linarith [D.pos x])
  obtain ⟨v, ev, _, cv, rc⟩ := D.grow_one lc (le_antisymm (hs c x) (D.sym hc)) (by linarith)
  have ra := D.row_leaf la ax (by decide)
  have ru := D.row_leaf (D.leaf_one eu (by linarith)) eu (by decide)
  refine D.arm ru rb ?_ ra rc ev (by linarith)
  intro f
  rw [D.row_of {a, b, c} (D.exhausted _ _)]
  · simp [ab, ac, bc, ea, eb, ec]
    ac_rfl
  · simp [ab, ac, bc, ea, eb, ec]
    linarith

theorem classify : D.Path ∨ D.Double ∨ D.Fork ∨ D.Special := by
  classical
  by_cases hd : D.Double
  · exact .inr (.inl hd)
  by_cases hf : D.Fork
  · exact .inr (.inr (.inl hf))
  by_cases hs : D.Simple
  swap
  · unfold Simple at hs
    push Not at hs
    obtain ⟨x, y, hm⟩ := hs
    exact .inr (.inr (.inr (D.multiple hd hm)))
  by_cases h : ∀ x, ∑ y, D.edge x y ≤ 2
  · exact .inl ⟨hs, h⟩
  right; right; right
  push Not at h
  obtain ⟨x, hx⟩ := h
  let s := Finset.univ.filter (fun y => D.edge x y = 1)
  have ht : 2 < s.card := by
    have : ∑ y, D.edge x y = ∑ y, if D.edge x y = 1 then 1 else 0 :=
      sum_congr rfl (by intro y _; have := hs x y; split <;> omega)
    rw [this] at hx
    simpa using hx
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image D.d (card_pos.mp (by omega))
  obtain ⟨b, hb, c, hc, bc⟩ : ∃ b ∈ s.erase a, ∃ c ∈ s.erase a, b ≠ c :=
    one_lt_card.mp (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨ba, hb⟩ := mem_erase.mp hb
  obtain ⟨ca, hc⟩ := mem_erase.mp hc
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  have ec := (mem_filter.mp hc).2
  rcases le_total (D.d b) (D.d c) with h | h
  · exact D.branch hs hf ba.symm ca.symm bc (hmin b hb) h ea eb ec
  · exact D.branch hs hf ca.symm ba.symm bc.symm (hmin c hc) h ea ec eb

end Diagram
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
