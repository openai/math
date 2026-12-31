module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Combinatorics for batch tensor presentations

Factor stable tuple reorder and lookup through comparisons/muxes on words.
We use Batcher bitonic merges, with a self-contained triangular wave argument:
a sublevel of a wave is one arc; projecting to half the circle and keeping
the lesser or greater key preserves this property. Output spec is just
range and monotonicity: this suffices when tie-breaking keys are included.
-/

@[expose] public section

namespace OAI.Geometry.Langlands.EF.Bitonic

variable {n : ℕ}

def offset (n a i : ℕ) := if a ≤ i then i - a else i + n - a

def Arc (p : Fin n → Prop) :=
  ∃ a l, a ≤ n ∧ l ≤ n ∧ ∀ i, p i ↔ offset n a i < l

theorem Arc.split {p : Fin (n+n) → Prop} (hp : Arc p)
    {lo hi : Fin n → Prop}
    (hl : ∀ i, lo i ↔ p (i.castAdd n) ∨ p (i.natAdd n))
    (hh : ∀ i, hi i ↔ p (i.castAdd n) ∧ p (i.natAdd n)) :
    Arc lo ∧ Arc hi ∧ (∀ i, hi i → ∀ j, lo j) := by
  obtain ⟨a, l, ha, hl', hp⟩ := hp
  let b := if a ≤ n then a else a-n
  have hb : b ≤ n := by unfold b; split <;> omega
  have both (i : Fin n) :
      (lo i ↔ offset n b i < min l n) ∧
      (hi i ↔ offset n b i < l-n) := by
    rw [hl, hh, hp, hp]
    simp only [Fin.val_castAdd, Fin.val_natAdd, offset, b]
    split_ifs <;> omega
  refine ⟨⟨b, _, hb, min_le_right _ _, fun i => (both i).1⟩,
    ⟨b, l-n, hb, by omega, fun i => (both i).2⟩, ?_⟩
  intro i hi j
  rw [(both i).2] at hi
  rw [(both j).1]
  unfold offset; split <;> omega

variable {α : Type} (k : α → ℕ)

def Wave (x : Fin n → α) := ∀ t, Arc (fun i => k (x i) ≤ t)

private theorem wave_append {l r : Fin n → α}
    (hl : Antitone (k ∘ l)) (hr : Monotone (k ∘ r)) :
    Wave k (Fin.append l r) := by
  intro t
  let a := (Finset.univ.filter fun i => t < k (l i)).card
  let b := (Finset.univ.filter fun i => k (r i) ≤ t).card
  have ha : a ≤ n := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hb : b ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨a, n+b-a, by omega, by omega, ?_⟩
  intro i
  beta_reduce
  induction i using Fin.addCases with
  | left j =>
      have : j.val < a ↔ t < k (l j) :=
        Tuple.lt_card_gt_iff_apply_gt_of_antitone (a := t) hl
      rw [Fin.append_left, Fin.val_castAdd, offset]
      split <;> omega
  | right j =>
      have : j.val < b ↔ k (r j) ≤ t :=
        Tuple.lt_card_le_iff_apply_le_of_monotone (a := t) hr
      rw [Fin.append_right, Fin.val_natAdd, offset]
      split <;> omega

theorem range_append {m} (l : Fin n → α) (r : Fin m → α) :
    Set.range (Fin.append l r) = Set.range l ∪ Set.range r := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact Or.inl ⟨_, rfl⟩
    | right j => rw [Fin.append_right]; exact Or.inr ⟨_, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, Fin.append_left _ _ _⟩
    · exact ⟨_, Fin.append_right _ _ _⟩

abbrev Vec (n : ℕ) (α : Type) := Fin n → α

def Good (x y : Vec n α) :=
  Set.range y = Set.range x ∧ Monotone (k ∘ y)

def comparePair (x y : α) := if k x ≤ k y then (x, y) else (y, x)

/-- One projection into low half and high half, then merge each half. -/
def splitStep (merge : Vec n α → Vec n α) (x : Vec (n+n) α) :=
  let p := fun i : Fin n => comparePair k (x (i.castAdd n)) (x (i.natAdd n))
  Fin.append (merge (fun i => (p i).1)) (merge (fun i => (p i).2))

def Merges (M : Vec n α → Vec n α) := ∀ x, Wave k x → Good k x (M x)

private theorem sorted_append {l r : Vec n α} (hl : Monotone (k ∘ l)) (hr : Monotone (k ∘ r))
    (gap : ∀ i j, k (l i) ≤ k (r j)) :
    Monotone (k ∘ Fin.append l r) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  · exact hl h
  · exact gap _ _
  · exfalso
    simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  · exact hr (Nat.le_of_add_le_add_left h)

theorem split_merges {M : Vec n α → Vec n α} (hm : Merges k M) :
    Merges k (splitStep k M) := by
  intro x hx
  let L (i : Fin n) := x (i.castAdd n)
  let R (i : Fin n) := x (i.natAdd n)
  let lo i := (comparePair k (L i) (R i)).1
  let hi i := (comparePair k (L i) (R i)).2
  have arcs (t : ℕ) := (hx t).split (lo := fun i => k (lo i) ≤ t)
      (hi := fun i => k (hi i) ≤ t)
      (by intro i; simp only [lo, L, R, comparePair]; split <;> simp only <;> omega)
      (by intro i; simp only [hi, L, R, comparePair]; split <;> simp only <;> omega)
  obtain ⟨el, ml⟩ := hm lo fun t => (arcs t).1
  obtain ⟨er, mr⟩ := hm hi fun t => (arcs t).2.1
  change Good _ _ (Fin.append (M lo) (M hi))
  constructor
  · have ex : Fin.append L R = x := Fin.append_castAdd_natAdd
    rw [range_append, el, er, ← ex, range_append]
    ext z
    simp only [Set.mem_union, Set.mem_range, ← exists_or]
    apply exists_congr
    intro i
    simp only [lo, hi, comparePair]; split <;> simp only [or_comm]
  · apply sorted_append k ml mr
    intro i j
    obtain ⟨u, hu⟩ : M lo i ∈ Set.range lo := el ▸ Set.mem_range_self _
    obtain ⟨v, hv⟩ : M hi j ∈ Set.range hi := er ▸ Set.mem_range_self _
    rw [← hu, ← hv]
    exact (arcs _).2.2 v le_rfl u

def Sorts (S : Vec n α → Vec n α) := ∀ x, Good k x (S x)

theorem singleton_sorts : Sorts (n := 1) k id :=
  fun _ => ⟨rfl, fun {i j} _ => Subsingleton.elim i j ▸ le_rfl⟩

def joinStep (M : Vec (n+n) α → Vec (n+n) α) (S : Vec n α → Vec n α)
    (x : Vec (n+n) α) :=
  let left := S (fun i => x (i.castAdd n))
  let right := S (fun i => x (i.natAdd n))
  M (Fin.append (fun i => left i.rev) right)

theorem join_sorts {M : Vec (n+n) α → Vec (n+n) α} (hm : Merges k M)
    {S : Vec n α → Vec n α} (hs : Sorts k S) :
    Sorts k (joinStep M S) := by
  intro x
  let l (i : Fin n) := x (i.castAdd n)
  let r (i : Fin n) := x (i.natAdd n)
  obtain ⟨el, ml⟩ := hs l
  obtain ⟨er, mr⟩ := hs r
  have anti : Antitone (k ∘ (S l ∘ Fin.revPerm)) :=
    fun _ _ h => ml (Fin.rev_le_rev.mpr h)
  obtain ⟨e, m⟩ := hm _ (wave_append k anti mr)
  refine ⟨e.trans ?_, m⟩
  have ex : Fin.append l r = x := Fin.append_castAdd_natAdd
  rw [range_append, Fin.revPerm.surjective.range_comp, el, er, ← range_append, ex]

theorem Good.unique {x y z : Vec n α} (hy : Good k x y)
    (hz : Set.range z = Set.range x) (hz' : StrictMono (k ∘ z)) : y = z := by
  choose f hf using show ∀ i, z i ∈ Set.range y from
    fun i => (hy.1.trans hz.symm).symm ▸ Set.mem_range_self _
  have hmono : StrictMono f := by
    intro i j hij
    apply lt_of_not_ge
    intro h
    have := hy.2 h
    simp only [Function.comp_apply, hf] at this
    exact (hz' hij).not_ge this
  funext i
  rw [← hf]
  congr
  exact (hmono.id_le i).antisymm (hmono.le_id i)

variable {w v : ℕ}

private theorem app (x : BitVec w) (y : BitVec v) :
    (x ++ y).toNat = x.toNat * 2^v + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem app_lt {x x' : BitVec w} {y y' : BitVec v}
    (h : x.toNat < x'.toNat ∨ x.toNat = x'.toNat ∧ y.toNat < y'.toNat) :
    (x ++ y).toNat < (x' ++ y').toNat := by
  rw [app, app]
  rcases h with h | ⟨h, hy⟩
  · calc
      _ < (x.toNat+1)*2^v := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left y.isLt _
      _ ≤ x'.toNat*2^v := Nat.mul_le_mul_right _ h
      _ ≤ _ := Nat.le_add_right _ _
  · rw [h]
    exact Nat.add_lt_add_left hy _

abbrev Rec (w : ℕ) (α : Type) := BitVec w × α

def val (x : Rec w α) := x.1.toNat

def stamp (v : ℕ) (keys : Fin n → BitVec w) (xs : Fin n → α) :
    Fin n → Rec (1+(w+v)) α :=
  fun i => (0#1 ++ (keys i ++ BitVec.ofNat v i), xs i)

def dummy (w v m : ℕ) (d : α) : Fin m → Rec (1+(w+v)) α :=
  fun i => (1#1 ++ (0#w ++ BitVec.ofNat v i), d)

private theorem ord {i j : Fin n} (h : n ≤ 2^v) (hij : i < j) :
    (BitVec.ofNat v i).toNat < (BitVec.ofNat v j).toNat := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i.isLt.trans_le h),
    Nat.mod_eq_of_lt (j.isLt.trans_le h)]
  exact hij

/-- Power-sized stable sorting restricts to arbitrary sizes via position keys. -/
theorem stable {m} (h : n+m ≤ 2^v) (keys : Fin n → BitVec w) (xs : Fin n → α) (d : α)
    {S : Vec (n+m) (Rec (1+(w+v)) α) → Vec (n+m) (Rec (1+(w+v)) α)}
    (hs : Sorts val S) (i : Fin n) :
    (S (Fin.append (stamp v keys xs) (dummy w v m d)) (i.castAdd m)).2 =
    xs (Tuple.sort (BitVec.toNat ∘ keys) i) := by
  let p := Tuple.sort (BitVec.toNat ∘ keys)
  have hy := hs (Fin.append (stamp v keys xs) (dummy w v m d))
  rw [Good.unique val (z := Fin.append (stamp v keys xs ∘ p) (dummy w v m d)) hy,
    Fin.append_left]
  · rfl
  · rw [range_append, range_append, p.surjective.range_comp]
  intro i j hij
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right, val, dummy, stamp]
  · rename_i i j
    change i < j at hij
    refine app_lt (Or.inr ⟨rfl, app_lt ?_⟩)
    have hp := Tuple.eq_sort_iff.mp (show p = _ from rfl)
    rcases (hp.1 hij.le).lt_or_eq with hh | hh
    · exact Or.inl hh
    · exact Or.inr ⟨hh, ord (by omega) (hp.2 _ _ hij hh)⟩
  · exact app_lt (Or.inl (by decide))
  · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
    omega
  · exact app_lt (Or.inr ⟨rfl, app_lt (Or.inr ⟨rfl,
      ord (by omega) (Nat.lt_of_add_lt_add_left hij)⟩)⟩)

def prev (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩

def lhs (x : Fin n → Rec w α) := fun i => (x i).2

def rhs (x : Fin n → Rec w α) :=
  fun i => bif (x i).1.ule (x (prev i)).1 then (x (prev i)).2 else (x i).2

theorem adjacent (x : Fin n → Rec w α) (h : Monotone (val ∘ x)) :
    lhs x = rhs x ↔ ∀ i j, val (x i) = val (x j) → (x i).2 = (x j).2 := by
  have p (i) : val (x (prev i)) ≤ val (x i) := h (Nat.sub_le _ _)
  have step (i) : lhs x i = rhs x i ↔
      (val (x i) = val (x (prev i)) → (x i).2 = (x (prev i)).2) := by
    simp only [lhs, rhs, Bool.cond_eq_ite, BitVec.ule_iff_le]
    change (_ = if val (x i) ≤ val (x (prev i)) then _ else _) ↔ _
    split
    · rename_i h
      simp only [h.antisymm (p i), true_implies]
    · rename_i h
      simp [Ne.symm (lt_of_not_ge h).ne]
  constructor
  · intro hx
    have lag (i) := (step i).mp (congrFun hx i)
    have ord (i j : Fin n) (hij : i ≤ j) (e : val (x i) = val (x j)) :
        (x i).2 = (x j).2 := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        rcases hij.eq_or_lt with rfl | lt
        · rfl
        have lt' : prev j < j := by simp only [Fin.lt_def, prev]; omega
        have le : i ≤ prev j := by simp only [Fin.le_def, prev]; omega
        have t := (h le).antisymm ((p j).trans e.ge)
        change val (x i) = _ at t
        exact (ih _ lt' le t).trans (lag j (e.symm.trans t)).symm
    intro i j e
    rcases le_total i j with hij | hij
    · exact ord i j hij e
    · exact (ord j i hij e.symm).symm
  · intro hx
    exact funext fun i => (step i).mpr (hx i _)

variable {ι β : Type}

def records (e : Fin n ≃ (α ⊕ ι)) (f : α → BitVec w)
    (mem : α → β) (idx : ι → α) (ys : ι → β) : Fin n → Rec w β :=
  fun i => Sum.elim (fun a => (f a, mem a)) (fun j => (f (idx j), ys j)) (e i)

noncomputable def byKey (x : Fin n → Rec w α) :=
  x ∘ Tuple.sort (val ∘ x)

/-- Lookup graph via equality: sort memory and queried record pairs together;
    adjacent equal-key pairs must have equal data. -/
theorem lookup (e : Fin n ≃ (α ⊕ ι)) {f : α → BitVec w} (hf : Function.Injective f)
    (mem : α → β) (idx : ι → α) (ys : ι → β) :
    let x := byKey (records e f mem idx ys)
    lhs x = rhs x ↔ mem ∘ idx = ys := by
  let s := records e f mem idx ys
  let g := (Tuple.sort (val ∘ s)).trans e
  let c := Sum.elim (fun a => (f a, mem a)) (fun j => (f (idx j), ys j))
  refine (adjacent (byKey s) (Tuple.monotone_sort (val ∘ s))).trans ?_
  change (∀ i j, val (c (g i)) = val (c (g j)) → (c (g i)).2 = (c (g j)).2) ↔ _
  constructor
  · intro h
    funext i
    obtain ⟨a, ha⟩ := g.surjective (.inl (idx i))
    obtain ⟨b, hb⟩ := g.surjective (.inr i)
    specialize h a b
    rw [ha, hb] at h
    exact h rfl
  · rintro rfl i j
    cases g i <;> cases g j <;> simp only [c, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, val] <;>
      exact fun h => congrArg mem (hf (BitVec.eq_of_toNat_eq h))

end OAI.Geometry.Langlands.EF.Bitonic
