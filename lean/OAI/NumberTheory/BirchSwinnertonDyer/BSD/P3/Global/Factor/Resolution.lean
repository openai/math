module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Rect


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor

open SharedCat

universe r
variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {S : Series σ} {a b c : Block I}

open Matrix MulOpposite
variable {s t u p : Set I} {i k : ℤ}

section
variable (S a)

abbrev Row := ∀ i, S.col a i → R

/-- Potential generators; supply enough to index by any row and
any finite vector on them. -/
inductive Key : Type r where
  | node (w : ℤ) (y : Row S a) (n : ℕ) (f : Fin n → Key) (r : Fin n → R)

abbrev RoomSpace := Row S a × (Key S a →₀ R)

end

namespace Key

def wt : Key S a → ℤ | node w .. => w

def target : Key S a → RoomSpace S a
  | node _ y _ f r => (y, ∑ i, Finsupp.single (f i) (r i))

lemma enough (k : ℤ) (x : RoomSpace S a) :
    ∃ h : Key S a, h.wt = k ∧ h.target = x := by
  let e := (Fintype.equivFin x.2.support).symm
  refine ⟨node k x.1 _ (fun i => e i) (fun i => x.2 (e i)), rfl,
    Prod.ext rfl ?_⟩
  refine (e.sum_comp (fun h => Finsupp.single h.val (x.2 h))).trans ?_
  exact (Finset.sum_attach _ (fun h => Finsupp.single h (x.2 h))).trans x.2.sum_single

def atPair (k : ℤ) (x : RoomSpace S a) := (enough k x).choose

end Key

def preRow : Row S a →+ Row S a where
  toFun y i := y (i+1) ᵥ* S.md a i (i+1)
  map_zero' := funext fun _ => zero_vecMul _
  map_add' _ _ := funext fun _ => add_vecMul ..

lemma preRow_eq (y : Row S a) (i j : ℤ) (h : i+1=j) :
    preRow y i = y j ᵥ* S.md a i j := by
  subst j; rfl

/-- Cone differential `v(y, z) = (∂y + e z, −D z)`. Here `∂` is
precomposition on rows. Each key's target gives its column of the
evaluation matrix `e` and of the negative resolution differential `−D`. -/
def v : RoomSpace S a →+ RoomSpace S a :=
  let d := Finsupp.liftAddHom fun h : Key S a =>
    { toFun := fun r => op r • h.target
      map_zero' := by simp
      map_add' := by simp [add_smul] }
  (preRow.prod 0).coprod d

lemma v_eq (x : RoomSpace S a) :
    v x = (preRow x.1,0) + ∑ h ∈ x.2.support, op (x.2 h) • h.target :=
  rfl

lemma v_row (y : Row S a) : v (y,0) = (preRow y,0) := by
  simp [v_eq]

lemma v_single (h : Key S a) (r : R) :
    v (0,Finsupp.single h r) = op r • h.target := by
  simp [v]

lemma v_right (hd : Disjoint t a.s) {r : R} (hr : r ∈ σ.R t)
    (x : RoomSpace S a) : v (op r • x) = op r • v x := by
  rw [v_eq,v_eq,smul_add,Finset.smul_sum]
  apply congrArg₂
  · simp only [Prod.smul_fst,Prod.smul_mk,smul_zero,Prod.mk.injEq,and_true]
    funext i j
    rw [Pi.smul_apply, Pi.smul_apply, op_smul_eq_mul,
      preRow_eq _ i _ rfl, preRow_eq _ i _ rfl]
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ =>
      (σ.commute hd hr (S.md_supp a _ _ k j)).right_comm _
  · change (op r • x.2).sum (fun h c => op c • h.target) = _
    rw [Finsupp.sum_smul_index' (by simp)]
    simp [Finsupp.sum,mul_smul]

structure Bounds (t : Set I) (k : ℤ) (x : RoomSpace S a) : Prop where
  y (i j) : x.1 i j ∈ σ.R (a.s ∪ t)
  z (h) : x.2 h ∈ σ.R t
  row {i : ℤ} : i ≠ k → x.1 i = 0
  key {h} : x.2 h ≠ 0 → h.wt + 1 = k

variable {x x' : RoomSpace S a}

lemma Bounds.mono (hx : Bounds s k x) (le : s ⊆ t) : Bounds t k x :=
  ⟨fun _ _ => σ.mono (Set.union_subset_union_right _ le) (hx.y ..),
    fun _ => σ.mono le (hx.z _), hx.row, hx.key⟩

lemma Bounds.flip (hx : Bounds t k x) (hd : Disjoint s (a.s ∪ t))
    {r} (hr : r ∈ σ.R s) : r • x = op r • x := by
  apply Prod.ext
  · exact funext fun i => funext fun j => (σ.commute hd hr (hx.y i j)).eq
  · exact Finsupp.ext fun h =>
      (σ.commute (hd.mono_right Set.subset_union_right) hr (hx.z h)).eq

/-- Valid generators over past support p. Exactly one per eligible pair. -/
inductive Valid (p : Set I) : Key S a → Prop where
  | mk {h} (nonempty : p.Nonempty) (wt : 0 ≤ h.wt)
      (bound : Bounds p h.wt h.target)
      (cycle : v h.target = 0)
      (canonical : h = Key.atPair h.wt h.target)
      (below : ∀ l, h.target.2 l ≠ 0 → Valid p l) : Valid p h

/-- Terms of the obstruction complex. Free part on valid generators. -/
structure Room (p u : Set I) (k : ℤ) (x : RoomSpace S a) : Prop
    extends Bounds u k x where
  valid {h} : x.2 h ≠ 0 → Valid p h

namespace Valid

variable {h : Key S a}

lemma nonempty : Valid p h → p.Nonempty | mk ne .. => ne
lemma wt : Valid p h → 0 ≤ h.wt | mk _ w .. => w
lemma cycle : Valid p h → v h.target = 0 | mk _ _ _ e .. => e

lemma room : Valid p h → Room p p h.wt h.target
  | mk _ _ b _ _ below => ⟨b,below _⟩

lemma mono (v : Valid p h) (le : p ⊆ t) : Valid t h := by
  induction v with
  | mk ne w b e c _ ih => exact mk (ne.mono le) w (b.mono le) e c ih

end Valid

namespace Room

lemma mono (hx : Room p u k x) (hp : p ⊆ s) (hu : u ⊆ t) : Room s t k x :=
  ⟨hx.toBounds.mono hu, fun h => (hx.valid h).mono hp⟩

lemma pure_row {y : Row S a} (supp : ∀ i j, y i j ∈ σ.R (a.s ∪ u))
    (zero : ∀ i, i ≠ k → y i = 0) : Room p u k (y,0) :=
  ⟨⟨supp, fun _ => zero_mem _, zero _, fun h => (h rfl).elim⟩, fun h => (h rfl).elim⟩

lemma zero : Room p u k (0 : RoomSpace S a) :=
  pure_row (fun _ _ => zero_mem _) (fun _ _ => rfl)

lemma add (hx : Room p u k x) (hx' : Room p u k x') : Room p u k (x+x') := by
  have key {h} (ne : (x+x').2 h ≠ 0) : h.wt + 1 = k ∧ Valid p h := by
    by_cases e : x.2 h = 0
    · simp only [Prod.snd_add,Finsupp.add_apply,e,zero_add] at ne
      exact ⟨hx'.key ne, hx'.valid ne⟩
    exact ⟨hx.key e,hx.valid e⟩
  exact ⟨⟨fun _ _ => add_mem (hx.y ..) (hx'.y ..),
    fun _ => add_mem (hx.z _) (hx'.z _), fun h => by simp [hx.row h,hx'.row h],
    fun h => (key h).1⟩, fun h => (key h).2⟩

lemma right (hx : Room p u k x) {r : R} (hr : r ∈ σ.R u) : Room p u k (op r • x) :=
  ⟨⟨fun _ _ => mul_mem (hx.y ..) (σ.mono Set.subset_union_right hr),
    fun _ => mul_mem (hx.z _) hr,
    fun h => by simp [hx.row h],
    fun ne => hx.key fun e => ne (by simp [e])⟩,
    fun ne => hx.valid fun e => ne (by simp [e])⟩

lemma neg (hx : Room p u k x) : Room p u k (-x) := by
  erw [← neg_one_smul Rᵐᵒᵖ x]
  exact hx.right (neg_mem (one_mem _))

lemma sum {ι : Type*} {l : Finset ι} {f : ι → RoomSpace S a}
    (hf : ∀ j ∈ l, Room p u k (f j)) : Room p u k (∑ j ∈ l, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

lemma diff (hx : Room p u k x) (hp : p ⊆ u) (hi : i+1=k) : Room p u i (v x) := by
  rw [v_eq]
  refine (pure_row (fun j l => ?_) (fun j ne => ?_)).add (sum fun l hl => ?_)
  · exact sum_mem (fun m _ => mul_mem (hx.y (j+1) m)
      (σ.mono Set.subset_union_left (S.md_supp a j (j+1) m l)))
  · rw [preRow_eq _ j _ rfl,hx.row (by omega),zero_vecMul]
  · rw [Finsupp.mem_support_iff] at hl
    have h := hx.key hl
    rw [show i = l.wt by omega]
    exact ((hx.valid hl).room.mono Set.Subset.rfl hp).right (hx.z l)

lemma square (hx : Room p u k x) (hd : Disjoint u a.s) : v (v x) = 0 := by
  have e : preRow (preRow x.1) = 0 := by
    funext i
    rw [preRow_eq _ i _ rfl,preRow_eq _ (i+1) _ rfl,vecMul_vecMul,S.md_md,vecMul_zero]
    rfl
  rw [v_eq x,map_add,v_row,e,Prod.mk_zero_zero,zero_add,map_sum]
  exact Finset.sum_eq_zero fun l hl => by
    rw [v_right hd (hx.z l),(hx.valid (Finsupp.mem_support_iff.mp hl)).cycle,smul_zero]

lemma above (pos : S.Positive) (hx : Room p u k x) (hk : k < 0) : x = 0 := by
  refine Prod.ext (funext fun i => ?_) (Finsupp.ext fun l => ?_)
  · by_cases e : i = k
    · subst i
      exact funext fun j => (S.below _ k (hk.trans_le (pos a))).false j |>.elim
    · exact hx.row e
  · by_contra ne
    have hl := hx.key ne
    have := (hx.valid ne).wt
    omega

lemma acyclic (hp : p.Nonempty) (pos : S.Positive) (hx : Room p p k x) (e : v x = 0) :
    ∃ y, Room p p (k+1) y ∧ v y = x := by
  obtain hk | hk := lt_or_ge k 0
  · exact ⟨0, zero, by rw [map_zero,hx.above pos hk]⟩
  let h := Key.atPair k x
  obtain ⟨hw,ht⟩ : h.wt = k ∧ h.target = x := (Key.enough k x).choose_spec
  have g : Valid p h := by
    refine .mk hp (hw ▸ hk) ?_ (ht ▸ e) ?_ ?_
    · rw [hw,ht]; exact hx.toBounds
    · rw [hw,ht]
    · rw [ht]; exact fun _ => hx.valid
  have eq {l} : Finsupp.single h (1 : R) l ≠ 0 → l=h := by
    contrapose!
    exact fun hl => Finsupp.single_eq_of_ne hl
  refine ⟨(0,Finsupp.single h 1), ⟨⟨fun _ _ => zero_mem _, fun l => ?_,
    fun _ => rfl, fun ne => (eq ne) ▸ congrArg (·+1) hw⟩,
    fun ne => (eq ne) ▸ g⟩, by simp [v_single,ht]⟩
  by_cases hi : h = l <;> simp [hi]

end Room

/-- Supports admissible for left action. -/
def Active (a : Block I) (p u s : Set I) :=
  s ⊆ a.s ∪ u ∧ (p.Nonempty → s ⊆ u ∧ Disjoint s (a.s ∪ p))

lemma Active.left (g : Active a p u s) (hx : Room p u k x)
    {r} (hr : r ∈ σ.R s) : Room p u k (r • x) :=
  ⟨⟨fun _ _ => mul_mem (σ.mono g.1 hr) (hx.y ..),
    fun l => by
      by_cases e : x.2 l = 0
      · simp [e]
      · exact mul_mem (σ.mono (g.2 (hx.valid e).nonempty).1 hr) (hx.z _),
    fun h => by simp [hx.row h],
    fun ne => hx.key fun e => ne (by simp [e])⟩,
    fun ne => hx.valid fun e => ne (by simp [e])⟩

lemma Active.linear (g : Active a p u s) (hx : Room p u k x)
    {r} (hr : r ∈ σ.R s) : v (r • x) = r • v x := by
  rw [v_eq, v_eq, smul_add, Finset.smul_sum]
  apply congrArg₂
  · simp only [Prod.smul_fst,Prod.smul_mk,smul_zero,Prod.mk.injEq,and_true]
    funext i
    exact smul_vecMul r _ _
  · change (r • x.2).sum (fun h c => op c • h.target) = _
    rw [Finsupp.sum_smul_index (by simp)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h := hx.valid (Finsupp.mem_support_iff.mp hl)
    beta_reduce
    rw [op_mul,mul_smul,← h.room.flip (g.2 h.nonempty).2 hr,smul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor
