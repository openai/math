module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.DeckStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.MatBD.MatBound

/-!
# Arrows for the shuffle model
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open Stage
open scoped Classical

variable {F : Type} [Field F]
variable {B : Type} {X Y Z X' Y' Z' : Stage B} {K : ℕ+}

abbrev Ambient (F : Type) (X Y : Stage B) :=
  ∀ K, Matrix (Y.idx K) (X.idx K) F

abbrev Sample (F : Type) (X Y : Stage B) :=
  ∀ K, Matrix (Y.I K) (X.I K) F

/-- Restrict parallel matrices to the canonically ordered indices. -/
def sample (a : Ambient F X Y) : Sample F X Y :=
  fun K => (a K).submatrix I.val I.val

/-- Arrows: equivariant matrices supported on same-board indices,
bounded at the samples. -/
structure Arrow (F : Type) [Field F] (X Y : Stage B) where
  m : Ambient F X Y
  off : ∀ K i j, Y.board i ≠ X.board j → m K i j = 0
  shift : ∀ K e i j, m K (Y.act e i) (X.act e j) = m K i j
  bd : MatBD .fast (sample m)

namespace Arrow

variable (a b : Arrow F X Y)

def ev : Sample F X Y := sample a.m

lemma support {i j} (h : a.m K i j ≠ 0) : Y.board i = X.board j :=
  by_contra fun n => h (a.off _ _ _ n)

lemma finite_col (j : X.idx K) : Function.HasFiniteSupport (fun i => a.m K i j) :=
  (Y.finite_fiber (X.board j)).subset (fun _ h => a.support h)

lemma ev_norm {i j} (h : Y.board i = X.board j) :
    a.ev K (Y.norm i) (X.norm j) = a.m K i j := by
  change a.m K (Y.act (enter (Y.board i))⁻¹ i) (X.act (enter (X.board j))⁻¹ j) = _
  rw [h,a.shift]

variable {a b} in
lemma ext (h : ∀ K i j, a.m K i j = b.m K i j) : a = b := by
  have : a.m = b.m := by ext K i j; exact h K i j
  cases a; cases b; cases this; rfl

variable {a b} in
lemma inj (h : a.ev = b.ev) : a = b := ext (fun K i j => by
  by_cases he : Y.board i = X.board j
  · rw [← a.ev_norm he, ← b.ev_norm he,h]
  · rw [a.off _ _ _ he,b.off _ _ _ he])

instance : Zero (Arrow F X Y) :=
  ⟨⟨0, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, MatBD.zero⟩⟩

instance : Neg (Arrow F X Y) :=
  ⟨fun a => ⟨-a.m, fun _ _ _ h => by simp [a.off _ _ _ h],
    fun _ _ _ _ => congrArg Neg.neg (a.shift ..), a.bd.neg⟩⟩

instance : Add (Arrow F X Y) :=
  ⟨fun a b => ⟨a.m + b.m, fun _ _ _ h => by simp [a.off _ _ _ h, b.off _ _ _ h],
    fun _ _ _ _ => congrArg₂ (· + ·) (a.shift ..) (b.shift ..), a.bd.add b.bd⟩⟩

instance : AddCommGroup (Arrow F X Y) where
  zero_add _ := ext (fun _ _ _ => zero_add _)
  add_zero _ := ext (fun _ _ _ => add_zero _)
  neg_add_cancel _ := ext (fun _ _ _ => neg_add_cancel _)
  add_assoc a b c := ext (fun K i j => add_assoc (a.m K i j) (b.m K i j) (c.m K i j))
  add_comm a b := ext (fun K i j => add_comm (a.m K i j) (b.m K i j))
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma m_zero (K i j) : (0 : Arrow F X Y).m K i j = 0 := rfl
@[simp] lemma m_add (K i j) : (a+b).m K i j = a.m K i j + b.m K i j := rfl
@[simp] lemma ev_zero (K) : (0 : Arrow F X Y).ev K = 0 := rfl
@[simp] lemma ev_add (K) : (a+b).ev K = a.ev K + b.ev K := rfl

lemma narrow {ι κ : Type} (f : κ → F) (r : ι → κ) (hr : Function.Injective r)
    (s : Function.support f ⊆ Set.range r) : ∑ᶠ k, f k = ∑ᶠ i, f (r i) := by
  rw [← finsum_mem_univ f, ← finsum_mem_range hr]
  exact finsum_mem_inter_support_eq _ _ _ (by rw [Set.univ_inter, Set.inter_eq_self_of_subset_right s])

def wire (c : Arrow F Y Z) : Ambient F X Z :=
  fun K => Matrix.of fun i j => ∑ᶠ k, c.m K i k * a.m K k j

lemma sample_wire (c : Arrow F Y Z) (K : ℕ+) :
    sample (a.wire c) K = c.ev K * a.ev K := by
  ext i j
  change ∑ᶠ k, c.m K i.val k * a.m K k j.val = _
  rw [narrow _ (I.val (X := Y)) (fun _ _ => I.ext), finsum_eq_sum_of_fintype, Matrix.mul_apply]
  · rfl
  · intro k h
    have e := a.support (right_ne_zero_of_mul h)
    exact ⟨⟨k, by rw [e]; exact j.normal⟩,rfl⟩

def seq (c : Arrow F Y Z) : Arrow F X Z where
  m := a.wire c
  off K i j h := finsum_eq_zero_of_forall_eq_zero (fun k => by
    by_contra ne
    exact h ((c.support (left_ne_zero_of_mul ne)).trans (a.support (right_ne_zero_of_mul ne))))
  shift K e i j :=
    (finsum_eq_of_bijective (Y.act e) (Y.action e).bijective
      (fun k => (congrArg₂ (· * ·) (c.shift K e i k) (a.shift K e k j)).symm)).symm
  bd := by
    rw [funext (a.sample_wire c)]
    exact c.bd.mul a.bd Y.limited_I.2

lemma m_seq (c : Arrow F Y Z) (K i j) :
    (a.seq c).m K i j = ∑ᶠ k, c.m K i k * a.m K k j := rfl

@[simp] lemma ev_seq (c : Arrow F Y Z) (K) : (a.seq c).ev K = c.ev K * a.ev K :=
  a.sample_wire _ _

def transpose : Arrow F Y X where
  m K := (a.m K).transpose
  off K i j h := a.off K j i (Ne.symm h)
  shift K e i j := a.shift K e j i
  bd := a.bd.transpose

lemma m_transpose (K i j) : a.transpose.m K i j = a.m K j i := rfl

/-- Action on a basis vector is another basis vector. -/
def Sends (i : X.idx K) (j : Y.idx K) : Prop :=
  ∀ k, a.m K k i = if k = j then 1 else 0

section
variable {a b} {i : X.idx K} {j : Y.idx K} {c : Arrow F Y Z}

lemma Sends.eval (h : a.Sends i j) (c : Arrow F Y Z) (k : Z.idx K) :
    (a.seq c).m K k i = c.m K k j := by
  rw [m_seq, finsum_eq_single _ j]
  · simp [h j]
  · intro l hl; simp [h l,hl]

lemma Sends.seq {k} (h : a.Sends i j) (hc : c.Sends j k) : (a.seq c).Sends i k :=
  fun l => (h.eval _ _).trans (hc l)

lemma Sends.compare (h : a.Sends i j) (h' : b.Sends i j) (k) :
    a.m K k i = b.m K k i := (h k).trans (h' k).symm

end

/-- Push-forward on indices. -/
def push (f : ∀ K, X.idx K → Y.idx K)
    (board : ∀ K i, Y.board (f K i) = X.board i)
    (act : ∀ K e i, f K (X.act e i) = Y.act e (f K i)) : Arrow F X Y where
  m K := Matrix.of fun i j => if i = f K j then 1 else 0
  off K i j h := ite_eq_right fun (he : i = f K j) => h (he.symm ▸ board _ _)
  shift K e i j := by simp [act]
  bd := MatBD.zero_one fun K i j => by
    change (if i.val = f K j.val then (1 : F) else 0) = 0 ∨ _
    by_cases h : i.val = f K j.val
    · exact .inr (ite_eq_left h)
    · exact .inl (ite_eq_right h)

def id (X : Stage B) : Arrow F X X :=
  push (fun _ i => i) (fun _ _ => rfl) (fun _ _ _ => rfl)

lemma sends_id (i : X.idx K) : (id (F := F) X).Sends i i := fun _ => rfl

variable {a} in
lemma Sends.ev {i : X.I K} {j : Y.I K} (h : a.Sends i.val j.val) (k : Y.I K) :
    a.ev K k i = if k = j then 1 else 0 :=
  (h k.val).trans (if_congr I.ext_iff.symm rfl rfl)

@[simp] lemma ev_id (X : Stage B) (K) : (id (F := F) X).ev K = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact (sends_id j.val).ev i

variable (X Y)

def inl : Arrow F X (X.plus Y) :=
  push (fun _ => Sum.inl) (fun _ _ => rfl) (fun _ _ _ => rfl)

def inr : Arrow F Y (X.plus Y) :=
  push (fun _ => Sum.inr) (fun _ _ => rfl) (fun _ _ _ => rfl)

lemma sends_inl (i : X.idx K) : (inl (F := F) X Y).Sends i (.inl i) := fun _ => rfl
lemma sends_inr (i : Y.idx K) : (inr (F := F) X Y).Sends i (.inr i) := fun _ => rfl

variable (F)

lemma ev_inl (K i j) :
    (inl (F := F) X Y).ev K i j = if i = plusI X Y K (.inl j) then 1 else 0 :=
  (sends_inl _ _ j.val).ev _

lemma ev_inr (K i j) :
    (inr (F := F) X Y).ev K i j = if i = plusI X Y K (.inr j) then 1 else 0 :=
  (sends_inr _ _ j.val).ev _

lemma ev_transpose (K i j) : a.transpose.ev K i j = a.ev K j i := rfl

lemma inl_inl : (inl (F := F) X Y).seq (inl X Y).transpose = id _ :=
  inj (by
    funext K; ext
    simp [Matrix.mul_apply,ev_transpose,ev_inl,Matrix.one_apply,eq_comm])

lemma inl_inr : (inl (F := F) X Y).seq (inr X Y).transpose = 0 :=
  inj (by
    funext K; ext
    simp [Matrix.mul_apply,ev_transpose,ev_inl,ev_inr])

lemma inr_inl : (inr (F := F) X Y).seq (inl X Y).transpose = 0 :=
  inj (by
    funext K; ext
    simp [Matrix.mul_apply,ev_transpose,ev_inr,ev_inl])

lemma inr_inr : (inr (F := F) X Y).seq (inr X Y).transpose = id _ :=
  inj (by
    funext K; ext
    simp [Matrix.mul_apply,ev_transpose,ev_inr,Matrix.one_apply,eq_comm])

lemma total :
    (inl (F := F) X Y).transpose.seq (inl X Y) +
    (inr X Y).transpose.seq (inr X Y) = id _ :=
  inj (by
    funext K; ext i j
    obtain ⟨j,rfl⟩ := (plusI X Y K).surjective j
    cases j <;>
      simp [Matrix.mul_apply,ev_transpose,ev_inl,ev_inr,Matrix.one_apply])

variable {F X Y}

/-- Fullness: realize any bounded samples with board support. -/
lemma full (M : Sample F X Y) (bd : MatBD .fast M)
    (h : ∀ K i j, Y.board i.val ≠ X.board j.val → M K i j = 0) :
    ∃ a : Arrow F X Y, a.ev = M := by
  let f : Ambient F X Y := fun K => Matrix.of fun i j =>
    if Y.board i = X.board j then M K (Y.norm i) (X.norm j) else 0
  have he : sample f = M := by
    ext K i j
    simp only [sample, Matrix.submatrix_apply, f, Matrix.of_apply, norm_val]
    split
    · rfl
    · exact (h _ _ _ ‹_›).symm
  exact ⟨⟨f, fun _ _ _ n => ite_eq_right n,
    fun _ _ _ _ => by simp [f,move,Finset.map_inj], by rwa [he]⟩,he⟩

lemma ev_nsmul (n : ℕ) (K) : (n • a).ev K = n • a.ev K := by
  induction n with
  | zero => simp
  | succ _ ih => rw [succ_nsmul, succ_nsmul, ev_add, ih]

variable (F X) in
lemma rational [NumberField F] (n : ℕ) (hn : 0 < n) :
    ∃ a : Arrow F X X, (n • id (F := F) X).seq a = id X ∧ a.seq (n • id X) = id X := by
  obtain ⟨a,ha⟩ := full (X := X) (Y := X) (F := F) (fun _ => (n : F)⁻¹ • 1)
    (MatBD.of_finite ((Set.finite_singleton (n : F)⁻¹).insert 0) (by
      intros; simp only [Matrix.smul_apply,Matrix.one_apply]; split <;> simp))
    (fun K i j h => by
      have ne : i ≠ j := fun e => h (by rw [e])
      simp [ne])
  have nz : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  exact ⟨a, inj (by
    funext K
    rw [ev_seq, ha, ev_nsmul, ev_id, ← Nat.cast_smul_eq_nsmul F, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, mul_inv_cancel₀ nz, one_smul]),
    inj (by
      funext K
      rw [ev_seq, ha, ev_nsmul, ev_id, ← Nat.cast_smul_eq_nsmul F, Matrix.smul_mul,
        Matrix.one_mul, smul_smul, mul_inv_cancel₀ nz, one_smul])⟩

end Arrow
end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
