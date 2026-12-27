module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Branch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# The reads used in sample multiplication

For one side at a time (x or y), take:

* countably many points in each curve with probes of a fixed reading depth b;
* countably many anchor slots with the right parameters, correspondingly
  a small pole q.

Pair any choice of one point per curve with any slot. Reading at the
slot then at the points maps onto the object of (b,q), is a retraction,
and can equally well be done by probing first and passing to the
slot afterwards. On a grid of the correct number of readings in each
coordinate, this gives a complete and independent set: we get associated
orthogonal projections.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

attribute [local instance 2000] Preorder.smallCategory

variable {ι : Type} {P : ι → Pencil}
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

abbrev flat (a : ℚ) : ι → ℚ := fun _ => a
abbrev rect (m : Pole) (a : ℚ) : Rectangle ι := (m,flat a)

variable [Fintype ι]

/-- Setup for multiplication on a master rectangle. -/
structure Desk (T : Panel P C) (m : Pole) (a : ℚ) extends T.Branch (flat a) where
  wide : 0 < m.width
  tall : 0 < a

namespace Desk

variable {T : Panel P C} {m : Pole} {a : ℚ} (D : Desk T m a)

abbrev wire (_D : Desk T m a) := T.wire (flat a)
abbrev V := D.wire.obj m
abbrev block (_D : Desk T m a) (q : Pole) (b : ℚ) := T.W.obj (rect q b)

lemma lengths_wire : D.wire.HasLengths ((a:ℝ)^Fintype.card ι) := by
  simpa [flat] using D.lengths

lemma len_V : len D.V = (a:ℝ)^Fintype.card ι * m.width := by
  rw [D.lengths_wire,posPart_eq_self.mpr D.wide.le]

lemma pos_V : 0 < len D.V := by
  rw [D.len_V]
  exact mul_pos (pow_pos (by exact_mod_cast D.tall) _) D.wide

lemma len_block {q : Pole} {b : ℚ} (hq : 0 ≤ q.width) (hb : 0 ≤ b) :
    len (D.block q b) = (b:ℝ)^Fintype.card ι * q.width := by
  rw [D.laws.len]
  simp [Rectangle.vol,posPart_eq_self.mpr hq,
    Rectangle.factor_of_nonneg (fun _ => hb)]

/-- Arithmetic choices on one axis. -/
structure Belt (q : Pole) (l : ℕ) where
  slot : ℕ → Slot D.wire q
  disj : Pairwise fun i j => (slot i).d ⊓ (slot j).d = 0
  fits i : (slot i).Fits m
  pos : 0 < q.width
  count : l * q.width = m.width

/-- Curve choices. -/
structure Strip (_D : Desk T m a) (b : ℚ) (n : ℕ) where
  k (i : ι) : ℕ → Card (P i) a
  off i j : (P i).y0 (k i j).x = 1
  depth i j : (k i j).t = b
  injective i : Function.Injective fun j => (k i j).x
  pos : 0 < b
  le_a : b ≤ a
  count : (n:ℝ) * b = a

variable {D} {q : Pole} {l : ℕ} {b : ℚ} {n : ℕ}
variable (S : D.Strip b n) (A : D.Belt q l)

include A in
lemma Belt.count_pos : 0 < l := by
  by_contra! h
  have := D.wide
  rw [← A.count, Nat.eq_zero_of_le_zero h] at this
  simp at this

include A in
lemma Belt.le : q ≤ m := (A.fits 0).le

namespace Strip

@[expose] def cards (x : ι → ℕ) : ∀ i, Card (P i) a := fun i => S.k i (x i)

/-- Pole after applying these probes to m. -/
abbrev after (x : ι → ℕ) := m + ∑ i, (S.cards x i).fee

lemma fits_after (k) (x) : (A.slot k).Fits (S.after x) :=
  (A.fits k).add (Finset.sum_nonneg fun _ _ => Card.nonneg _) (Pole.IsPin.sum fun _ _ => Card.pin _)

/-- Testing on the original wire. -/
@[expose] def test (x) : D.V ⟶ D.wire.obj (S.after x) :=
  (D.X.cost (S.cards x) m).restrict

include S in
lemma le : flat (ι:=ι) b ≤ flat a := fun _ => S.le_a

include S A in
lemma le_rect : rect (ι:=ι) q b ≤ rect m a := ⟨A.le,S.le⟩

include S A in
lemma pos_block : 0 < len (D.block q b) := by
  rw [D.len_block A.pos.le S.pos.le]
  exact mul_pos (pow_pos (by exact_mod_cast S.pos) _) A.pos

variable (k : ℕ) (x : ι → ℕ)

private def read : D.wire.obj q ⟶ D.wire.obj q :=
  ofEl (D.X.read (A.slot k) (S.cards x))

private def sub : D.block q b ⟶ D.wire.obj q :=
  T.W.incl (show rect q b ≤ rect q a from ⟨le_rfl,S.le⟩)

private lemma retract :
    ∃ e : D.wire.obj q ⟶ D.block q b,
      S.sub ≫ e = 𝟙 _ ∧
      S.read A k x ≫ e = e ∧
      e ≫ S.sub ≫ S.read A k x = S.read A k x := by
  apply Row.retract
  · rw [read,← Ruler.ofEl_mul,Rulers.read_idem]
  · intro y
    obtain ⟨w,hw,eq⟩ := D.X.fill (A.slot k) (k:=S.cards x)
      (fun _ => S.pos) S.le (fun i => S.depth i _) (fun i => S.off i _) y
    obtain ⟨z,rfl⟩ := D.unslice S.le hw
    exact ⟨z,by rw [ap_comp,read,ap_ofEl]; exact eq⟩
  · rw [read, D.X.normalized (k:=S.cards x) _ D.lengths
      (fun _ => S.pos.le) S.le (fun i => S.depth i _),
      D.len_block A.pos.le S.pos.le]
    simp [A.pos.le,mul_comm]

private def back : D.wire.obj q ⟶ D.block q b := (S.retract A k x).choose

/-- Small-block reading. -/
def take : D.V ⟶ D.block q b := Slot.project (A.fits k) ≫ S.back A k x

lemma take_retract :
    T.W.incl (S.le_rect A) ≫ S.take A k x = 𝟙 _ := by
  have h := (S.retract A k x).choose_spec.1
  rw [show T.W.incl (S.le_rect A) = S.sub ≫ D.wire.incl (A.fits k).le from
      (T.W.incl_trans _ _).symm,
    Category.assoc,take,← Category.assoc (D.wire.incl _),Slot.incl_project,Category.id_comp]
  exact h

instance : Epi (S.take A k x) :=
  epi_of_epi_fac (S.take_retract A k x)

/-- Can do take by testing first, then projecting at the anchor. -/
lemma via :
    ∃ e, S.take A k x = S.test x ≫ Slot.project (S.fits_after A k x) ≫ e := by
  refine ⟨S.back A k x, ?_⟩
  rw [← Category.assoc,test,
    ← (D.X.acts_read (A.slot k) (S.cards x)).intertwine (A.fits k),
    Category.assoc]
  exact congrArg (Slot.project _ ≫ ·) (S.retract A k x).choose_spec.2.1.symm

private lemma take_zero {z} (hz : ap (S.take A k x) z = 0) :
    D.X.read (A.slot k) (S.cards x) (ap (Slot.project (A.fits k)) z) = 0 := by
  suffices ap (S.read A k x) (ap (Slot.project (A.fits k)) z) = 0 by
    simpa [read]
  rw [← (S.retract A k x).choose_spec.2.2,ap_comp]
  rw [take,ap_comp,back] at hz
  rw [hz,map_zero]

end Strip

open Classical

abbrev Points (ι : Type) (n : ℕ) := ι → Fin n
abbrev Grid (ι : Type) (l n : ℕ) := Fin l × Points ι n

namespace Strip
include S in
lemma count_pos : 0 < n := Nat.pos_of_ne_zero fun eq =>
  (Rat.cast_pos (K:=ℝ) |>.mpr D.tall).ne' (by rw [← S.count,eq]; simp)

include S A in
lemma card_grid :
    Fintype.card (Grid ι l n) * len (D.block q b) = len D.V := by
  have he : (n:ℝ) * b = a := S.count
  rw [D.len_V,D.len_block A.pos.le S.pos.le,← he,← A.count,mul_pow]
  simp [Grid,Points]
  ring

variable (e : Fin l ↪ ℕ) (d : ι → Fin n ↪ ℕ)

abbrev line (j : Grid ι l n) : D.V ⟶ D.block q b :=
  S.take A (e j.1) (fun i => d i (j.2 i))

lemma split :
    ∃ g : Grid ι l n → (D.block q b ⟶ D.V),
      (∑ j, S.line A e d j ≫ g j) = 𝟙 _ ∧
      (∀ j, (S.line A e d j ≫ g j) ≫ (S.line A e d j ≫ g j) = S.line A e d j ≫ g j) ∧
      Pairwise (fun j k => (S.line A e d j ≫ g j) ≫ (S.line A e d k ≫ g k) = 0) := by
  have hz : Row.null (S.line A e d) = ⊥ := by
    rw [Row.null_eq_bot]
    intro z hz
    refine Slot.joint_zero (fun j => A.slot (e j)) (fun j => A.fits _)
      (fun _ _ h => A.disj (e.injective.ne h)) (by simpa using A.count)
      D.lengths (fun j => ?_)
    have hl i : CardList (fun t => S.k i (d i t)) := by
      refine ⟨fun _ => by rw [S.depth]; exact S.pos.le,(S.injective i).comp (d i).injective,?_⟩
      simp_rw [S.depth]
      have count : (n:ℚ) * b = a := by exact_mod_cast S.count
      simp [count]
    refine D.X.read_detects_grid (A.slot (e j)) (fun _ => S.count_pos) hl (fun t => ?_)
    exact S.take_zero A _ _ (hz (j,t))
  refine (Row.independent_of_sum ?_ hz).projectors hz
  rw [← S.card_grid A, ← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum (fun _ _ => rk_le_len_target _)

end Strip

/-- Choice of two strips with matching points. -/
lemma strips {η : ℝ} (s : Window a η) :
    ∃ (X : D.Strip s.a s.nx) (Y : D.Strip s.b s.ny),
      ∀ i t, (X.k i t).x = (Y.k i t).x := by
  let e i := (D.X i).land.low.natEmbedding _
  let p i := (e i).trans (Function.Embedding.subtype _)
  have aux {z : ℚ} {l : ℕ} (pos : (0:ℝ) < z) (lt : (z:ℝ) < s.δ)
      (ct : (l:ℝ)*z=a) :
      ∃ X : D.Strip z l, ∀ i t, (X.k i t).x = p i t := by
    choose k hx ht using fun i t => Card.exists_at (D.X i).land a (p i t) z
    refine ⟨⟨k,?_,ht,?_,Rat.cast_pos.mp pos,
      (Rat.cast_le.mp (lt.trans s.lt_α).le).trans s.α_le_A,ct⟩,hx⟩
    · intro i t; rw [hx]; exact (e i t).property.1.1
    · intro i; simpa only [hx] using (p i).injective
  obtain ⟨X,x⟩ := aux s.a_pos s.a_lt s.nx_eq
  obtain ⟨Y,y⟩ := aux s.b_pos s.b_lt s.ny_eq
  exact ⟨_,_,fun i t => (x i t).trans (y i t).symm⟩

end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
