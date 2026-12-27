module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cubes
import Mathlib.Algebra.QuadraticDiscriminant


@[expose] public noncomputable section

/-!
## Pivot energy of an ordered grid on a board

Density-one board. Given a cut in the top box, the pivot at a cell is
the length intersecting that cut plus the later cells (i.e.
intersecting **the sum** of cut and later cells). On a direct-sum grid,
this is exactly the length in that cell realizable with zero projection
in all earlier cells. Pivots telescope. Track squared pivot density;
a parent with a child of zero pivot contributes a definite energy increase
on refinement.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Ops

namespace Board

open Classical

variable {d : Type} {D : Finset d}
variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (b : Board D A L)
variable {s t : ℝ} {x : d → ℝ} {Z : L} {R : Box d}
variable {l l' : List (d → ℝ)}

def weight (D : Finset d) (s : ℝ) (l : List (d → ℝ)) : ℝ := l.length * s^D.card

@[simp] lemma weight_nil : weight D s [] = 0 := by simp [weight]

lemma weight_cons : weight D s (x :: l) = s^D.card + weight D s l := by
  simp [weight, add_mul, add_comm]

lemma weight_append : weight D s (l ++ l') = weight D s l + weight D s l' := by
  simp [weight, add_mul]

def stack (s : ℝ) (l : List (d → ℝ)) :=
  l.toFinset.sup (fun x => b.W (cell D s x))

@[simp] lemma stack_nil : b.stack s [] = ⊥ := by simp [stack]

lemma stack_cons : b.stack s (x :: l) = b.W (cell D s x) ⊔ b.stack s l := by simp [stack]

lemma stack_append : b.stack s (l ++ l') = b.stack s l ⊔ b.stack s l' := by
  simp [stack, Finset.sup_union]

lemma stack_le : b.stack s l ≤ Z ↔ ∀ x ∈ l, b.W (cell D s x) ≤ Z := by simp [stack]

lemma stack_fin : b.fin (b.stack s l) :=
  b.fin_sup₀ (fun _ _ => b.fin_W _)

def pivot (R : Box d) (Z : L) : ℝ := b.size (b.W R ⊓ Z)

lemma pivot_bounds : 0 ≤ b.pivot R Z ∧ b.pivot R Z ≤ b.size (b.W R) :=
  ⟨b.size_nonneg (b.fin_down inf_le_left (b.fin_W _)),
    b.size_mono inf_le_left (b.fin_W _)⟩

lemma pivot_eq (hZ : b.fin Z) :
    b.pivot R Z = b.size (b.W R) - (b.size (Z ⊔ b.W R) - b.size Z) := by
  rw [sup_comm]
  unfold pivot
  linarith only [b.valuation (b.fin_W R) hZ]

def score (R : Box d) (Z : L) := (b.pivot R Z)^2 / b.size (b.W R)

def energy (s : ℝ) (Z : L) : List (d → ℝ) → ℝ
  | [] => 0
  | x :: l => b.score (cell D s x) (Z ⊔ b.stack s l) + energy s Z l

@[simp] lemma energy_nil : b.energy s Z [] = 0 := by rw [energy]

lemma energy_cons : b.energy s Z (x :: l) =
    b.score (cell D s x) (Z ⊔ b.stack s l) + b.energy s Z l := by rw [energy]

lemma energy_append :
    b.energy s Z (l ++ l') = b.energy s (Z ⊔ b.stack s l') l + b.energy s Z l' := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.cons_append, energy, ih, stack_append, energy_cons,
      add_assoc, sup_assoc, sup_comm (b.stack s l)]

lemma size_cell (hd : b.density = 1) (hs : 0 ≤ s) :
    b.size (b.W (cell D s x)) = s^D.card := by rw [b.size_W, cell_vol hs, hd, one_mul]

lemma energy_le (hd : b.density = 1) (hs : 0 < s) :
    b.energy s Z l ≤ weight D s l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [energy, weight_cons]
    refine add_le_add ?_ ih
    rw [score, b.size_cell hd hs.le, div_le_iff₀ (pow_pos hs _)]
    obtain ⟨hp,hq⟩ := b.pivot_bounds (R:=cell D s x) (Z:=Z ⊔ b.stack s l)
    rw [b.size_cell hd hs.le] at hq
    simpa [sq] using mul_self_le_mul_self hp hq

def inside (D : Finset d) (s : ℝ) (l : List (d → ℝ)) (R : Box d) : Prop :=
  ∀ x ∈ l, cell D s x ≤ R

def disjoint (D : Finset d) (s : ℝ) (l : List (d → ℝ)) : Prop :=
  l.Pairwise fun x y => Apart D (cell D s x) (cell D s y)

lemma disjoint.apart (h : disjoint D s l) {x y} (hx : x ∈ l) (hy : y ∈ l)
    (hne : x ≠ y) : Apart D (cell D s x) (cell D s y) := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hs,hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl|hx'
    · exact hs _ ((List.mem_cons.mp hy).resolve_left hne.symm)
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (hs _ hx').symm
    · exact ih hl hx' hy

lemma cell_pos (hs : 0 < s) : 0 < (cell D s x).volOn D :=
  by rw [cell_vol hs.le]; positivity

lemma disjoint.nodup (h : disjoint D s l) (hs : 0 < s) : l.Nodup :=
  List.Pairwise.imp (fun ha e => ha.ne (cell_pos hs) (congrArg _ e)) h

structure Subdivides (R : Box d) (s : ℝ) (l : List (d → ℝ)) : Prop where
  slots : inside D s l R
  weight : weight D s l = R.volOn D
  stack : b.stack s l = b.W R
  disjoint : disjoint D s l

def children (D : Finset d) (n : ℕ) (t : ℝ) (x : d → ℝ) : List (d → ℝ) :=
  Finset.univ.toList.map (fun v : D → Fin n => corner t v + x)

lemma mem_children {n} {y} : y ∈ children D n t x ↔
    ∃ v : D → Fin n, corner t v + x = y := by simp [children]

lemma sub_children (n : ℕ) (ht : 0 ≤ t) :
    b.Subdivides (cell D (n*t) x) t (children D n t x) where
  slots := by
    intro y hy
    obtain ⟨v,rfl⟩ := mem_children.mp hy
    exact step_le ht _
  weight := by
    simp [weight,children,cell_vol (mul_nonneg (Nat.cast_nonneg n) ht),mul_pow]
  stack := by
    rw [b.W_children n ht]
    have : (children D n t x).toFinset = Finset.univ.image
        (fun v : D → Fin n => corner t v + x) := by
      ext
      simp [mem_children]
    rw [Board.stack,this,Finset.sup_image]; rfl
  disjoint := by
    rw [children, disjoint, List.pairwise_map]
    exact List.Pairwise.imp (fun h => separated ht h) (Finset.nodup_toList _)

lemma group_mem {m : ℕ} (hm : 0 < m) (v : D → Fin m) :
    corner (m*t) v + x ∈ children D (m*m) t x := by
  refine mem_children.mpr ⟨fun i => ⟨(v i).val * m, Nat.mul_lt_mul_of_pos_right (v i).isLt hm⟩,
    congrArg (· + x) (funext fun i => ?_)⟩
  by_cases h : i ∈ D <;> simp [corner,h,mul_assoc]

lemma Subdivides.last {b : Board D A L} (h : b.Subdivides R t l)
    (hx : x ∈ l) : ∃ l', b.Subdivides R t (l' ++ [x]) := by
  let l' := l.erase x
  have hp : l.Perm (l' ++ [x]) := (List.perm_cons_erase hx).trans
    (List.perm_append_comm (l₁:=[x]))
  refine ⟨l', ⟨fun y hy => h.slots y (hp.mem_iff.mpr hy),?_,?_,?_⟩⟩
  · rw [← h.weight,Board.weight, Board.weight,hp.length_eq]
  · have he : l.toFinset = (l' ++ [x]).toFinset := Finset.ext fun _ =>
      List.mem_toFinset.trans (hp.mem_iff.trans List.mem_toFinset.symm)
    rw [← h.stack, Board.stack, Board.stack, he]
  · exact (hp.pairwise_iff (fun h => h.symm)).mp h.disjoint

/-- Sum of pivots, written telescoped. -/
def pivots (s : ℝ) (Z : L) (l : List (d → ℝ)) :=
  weight D s l - (b.size (Z ⊔ b.stack s l) - b.size Z)

@[simp] lemma pivots_nil : b.pivots s Z [] = 0 := by simp [pivots]

lemma pivots_cons (hd : b.density = 1) (hs : 0 ≤ s) (hz : b.fin Z) :
    b.pivots s Z (x::l) = b.pivot (cell D s x) (Z ⊔ b.stack s l) + b.pivots s Z l := by
  rw [b.pivot_eq (b.fin_sup hz b.stack_fin), b.size_cell hd hs,
    pivots,pivots, weight_cons, stack_cons, sup_comm (b.W _), sup_assoc]
  ring

lemma pivots_grid (hd : b.density = 1) (hz : b.fin Z) (h : b.Subdivides R s l) :
    b.pivots s Z l = b.pivot R Z := by
  rw [pivots,b.pivot_eq hz, h.stack, h.weight, b.size_W, hd, one_mul]

/-- Sum of volume × squared density difference from c, via expansion. -/
def variance (c s : ℝ) (Z : L) (l : List (d → ℝ)) :=
  b.energy s Z l - (2*c*b.pivots s Z l - c^2*weight D s l)

variable {c : ℝ}

@[simp] lemma variance_nil : b.variance c s Z [] = 0 := by simp [variance]

lemma variance_cons (hd : b.density = 1) (hs : 0 < s) (hz : b.fin Z) :
    b.variance c s Z (x::l) =
    (b.pivot (cell D s x) (Z ⊔ b.stack s l) / s^D.card - c)^2 * s^D.card +
    b.variance c s Z l := by
  rw [variance,variance,b.pivots_cons hd hs.le hz, energy_cons, score, b.size_cell hd hs.le,
    weight_cons]
  field_simp; ring

/-- Energy gain on refining a cell equals integrated squared density change. -/
lemma gain (hd : b.density = 1) (hs : 0 < s) (hz : b.fin Z)
    (h : b.Subdivides (cell D s x) t l) :
    b.energy t Z l - b.score (cell D s x) Z =
      b.variance (b.pivot (cell D s x) Z / s^D.card) t Z l := by
  rw [variance,b.pivots_grid hd hz h,score,b.size_cell hd hs.le,h.weight,cell_vol hs.le]
  field_simp; ring

lemma variance_nonneg (hd : b.density = 1) (hs : 0 < s) (hz : b.fin Z) :
    0 ≤ b.variance c s Z l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [b.variance_cons hd hs hz]
    exact add_nonneg (by positivity) ih

lemma variance_last (hd : b.density = 1) (hs : 0 < s) (hz : b.fin Z)
    (hj : b.W (cell D s x) ⊓ Z = ⊥) :
    c^2*s^D.card ≤ b.variance c s Z (l ++ [x]) := by
  induction l with
  | nil =>
    rw [List.nil_append,b.variance_cons hd hs hz]
    simp [pivot,hj]
  | cons y l ih =>
    rw [List.cons_append,b.variance_cons hd hs hz]
    exact ih.trans (le_add_of_nonneg_left (by positivity))

/-- Combined refinement invariant. -/
structure Refines (s t : ℝ) (l l' : List (d → ℝ)) : Prop where
  sub (y) : y ∈ l' → ∃ x ∈ l, cell D t y ≤ cell D s x
  disjoint : disjoint D t l'
  weight : weight D t l' = weight D s l
  stack : b.stack t l' = b.stack s l

variable {b} {r : List (d → ℝ)}

lemma Refines.nil : b.Refines s t [] [] :=
  ⟨by simp, by simp [Board.disjoint], by simp, by simp⟩

lemma Refines.cons (hs : 0 ≤ s) (h : b.Subdivides (cell D s x) t r)
    (ha : Board.disjoint D s (x::l)) (h' : b.Refines s t l l') :
    b.Refines s t (x::l) (r ++ l') where
  sub y hy := by
    rcases List.mem_append.mp hy with hy|hy
    · exact ⟨x,List.mem_cons_self,h.slots y hy⟩
    · obtain ⟨z,hz,p⟩ := h'.sub y hy
      exact ⟨z,List.mem_cons_of_mem _ hz,p⟩
  disjoint := by
    refine List.pairwise_append.mpr ⟨h.disjoint,h'.disjoint,?_⟩
    intro y hy z hz
    obtain ⟨w,hw,p⟩ := h'.sub z hz
    exact ((List.pairwise_cons.mp ha).1 w hw).mono (h.slots y hy) p
  weight := by rw [weight_append,h.weight,h'.weight,cell_vol hs,weight_cons]
  stack := by rw [stack_append,h.stack,h'.stack,stack_cons]

lemma Refines.grid (h : b.Refines s t l l') (g : b.Subdivides R s l) :
    b.Subdivides R t l' :=
  ⟨fun y hy => by
    obtain ⟨x,hx,p⟩ := h.sub y hy
    exact p.trans (g.slots x hx),
   h.weight.trans g.weight,h.stack.trans g.stack,h.disjoint⟩

end Board

end BSD.P2.Ops


namespace BSD.P2.Ops

namespace Board

open Classical

variable {d : Type} {D : Finset d}
variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (b : Board D A L)
variable {s t : ℝ} {x : d → ℝ} {Z : L} {R : Box d}
variable {l l' : List (d → ℝ)}

/-- Good test, Z here already including later parents. -/
def Good (n : ℕ) (t : ℝ) (Z : L) (x : d → ℝ) : Prop :=
  ∀ y ∈ children D n t x, b.W (cell D t y) ⊓ Z ≠ ⊥

def good (n : ℕ) (t s : ℝ) (Z : L) : List (d → ℝ) → Finset (d → ℝ)
  | [] => ∅
  | x::l => if b.Good n t (Z ⊔ b.stack s l) x then insert x (good n t s Z l) else good n t s Z l

private def lost (f : Box d → L → ℝ) (n : ℕ) (t s : ℝ) (Z : L) : List (d → ℝ) → ℝ
  | [] => 0
  | x::l =>
    (if b.Good n t (Z ⊔ b.stack s l) x then 0 else f (cell D s x) (Z ⊔ b.stack s l)) +
      lost f n t s Z l

variable {n : ℕ}

lemma good_sub (h : x ∈ b.good n t s Z l) : x ∈ l := by
  induction l with
  | nil => simp [good] at h
  | cons y l ih =>
    rw [List.mem_cons]
    rw [good] at h
    split at h
    · exact (Finset.mem_insert.mp h).imp_right ih
    · exact Or.inr (ih h)

lemma at_good (hd : l.Nodup) (h : x ∈ b.good n t s Z l) (hs : x::l' <:+ l) :
    b.Good n t (Z ⊔ b.stack s l') x := by
  induction l with
  | nil => simp [good] at h
  | cons y l ih =>
    obtain ⟨hy,hd⟩ := List.nodup_cons.mp hd
    rw [good] at h
    rcases List.suffix_cons_iff.mp hs with h'|h'
    · cases h'
      exact of_not_not fun hn => hy (b.good_sub (by rwa [_root_.ite_eq_right hn] at h))
    · apply ih hd _ h'
      have hne : x ≠ y := ne_of_mem_of_not_mem (h'.subset List.mem_cons_self) hy
      split at h
      · exact (Finset.mem_insert.mp h).resolve_left hne
      · exact h

private lemma good_volume (hd : b.density = 1) (hs : 0 < s) (hz : b.fin Z) (hl : l.Nodup) :
    b.pivots s Z l ≤ (b.good n t s Z l).card * s^D.card + b.lost b.pivot n t s Z l := by
  induction l with
  | nil => simp [good,lost]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    rw [b.pivots_cons hd hs.le hz,good,lost]
    split
    · have hp := (b.pivot_bounds (R:=cell D s x) (Z:=Z ⊔ b.stack s l)).2
      rw [b.size_cell hd hs.le] at hp
      rw [Finset.card_insert_of_notMem (fun h => hx (b.good_sub h)), Nat.cast_add,Nat.cast_one]
      linarith only [hp,ih hl]
    · linarith only [ih hl]

private lemma lost_nonneg (hd : b.density = 1) (hs : 0 < s) :
    0 ≤ b.lost b.score n t s Z l := by
  induction l with
  | nil => simp [lost]
  | cons x l ih =>
    rw [lost]
    refine add_nonneg ?_ ih
    split
    · exact le_rfl
    · rw [score,b.size_cell hd hs.le]
      positivity

private lemma quadratic (v p c : ℝ) (hv : 0 < v) :
    0 ≤ v*(c*c) + 2*p*c + p^2/v := by
  rw [← neg_le_iff_add_nonneg', le_div_iff₀ hv]
  linarith only [sq_nonneg (v*c+p)]

private lemma lost_cs (hd : b.density = 1) (hs : 0 < s) :
    (b.lost b.pivot n t s Z l)^2 ≤ weight D s l * b.lost b.score n t s Z l := by
  have h : discrim (weight D s l) (2*b.lost b.pivot n t s Z l) (b.lost b.score n t s Z l) ≤ 0 := by
    apply discrim_le_zero
    intro c
    induction l with
    | nil => simp [lost]
    | cons x l ih =>
      rw [weight_cons,lost,lost]
      split
      · linarith only [ih,mul_nonneg (pow_nonneg hs.le D.card) (mul_self_nonneg c)]
      · rw [score,b.size_cell hd hs.le]
        linarith only [ih,quadratic _ (b.pivot (cell D s x) (Z ⊔ b.stack s l)) c
          (pow_pos hs D.card)]
  unfold discrim at h; linarith only [h]

private lemma parents_gain (hd : b.density = 1) (hs : 0 < s) (ht : 0 < t)
    (hn : n*t = s) (hz : b.fin Z) :
    ∃ l, b.Subdivides (cell D s x) t l ∧
      (if b.Good n t Z x then 0 else b.score (cell D s x) Z) ≤
      n^D.card * (b.energy t Z l - b.score (cell D s x) Z) := by
  have h := b.sub_children (x:=x) n ht.le
  rw [hn] at h
  by_cases hg : b.Good n t Z x
  · refine ⟨_, h, ?_⟩
    rw [_root_.ite_eq_left hg,b.gain hd hs hz h]
    exact mul_nonneg (by positivity) (b.variance_nonneg hd ht hz)
  · rw [_root_.ite_eq_right hg]
    unfold Good at hg
    push Not at hg
    obtain ⟨y,hy,hzero⟩ := hg
    obtain ⟨l,hl⟩ := h.last hy
    refine ⟨_, hl, ?_⟩
    rw [b.gain hd hs hz hl]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (b.variance_last hd ht hz hzero) (by positivity))
    rw [score,b.size_cell hd hs.le,mul_left_comm,← mul_pow,hn]
    field_simp

private lemma refine_grid (hd : b.density = 1) (hs : 0 < s) (ht : 0 < t)
    (hn : n*t = s) (hz : b.fin Z) (hl : disjoint D s l) :
    ∃ l', b.Refines s t l l' ∧
      b.lost b.score n t s Z l ≤ n^D.card * (b.energy t Z l' - b.energy s Z l) := by
  induction l with
  | nil => exact ⟨_, Refines.nil, by simp [lost]⟩
  | cons x l ih =>
    obtain ⟨ls,hls,g⟩ := b.parents_gain (x:=x) hd hs ht hn
      (b.fin_sup hz (b.stack_fin (s:=s) (l:=l)))
    obtain ⟨l',hl',g'⟩ := ih (List.pairwise_cons.mp hl).2
    refine ⟨_,hl'.cons hs.le hls hl, ?_⟩
    rw [lost,energy_append,hl'.stack,energy_cons,add_sub_add_comm,mul_add]
    exact add_le_add g g'

variable {r e δ : ℝ}

private lemma close (hd : b.density = 1) (hz : b.fin Z) (hr : 0 < r) (he : 0 < e)
    (hδ : 0 < δ) :
    ∃ s l, 0 < s ∧ s ≤ e ∧ b.Subdivides (patch D r) s l ∧
      ∀ t ls, 0 < t → b.Subdivides (patch D r) t ls →
        b.energy t Z ls - b.energy s Z l ≤ δ := by
  let set : Set ℝ := {z | ∃ s l, 0 < s ∧ b.Subdivides (patch D r) s l ∧
    z = b.energy s Z l}
  have hne : set.Nonempty := by
    have hsub := b.sub_children (x:=0) 1 hr.le
    rw [Nat.cast_one,one_mul,cell_zero] at hsub
    exact ⟨_,r,_,hr,hsub,rfl⟩
  have hb : BddAbove set := by
    refine ⟨(patch D r).volOn D,?_⟩
    rintro _ ⟨s,l,hs,hw,rfl⟩
    exact (b.energy_le hd hs).trans_eq hw.weight
  obtain ⟨_,⟨s,l,hs,hsub,rfl⟩,hnear⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self _ hδ)
  obtain ⟨u,hu,hue,m,hm⟩ := tile_width he hs
  obtain ⟨l',hl',g⟩ := b.refine_grid hd hs hu hm hz hsub.disjoint
  have gm : 0 ≤ b.energy u Z l' - b.energy s Z l := by
    have hmpos : 0 < (m:ℝ) := pos_of_mul_pos_left (hm.symm ▸ hs) hu.le
    exact nonneg_of_mul_nonneg_right ((b.lost_nonneg hd hs).trans g) (pow_pos hmpos _)
  refine ⟨u,l',hu,hue,hl'.grid hsub, fun t ls ht h => ?_⟩
  linarith only [hnear,gm,le_csSup hb (show b.energy t Z ls ∈ set from ⟨t,ls,ht,h,rfl⟩)]

/-- A fine ordered grid with good volume nearly the cut size. -/
lemma many_good (hd : b.density = 1) (hz : Z ≤ b.W (patch D r)) (hr : 0 < r) (he : 0 < e)
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ s l, 0 < s ∧ s ≤ e ∧ b.Subdivides (patch D r) s l ∧
      ∀ t : ℝ, 0 < t → n*t = s →
        b.size Z - ε ≤ (b.good n t s Z l).card * s^D.card := by
  let δ : ℝ := ε^2 / (r^D.card * n^D.card)
  have hz' := b.fin_down hz (b.fin_W _)
  obtain ⟨s,l,hs,hse,hsub,hnear⟩ := b.close hd hz' hr he (show 0 < δ by unfold δ; positivity)
  refine ⟨s,l,hs,hse,hsub, fun t ht hn' => ?_⟩
  obtain ⟨l',hl',gain⟩ := b.refine_grid hd hs ht hn' hz' hsub.disjoint
  have g := hnear t l' ht (hl'.grid hsub)
  have bad : b.lost b.pivot n t s Z l ≤ ε := by
    apply le_of_sq_le_sq _ hε.le
    refine (b.lost_cs hd hs).trans ?_
    rw [hsub.weight,patch_vol hr.le]
    refine (mul_le_mul_of_nonneg_left gain (pow_nonneg hr.le _)).trans ?_
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).mp g
  have p := b.good_volume (n:=n) (t:=t) hd hs hz' (hsub.disjoint.nodup hs)
  rw [b.pivots_grid hd hz' hsub,pivot,inf_of_le_right hz] at p
  exact sub_le_iff_le_add.mpr (p.trans (add_le_add le_rfl bad))

end Board

end BSD.P2.Ops

end OAI.NumberTheory.BirchSwinnertonDyer
