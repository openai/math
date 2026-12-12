import OAI.Geometry.LittleDisks

/-!
Partial placements of little disks compose, and sums on a vertical partition telescope.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical

structure PartialPlacement (Y : Type) [NormedAddCommGroup Y] (I J : Type) where
  uses : I → J → Prop
  uniq : ∀ {i j j'}, uses i j → uses i j' → j = j'
  zone : I → LittleDisk Y
  reset : ∀ i, (¬∃ j, uses i j) → zone i = 1

namespace PartialPlacement

variable {Y : Type} [NormedAddCommGroup Y] {I J K L : Type}

lemma ext {a b : PartialPlacement Y I J} (e : ∀ i j, a.uses i j ↔ b.uses i j)
    (k : ∀ i j, a.uses i j → a.zone i = b.zone i) : a = b := by
  have r : a.uses = b.uses := funext fun i => funext fun j => propext (e i j)
  have z : a.zone = b.zone := by
    funext i
    by_cases h : ∃ j, a.uses i j
    · exact k i _ h.choose_spec
    · rw [a.reset i h, b.reset i (r ▸ h)]
  cases a; cases b; cases r; cases z; rfl

def Unique (r : I → J → Prop) : Prop :=
  ∀ ⦃i j j'⦄, r i j → r i j' → j = j'

def of (r : I → J → Prop) (h : Unique r) (z : I → LittleDisk Y) : PartialPlacement Y I J where
  uses := r
  uniq u := h u
  zone i := if ∃ j, r i j then z i else 1
  reset _ h := ite_eq_right h

lemma zone_of {r : I → J → Prop} {h : Unique r} (z : I → LittleDisk Y)
    {i : I} {j : J} (u : r i j) :
    (of r h z).zone i = z i :=
  ite_eq_left (show ∃ j, r i j from ⟨j, u⟩)

def one : PartialPlacement Y I I where
  uses := Eq
  uniq h k := h.symm.trans k
  zone _ := 1
  reset _ _ := rfl

variable [NormedSpace ℝ Y]

def seq (a : PartialPlacement Y I J) (b : PartialPlacement Y J K) : PartialPlacement Y I K :=
  of (fun i k => ∃ j, a.uses i j ∧ b.uses j k)
    (fun _ _ _ ⟨_, h, u⟩ ⟨_, k, v⟩ => b.uniq (a.uniq h k ▸ u) v)
    (fun i => if h : ∃ j, a.uses i j then b.zone h.choose * a.zone i else 1)

lemma zone_seq {a : PartialPlacement Y I J} {b : PartialPlacement Y J K}
    {i : I} {j : J} {k : K} (u : a.uses i j) (v : b.uses j k) :
    (a.seq b).zone i = b.zone j * a.zone i := by
  have h : ∃ j, a.uses i j := ⟨_, u⟩
  erw [seq, zone_of _ (j := k) ⟨j, u, v⟩, dite_eq_left h, a.uniq h.choose_spec u]

variable (a : PartialPlacement Y I J) (b : PartialPlacement Y J K) (c : PartialPlacement Y K L)

def plot (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (I J : Type) : Topology.AffinePlot (PartialPlacement Y I J) :=
  ((Topology.AffinePlot.discrete _).induced uses).and
    (Topology.AffinePlot.iInf fun i => (LittleDisk.plot Y).induced fun a => a.zone i)

variable [FiniteDimensional ℝ Y]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E} {hs : Topology.AffinePlot.Cell s}

lemma ok_iff {f : E → PartialPlacement Y I J} :
    (plot Y I J).Admissible hs f ↔
     (∀ x ∈ s, ∀ y ∈ s, (f x).uses = (f y).uses) ∧
     ∀ i x, x ∈ s → Homothety.SmoothFamilyAt (vec E) (fun q => ((f q).zone i).toHomothety) s x := by
  constructor
  · rintro ⟨⟨_, e⟩, m⟩
    exact ⟨fun _ hx _ hy => (e hx).trans (e hy).symm, m⟩
  · rintro ⟨e, m⟩
    obtain ⟨x, hx⟩ := hs.nonempty
    exact ⟨⟨_, fun y hy => e y hy x hx⟩, m⟩

end PartialPlacement

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure HorizontalPlacement (I J : Type) extends PartialPlacement Plane I J where
  sep : ∀ {i k j}, uses i j → uses k j → ∀ {y}, y ∈ (zone i).closedBall → y ∈ (zone k).closedBall → i = k

namespace HorizontalPlacement

variable {I J K L : Type}

lemma ext {a b : HorizontalPlacement I J} (e : a.toPartialPlacement = b.toPartialPlacement) :
    a = b := by
  cases a; cases b; cases e; rfl

def one : HorizontalPlacement I I where
  toPartialPlacement := .one
  sep u v _ _ _ := Eq.trans u (Eq.symm v)

def seq (a : HorizontalPlacement I J) (b : HorizontalPlacement J K) : HorizontalPlacement I K where
  toPartialPlacement := a.toPartialPlacement.seq b.toPartialPlacement
  sep := by
    rintro i k j ⟨r, u, h⟩ ⟨s, v, g⟩ y yi yk
    rw [PartialPlacement.zone_seq u h] at yi
    rw [PartialPlacement.zone_seq v g] at yk
    obtain rfl := b.sep h g (LittleDisk.nest_closedBall _ _ yi) (LittleDisk.nest_closedBall _ _ yk)
    rw [LittleDisk.closedBall_mul] at yi yk
    exact a.sep u v yi yk

lemma zone_seq {a : HorizontalPlacement I J} {b : HorizontalPlacement J K} {i j k}
    (u : a.uses i j) (v : b.uses j k) : (a.seq b).zone i = b.zone j * a.zone i :=
  PartialPlacement.zone_seq u v

/-- Inert restriction. -/
def pick (e : J ↪ I) : HorizontalPlacement I J where
  uses i j := i = e j
  uniq u v := e.injective (u.symm.trans v)
  zone _ := 1
  reset _ _ := rfl
  sep u v _ _ _ := u.trans v.symm

def plot (I J : Type) : Topology.AffinePlot (HorizontalPlacement I J) :=
  (PartialPlacement.plot Plane I J).induced toPartialPlacement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E} {hs : Topology.AffinePlot.Cell s}

lemma ok_iff {f : E → HorizontalPlacement I J} :
    (plot I J).Admissible hs f ↔
     (∀ x ∈ s, ∀ y ∈ s, (f x).uses = (f y).uses) ∧
     ∀ i x, x ∈ s → Homothety.SmoothFamilyAt (vec E) (fun q => ((f q).zone i).toHomothety) s x :=
  PartialPlacement.ok_iff

end HorizontalPlacement

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical

variable {m n k l : ℕ}

/-- Consecutive block of edges bounded by vertices. -/
def span (a b : Fin (m+1)) (i : Fin m) : Prop :=
  a ≤ i.castSucc ∧ i.succ ≤ b

namespace span

variable {a b c d : Fin (m+1)} {i j : Fin m}

lemma mono (h : span a b i) (u : c ≤ a) (v : b ≤ d) : span c d i :=
  ⟨u.trans h.1, h.2.trans v⟩

lemma lt (h : span a b i) : a < b :=
  lt_of_le_of_lt h.1 (lt_of_lt_of_le (Nat.lt_succ_self _) h.2)

lemma before (u : span a b i) (v : span c d j) (e : b ≤ c) : i < j := by
  exact u.2.trans (e.trans v.1)

lemma single (i j : Fin m) : span j.castSucc j.succ i ↔ i = j := by
  simp only [span, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  omega

lemma split (h : a ≤ b) (k : b ≤ c) : span a c i ↔ span a b i ∨ span b c i := by
  simp only [span, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  omega

lemma induction (h : a ≤ b) {P : Fin (m+1) → Prop} (base : P a)
    (step : ∀ i : Fin m, a ≤ i.castSucc → P i.castSucc → P i.succ) : P b := by
  induction b using Fin.induction with
  | zero => exact (le_antisymm h (Fin.zero_le _)) ▸ base
  | succ i ih =>
    rcases h.eq_or_lt with e|e
    · exact e ▸ base
    have u : a ≤ i.castSucc := Nat.lt_succ_iff.mp e
    exact step i u (ih u)

end span

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical

variable {I J K : Type} {A B : Type} [AddCommMonoid A] [AddCommMonoid B]

variable [Finite I] [Finite J]

def collect (p : I → Prop) := (Set.toFinite {i | p i}).toFinset

lemma mem_collect (p : I → Prop) (i : I) : i ∈ collect p ↔ p i :=
  Set.Finite.mem_toFinset _

def total (p : I → Prop) (f : I → A) := ∑ i ∈ collect p, f i

variable {p q : I → Prop} {f g : I → A}

lemma total_congr (h : ∀ i, p i → f i = g i) : total p f = total p g :=
  Finset.sum_congr rfl fun _ hi => h _ ((mem_collect _ _).mp hi)

lemma total_congr' (e : ∀ i, p i ↔ q i)
    (h : ∀ i, p i → f i = g i) : total p f = total q g := by
  obtain rfl : p = q := funext fun _ => propext (e _)
  exact total_congr h

lemma total_zero (h : ∀ i, p i → f i = 0) : total p f = 0 :=
  Finset.sum_eq_zero fun _ hi => h _ ((mem_collect _ _).mp hi)

lemma total_single {x} (hx : p x) (h : ∀ i, p i → i ≠ x → f i = 0) :
    total p f = f x :=
  Finset.sum_eq_single_of_mem _ ((mem_collect _ _).mpr hx) fun _ hi =>
    h _ ((mem_collect _ _).mp hi)

lemma total_map (k : A →+ B) (p : I → Prop) (f : I → A) :
    k (total p f) = total p (fun i => k (f i)) :=
  map_sum _ _ _

lemma total_apply (p : I → Prop) (f : I → K → A) (x : K) :
    total p f x = total p (fun i => f i x) :=
  Finset.sum_apply _ _ _

lemma total_sub {B : Type} [AddCommGroup B] (p : I → Prop) (f g : I → B) :
    total p (fun i => f i - g i) = total p f - total p g :=
  Finset.sum_sub_distrib _ _

lemma total_swap (p : I → Prop) (q : J → Prop) (f : I → J → A) :
    total p (fun i => total q (f i)) = total q (fun j => total p (fun i => f i j)) :=
  Finset.sum_comm

lemma total_filter (r : I → Prop) (h : ∀ i, p i ↔ q i ∧ r i) (f : I → A) :
    total p f = total q (fun i => if r i then f i else 0) := by
  have e : collect p = (collect q).filter r := by ext; simp [mem_collect,h]
  rw [total, e, Finset.sum_filter, total]

lemma total_union {r : I → Prop} (e : ∀ i, p i ↔ q i ∨ r i)
    (d : ∀ i, q i → ¬ r i) (f : I → A) :
    total p f = total q f + total r f := by
  have k : collect p = collect q ∪ collect r := by ext; simp [mem_collect,e]
  have l : Disjoint (collect q) (collect r) := Finset.disjoint_left.mpr
    fun _ a b => d _ ((mem_collect _ _).mp a) ((mem_collect _ _).mp b)
  unfold total; rw [k, Finset.sum_union l]

lemma total_flat {q : J → Prop} {r : J → I → Prop} {g : J → I → A}
    (e : ∀ i, p i ↔ ∃ j, r j i ∧ q j)
    (u : ∀ i j k, r j i → q j → r k i → q k → j = k)
    (h : ∀ j i, q j → r j i → g j i = f i) :
    total q (fun j => total (r j) (g j)) = total p f := by
  have a (j : J) (hj : q j) :
      total (r j) (g j) = total p (fun i => if r j i then g j i else 0) :=
    total_filter _ (fun i => ⟨fun hi => ⟨(e i).mpr ⟨j, hi, hj⟩, hi⟩, And.right⟩) _
  rw [total_congr a, total_swap]
  refine total_congr fun i hi => ?_
  obtain ⟨j, v, w⟩ := (e i).mp hi
  rw [total_single w (fun k t d => ite_eq_right (fun s => d (u i k j s t v w))),
    ite_eq_left v, h j i w v]

namespace span
variable {m : ℕ} {a b c : Fin (m+1)}

lemma partition (u : a ≤ b) (v : b ≤ c) (w : Fin m → A) :
    total (span a c) w = total (span a b) w + total (span b c) w :=
  total_union (fun _ => split u v)
    (fun _ h k => (before h k le_rfl).false) w

lemma telescoping {A : Type} [AddCommGroup A] (v : Fin (m+1) → A)
    (h : a ≤ b) :
    total (span a b) (fun i => v i.succ - v i.castSucc) = v b - v a := by
  refine induction h (P := fun b =>
    total (span a b) (fun i => v i.succ - v i.castSucc) = v b - v a) ?_ ?_
  · rw [sub_self]; exact total_zero fun i u => (lt_irrefl _ u.lt).elim
  · intro i u k
    rw [partition u (Nat.le_succ i.val), k,
      total_single ((single i i).mpr rfl) (fun _ h d => (d ((single _ _).mp h)).elim)]
    abel

end span

end

end OAI.Geometry.Skein.CouponArray.Diagram
