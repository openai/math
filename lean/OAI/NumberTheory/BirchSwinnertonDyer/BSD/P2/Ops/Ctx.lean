module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Extent


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
open Classical

variable {z : Ribbon} {I K : Type}

@[reducible] def slotKind (j : Coord I K) : SlotKind :=
  match j.2 with
  | none => .arithmetic
  | some _ => .pencil

abbrev Ctx (z : Ribbon) (I K : Type) :=
  (j : Coord I K) → Extent z (slotKind j)

namespace Ctx
variable (x y : Ctx z I K) (B C : Box (Coord I K)) (D : Finset (Coord I K))

def box (B : Box (Coord I K)) : Ctx z I K := fun j => .interval (B j)

@[simp] lemma box_apply (j) : box B j = Extent.interval (z := z) (B j) := rfl

def volOn : ℝ := ∏ j ∈ D, max (x j).width 0

def vol [Fintype I] [Fintype K] : ℝ := x.volOn Finset.univ

@[simp] lemma box_zero : box 0 = (0 : Ctx z I K) := funext fun _ => Extent.interval_zero

lemma box_add : box (B+C) = box B + (box C : Ctx z I K) :=
  funext fun _ => Extent.interval_add ..

@[simp] lemma box_le_box : box (z := z) B ≤ box C ↔ B ≤ C :=
  forall_congr' fun _ => Extent.interval_le_interval ..

@[simp] lemma volOn_box : (box (z := z) B).volOn D = B.volOn D := by
  simp [Box.volOn,volOn,NonemptyInterval.length_nonneg]

@[simp] lemma vol_box [Fintype I] [Fintype K] : (box (z := z) B).vol = B.vol :=
  volOn_box ..

lemma volOn_nonneg : 0 ≤ x.volOn D := Finset.prod_nonneg fun _ _ => le_max_right ..

def std : Box (Coord I K) := fun j => seg 0 (x j).width
def cap : Box (Coord I K) := fun j => (x j).cap
def price : Box (Coord I K) := fun j => (x j).price
def center : Ctx z I K := fun j => (x j).center

lemma le_box_cap : x ≤ box x.cap := fun _ => Extent.le_interval_cap _

@[simp] lemma volOn_std : x.std.volOn D = x.volOn D := by simp [Box.volOn, volOn, std]

lemma volOn_pos : 0 < x.volOn D ↔ ∀ j ∈ D, 0 < (x j).width := by
  rw [← volOn_std, Box.volOn_pos]; simp [std]

lemma center_le : x.center ≤ box x.price := fun _ => Extent.center_le _

@[simp] lemma cap_box : (box (z := z) B).cap = B := funext fun _ => Extent.cap_interval _

@[simp] lemma price_box : (box (z := z) B).price = pointBox B.lo :=
  funext fun _ => Extent.price_interval _

@[simp] lemma center_apply (j) : x.center j = (x j).center := rfl

@[simp] lemma center_box : (box (z := z) B).center = box (pointBox B.lo) :=
  funext fun _ => Extent.center_interval _

@[simp] lemma center_zero : (0 : Ctx z I K).center = 0 :=
  funext fun _ => Extent.center_zero

lemma center_add : (x+y).center = x.center + y.center :=
  funext fun _ => Extent.center_add ..

/-- Width zero at every slot. -/
def Flat : Prop := ∀ j, (x j).width = 0

@[simp] lemma flat_zero : (0 : Ctx z I K).Flat := fun _ => Extent.width_zero

lemma flat_pointBox (f : Coord I K → ℝ) : (box (z := z) (pointBox f)).Flat := by
  intro j; simp

lemma flat_center : x.center.Flat := fun _ => Extent.width_center _

namespace Flat
variable {x y}

lemma add (h : x.Flat) (h' : y.Flat) : (x+y).Flat := fun j => by simp [h j,h' j]
lemma neg (h : x.Flat) : (-x).Flat := fun j => by simp [h j]

lemma center (h : x.Flat) : x.center = x := funext fun j => Extent.center_of (h j)

lemma std_add (h : y.Flat) (x) : std (x+y) = std x := by funext j; simp [std, h j]

lemma volOn_add (h : y.Flat) (x) : (x+y).volOn D = volOn x D := by
  simp only [← volOn_std, h.std_add]

end Flat

def put (j : Coord I K) (p : Extent z (slotKind j)) : Ctx z I K :=
  Function.update x j p

def only (j : Coord I K) (p : Extent z (slotKind j)) : Ctx z I K :=
  put 0 j p

def mix (D : Finset (Coord I K)) (x y : Ctx z I K) : Ctx z I K :=
  fun j => if j ∈ D then x j else y j

variable {x y D} {j j' : Coord I K} {p : Extent z (slotKind j)}

@[simp] lemma put_same : x.put j p j = p := Function.update_self ..
@[simp] lemma put_other (h : j' ≠ j) : x.put j p j' = x j' := Function.update_of_ne h ..

@[simp] lemma only_same : only j p j = p := put_same
@[simp] lemma only_other (h : j' ≠ j) : only j p j' = 0 := put_other h

@[simp] lemma mix_mem (h : j ∈ D) : mix D x y j = x j := _root_.ite_eq_left h
@[simp] lemma mix_notMem (h : j ∉ D) : mix D x y j = y j := _root_.ite_eq_right h

lemma flat_only (h : p.width = 0) : (only j p).Flat := by
  intro i; rcases eq_or_ne i j with rfl|e
  · simpa
  · simp [e]

lemma add_only : x + only j p = x.put j (x j + p) := by
  funext i; rcases eq_or_ne i j with rfl|e <;> simp_all

@[simp] lemma box_put (u) : box (z := z) (B.put j u) = (box B).put j (.interval u) := by
  funext i; rcases eq_or_ne i j with rfl|e
  · simp
  · simp [e]

@[simp] lemma box_only (u) : box (z := z) (Box.only j u) = only j (.interval u) := by
  simp [Box.only,only]

end Ctx


variable {D : Finset (Coord I K)}
variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

structure Dial (z : Ribbon) (D : Finset (Coord I K)) (A L : Type*)
    [Ring A] [Lattice L] [OrderBot L] extends Board D A L where
  tick : (j : Coord I K) → Extent z (slotKind j) → A
  tick_center (j p) : tick j p.center = tick j p
  commute_tick (j p j' p') : Commute (tick j p) (tick j' p')
  unit_tick {j} (h : j ∈ D) (p) : IsUnit (tick j p)
  bound_tick {j} (h : j ∈ D) (p) : toBoard.Bounds (tick j p) (Box.only j p.price)
  push_tick_add {j} (h : j ∈ D) (p q B) :
    push (tick j (p+q)) (W B) = push (tick j p) (push (tick j q) (W B))

namespace Dial

variable (m : Dial z D A L) {x y : Ctx z I K}
variable {j : Coord I K} {p q : Extent z (slotKind j)}

def spin (s : Finset (Coord I K)) (x : Ctx z I K) : A :=
  s.noncommProd (fun j => m.tick j (x j)) (fun _ _ _ _ _ => m.commute_tick ..)

/-- The extension to contexts (automatically zero on a negative active width). -/
def read (x : Ctx z I K) : L := m.push (m.spin D x) (m.W x.std)

variable {s : Finset (Coord I K)}

lemma spin_empty (x) : m.spin ∅ x = 1 := Finset.noncommProd_empty ..

lemma spin_insert (h : j ∉ s) (x) :
    m.spin (insert j s) x = m.tick j (x j) * m.spin s x :=
  Finset.noncommProd_insert_of_notMem s j _ _ h

lemma spin_congr (h : ∀ j ∈ s, x j = y j) : m.spin s x = m.spin s y :=
  Finset.noncommProd_congr rfl (fun j hj => congrArg _ (h j hj)) _

lemma commute_spin {a : A} (h : ∀ j p, Commute a (m.tick j p)) (s x) :
    Commute a (m.spin s x) := by
  induction s using Finset.induction_on with
  | empty => rw [spin_empty]; exact Commute.one_right _
  | insert _ _ hj ih => rw [spin_insert _ hj]; exact (h ..).mul_right ih

lemma unit_spin (h : s ⊆ D) (x) : IsUnit (m.spin s x) := by
  induction s using Finset.induction_on with
  | empty => rw [spin_empty]; exact isUnit_one
  | insert _ _ hj ih =>
    rw [Finset.insert_subset_iff] at h
    rw [spin_insert _ hj]; exact (m.unit_tick h.1 _).mul (ih h.2)

lemma push_swap (j p s x U) :
    m.push (m.spin s x) (m.push (m.tick j p) U) =
      m.push (m.tick j p) (m.push (m.spin s x) U) := by
  rw [← m.push_mul, ← m.push_mul,
    (m.commute_spin (m.commute_tick j p) s x).eq]

lemma spin_center (s x) : m.spin s x.center = m.spin s x :=
  Finset.noncommProd_congr rfl (fun _ _ => m.tick_center ..) _

lemma bounds_spin_aux (h : s ⊆ D) (x) :
    m.Bounds (m.spin s x) (Box.mix s x.price 0) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [spin_empty,show Box.mix ∅ x.price 0 = 0 by funext; simp]
    exact m.bounds_one
  | insert j s hj ih =>
    rw [Finset.insert_subset_iff] at h
    have eq : Box.mix (insert j s) x.price 0 =
        Box.only j (x j).price + Box.mix s x.price 0 := by
      funext k
      rcases eq_or_ne k j with rfl | e
      · simp [hj,Ctx.price]
      · rw [Pi.add_apply,Box.only_other e,zero_add]
        simp [Box.mix,e]
    rw [eq,spin_insert _ hj]
    exact (m.bound_tick h.1 _).mul (ih h.2)

lemma bounds_spin (x) : m.Bounds (m.spin D x) x.price :=
  fun B => (m.bounds_spin_aux le_rfl x B).trans
    (m.W_congr (fun _ hj => congrArg (_ + ·) (Box.mix_mem hj))).le

lemma push_spin_add (h : s ⊆ D) (x y B) :
    m.push (m.spin s (x+y)) (m.W B) =
      m.push (m.spin s x) (m.push (m.spin s y) (m.W B)) := by
  induction s using Finset.induction_on with
  | empty => simp [spin_empty]
  | insert j s hj ih =>
    rw [Finset.insert_subset_iff] at h
    simp only [spin_insert _ hj, m.push_mul, Pi.add_apply]
    rw [← push_swap, m.push_tick_add h.1, push_swap, push_swap, ih h.2, push_swap]

lemma push_spin_zero (h : s ⊆ D) (B) : m.push (m.spin s 0) (m.W B) = m.W B := by
  apply (m.pushUnit (m.unit_spin h 0).unit).injective
  simpa using (m.push_spin_add h 0 0 B).symm

lemma push_spin_only (hj : j ∈ D) (p) (B) :
    m.push (m.spin D (Ctx.only j p)) (m.W B) = m.push (m.tick j p) (m.W B) := by
  have key := m.spin_insert (Finset.notMem_erase j D) (Ctx.only j p)
  rw [Finset.insert_erase hj] at key
  rw [key]
  have e : m.spin (D.erase j) (Ctx.only j p) = m.spin _ 0 :=
    m.spin_congr fun _ h => Ctx.only_other (Finset.mem_erase.mp h).1
  rw [Ctx.only_same,e,m.push_mul,m.push_spin_zero (Finset.erase_subset ..)]

@[simp] lemma fin_read (x) : m.fin (m.read x) := m.fin_push _ (m.fin_W _)

lemma size_read (x) : m.size (m.read x) = m.density * x.volOn D := by
  rw [read,m.size_push (m.unit_spin le_rfl x) (m.fin_W _), m.size_W, Ctx.volOn_std]

lemma read_bot (hj : j ∈ D) (h : (x j).width ≤ 0) : m.read x = ⊥ :=
  m.eq_bot (m.fin_read _) (by
    rw [size_read, Ctx.volOn, Finset.prod_eq_zero hj (max_eq_right h),mul_zero])

lemma read_congr (h : ∀ j ∈ D, x j = y j) : m.read x = m.read y := by
  rw [read,read,spin_congr m h,m.W_congr (B:=x.std) (C:=y.std)
    (fun j hj => by simp [Ctx.std,h j hj])]

@[simp] lemma read_box (B) : m.read (.box B) = m.W B := by
  have hb := m.bounds_spin (.box B)
  rw [Ctx.price_box] at hb
  have : (Ctx.box (z := z) B).std + pointBox B.lo = B := by
    funext j
    ext <;> simp [Ctx.std,Box.lo, NonemptyInterval.length,(B j).fst_le_snd]
  rw [read,hb.push_point (m.unit_spin le_rfl _),this]

lemma push_read (y x) : m.push (m.spin D y) (m.read x) = m.read (x+y.center) := by
  rw [read,read,(y.flat_center).std_add,add_comm x,
    push_spin_add m le_rfl,m.spin_center]

lemma push_tick_read (hj : j ∈ D) (p x) :
    m.push (m.tick j p) (m.read x) = m.read (x + .only j p.center) := by
  let y := Ctx.only j p.center
  have flat : y.Flat := Ctx.flat_only (Extent.width_center p)
  change _ = m.read (x+y)
  rw [read,read,flat.std_add,m.push_spin_add le_rfl,m.push_spin_only hj,m.tick_center,m.push_swap]

lemma read_compare (h : ∀ j ∈ D, x j ≤ y j) : m.read x ≤ m.read y := by
  by_cases hx : ∀ j ∈ D, 0 ≤ (x j).width
  swap
  · push Not at hx
    obtain ⟨j,hj,hw⟩ := hx
    rw [m.read_bot hj hw.le]; exact bot_le
  have e := m.push_spin_add le_rfl y (x-y) x.std
  rw [add_sub_cancel] at e
  rw [read,e,read]
  refine m.push_mono _ ((m.bounds_spin _ _).trans (m.W_compare fun j hj => ?_))
  have hp := Extent.price_le_std (p := x j - y j) (x := 0) (by simpa using h j hj)
  rw [Extent.width_sub,zero_sub,neg_sub] at hp
  have w := sub_nonneg.mpr (Extent.width_mono (h j hj))
  exact (add_le_add (le_refl (seg 0 _)) hp).trans (by simp [seg_add_seg (hx j hj) w,Ctx.std])

lemma read_mono : Monotone m.read := fun _ _ h => m.read_compare fun j _ => h j

/-- Translation formula with any decomposition into box plus center. -/
lemma recipe {B} (y : Ctx z I K)
    (h : ∀ j ∈ D, x j = (.interval (B j)) + (y j).center) :
    m.read x = m.push (m.spin D y) (m.W B) := by
  rw [← read_box,push_read]; exact m.read_congr h

lemma push_read_le {a : A} {B : Box (Coord I K)} (hb : m.Bounds a B)
    (hc : ∀ j ∈ D, ∀ p, Commute a (m.tick j p)) (x) :
    m.push a (m.read x) ≤ m.read (x + .box B) := by
  by_cases hx : ∀ j ∈ D, 0 ≤ (x j).width
  swap
  · push Not at hx
    obtain ⟨j,hj,hw⟩ := hx
    rw [m.read_bot hj hw.le, m.push_bot]; exact bot_le
  have hm (s) (h : s ⊆ D) : Commute a (m.spin s x) := by
    induction s using Finset.induction_on with
    | empty => rw [spin_empty]; exact Commute.one_right _
    | insert _ _ hj ih =>
      rw [Finset.insert_subset_iff] at h
      rw [spin_insert _ hj]; exact (hc _ h.1 _).mul_right (ih h.2)
  rw [read, ← m.push_mul, (hm _ le_rfl).eq,m.push_mul]
  refine (m.push_mono _ (hb _)).trans (m.recipe x ?_).ge
  intro j hj
  simp only [Pi.add_apply,Ctx.box_apply,Ctx.std, Extent.interval_add,
    Extent.interval_seg _ _ (hx j hj), Extent.center]
  abel

/-- Uniqueness on active contexts. Only arithmetic translations need to be tested. -/
lemma read_unique (V : Ctx z I K → L)
    (hc : ∀ x y, (∀ j ∈ D, x j = y j) → V x = V y)
    (hb : ∀ B, V (.box B) = m.W B)
    (hz : ∀ x, ∀ j ∈ D, (x j).width < 0 → V x = ⊥)
    (ht : ∀ i, (i,none) ∈ D → ∀ p y,
      m.push (m.tick (i,none) p) (V y) = V (y + .only (i,none) p.center)) :
    m.read = V := by
  funext x
  by_cases hx : ∀ j ∈ D, 0 ≤ (x j).width
  swap
  · push Not at hx
    obtain ⟨j,hj,hw⟩ := hx
    rw [m.read_bot hj hw.le,hz _ _ hj hw]
  let B : Box (Coord I K)
    | j@(_,none) => x.std j
    | j@(_,some _) => x.cap j
  have h (s) (hs : s ⊆ D) :
      m.read (Ctx.mix s x (.box B)) = V (Ctx.mix s x (.box B)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show Ctx.mix ∅ x (.box B) = .box B by funext; simp,m.read_box,hb]
    | insert j s hj ih =>
      rw [Finset.insert_subset_iff] at hs
      have he :
          Ctx.mix (insert j s) x (.box B) =
            Ctx.mix s x (.box B) + Ctx.only j (x j - .interval (B j)) := by
        funext k
        rcases eq_or_ne k j with rfl | e
        · simp [hj]
        · simp [Ctx.mix,e]
      rw [he]
      rcases j with ⟨i,_ | k⟩
      · have : x (i,none) - .interval (B (i,none)) = (x (i,none)).center := by
          simp [Extent.center,B,Ctx.std,Extent.interval_seg _ _ (hx _ hs.1)]
        rw [this,← ht i hs.1,← m.push_tick_read hs.1,ih hs.2]
      · have e : x (i,some k) = .interval (B (i,some k)) := by
          have h := sub_nonneg.mp ((hx _ hs.1).trans (x (i,some k)).width_le)
          simp [B,Ctx.cap,Extent.cap,Extent.interval_seg _ _ h]
        rw [e,sub_self,show Ctx.only (z := z) (i,some k) 0 = 0 by
          funext j; rcases eq_or_ne j (i,some k) with rfl|h; exact Ctx.only_same; exact Ctx.only_other h,add_zero]
        exact ih hs.2
  have e : ∀ j ∈ D, Ctx.mix D x (.box B) j = x j := fun _ => Ctx.mix_mem
  rw [← m.read_congr e,h _ le_rfl,hc _ _ e]

/-! ### Freezing -/

section Freeze
variable [DecidableEq (Coord I K)]

def freeze (h : s ⊆ D) (F : Box (Coord I K)) : Dial z s A L where
  toBoard := m.toBoard.freeze h F
  tick := m.tick
  tick_center := m.tick_center
  commute_tick := m.commute_tick
  unit_tick hj := m.unit_tick (h hj)
  bound_tick hj _ := (m.bound_tick (h hj) _).freeze
    (fun _ he => Box.only_other (ne_of_mem_of_not_mem hj he).symm) _ _
  push_tick_add hj _ _ _ := m.push_tick_add (h hj) ..

lemma read_freeze (h : s ⊆ D) (F x) :
    (m.freeze h F).read x = m.read (Ctx.mix s x (.box F)) := by
  rw [(m.freeze h F).read_unique (fun x => m.read (Ctx.mix s x (.box F)))]
  · intro x y e; congr 1
    funext j
    by_cases hj : j ∈ s
    · simpa [hj] using e j hj
    · simp [hj]
  · intro B
    rw [show Ctx.mix s (.box B) (.box (z := z) F) = .box (Box.mix s B F) by
      funext j; by_cases hj : j ∈ s <;> simp [hj],m.read_box]
    rfl
  · intro x j hj w
    exact m.read_bot (h hj) (by simpa [hj] using w.le)
  · intro i hi p y
    change m.push (m.tick _ p) _ = _
    rw [m.push_tick_read (h hi)]
    congr 1
    funext j; by_cases hj : j ∈ s
    · simp [hj]
    · simp [hj,(ne_of_mem_of_not_mem hi hj).symm]

end Freeze

def Meets : Prop :=
  ∀ x y, m.read (x ⊓ y) = m.read x ⊓ m.read y

lemma meets_of_unary
    (h : ∀ j ∈ D, ∀ B p q,
      m.read ((Ctx.box B).put j p) ⊓ m.read ((Ctx.box B).put j q) ≤
        m.read ((Ctx.box B).put j (p ⊓ q))) :
    m.Meets := by
  -- Translating both, may assume the minimum has no displacement.
  suffices aux : ∀ x y, (x ⊓ y).center = 0 → m.read x ⊓ m.read y ≤ m.read (x ⊓ y) by
    intro x y
    refine le_antisymm (le_inf (m.read_mono inf_le_left) (m.read_mono inf_le_right)) ?_
    let t := -(x ⊓ y).center
    have e : t.center = t := (x ⊓ y).flat_center.neg.center
    apply (m.push_le_push_iff (m.unit_spin le_rfl t)).mp
    rw [m.push_inf (m.unit_spin le_rfl t), m.push_read,m.push_read,m.push_read, e, inf_add]
    exact aux _ _ (by rw [← inf_add,Ctx.center_add,e]; exact add_neg_cancel _)
  intro x y he
  let a := x ⊓ y
  let V := m.read x ⊓ m.read y
  let B := (x ⊔ y).cap
  have hx : x ≤ .box B := le_sup_left.trans (x ⊔ y).le_box_cap
  have hy : y ≤ .box B := le_sup_right.trans (x ⊔ y).le_box_cap
  have top : V ≤ m.W B := inf_le_of_left_le (by rw [← read_box]; exact m.read_mono hx)
  have single (j) (hj : j ∈ D) : V ≤ m.read ((Ctx.box B).put j (a j)) := by
    have step (w : Ctx z I K) (hw : w ≤ .box B) :
        m.read w ≤ m.read ((Ctx.box B).put j (w j)) := by
      refine m.read_compare fun k _ => ?_
      rcases eq_or_ne k j with rfl|e
      · simp
      · rw [Ctx.put_other e]; exact hw k
    exact (inf_le_inf (step x hx) (step y hy)).trans (h j hj B _ _)
  by_cases hV : V ≤ ⊥
  · exact hV.trans bot_le
  have at_slot (j) (hj : j ∈ D) : a j = .interval (a.std j) := by
    have hn : 0 ≤ (a j).width :=
      le_of_not_gt fun hn => hV ((single j hj).trans_eq (m.read_bot hj (by simpa using hn.le)))
    have hd : (a j).center = 0 := congrFun he j
    rw [Ctx.std,Extent.interval_seg _ _ hn]
    exact sub_eq_zero.mp hd

  have step (s) (hs : s ⊆ D) : V ≤ m.W (Box.mix s a.std B) := by
    induction s using Finset.induction_on with
    | empty =>
      exact top.trans_eq (m.W_congr (by simp))
    | insert j s hj ih =>
      rw [Finset.insert_subset_iff] at hs
      have hjV := single j hs.1
      rw [at_slot j hs.1,← Ctx.box_put,m.read_box] at hjV
      have hboth := le_inf (ih hs.2) hjV
      rw [m.W_inf] at hboth
      refine hboth.trans (m.W_compare fun k hk => ?_)
      rcases eq_or_ne k j with rfl|e
      · have hle : a.std k ≤ B k :=
          (Extent.interval_le_interval (z:=z) (k:=slotKind k) ..).mp (by
            rw [← at_slot k hk]; exact (inf_le_left.trans hx) k)
        simp [Box.clip,hj,clipInto_self hle]
      · refine clipInto_le.trans ?_
        by_cases hks : k ∈ s <;> simp [hks,e]
  rw [← m.read_congr (x := Ctx.box (Box.mix D a.std B)) (y := x⊓y)
    (fun j hj => by simpa [hj,a] using (at_slot j hj).symm),m.read_box]
  exact step _ le_rfl

end Dial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
