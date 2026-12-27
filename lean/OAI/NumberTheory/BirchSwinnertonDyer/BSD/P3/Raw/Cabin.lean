module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee

/-!
# Test cabins

A finite block in which we can read scalar cell formulas (and hence
also work with chart-level slots at arbitrary tops). This file:
geometry and folios.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory
open SharedCat P2 P4

structure Cabin (C : Context) where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  [ne : Nonempty I]
  B : AxBlock ℝ I
  allows : C.model.Allows B

namespace Cabin
attribute [instance] fin ord ne

variable {C : Context} (b : Cabin C)

abbrev k := b.B.k
abbrev range := Set.range b.k

abbrev refined := b.B.map phy
abbrev phys := b.refined.map (.subtype _)
abbrev T := Twist b.I Pole Seam

@[instance_reducible] def W : WX C where
  α := Unit
  I := b.I
  b := ⟨0,0⟩
  B _ := b.B
  allows _ := b.allows

lemma block : C.Block b.range := b.W.block ()

/-- Inner name, for a live axis in range. -/
def axis : ℝ → b.I := Function.invFun b.k

@[simp] lemma axis_k (i) : b.axis (b.k i) = i := Function.leftInverse_invFun b.k.injective i

lemma k_axis {i} (h : i ∈ b.range) : b.k (b.axis i) = i := Function.invFun_eq h

lemma axis_inj : b.range.InjOn b.axis :=
  fun _ hi _ hj h => (b.k_axis hi).symm.trans ((congrArg b.k h).trans (b.k_axis hj))

/-- Minimal allowed support for chosen axes. -/
@[instance_reducible] def little (C : Context) {ι : Type} [Fintype ι] [LinearOrder ι]
    [Nonempty ι] (k : ι ↪ ℝ) (hk : ∀ i, k i ∈ C.model.axes) : Cabin C :=
  ⟨ι, C.model.block k, C.model.allows_block hk⟩

lemma exists_cabin {s : Set ℝ} (h : C.Block s) : ∃ b : Cabin C, s ⊆ b.range := by
  let i := Classical.ofNonempty (α := C.model.axes)
  let t := s ∪ ({i.val} : Set ℝ)
  have ht : C.Block t := h.union (.singleton i.property)
  let := ht.finite.fintype
  let : Nonempty t := ⟨⟨i.val,Or.inr rfl⟩⟩
  exact ⟨little C (.subtype (· ∈ t)) (fun j => ht.subset j.property),
    fun x hx => ⟨⟨x,.inl hx⟩,rfl⟩⟩

instance : Preorder (Cabin C) := .lift range

instance : Nonempty (Cabin C) := ⟨(exists_cabin (.empty C)).choose⟩

instance : IsDirectedOrder (Cabin C) :=
  ⟨fun a b => let ⟨c,h⟩ := exists_cabin (a.block.union b.block)
              ⟨c,Set.union_subset_iff.mp h⟩⟩

open Filter

lemma eventually_contains {s : Set ℝ} (h : C.Block s) :
    ∀ᶠ b : Cabin C in atTop, s ⊆ b.range :=
  let ⟨b,hb⟩ := exists_cabin h
  (eventually_ge_atTop b).mono fun _ he => hb.trans he

variable (D : Sheet C) (a : Spokes)

def Room : Prop := D.box.live ⊆ b.range

structure Covers : Prop where
  room : b.Room D
  face : ↑a.face ⊆ b.range
  valid : Valid C a

lemma room_base : b.Room (.base C) := by simp [Room]

lemma eventually_room : ∀ᶠ b : Cabin C in atTop, b.Room D :=
  eventually_contains ⟨D.box.finite_live, D.live⟩

lemma eventually_covers {a} (h : Valid C a) :
    ∀ᶠ b : Cabin C in atTop, b.Covers D a :=
  ((eventually_room D).and (eventually_contains ⟨a.face.finite_toSet, h.live⟩)).mono
    fun _ ⟨hr,ha⟩ => ⟨hr,ha,h⟩

lemma Covers.root {b : Cabin C} {D a} (h : b.Covers D a) :
    a.root ∈ b.range := h.face a.root_mem

lemma Covers.axes {b : Cabin C} {D a} (h : b.Covers D a) :
    (D.ribbon a).axes C ⊆ b.range :=
  Set.union_subset h.face h.room

/-- Rectangle. -/
def rect : b.T := Twist.rectangle fun i => D (b.k i)

lemma rect_mono : Monotone b.rect :=
  fun _ _ h => (Twist.rectangle_le_rectangle ..).mpr (fun _ => h _)

def seam (i : ℝ) : Cut b.T :=
  seamCut (b.axis i) (b.axis a.root) ⟨(a.spoke i).seam,(a.spoke i).seam_nonneg⟩

/-- Leaf order is arbitrary, unchanged when changing sheet. -/
def spokes : List (Cut b.T) :=
  (a.face.erase a.root).toList.map (b.seam a)

lemma mem_spokes {p} : p ∈ b.spokes a ↔ ∃ i, a.Leaf i ∧ b.seam a i = p := by
  simp [spokes, Stars.Aster.Leaf, and_comm]

lemma seam_mem {i} (h : a.Leaf i) : b.seam a i ∈ b.spokes a :=
  (b.mem_spokes a).mpr ⟨_,h,rfl⟩

lemma spokes_eq_nil (e : a.face = {a.root}) : b.spokes a = [] := by
  simp [spokes, e]

@[simp] lemma spokes_single (i) : b.spokes (.single i) = [] := b.spokes_eq_nil _ rfl

lemma spokes_edge {i} (ne : i ≠ a.root) (e : a.face = {i,a.root}) :
    b.spokes a = [b.seam a i] := by
  simp [spokes, e, Finset.erase_insert_of_ne ne]

abbrev Ceiling := Wide.Pole (Place ℚ)

def rise : Ceiling →+o b.T :=
  (Twist.unaryHom (b.axis a.root)).comp
    { toFun := Pole.uniform
      map_add' := Pole.uniform_add
      map_zero' := Pole.uniform_zero
      monotone' := fun _ _ h => Pole.uniform_le.mpr h }

lemma rise_apply (o) :
    b.rise a o = Twist.unary (b.axis a.root) (Pole.uniform o) := rfl

@[simp] lemma rise_le (o o') : b.rise a o ≤ b.rise a o' ↔ o ≤ o' :=
  (Twist.unary_le_unary ..).trans Pole.uniform_le

/-- Top twist. -/
def top (o : Ceiling) : b.T := b.rect D + b.rise a o

@[simp] lemma top_zero : b.top D a 0 = b.rect D := by simp [top]

@[simp] lemma top_le (o o') :
    b.top D a o ≤ b.top D a o' ↔ o ≤ o' := by simp [top]

lemma top_mono {E : Sheet C} {a' : Spokes} (d : D ≤ E)
    (r : a.root = a'.root) {o o'} (e : o ≤ o') :
    b.top D a o ≤ b.top E a' o' :=
  add_le_add (b.rect_mono d) <| by
    rw [rise_apply,r,← rise_apply]
    exact (b.rise_le ..).mpr e

def stamp (p : Cut Pole) : Cut b.T := unaryCut (b.axis a.root) p

def mark (v : Place ℚ) (t : ℝ) : Cut Pole :=
  ⟨max t 0 • Pole.atBase v, smul_nonneg (le_max_right ..) (Pole.atBase_nonneg _)⟩

lemma stamp_mark (v t) :
    (b.stamp a (mark v t)).val = b.rise a (Finsupp.single v (max t 0)) := by
  rw [rise_apply, Pole.uniform_single]; rfl

/-- Rectangle folio. -/
@[instance_reducible] def cover : Folio b.T := ⟨[],b.rect D⟩

/-- Regular star folio. -/
@[instance_reducible] def page : Folio b.T := ⟨b.spokes a,b.rect D⟩

/-- With meromorphic top. -/
@[instance_reducible] def upper (o : Ceiling) : Folio b.T :=
  ⟨b.spokes a,b.top D a o⟩

/-- With meromorphic top and pin marking. -/
@[instance_reducible] def marked (o : Ceiling) (p : Cut Pole) : Folio b.T :=
  ⟨b.stamp a p :: b.spokes a,b.top D a o⟩

/-- Band-reading folio. -/
abbrev slice (v : Place ℚ) (k l : ℝ) : Folio b.T :=
  b.marked D a (Finsupp.single v (-k)) (mark v (l-k))

@[simp] lemma upper_zero : b.upper D a 0 = b.page D a := by
  simp [upper,page]

lemma cover_mono : Monotone b.cover :=
  fun _ _ d => Folio.le_of_subset (b.rect_mono d) (by simp [cover])

lemma cover_le_page : b.cover D ≤ b.page D a :=
  Folio.le_of_subset le_rfl (by simp [cover])

lemma page_le_upper : b.page D a ≤ b.upper D a 0 := by simp

lemma upper_le_page : b.upper D a 0 ≤ b.page D a := by simp

@[simp] lemma upper_le (o o') : b.upper D a o ≤ b.upper D a o' ↔ o ≤ o' :=
  ⟨fun h => (b.top_le ..).mp h.1, fun h => Folio.le_of_subset
    ((b.top_le ..).mpr h) (by simp [upper])⟩

lemma upper_mono : Monotone (b.upper D a) := fun _ _ => (b.upper_le ..).mpr

lemma upper_marked (o p) : b.upper D a o ≤ b.marked D a o p :=
  Folio.le_of_subset le_rfl fun _ => List.mem_cons_of_mem _

lemma upper_slice (v k l) :
    b.upper D a (Finsupp.single v (-k)) ≤ b.slice D a v k l :=
  b.upper_marked ..

lemma slice_bottom (v k l) :
    (b.slice D a v k l).d - b.stamp a (mark v (l-k)) =
      b.top D a (Finsupp.single v (-max k l)) := by
  rw [stamp_mark]
  unfold slice marked
  change b.rect D + b.rise a _ - _ = _
  rw [add_sub_assoc, ← map_sub, ← Finsupp.single_sub]
  rw [show -k - max (l-k) 0 = -max k l by
    rcases le_total k l with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]; abel
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h, sub_zero]]
  rfl

lemma slice_anti (v) {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    b.slice D a v k l ≤ b.slice D a v k' l' := by
  have h : (b.slice D a v k l).d ≤ (b.slice D a v k' l').d :=
    (b.top_le ..).mpr (Finsupp.single_le_single.mpr (neg_le_neg hk))
  refine ⟨h, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · refine ⟨_,List.mem_cons_self,?_⟩
    rw [slice_bottom,slice_bottom,top_le,Finsupp.single_le_single,neg_le_neg_iff]
    exact max_le_max hk hl
  · exact ⟨p,List.mem_cons_of_mem _ hp,sub_le_sub_right h _⟩

section
variable {i : ℝ} {p : Pole}

lemma rect_add {E : Sheet C} (hi : i ∈ b.range) (h : E i = D i + p)
    (hoff : ∀ j, j ≠ i → E j = D j) :
    b.rect E = b.rect D + Twist.unary (b.axis i) p := by
  apply Twist.ext
  · funext j
    obtain rfl|ne := eq_or_ne j (b.axis i)
    · simp [rect,b.k_axis hi,h]
    · have nne : b.k j ≠ i := ne_of_apply_ne b.axis (by simpa)
      simp [rect,ne,hoff _ nne]
  · simp [rect]

lemma rect_update (hi : i ∈ b.range) (hp : 0 < p.width) :
    b.rect (D.update (b.block.subset hi) hp) =
      b.rect D + Twist.unary (b.axis i) (p - D i) :=
  b.rect_add D hi (by simp) (fun j h => by simp [h])

lemma top_update (hi : i ∈ b.range) (hp : 0 < p.width) (o) :
    b.top (D.update (b.block.subset hi) hp) a o =
      b.top D a o + Twist.unary (b.axis i) (p - D i) := by
  rw [top,top,b.rect_update D hi]; abel

variable {b D a}
lemma Room.update (h : b.Room D) (hi : i ∈ b.range) (hp : 0 < p.width) :
    b.Room (D.update (b.block.subset hi) hp) := by
  intro j hj
  obtain rfl|ne := eq_or_ne j i
  · exact hi
  exact h (by simpa [ne] using hj)

lemma Covers.update (h : b.Covers D a) (hi : i ∈ b.range) (hp : 0 < p.width) :
    b.Covers (D.update (b.block.subset hi) hp) a :=
  ⟨h.room.update hi hp,h.face,h.valid⟩
end

end Cabin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
