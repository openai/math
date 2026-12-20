module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Pair
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-!
# Transport of placements through UP links
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Filter

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {C : Sheet} [C.Length] {D : Sheet}
  {F : (UP U (fun _ => C)).Map D}

/-- Operators track through a UP link. -/
def Tracks (x : F.UPLink) (f : ∀ i, (x.src i).End) (d : x.tgt.End) : Prop :=
  x.Arr x (fun i => (f i).arr) d.arr


namespace Tracks

variable {x : F.UPLink} {f g : ∀ i, (x.src i).End} {d e : x.tgt.End}

theorem arr (h : Tracks x f d) : x.Arr x (fun i => (f i).arr) d.arr := h

theorem exists_op (x : F.UPLink) (f : ∀ i, (x.src i).End) : ∃ d, Tracks x f d :=
  ⟨⟨x.arr x (fun i => (f i).arr), ⟨by simp, by simp⟩⟩,
    x.arr_self x (.of_forall fun i => (f i).on)⟩

theorem one (x : F.UPLink) : Tracks x (fun _ => 1) 1 := Map.UPLink.Arr.id x

theorem zero (x : F.UPLink) : Tracks x (fun _ => 0) 0 := Map.UPLink.Arr.zero x x

theorem add (h : Tracks x f d) (k : Tracks x g e) :
    Tracks x (fun i => f i + g i) (d + e) := h.arr.add k.arr

theorem sub (h : Tracks x f d) (k : Tracks x g e) :
    Tracks x (fun i => f i - g i) (d - e) := h.arr.sub k.arr

theorem mul (h : Tracks x f d) (k : Tracks x g e) :
    Tracks x (fun i => f i * g i) (d * e) := h.arr.comp k.arr

theorem natCast (x : F.UPLink) (n : ℕ) : Tracks x (fun _ => ↑n) ↑n := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact zero _
  | succ n ih => simp only [Nat.cast_succ]; exact ih.add (one _)


theorem sum {α : Type*} {p : α → ∀ i, (x.src i).End} {q : α → x.tgt.End}
    (s : Finset α) (h : ∀ j, Tracks x (p j) (q j)) :
    Tracks x (fun i => ∑ j ∈ s, p j i) (∑ j ∈ s, q j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | insert j _ hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

end Tracks

variable [C.Tensor] [C.Rectangle] [D.Tensor] [D.Rectangle] [F.PP]

/-- Slot actions transport through two links. -/
structure Placed (x y : F.UPLink)
    (s : ∀ i, Slot (x.src i) (y.src i)) (t : Slot x.tgt y.tgt) : Prop where
  op {f d} : Tracks x f d → Tracks y (fun i => (s i).op (f i)) (t.op d)
  cut {A a} : x.Cut A a → y.Cut (fun i => (s i).cut (A i)) (t.cut a)

namespace Placed

theorem comp {x y z : F.UPLink} {r s t u}
    (h : Placed y z s u) (k : Placed x y r t) :
    Placed x z (fun i => (s i).comp (r i)) (u.comp t) where
  op hf := h.op (k.op hf)
  cut ha := h.cut (k.cut ha)


theorem ofIso {x y : F.UPLink} {a b}
    (h : x.Arr y a b) (ha : ∀ i, a i :ₒ x.src i ⟶ y.src i)
    (hi : ∀ i, (a i).Iso) :
    Placed x y (fun i => Slot.ofIso (a i) (ha i) (hi i))
      (Slot.ofIso b h.on (h.iso (.of_forall hi))) where
  op hf := h.comp (hf.arr.comp (h.inv (.of_forall hi)))
  cut hu := h.map hu

theorem ofEq {x y : F.UPLink} (h : x = y) :
    Placed x y (fun _ => Slot.ofEq (by rw [h])) (Slot.ofEq (by rw [h])) := by
  cases h
  exact ofIso (Map.UPLink.Arr.id x) (fun _ => by wt) (fun _ => by wt)

variable [C.ProductLength] [C.Reg] [F.Sym]

theorem swap (x y : F.UPLink) :
    Placed (x * y) (y * x) (fun i => Slot.swap (x.src i) (y.src i))
      (Slot.swap x.tgt y.tgt) :=
  ofIso (Map.UPLink.Arr.swap x y) (fun _ => by wt) (fun _ => by wt)

theorem revTest (x y : F.UPLink) :
    Placed (x * x * y) (x * x * y) (fun i => Slot.revTest (x.src i) (y.src i))
      (Slot.revTest x.tgt y.tgt) :=
  ofIso ((Map.UPLink.Arr.swap x x).mul (.id y)) (fun _ => by wt) (fun _ => by wt)

variable [F.Total]

theorem right (x y : F.UPLink) :
    Placed x (x * y) (fun i => Slot.right (x.src i) (y.src i))
      (Slot.right x.tgt y.tgt) where
  op hf := hf.arr.mul (.id y)

  cut ha := (ha.inf (.full x)).mul (.full y)

theorem left (x y : F.UPLink) :
    Placed y (x * y) (fun i => Slot.left (x.src i) (y.src i))
      (Slot.left x.tgt y.tgt) :=
  (swap y x).comp (right y x)

theorem mid (x y z : F.UPLink) :
    Placed (x * z) (x * y * z) (fun i => Slot.mid (x.src i) (y.src i) (z.src i))
      (Slot.mid x.tgt y.tgt z.tgt) := by
  have h : (x * z * y).Arr (x * y * z) (fun i => (x.src i).id * (z.src i).swap (y.src i))
      (x.tgt.id * z.tgt.swap y.tgt) := by
    rw [mul_assoc, mul_assoc]
    exact (Map.UPLink.Arr.id x).mul (.swap z y)
  exact (ofIso h (fun _ => by wt) (fun _ => by wt)).comp (right (x * z) y)

theorem amp (x y : F.UPLink) :
    Placed (x * x) (x * y * (x * y)) (fun i => Slot.amp (x.src i) (y.src i))
      (Slot.amp x.tgt y.tgt) :=
  (ofEq (mul_assoc (x * y) x y)).comp ((right (x * y * x) y).comp (mid x y x))

theorem ampTest (x y z : F.UPLink) :
    Placed (x * x) (x * y * (x * y) * z)
      (fun i => Slot.ampTest (x.src i) (y.src i) (z.src i))
      (Slot.ampTest x.tgt y.tgt z.tgt) :=
  (right (x * y * (x * y)) z).comp (amp x y)


theorem test₁ (x y : F.UPLink) :
    Placed (x * x * y) (x * x * (x * (y * y)))
      (fun i => Slot.test₁ (x.src i) (y.src i))
      (Slot.test₁ x.tgt y.tgt) :=
  (mid x x (x * (y * y))).comp <|
    (ofEq (mul_assoc x x (y * y))).comp <|
    (ofEq (mul_assoc (x * x) y y)).comp <| right (x * x * y) y

theorem test₂ (x y : F.UPLink) :
    Placed (x * x * y) (x * x * (x * (y * y)))
      (fun i => Slot.test₂ (x.src i) (y.src i))
      (Slot.test₂ x.tgt y.tgt) :=
  (ofEq (mul_assoc x x (x * (y * y))).symm).comp <|
    (left x _).comp <|
    (ofEq (mul_assoc x x (y * y))).comp <|
    (ofEq (mul_assoc (x * x) y y)).comp <| mid (x * x) y y

end Placed
end OAI.NumberTheory.BSD.RADCOM.Split
