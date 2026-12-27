module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shoulder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Detecting equations from high points

A coherence proof pattern for matrix transactions. A beacon supplies
a relation (“reading”) from high dynamic points into a simpler type,
e.g., global raw vectors. The relation need only be total at high
degrees. It identifies points. To prove an equation on points, reduce
each variable to those with readings, and produce matching readings.

No check of the twist degree is required at low twists: affine maps
are determined on the high region too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
namespace BSD
open SharedCat P2

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]
variable {T U V : Type*}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U]
variable [AddCommGroup V] [Preorder V]
variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

theorem P2.RayData.nonempty_high [IsDirectedOrder A]
    {p : T → Prop} (h : ∀ᶠ d in r.high, p d) : ∃ d, p d :=
  let ⟨_,ha⟩ := ((r.eventually_high.mp h) 0 ⟨fun _ => ⟨_,Set.univ_nonempty⟩⟩).exists
  ⟨_,ha⟩

namespace SharedCat.TMap

theorem ext_high [IsDirectedOrder A] {f g : TMap T U}
    (high : ∀ᶠ d in r.high, f d = g d) : f = g := by
  have lin (x : T) : f.lin x = g.lin x := by
    obtain ⟨d,h,k⟩ := RayData.nonempty_high (high.and ((r.high_shift x).eventually high))
    change f (d+x) = g (d+x) at k
    rw [f.add, g.add, h] at k
    exact add_left_cancel k
  obtain ⟨d,h⟩ := RayData.nonempty_high high
  ext x
  rw [← sub_left_inj (a := f d), f.sub_apply, h, g.sub_apply, lin]

end SharedCat.TMap

namespace P2

variable [IsOrderedAddMonoid U] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable [HasVectors C] [HasVectors D] [HasVectors E]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}


/-- A supply of readings of high points. -/
structure Beacon {α : Type*} (r : RayData I A T) (Read : Pt X → α → Prop) : Prop where
  weak : r.IsWeak X
  enough : ∀ᶠ d in r.high, ∀ v, ∃ a, Read ⟨d,v⟩ a
  faithful : ∀ {x y a}, Read x a → Read y a → x = y

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]

theorem Pt.ext_high (hY : s.IsWeak Y) {f g : Pt X → Pt Y}
    (hf : Flow r s f) (hg : Flow r s g)
    (high : ∀ᶠ d in r.high, ∀ v, f ⟨d,v⟩ = g ⟨d,v⟩) : f = g := by
  obtain ⟨τ,_,ht⟩ := hf.follows
  obtain ⟨σ,_,hs⟩ := hg.follows
  have e : τ = σ := TMap.ext_high (r := r) (high.mono fun d h =>
    (ht ⟨d,0⟩).symm.trans ((congrArg deg (h 0)).trans (hs ⟨d,0⟩)))
  exact funext (fun x => eq_high hY hf hg x (by rw [ht, hs, e]) high)

variable {α β : Type*} {M : Pt X → α → Prop} {N : Pt Y → β → Prop}

/-- Check an equation in one variable on points with readings. -/
theorem Beacon.test (x : Beacon r M) (y : Beacon s N)
    {f g : Pt X → Pt Y}
    (hf : Pt.Flow r s f) (hg : Pt.Flow r s g) (p : Pt X)
    (test : ∀ u a, M u a → f u = g u) : f p = g p :=
  congrFun (Pt.ext_high y.weak hf hg (x.enough.mono fun _ h v =>
    let ⟨a,ha⟩ := h v
    test _ a ha)) p

end P2
end BSD

namespace BSD.P2.Shoulder
open SharedCat

universe h

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {A B H : Type}
  [AddCommGroup A] [PartialOrder A]
  [AddCommGroup B] [PartialOrder B]
  [AddCommGroup H] [PartialOrder H]
variable {P Q R : Type*}
  [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable [HasVectors P] [HasVectors Q] [HasVectors R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
  {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

variable (D : Shoulder r X) (E : Shoulder s Y) (G : Shoulder t Z)

@[instance_reducible] def encode {x} (h : D.wide x) (v : Vec (D.atD h)) : Pt X :=
  ⟨x,(v.push (reps P)).ap (D.iso h).inv⟩

@[simp] theorem deg_encode {x} (h : D.wide x) (v) :
    (D.encode h v).deg = x := rfl

theorem encode_injective {x} (h : D.wide x) :
    Function.Injective (D.encode h) := by
  intro v w e
  have ev := eq_of_heq ((Pt.mk.inj e).2)
  exact Vec.push_injective (reps P) (Vec.ap_injective (D.iso h).inv ev)

theorem exists_encode (x : Pt X) (h : D.wide x.deg) :
    ∃ v, x = D.encode h v := by
  obtain ⟨v,e⟩ := Vec.push_surjective (reps P) (x.val.ap (D.iso h).hom)
  exact ⟨v, congrArg (Pt.mk x.deg) (by rw [e, Vec.ap_inv_ap_hom])⟩

theorem eq_encode_iff {x} (h : D.wide x) (w : Vec ((Γ X).obj x)) (v : Vec (D.atD h)) :
    (⟨x,w⟩ : Pt X) = D.encode h v ↔
      w.ap (D.iso h).hom = v.push (reps P) := by
  constructor
  · intro e
    rw [eq_of_heq ((Pt.mk.inj e).2), Vec.ap_hom_ap_inv]
  · intro e
    exact congrArg (Pt.mk x) (by rw [← e, Vec.ap_inv_ap_hom])

theorem encode_on {x} (h : D.wide x) (v : Vec (D.atD h)) :
    (D.encode h v).val.ap (D.iso h).hom = v.push (reps P) :=
  (D.eq_encode_iff h _ _).mp rfl

theorem encode_le {x x'} (h : D.wide x) (k : D.wide x') (i : x ≤ x')
    (v : Vec (D.atD h)) (w : Vec (D.atD k)) :
    D.encode h v ≤ D.encode k w ↔ v.ap (D.step h k i) = w := by
  have e : ((D.encode h v).val.ap ((Γ X).map (homOfLE i))).ap (D.iso k).hom =
      Vec.push (reps P) (v.ap (D.step h k i)) := by
    rw [← Vec.ap_comp, (D.square h k i).w, Vec.ap_comp, D.encode_on, Vec.push_ap]
  constructor
  · rintro ⟨_,g⟩
    exact Vec.push_injective (reps P) (by rw [← e, g, D.encode_on])
  · intro g
    exact ⟨i,Vec.ap_injective (D.iso k).hom (by rw [e, g, D.encode_on])⟩


variable [IsOrderedAddMonoid A] [IsDirectedOrder A] [IsOrderedAddMonoid B] [IsDirectedOrder B]
  [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {D E G}

theorem Move.pt_encode {F : P ⥤ Q} [F.Additive] [Vec.Push F] {τ : TMap T U}
    (M : D.Move E F τ) {x} (h : D.wide x) (v : Vec (D.atD h)) :
    M.txn.pt (D.encode h v) =
      E.encode (M.wide h) ((v.push F).ap (M.iso h).hom) := by
  apply (E.eq_encode_iff (M.wide h)
    (((D.encode h v).val.push (Obj.change F)).ap (M.txn.app x).hom) _).mpr
  rw [← Vec.ap_comp, M.txn_iso h, Vec.ap_comp, Vec.push_ap, D.encode_on,
      Obj.vec_change_reps]
  exact Vec.push_ap (reps Q) (Vec.push F v) (M.iso h).hom

theorem Combine.pt_encode {μ : BiAdd P Q R} [Vec.Prod μ] {τ : TMap₂ T U V}
    (M : D.Combine E G μ τ) {x y} (h : D.wide x) (k : E.wide y)
    (v : Vec (D.atD h)) (w : Vec (E.atD k)) :
    M.stack.pt (D.encode h v) (E.encode k w) =
      G.encode (M.wide h k) ((Vec.prod μ v w).ap (M.iso h k).hom) := by
  apply (G.eq_encode_iff (M.wide h k)
    ((Vec.prod μ.day (D.encode h v).val (E.encode k w).val).ap
      (M.stack.app x y).hom) _).mpr
  rw [← Vec.ap_comp, M.stack_iso h k, Vec.ap_comp, Vec.prod_ap, D.encode_on, E.encode_on,
      Obj.vec_day_reps]
  exact Vec.push_ap (reps R) (Vec.prod μ v w) (M.iso h k).hom

theorem Move.flow {F : P ⥤ Q} [F.Additive] [Vec.Push F] {τ : TMap T U}
    (M : D.Move E F τ) : Pt.Flow r s M.txn.pt :=
  M.txn.flow M.rays

variable {μ : BiAdd P Q R} [Vec.Prod μ] {τ : TMap₂ T U V}
variable (M : D.Combine E G μ τ)

theorem Combine.flow_left (x : Pt X) : Pt.Flow s t (M.stack.pt x) :=
  M.stack.flow_left x (M.rays_left _)

theorem Combine.flow_right (y : Pt Y) : Pt.Flow r t (fun x => M.stack.pt x y) :=
  M.stack.flow_right y (M.rays_right _)

omit [IsOrderedAddMonoid A] [IsDirectedOrder A] in
theorem encode_isIso (D : Shoulder r X) {x} (h : D.wide x) (v : Vec (D.atD h))
    (hv : IsIso v.hom) :
    IsIso (D.encode h v).val.hom := by
  change IsIso ((reps P).map v.hom ≫ (D.iso h).inv)
  infer_instance

end BSD.P2.Shoulder

end OAI.NumberTheory.BirchSwinnertonDyer
