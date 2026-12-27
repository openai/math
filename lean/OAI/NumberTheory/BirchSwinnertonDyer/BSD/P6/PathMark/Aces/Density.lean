module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Canvas
public import Mathlib.Basic.Finite.Sigma

/-!
# Finite presentation of individual classes

A representing cycle uses only finitely many objects and short sequences. In
`density` we restrict to these finite data to find a source category for the
class.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
variable {k : ℕ} {d : ℤ}

theorem OK.emb {F} (hf : A.OK B F) (he : Emb F) : Emb (hf.on k) where
  obj X Y e := Tube.ext (he.ext (congrArg Tube.val e))
  arr {X Y} := by
    intro f g h
    let u := (hf.on k) ⋙ B.exposeTube k
    have e : u.map f = u.map g := h
    change (A.exposeTube k).map f = (A.exposeTube k).map g
    ext i
    exact he.arr (NatTrans.congr_app e i)

/-- Lift a K-class if every support tile lifts. -/
theorem lift_support {F} (hf : A.OK B F) (he : Emb F) (x : B.lap d)
    (h : ∀ k, ∀ t ∈ (x.val k).support, ∃ q, q ⋙ hf.on k = t.p) :
    ∃ y, hf.map y = ink x := by
  have hx := x.property.1
  have lift (k : ℕ) : ∃ y, At (d-k) y ∧ push (hf.on k) y = x.val k := by
    apply Paint.lift_support
    intro t ht
    obtain ⟨q,e⟩ := h k t ht
    rw [← (at_iff _).mp (hx k).grade t ht]
    exact ⟨dab q, at_dab _, by rw [push_dab,e]; rfl⟩
  let y : A.Canvas := fun k => (lift k).choose
  have ey k : push (hf.on k) (y k) = x.val k := (lift k).choose_spec.2
  have eqy : hf.draft y = x.val := funext ey
  have cy : y ∈ A.lap d := by
    rw [mem_lap]
    constructor
    · intro k
      refine ⟨(lift k).choose_spec.1, ?_, ?_⟩
      · have s := (hx k).cured
        constructor
        · rw [← aug_push (hf.on k), ey]; exact s.1
        · apply (hf.emb he).push
          rw [← cure_push, ey]
          exact s.2
      cases k
      · trivial
      · rename_i k; intro i a ha
        apply (hf.emb (k := k) he).push
        rw [push_push, ← hf.on_face, ← push_push, ey, map_zero, (hx (k+1)).side i a ha]
    · funext k; apply (hf.emb he).push
      have : hf.draft (δ y) = hf.draft 0 := by rw [map_zero, hf.draft_δ, eqy]; exact x.property.2
      exact congrFun this k
  exact ⟨ink ⟨y,cy⟩, by rw [OK.map_ink]; exact congrArg ink (Subtype.ext eqy)⟩


namespace Stencil

@[ext] structure Label (s : Set C) where
  val : C
  mem : val ∈ s

variable {s : Set C}

instance : Category (Label s) where
  Hom x y := x.val ⟶ y.val
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

def drop (s : Set C) : Label s ⥤ C where
  obj := Label.val
  map f := f

theorem emb : Emb (drop s) where
  obj _ _ := Label.ext
  arr h := h

def rule (A : Aces C) (s : Set C) (r : Set (Peg ⥤ C)) : Aces (Label s) :=
  ofTrail fun p => A.Trail (p ⋙ drop s) ∧ p ⋙ drop s ∈ r

variable {r : Set (Peg ⥤ C)}

theorem trail (p : Peg ⥤ Label s) :
    (rule A s r).Trail p ↔ A.Trail (p ⋙ drop s) ∧ p ⋙ drop s ∈ r :=
  ofTrail_iff ..

theorem ok : (rule A s r).OK A (drop s) :=
  ok_of_trail (fun p hp => ((trail p).mp hp).1)

theorem few (hs : s.Finite) (hr : r.Finite) : (rule A s r).Few := by
  constructor
  · have := hs.to_subtype
    exact Finite.of_injective (fun x => (⟨x.val,x.mem⟩ : s))
      (fun _ _ e => Label.ext (congrArg Subtype.val e))
  · have hinj : Function.Injective (fun p : Peg ⥤ Label s => p ⋙ drop s) :=
      fun _ _ => emb.ext
    exact (hr.preimage hinj.injOn).subset (fun p hp => ((trail p).mp hp).2)

def liftObj (X : A.Tube k) (hs : ∀ v, X.val.obj v ∈ s)
    (hr : ∀ f, f ⋙ X.val ∈ r) : (rule A s r).Tube k where
  val := {
    obj := fun v => ⟨_,hs v⟩
    map := fun f => X.val.map f
    map_id := fun v => X.val.map_id v
    map_comp := fun f g => X.val.map_comp f g
  }
  sharp := fun _ f h => (trail _).mpr ⟨X.sharp h, hr f⟩

theorem liftTile (t : Tile (A.Tube k))
    (hs : ∀ x v, (t.p.obj x).val.obj v ∈ s)
    (hr : ∀ x f, f ⋙ (t.p.obj x).val ∈ r) :
    ∃ q, q ⋙ (ok (A := A) (s := s) (r := r)).on k = t.p := by
  let a := t.p ⋙ exposeTube A k
  let X := fun x => liftObj (t.p.obj x) (hs x) (hr x)
  let v := fun {x y} (f : x ⟶ y) => show (X x).val ⟶ (X y).val from
    { app := fun u => (a.map f).app u
      naturality := fun _ _ g => (a.map f).naturality g }
  refine ⟨⟨X,@v,?_,?_⟩, rfl⟩
  · intro x
    show v (𝟙 x) = 𝟙 _
    ext u; exact NatTrans.congr_app (a.map_id _) u
  · intro x y z f g
    show v (f ≫ g) = v f ≫ v g
    ext u; exact NatTrans.congr_app (a.map_comp f g) u

end Stencil

/-- Every K-class comes from a category with finitely many objects
and finitely many shorts. -/
theorem density (x : A.K d) :
    ∃ (J : Type 1) (_cat : Category.{0} J) (P : Aces J), P.Few ∧
      ∃ (F : J ⥤ C) (hf : P.OK A F) (y : P.K d), hf.map y = x := by
  obtain ⟨x,rfl⟩ := ink_rep x
  let Idx := (k : Fin (d.toNat+1)) × (t : ↥(x.val k).support) × Wire t.val.n
  let k (i : Idx) := i.1.val
  let fig (i : Idx) : Tri (k i) ⥤ C := (i.2.1.val.p.obj i.2.2).val
  let s := Set.range (fun p : (i : Idx) × Tri (k i) => (fig p.1).obj p.2)
  let r := Set.range (fun p : (i : Idx) × (Peg ⥤ Tri (k i)) => p.2 ⋙ fig p.1)
  have (n : ℕ) : Finite (Peg ⥤ Tri n) := Finite.of_injective
    (fun f => f.obj) (fun _ _ h => gridExt fun x i => congrArg (fun p => p.c i) (congrFun h x))
  refine ⟨_, _, Stencil.rule A s r, Stencil.few (Set.finite_range _) (Set.finite_range _),
    _, Stencil.ok, lift_support _ Stencil.emb x ?_⟩
  intro j t ht
  have hj : j < d.toNat+1 := by
    by_contra! h
    rw [tone_over x.property.1 (by omega)] at ht; simp at ht
  let i := fun v => (⟨⟨j,hj⟩,⟨t,ht⟩,v⟩ : Idx)
  exact Stencil.liftTile t (fun v a => ⟨⟨i v,a⟩,rfl⟩) (fun v f => ⟨⟨i v,f⟩,rfl⟩)

end BSD.P6.PathMark.Aces
end
end OAI.NumberTheory.BirchSwinnertonDyer
