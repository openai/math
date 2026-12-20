module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Base
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Cutting and idempotents on sheets
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local.Sheet

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj Function

variable {C : Stage} {E : Geo} {X Y Z : Sheet C} {g g' : Grid E}
variable {ι : Type} [Finite ι]

@[implicit_reducible] def prod (X Y : Sheet C) : Sheet C where
  obj a := X.obj a ×ₒ Y.obj a
  op i a b s := (X.op i a b s).prodMap (Y.op i a b s)

@[implicit_reducible] def pi (X : ι → Sheet C) : Sheet C where
  obj a := C.pi (fun τ => (X τ).obj a)
  op i a b s := Hom.piMap (fun τ => (X τ).op i a b s)

def fst (X Y : Sheet C) : MapOn g (X.prod Y) X where
  hom _ := Obj.fst _ _
  sq _ := ⟨rfl⟩

def snd (X Y : Sheet C) : MapOn g (X.prod Y) Y where
  hom _ := Obj.snd _ _
  sq _ := ⟨rfl⟩

def piEval (X : ι → Sheet C) (τ : ι) : MapOn g (pi X) (X τ) where
  hom _ := Obj.eval _ τ
  sq _ := ⟨rfl⟩

def MapOn.add (f f' : MapOn g X Y) : MapOn g X Y where
  hom ha := f.hom ha + f'.hom ha
  sq m := ((f.sq m).flip.hadd (f'.sq m).flip).flip

def MapOn.subt (f f' : MapOn g X Y) : MapOn g X Y where
  hom ha := f.hom ha - f'.hom ha
  sq m := by
    apply Sq.of_apply
    intro x
    rw [Hom.sub_apply, Hom.sub_apply, map_sub, (f.sq m).w_apply, (f'.sq m).w_apply]

def MapOn.prod (f : MapOn g X Y) (f' : MapOn g X Z) : MapOn g X (Y.prod Z) where
  hom ha := (f.hom ha).prod (f'.hom ha)
  sq m := .of_apply fun x => Prod.ext ((f.sq m).w_apply x) ((f'.sq m).w_apply x)

def MapOn.pi {U : ι → Sheet C} (f : ∀ τ, MapOn g X (U τ)) : MapOn g X (pi U) where
  hom ha := Hom.pi (fun τ => (f τ).hom ha)
  sq m := .of_apply fun x => funext fun τ => ((f τ).sq m).w_apply x

def MapOn.iso (f : MapOn g X Y) (h : ∀ {a} (ha : g.Live a), Bijective (f.hom ha)) :
    IsoOn g X Y where
  iso ha := ⟨_, h ha⟩
  sq m := f.sq m

def IsoOn.prod {U : Sheet C} (e : IsoOn g X Y) (f : IsoOn g Z U) :
    IsoOn g (X.prod Z) (Y.prod U) where
  iso ha := (e.iso ha).prod (f.iso ha)
  sq m := (e.sq m).prod (f.sq m)

def IsoOn.pi {U V : ι → Sheet C} (e : ∀ τ, IsoOn g (U τ) (V τ)) :
    IsoOn g (pi U) (pi V) where
  iso ha := Iso.pi (fun τ => (e τ).iso ha)
  sq m := .of_apply fun x => funext fun τ => ((e τ).sq m).w_apply (x τ)

/-! ## Cuts -/

abbrev Part (X : Sheet C) := ∀ a, (X.obj a).Cut

@[implicit_reducible] def cut (X : Sheet C) (U : X.Part) : Sheet C where
  obj a := (U a).sub
  op i a b s := by
    classical
    exact if h : (X.op i a b s).map (U a) ≤ U b then (X.op i a b s).subMap _ _ h else 0

structure Stable (X : Sheet C) (g : Grid E) (U : X.Part) : Prop where
  step {i : Axis} {a b : Addr} {s : MarkVal} (m : g.Move i a b s) :
    (X.op i a b s).map (U a) ≤ U b

variable {U : X.Part}

theorem Stable.mono (hu : X.Stable g U) (sub : g'.Sub g) : X.Stable g' U :=
  ⟨fun m => hu.step (m.mono sub)⟩

def Stable.incl (hu : X.Stable g U) : MapOn g (X.cut U) X where
  hom {a} _ := Cut.incl (U a)
  sq m := by
    dsimp only [Sheet.cut]
    rw [dite_eq_left (hu.step m)]
    exact ⟨rfl⟩

theorem Stable.mono_incl (hu : X.Stable g U) : hu.incl.Mono :=
  fun _ _ => Cut.incl_injective _

def MapOn.into (f : MapOn g Y X) (hu : X.Stable g U)
    (h : ∀ {a} (ha : g.Live a) (y : Y.obj a), f.hom ha y ∈ U a) :
    MapOn g Y (X.cut U) where
  hom {a} ha := (f.hom ha).restrict (U a) (by
    intro x hx
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
    exact h ha y)
  sq m := by
    apply Sq.of_bot _ (hu.incl.sq m) (hu.mono_incl m.tgt)
    exact f.sq m

theorem MapOn.showsCut (f : MapOn g Y X) (mono : f.Mono)
    (h : ∀ {a} (ha : g.Live a), (f.hom ha).range = U a) :
    X.Stable g U ∧ Nonempty (IsoOn g (X.cut U) Y) := by
  have hu : X.Stable g U := by
    constructor
    intro i a b s m
    rw [← h m.src, ← h m.tgt]
    exact (f.sq m).map_range_le
  refine ⟨hu, ⟨IsoOn.symm ?_⟩⟩
  refine { iso := fun ha => (f.hom ha).subIso (mono ha) (h ha), sq := ?_ }
  intro i a b s m
  apply Sq.of_bot _ (hu.incl.sq m) (hu.mono_incl m.tgt)
  exact f.sq m

/-! ## Projected inverse images -/

abbrev End (X : Sheet C) := ∀ a, X.obj a ⟶ₒ X.obj a

def through (X : Sheet C) (U : X.Part) (p : X.End) : X.Part :=
  fun a => (p a).comap (U a)

structure Gate (X : Sheet C) (g : Grid E) (U : X.Part) (p : X.End) : Prop where
  sq {i : Axis} {a b : Addr} {s : MarkVal} (m : g.Move i a b s) :
    Sq (p a) (p b) (X.op i a b s) (X.op i a b s)
  idem {a} (ha : g.Live a) (x : X.obj a) : p a (p a x) = p a x
  mem {a} (ha : g.Live a) {x : X.obj a} : x ∈ U a → p a x ∈ U a

variable {p q r : X.End}

def Gate.map (hp : X.Gate g U p) : MapOn g X X where
  hom {a} _ := p a
  sq m := hp.sq m

theorem Gate.mono (hp : X.Gate g U p) (sub : g'.Sub g) : X.Gate g' U p where
  sq m := hp.sq (m.mono sub)
  idem ha := hp.idem (ha.mono sub)
  mem ha := hp.mem (ha.mono sub)

theorem Stable.through (hu : X.Stable g U) (hp : X.Gate g U p) :
    X.Stable g (X.through U p) where
  step m := (hp.sq m).map_comap_le _ |>.trans
    ((p _).comap_mono (hu.step m))

/-- Retracting onto the preimage, via
`x ↦ (px,x)` and `(y,z) ↦ y+z−pz`. -/
theorem valid_cut_through [MarkAPI] {k : C.Scalars Kalg}
    (hu : X.Stable g U) (hp : X.Gate g U p) (hv : ((X.cut U).prod X).Valid g k) :
    (X.cut (X.through U p)).Valid g k := by
  have ht := hu.through hp
  let f := ((hp.map.comp ht.incl).into hu (fun _ v => v.2)).prod ht.incl
  let b := ((hu.incl.comp (fst _ X)).add (snd _ _)).subt (hp.map.comp (snd _ _))
  have hb {a} (ha : g.Live a) (v) : b.hom ha v ∈ X.through U p a := by
    change p a (v.1.1 + v.2 - p a v.2) ∈ U a
    rw [map_sub, map_add, hp.idem ha, add_sub_cancel_right]
    exact hp.mem ha v.1.2
  refine hv.retract f (b.into ht hb) ?_
  intro a ha x
  apply Subtype.ext
  change p a x.val + x.val - p a x.val = x.val
  exact add_sub_cancel_left ..

/-- On orthogonal sums of gates:
`(x,y) ↦ (x+y-py,x-py)`.
The inverse is `(u,v) ↦ (v+p(u−v),u−v)`. -/
theorem through_add
    (hu : X.Stable g U) (hp : X.Gate g U p) (hq : X.Gate g U q) (hr : X.Gate g U r)
    (add : ∀ {a}, g.Live a → r a = p a + q a)
    (pq : ∀ {a}, g.Live a → p a ∘ₒ q a = 0)
    (qp : ∀ {a}, g.Live a → q a ∘ₒ p a = 0) :
    Nonempty (IsoOn g ((X.cut (X.through U r)).prod X)
      ((X.cut (X.through U p)).prod (X.cut (X.through U q)))) := by
  let x := (hu.through hr).incl.comp (fst _ X)
  let v := x.subt (hp.map.comp (snd _ _))
  let u := v.add (snd _ _)
  have pq' {a} (ha : g.Live a) z : p a (q a z) = 0 := DFunLike.congr_fun (pq ha) z
  have qp' {a} (ha : g.Live a) z : q a (p a z) = 0 := DFunLike.congr_fun (qp ha) z
  have hu' {a} (ha : g.Live a) (w) : u.hom ha w ∈ X.through U p a := by
    change p a (w.1.1 - p a w.2 + w.2) ∈ U a
    rw [map_add, map_sub, hp.idem ha, sub_add_cancel]
    have h := hp.mem ha (show r a w.1.1 ∈ U a from w.1.2)
    rwa [add ha, Hom.add_apply, map_add, hp.idem ha, pq' ha, add_zero] at h
  have hv {a} (ha : g.Live a) (w) : v.hom ha w ∈ X.through U q a := by
    change q a (w.1.1 - p a w.2) ∈ U a
    rw [map_sub, qp' ha, sub_zero]
    have h := hq.mem ha (show r a w.1.1 ∈ U a from w.1.2)
    rwa [add ha, Hom.add_apply, map_add, qp' ha, hq.idem ha, zero_add] at h
  let f := (u.into (hu.through hp) hu').prod (v.into (hu.through hq) hv)
  refine ⟨f.iso ?_⟩
  intro a ha
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have h₁ : w.1.1 - p a w.2 + w.2 = 0 := congrArg (fun z => z.1.1) hw
    have h₂ : w.1.1 - p a w.2 = 0 := congrArg (fun z => z.2.1) hw
    rw [h₂, zero_add] at h₁
    rw [h₁, map_zero, sub_zero] at h₂
    exact Prod.ext (Subtype.ext h₂) h₁
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have mem : v + p a (u-v) ∈ X.through U r a := by
      change r a _ ∈ U a
      rw [add ha, Hom.add_apply, map_add, hp.idem ha, map_add, qp' ha, add_zero,
        map_sub, add_sub_cancel]
      exact (U a).add_mem hu hv
    refine ⟨⟨⟨_, mem⟩, u-v⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change v + p a (u-v) - p a (u-v) + (u-v) = u
      rw [add_sub_cancel_right, add_sub_cancel]
    · exact add_sub_cancel_right v (p a (u-v))

/-- Packing by offsets.

The map is summation with the first component, which can be
recovered from the outputs using the gate and joint detection.
-/
theorem pack
    (V : ι → X.Part) (stable : ∀ τ, X.Stable g (V τ))
    (detect : ∀ {a}, g.Live a → ∀ x : X.obj a, (∀ τ, x ∈ V τ a) → x = 0)
    (hp : ∀ τ, X.Gate g (V τ) p)
    (f : MapOn g Y X) (mono : f.Mono)
    (fixed : ∀ {a} (ha : g.Live a) (y : Y.obj a), p a (f.hom ha y) = f.hom ha y) :
    ∃ t : MapOn g (Y.prod (pi (fun τ => X.cut (X.through (V τ) p))))
        (pi (fun _ : ι => X)), t.Mono := by
  let Z τ := X.cut (X.through (V τ) p)
  let t (τ : ι) : MapOn g (Y.prod (pi Z)) X :=
    (f.comp (fst _ _)).add ((((stable τ).through (hp τ)).incl.comp (piEval Z τ)).comp (snd _ _))
  refine ⟨MapOn.pi t, fun a ha => (injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨y,z⟩ h
  have hz (τ : ι) : f.hom ha y + (z τ).1 = 0 :=
    congrFun h τ
  have hy : f.hom ha y = 0 := by
    refine detect ha _ (fun τ => ?_)
    rw [← fixed ha, eq_neg_of_add_eq_zero_left (hz τ), map_neg]
    exact (V τ a).neg_mem (z τ).2
  have hy' : y = 0 := mono ha (by rw [hy, map_zero])
  refine Prod.ext hy' <| funext fun τ => Subtype.ext ?_
  change (z τ).1 = 0
  simpa only [hy, zero_add] using hz τ

end OAI.NumberTheory.BSD.C07.Local.Sheet
