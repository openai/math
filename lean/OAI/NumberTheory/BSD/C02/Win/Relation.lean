module
public import OAI.NumberTheory.BSD.C02.Win.Basic

/-!
# Relations and products
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win.Box

/-- Compatible relation: a subalgebra of a product. This includes closure
under slicing, to facilitate transfer of identities involving this operation.
Main use: the case of a surjection from a subalgebra of `C` onto `B`. -/
structure Rel (B : Box) (C : Box) where
  r {I} : B I → C I → Prop
  bot (I) : r (⊥ : B I) ⊥
  top (I) : r (⊤ : B I) ⊤
  inf {I} {x y : B I} {u v} : r x u → r y v → r (x ⊓ y) (u ⊓ v)
  sup {I} {x y : B I} {u v} : r x u → r y v → r (x ⊔ y) (u ⊔ v)
  mix (I g) {x u} : r x u → r (B.mix I g x) (C.mix I g u)
  perm (I J e) {x u} : r x u → r (B.perm I J e x) (C.perm I J e u)
  block (I J) {x u} : (∀ i, r (x i) (u i)) → r (B.block I J x) (C.block I J u)
  slice (I J i) {x u} : r x u → r (B.slice I J i x) (C.slice I J i u)

variable {B : Box} {C : Box}

namespace Rel

variable (ρ : Rel B C)

/-- The relation makes `B` a homomorphic image of a subalgebra of `C`. -/
structure Covers : Prop where
  lift {I} (x : B I) : ∃ u, ρ.r x u
  eq {I} {x y : B I} {u} : ρ.r x u → ρ.r y u → x = y

lemma Covers.eq_of_eq {ρ} (h : Covers (B := B) (C := C) ρ)
    {I} {x y : B I} {u v} (hx : ρ.r x u) (hy : ρ.r y v) (e : u = v) :
    x = y := by subst v; exact h.eq hx hy

lemma Covers.le {ρ} (h : Covers (B := B) (C := C) ρ)
    {I} {x y : B I} {u v} (hx : ρ.r x u) (hy : ρ.r y v) (e : u ≤ v) :
    x ≤ y :=
  inf_eq_left.mp (h.eq_of_eq (ρ.inf hx hy) hx (inf_eq_left.mpr e))

lemma axis (I J : Slots) (i : I) {x u} (h : ρ.r x u) :
    ρ.r (B.axis I J i x) (C.axis I J i u) := by
  apply ρ.block
  intro j
  unfold Slots.only
  split
  · exact h
  · exact ρ.bot J

def flip : Rel C B where
  r u x := ρ.r x u
  bot := ρ.bot
  top := ρ.top
  inf := ρ.inf
  sup := ρ.sup
  mix I g := ρ.mix I g
  perm I J e := ρ.perm I J e
  block I J := ρ.block I J
  slice I J i := ρ.slice I J i

end Rel

def Hom.graph (f : B.Hom C) (h : B.AxisFull) (k : C.AxisInj) : Rel B C where
  r x u := f _ x = u
  bot := f.map_bot
  top := f.map_top
  inf := by rintro I x y _ _ rfl rfl; exact f.map_inf ..
  sup := by rintro I x y _ _ rfl rfl; exact f.map_sup ..
  mix := by rintro I g x _ rfl; exact f.map_mix ..
  perm := by rintro I J e x _ rfl; exact f.map_perm ..
  block _ _ _ _ H := (f.map_block ..).trans (congrArg _ (funext H))
  slice := by rintro I J i x _ rfl; exact f.map_slice h k ..

section pi

variable {ι : Type*} (D : ι → Box)

/-- Product box. -/
abbrev pi : Box where
  L I := ∀ a, D a I
  mix I g x a := (D a).mix I g (x a)
  perm I J e x a := (D a).perm I J e (x a)
  block I J x a := (D a).block I J (fun i => x i a)

def proj (a : ι) : (pi D).Hom (D a) where
  app _ x := x a
  map_bot _ := rfl
  map_top _ := rfl
  map_inf _ _ _ := rfl
  map_sup _ _ _ := rfl
  map_mix _ _ _ := rfl
  map_perm _ _ _ _ := rfl
  map_block _ _ _ := rfl

lemma axis_pi (I J : Slots) (i : I) (x : pi D J) (a) :
    (pi D).axis I J i x a = (D a).axis I J i (x a) :=
  (proj D a).map_axis I J i x

lemma full_pi (h : ∀ a, (D a).AxisFull) : (pi D).AxisFull := by
  intro I J i z hz
  refine ⟨fun a => (D a).slice I J i (z a), ?_⟩
  funext a
  rw [axis_pi, (h a).axis_slice]
  exact inf_eq_left.mpr ((hz a).trans_eq (axis_pi ..))

lemma slice_pi (h : ∀ a, (D a).Linear) (I J : Slots) (i : I) (z : pi D (I.prod J)) (a) :
    (pi D).slice I J i z a = (D a).slice I J i (z a) :=
  (proj D a).map_slice (full_pi D fun b => (h b).full) (h a).axisInj I J i z

end pi
end OAI.NumberTheory.BSD.C02.Win.Box
