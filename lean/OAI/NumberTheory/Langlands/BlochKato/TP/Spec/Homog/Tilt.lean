module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Basic

/-!
# Changing exponents and clearance of atoms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

open AddMonoidAlgebra

variable {G H T S A : Type} [AddCommMonoid G] [AddCommMonoid H] [Ring A]

/-- Atom renaming accompanied by a shift v of exponent per atom. -/
def changeIdx (f : G →+ H) (j : T → S) (v : H) : Idx G T →+ Idx H S where
  toFun x := (f x.1 + x.2.toMul.toList.length • v, .ofMul (FreeMonoid.map j x.2.toMul))
  map_zero' := by ext <;> simp
  map_add' x y := by simp [add_nsmul]; exact add_add_add_comm ..

def tilt (f : G →+ H) (j : T → S) (v : H) : Poly G T →+* Poly H S :=
  mapDomainRingHom ℤ (changeIdx f j v)

@[simp] theorem tilt_X (f : G →+ H) (j : T → S) (v : H) (x : G) :
    tilt f j v (X x) = X (f x) := by
  simp [tilt,X,changeIdx]

@[simp] theorem tilt_Y (f : G →+ H) (j : T → S) (v : H) (t : T) :
    tilt f j v (Y t) = X v * Y (j t) := by
  simp [tilt,X,Y,single_mul_single,changeIdx,one_nsmul]

theorem plug_tilt (f : G →+ H) (j : T → S) (v : H)
    (a : T → AddMonoidAlgebra A G) (b : S → AddMonoidAlgebra A H)
    (h : ∀ t, single v 1 * b (j t) = mapDomainRingHom A f (a t))
    (p : Poly G T) :
    plug b (tilt f j v p) = mapDomainRingHom A f (plug a p) := by
  suffices (plug b).comp (tilt f j v) = (mapDomainRingHom A f).comp (plug a)
    from DFunLike.congr_fun this p
  refine hom_ext _ _ (fun x => ?_) (fun t => ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, tilt_X, plug_X, plug_X, map_single]
  · rw [RingHom.comp_apply, RingHom.comp_apply, tilt_Y, map_mul, plug_X, plug_Y, h, plug_Y]

/-- Plain inclusion on exponents. -/
def idx (f : G →+ H) : Idx G T →+ Idx H T where
  toFun x := (f x.1, x.2)
  map_zero' := by simp
  map_add' x y := by simp

def extend (f : G →+ H) : Poly G T →+* Poly H T := mapDomainRingHom _ (idx f)

theorem extend_injective {f : G →+ H} (hf : Function.Injective f) :
    Function.Injective (extend (T := T) f) :=
  mapDomain_injective (f := idx f) fun _ _ h =>
    Prod.ext (hf (congrArg Prod.fst h)) (by have := congrArg Prod.snd h; exact this)

@[simp] theorem extend_X (f : G →+ H) (x : G) : extend (T := T) f (X x) = X (f x) :=
  map_single (idx f) _ _

@[simp] theorem extend_Y (f : G →+ H) (t : T) : extend f (Y t) = Y t := by
  simp [extend,Y,idx]

theorem plug_extend (f : G →+ H) (a : T → AddMonoidAlgebra A G) (p : Poly G T) :
    plug (fun t => mapDomainRingHom A f (a t)) (extend f p) =
      mapDomainRingHom A f (plug a p) := by
  suffices (plug (fun t => mapDomainRingHom A f (a t))).comp (extend f) =
      (mapDomainRingHom A f).comp (plug a)
    from DFunLike.congr_fun this p
  exact hom_ext _ _ (fun _ => by simp) (fun _ => by simp)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog
