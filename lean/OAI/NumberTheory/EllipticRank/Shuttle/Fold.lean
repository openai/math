module
public import OAI.NumberTheory.EllipticRank.HX.Biprod
public import OAI.NumberTheory.EllipticRank.HX.Spell
public import OAI.NumberTheory.EllipticRank.HX.Lucid
public import OAI.NumberTheory.RankCircuits.HX.Weight

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

variable {T : C.Obj}

theorem Obj.Lucid.pow (X : C.Obj) [X.Lucid] (I : NSA.Obj.{0}) [G.Small I] :
    (X.pow I).Lucid := ⟨by
  rw [Obj.pi_den,den X]
  ext
  rw [Zone.mem_pi]
  simp only [Zone.mem_bot]
  exact ⟨fun h => Pin.pi_ext fun i => by simp [h], by rintro rfl; simp⟩⟩

def Spell.double {f : X ⟶ₕ Y} {g : Z ⟶ₕ T} (p : Spell f) (q : Spell g) :
    Spell (f.prod g) :=
  (p.comp (fst ..)).pair (q.comp (snd ..))

@[legal] theorem Spell.legal_double : Legal (@double G κ C) := by unfold double; legal

def Spell.raise {f : X ⟶ₕ Y} (p : Spell f) (I : NSA.Obj.{0}) [G.Small I] :
    Spell (f.pow I) :=
  block (v := fun _ => f) (fun _ => p)

/-- An isomorphism spelled both ways. -/
structure Fold (X Y : C.Obj) where
  iso : X ≃ₕ Y
  sp : Spell iso.hom
  sp' : Spell iso.symm.hom

namespace Fold
variable (p : Fold X Y)

private theorem mono [Y.Lucid] {f : X ⟶ₕ Y} (a : Spell f)
    {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w)) (U : X.Sub) :
    w (f.image U).zone ≤ w U.zone := by
  rw [←a.hom,Descends.zone_image,Obj.Lucid.den Y]
  simpa using hw.image_le U.zone a.val

/-- On objects with denominator zero, there's no loss of weight in either direction. -/
theorem weight [X.Lucid] [Y.Lucid] {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w)) (U : X.Sub) :
    w (p.iso.image U).zone = w U.zone := by
  refine le_antisymm (mono p.sp hw U) ?_
  simpa using mono p.sp' hw (p.iso.image U)

def refl (X : C.Obj) : Fold X X :=
  ⟨Obj.Iso.refl _, Spell.id _, (Spell.id _).move (by simp; rfl)⟩

def trans (q : Fold Y Z) : Fold X Z :=
  ⟨p.iso.trans q.iso, q.sp.comp p.sp, (p.sp'.comp q.sp').move (by simp; rfl)⟩

def combine {f : X ⟶ₕ Y} {g : Y ⟶ₕ X} (a : Spell f) (b : Spell g)
    (l : ∀ x : X.El ⊤, g (f x) = x)
    (r : ∀ y : Y.El ⊤, f (g y) = y) : Fold X Y :=
  let e : X ≃ₕ Y := ⟨f, Hom.bijective_of_inverse g l r⟩
  ⟨e, a, b.move <| Hom.ext fun y => by
    simpa using congrArg (fun t => e.symm t) (show e (g y) = y from r y)⟩

def prod (q : Fold Z T) : Fold (X ×ₕ Z) (Y ×ₕ T) :=
  combine (p.sp.double q.sp) (p.sp'.double q.sp') (by intro; simp) (by intro; simp)

def pow (I : NSA.Obj.{0}) [G.Small I] : Fold (X.pow I) (Y.pow I) :=
  combine (p.sp.raise I) (p.sp'.raise I)
    (fun _ => Obj.El.pi_ext fun _ => by simp)
    (fun _ => Obj.El.pi_ext fun _ => by simp)

@[simp] theorem prod_apply (q : Fold Z T) (x : (X ×ₕ Z).El s) :
    (p.prod q).iso x = (p.iso x.fst).pair (q.iso x.snd) := by
  change (p.iso.hom.prod q.iso.hom) x = _
  simp

@[simp] theorem pow_apply (x : (X.pow I).El s) (i : I) :
    ((p.pow I).iso x).eval i = p.iso (x.eval i) := by
  change ((p.iso.hom.pow I) x).eval i = _
  simp

@[simp] theorem trans_iso (q : Fold Y Z) : (p.trans q).iso = p.iso.trans q.iso := rfl

def prodPow (X Y : C.Obj) (I : NSA.Obj.{0}) [G.Small I] :
    Fold ((X ×ₕ Y).pow I) (X.pow I ×ₕ Y.pow I) where
  iso := X.prodPow Y I
  sp := ((Spell.fst X Y).raise I).pair ((Spell.snd X Y).raise I)
  sp' := (Spell.pi (fun i : I => (Spell.eval (fun _ => X) i).double
    (Spell.eval (fun _ => Y) i))).move
      (Hom.ext fun _ => Obj.El.pi_ext fun i => by simp (disch := licit))

def swapSpell (X : C.Obj) (I J : NSA.Obj.{0}) [G.Small I] [G.Small J] :
    Spell (X.powSwap I J).hom :=
  (Spell.pi (fun i : I => Spell.pi (fun j : J =>
    (Spell.eval (fun _ => X) i).comp (Spell.eval (fun _ => X.pow I) j)))).move
    (Hom.ext fun _ => Obj.El.pi_ext fun i => Obj.El.pi_ext fun j => by simp (disch := licit))

def powSwap (X : C.Obj) (I J : NSA.Obj.{0}) [G.Small I] [G.Small J] :
    Fold ((X.pow I).pow J) ((X.pow J).pow I) :=
  ⟨_,swapSpell X I J,(swapSpell X J I).move (by simp)⟩

end Fold
end OAI.NumberTheory.RankCircuits.HX
