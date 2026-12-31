module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Wick.TubeUnits

/-! Affine coefficients for units in the infinitesimal complex. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open Inf
namespace Wick

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] (s : R)

@[instance_reducible]
def boxU : AffCoeff R where
  val x := (lamp (dg s 1 x)).cx
  r x f := lam _ _ (dgMap s 1 x (f.comp x) f (fun _ => rfl))
  r_id x _ z := ULift.ext _ _ (ext (DFunLike.congr_fun (Env.push_id x) (val z.down)))
  r_r x f g i z := ULift.ext _ _ (ext (DFunLike.congr_fun
    (Env.push_comp x (f.comp x) (g.comp (f.comp x)) f g (fun _ => rfl) (fun _ => rfl)
      (id (α:=V i)) id (dvd_refl s) dvd_rfl (fun _ => rfl) (le_refl 2) le_rfl) (val z.down)))

@[instance_reducible]
def redU : AffCoeff R where
  val x := (pool (Red s x)).cx
  r x f := pond (Red.push x (f.comp x) f (fun _ => rfl) dvd_rfl)
  r_id x _ z := ULift.ext _ _ (ext (DFunLike.congr_fun (Red.push_id x) (val z.down)))
  r_r x f g _ z := ULift.ext _ _ (ext (DFunLike.congr_fun
    (Red.push_comp x (f.comp x) (g.comp (f.comp x)) f g (fun _ => rfl) (fun _ => rfl)
      (dvd_refl s) dvd_rfl (fun _ => rfl)) (val z.down)))

def inclU : (gr s 1).Hom (boxU s) where
  app x := incl (dg s 1 x)
  natural _ _ _ _ := lam_incl ..

def projU : (boxU s).Hom (redU s) where
  app x := proj (dg s 1 x)
  natural _ _ _ _ := (proj_lam ..).symm

variable {s t : R} (h : t ∣ s) (x : R →+* A)

def dimmer (h : t ∣ s) :
    (dg s 1 x).Hom (dg t 1 x) (Red.push x x (.id _) (fun _ => rfl) h) where
  g _ := Env.push x x (.id _) (fun _ => rfl) id h le_rfl
  over _ := Env.red_push x x (.id _) (fun _ => rfl) id h le_rfl
  natural g := Env.face_push x x (.id _) (fun _ => rfl) g h le_rfl

include h in
def grDrop : (gr s 1).Hom (gr t 1) where
  app x := (dimmer x h).chain
  natural x f i z :=
    (EtaleTheory.Inf.ses t 1 (f.comp x) i).inj ((drop h le_rfl).natural x f i ((inc s 1 x).f i z))

def boxDrop : (boxU s).Hom (boxU t) where
  app x := lam _ _ (dimmer x h)
  natural x f i z := ULift.ext _ _ (ext (congrArg ULift.down
    ((drop h (le_refl 2)).natural x f i (ULift.up (val z.down)))))

def redDrop : (redU s).Hom (redU t) where
  app x := pond (Red.push x x (.id _) (fun _ => rfl) h)
  natural x f _ z := by
    refine ULift.ext _ _ (ext ?_)
    let m (s t : R) (h : t ∣ s) := Red.push x (f.comp x) f (fun _ => rfl) h
    change m t t dvd_rfl (Red.push x x _ _ _ (val z.down)) =
      Red.push _ _ _ _ _ (m s s dvd_rfl (val z.down))
    obtain ⟨a,h⟩ := Red.surj s x (val z.down)
    unfold m
    rw [← h, Red.push_mk, Red.push_mk, Red.push_mk, Red.push_mk]
    rfl

lemma incl_drop (i z) :
    ((inclU t).app x).f i (((grDrop h).app x).f i z) =
    ((boxDrop h).app x).f i (((inclU s).app x).f i z) :=
  (lam_incl _ _ (dimmer x h) i z).symm

lemma proj_drop (i z) :
    ((projU t).app x).f i (((boxDrop h).app x).f i z) =
    ((redDrop h).app x).f i (((projU s).app x).f i z) :=
  proj_lam _ _ (dimmer x h) i z

end Wick
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
