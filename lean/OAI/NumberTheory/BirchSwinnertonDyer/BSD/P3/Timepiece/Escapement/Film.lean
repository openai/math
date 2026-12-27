module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Mount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Solo

/-!
# Realization of players and cubes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Cast Ramp P2
open Category

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type}

/-- Variation of one coordinate. Other seams and poles may be nontrivial.
No seam can involve this coordinate (by using the passive setting). -/
structure Vertical (s : Act → State p I) (i : I) (w : Wet R p) : Prop where
  rim (x) : (s x).rim i = Rim.act w x
  solo (x y) : Solo (s x) (s y) i

namespace Vertical

variable {s : Act → State p I} {i : I} {w : Wet R p} (v : Vertical s i w)
include v

theorem mono : Monotone s := fun x y h =>
  ⟨fun j => by
    by_cases ne : j = i
    · subst j
      rw [v.rim, v.rim]
      exact Rim.act_mono w h
    exact ((v.solo x y).rim ne).le,
   (v.solo x y).seam.le⟩

theorem live {x} : (s x).Live i ↔ x.live := by
  rw [State.Live, v.rim]
  rfl

end Vertical

theorem State.mount_vertical (w : I → Wet R p) (a : I → Act) (i : I) :
    Vertical (fun x => mount w (put a i x)) i (w i) :=
  ⟨fun _ => by simp [mount], fun _ _ => ⟨rfl, fun ne => by simp [mount, put_ne ne]⟩⟩

theorem Cast.Delta.of_desc {C : Type*} [Category* C] [Preadditive C]
    {X Y Z : C} [HasBinaryBiproduct X Y] {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsIso (biprod.desc f g)) : Delta f g := by
  have a : f ≫ inv (biprod.desc f g) = biprod.inl := by
    rw [← cancel_mono (biprod.desc f g)]
    simp
  have b : g ≫ inv (biprod.desc f g) = biprod.inr := by
    rw [← cancel_mono (biprod.desc f g)]
    simp
  refine ⟨inv (biprod.desc f g) ≫ biprod.fst, inv (biprod.desc f g) ≫ biprod.snd,
    by rw [← assoc, a]; simp, by rw [← assoc, a]; simp,
    by rw [← assoc, b]; simp, by rw [← assoc, b]; simp, ?_⟩
  rw [assoc, assoc, ← Preadditive.comp_add, ← biprod.desc_eq, IsIso.inv_hom_id]

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I] (A : Drama R z c p n) (B : Block z I)

variable {s : Act → State p I} {i : I} {w : Wet R p} (v : Vertical s i w)

theorem vert_fit :
    Fit (fun x => A.obj B (s x)) (fun h => A.arr B (v.mono h)) where
  wake h t := A.wakeIso B (v.mono h) (v.solo _ _) (mt v.live.mp t.asleep)
    (v.live.mpr t.live)
    (by rw [v.rim, v.rim, Rim.act_pole, t.wet, t.dry, t.gate]; rfl)
    (by rw [v.rim, v.rim, Rim.act_dead _ t.asleep, Rim.act_wd _ t.live, t.width])
  jog h t := A.jogIso B (v.mono h) (v.solo _ _) (v.live.mpr t.live)
    (by rw [v.rim, v.rim, Rim.act_depth, Rim.act_depth, t.depth])
    (by rw [v.rim, v.rim]; exact Rim.act_jog w t)
  split h k t := Delta.of_desc <| A.biprodIso B (v.mono h) (v.mono k)
    (v.solo _ _) (v.solo _ _) (mt v.live.mp t.asleep)
    (by rw [v.rim, v.rim, v.rim, Rim.act_dead _ (mt h.more t.asleep),
      Rim.act_dead _ (mt k.more t.asleep), Rim.act_dead _ t.asleep, ← add_mul, t.width])
    (by rw [v.rim, v.rim, v.rim]; exact Rim.act_apart w t)

/-- Evaluation of unary operations at an isolated axis. -/
def player : Player (Cinema R) where
  obj x := A.obj B (s x)
  arr h := A.arr B (v.mono h)
  refl _ := A.arr_refl ..
  comp _ _ := (A.arr_comp ..).symm
  wake := (A.vert_fit B v).wake
  jog := (A.vert_fit B v).jog
  split := (A.vert_fit B v).split

def arrIso {t u : State p I} (eq : t = u) : A.obj B t ≅ A.obj B u where
  hom := A.arr B eq.le
  inv := A.arr B eq.ge
  hom_inv_id := (A.arr_comp ..).trans (A.arr_refl ..)
  inv_hom_id := (A.arr_comp ..).trans (A.arr_refl ..)

/-- Cube on these axes. At the lull point we have precisely the passive
state, so we use the canonical passive identification. -/
def production (w : I → Wet R p) : Show (W R c n) I where
  obj x := A.obj B (State.mount w x)
  arr h := A.arr B (State.mount_mono w h)
  refl _ := A.arr_refl ..
  comp _ _ := (A.arr_comp ..).symm
  fit _ _ := A.vert_fit B (State.mount_vertical ..)
  iso := A.pass B ≪≫ A.arrIso B (State.mount_lull w).symm

theorem production_iso (w : I → Wet R p) :
    (A.production B w).iso.hom =
      (A.pass B).hom ≫ A.arr B (State.mount_lull w).ge := rfl

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
