module

public import OAI.NumberTheory.EllipticRank.Geo.Lens
public import OAI.NumberTheory.EllipticRank.FW.Cube

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open FW

@[internal] def prize (p : ★(Stage)) : ℝˢ := ★(p.coin)
@[internal] def mist (p : ★(Stage)) : ℝˢ := ★(p.streak)

@[internal] def move {s : Scene p} {i : Color} (h : s.Pending i) : Steps p :=
  ★(⟨s,i,h⟩)

@[internal] def stageMask (s : Scene p) : Masks p := ★(scene s)
@[internal] def stageScope (s : Scene p) : Window p := ★(Seat (scene s))

/-- State subobject. -/
def store (s : Scene p) := a.view (stageScope s)

@[legal] theorem legal_store : Legal a.store := by unfold store; legal

variable (r : Stories p)

/-- State edge operator, identity if not pending. -/
def march (s : Scene p) (i : Color) :=
  if h : s.Pending i then a.run r (move h) else Hom.id V

@[legal] theorem legal_march : Legal (a.march r) := by unfold march; legal

/-- FW skeleton for any recipe. -/
def avatar : Skeleton p V where
  store := a.store
  edge := a.march r
  unit := G.res (prize p)
  signal := G.res (mist p)

variable (s : Scene p) (i : Color)

theorem march_fixed (h : ¬ s.Pending i) : a.march r s i = Hom.id V :=
  dite_eq_right h

theorem march_eq (h : s.Pending i) : a.march r s i = a.run r (move h) :=
  dite_eq_left h

theorem march_sends (h : s.Pending i) :
    (a.march r s i).image (a.store s) ≤ a.store (s.push i 1) := by
  rw [march_eq _ _ _ _ h]
  apply a.play_sends
  standardize
  refine ⟨r.gate _,fun z _ _ ne _ => ?_⟩
  obtain ⟨_,_,path,_⟩ := Recipe.edge ne
  exact ⟨path.dst.1.false,path.dst.2⟩

theorem march_square (j) (ne : i ≠ j) (hi : s.Pending i) (hj : s.Pending j) :
    (a.march r (s.push i 1) j).comp (a.march r s i) =
      (a.march r (s.push j 1) i).comp (a.march r s j) := by
  have hi' : (s.push j 1).Pending i := by
    standardize with ne hi; exact (push_pending 1 ne).mpr hi
  have hj' : (s.push i 1).Pending j := by
    standardize with ne hj; exact (push_pending 1 (Ne.symm ne)).mpr hj
  rw [a.march_eq r _ _ hi, a.march_eq r _ _ hj, a.march_eq r _ _ hi', a.march_eq r _ _ hj']
  apply a.cross
  standardize with ne
  exact Diamond.make (f:=⟨s,i,hi⟩) (g:=⟨s,j,hj⟩) rfl ne

end Console
end OAI.NumberTheory.EllipticRank.Geo
