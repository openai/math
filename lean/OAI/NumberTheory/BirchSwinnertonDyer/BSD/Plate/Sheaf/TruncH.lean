module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.TruncH

/-!
# Cohomology sheaves and truncation

`tauProj` projects the canonical truncation to its top cohomology,
viewed in the cohomology sheaf. Naturality for graded maps and pairings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf
open Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {A : Sheaf X} {B : Sheaf Y} {x : X} {y : Y} {i j k : ℤ}

theorem tail_ι_H_range (A : Sheaf X) (i : ℤ) :
    (A.tail i).ι.H.range = A.H.tail i :=
  Sub.ext fun _ => DG.tail_ι_H_range ..

theorem tail_ι_H_ker (A : Sheaf X) (i : ℤ) :
    (A.tail i).ι.H.ker.sheaf.Single i :=
  fun _ => DG.tail_ι_H_ker _ _

theorem tau_ι_H_range (A : Sheaf X) (i : ℤ) :
    (A.tau i).ι.H.range = A.H.tau i :=
  Sub.ext fun _ => DG.tau_ι_H_range ..

theorem injective_tau_ι_H (A : Sheaf X) (i : ℤ) :
    (A.tau i).ι.H.Injective :=
  fun _ => DG.injective_tau_ι_H ..

theorem qi_tau_ι : (A.tau i).ι.QI ↔ A.H.LE i :=
  forall_congr' fun _ => DG.qi_tau_ι

theorem Map.QI.tauMap {u : A.Map f B k} (h : u.QI) (e : i+k = j) :
    (u.tauMap i j e.le).QI :=
  fun y => (h y).tauMap e

theorem Map.QI.tau {u : A.Map f B} (h : u.QI) (i : ℤ) :
    (u.tau i).QI :=
  h.tauMap (add_zero i)

/-- Projection of canonical truncation to its top cohomology, as a
map to total cohomology sheaf. -/
def tauProj (A : Sheaf X) (i : ℤ) : (A.tau i).sheaf.Hom A.H where
  at_ x := (A.stalk x).tauProj i
  good' h := ((((A.tau i).sheaf_good).mp h).part i).cl
    (fun _ => DG.cycle_part_of_tau (Subtype.prop _))

theorem tauProj_stalk (A : Sheaf X) (i x) :
    A.tauProj i x = (A.stalk x).tauProj i := rfl

theorem tauProj_apply (A : Sheaf X) (i x a) :
    A.tauProj i x a =
      (A.stalk x).cl ((A.stalk x).part i a) (DG.cycle_part_of_tau a.prop) := rfl

theorem tauProj_linear (A : Sheaf X) (i) (R : Type) [CommRing R]
    [∀ x, Module R (A.stalk x)] [A.Linear R] :
    (A.tauProj i).Linear R :=
  fun _ => DG.tauProj_linear _ _ R

theorem deg_tauProj (A : Sheaf X) (i x a) :
    (A.H.stalk x).Deg i (A.tauProj i x a) :=
  DG.deg_tauProj _ _ _

theorem H_tauProj (A : Sheaf X) (i x a) :
    (A.tauProj i).H x a =
      A.H.classIso (fun _ => cycle_H) x ((A.H.stalk x).part i ((A.tau i).ι.H x a)) :=
  DG.H_tauProj _ _ _

theorem qi_tauProj : (A.tauProj i).QI ↔ A.H.Single i :=
  forall_congr' fun _ => DG.qi_tauProj

theorem Map.tauProj_naturality (u : A.Map f B k) (e : i+k = j) (y a) :
    u.H y (A.tauProj i (f y) a) = B.tauProj j y (u.tauMap i j e.le y a) :=
  (u y).tauProj_naturality e a

theorem Map.tauProj_naturality₀ (u : A.Map f B) (i y a) :
    u.H y (A.tauProj i (f y) a) = B.tauProj i y (u.tau i y a) :=
  u.tauProj_naturality (add_zero i) y a

theorem Map.H_tauProj (u : A.Map f B k) (e : i+k = j) :
    u.H.composeRight (A.tauProj i) =
      (B.tauProj j).composeLeft (u.tauMap i j e.le) :=
  ext fun y => DG.Hom.ext fun a => u.tauProj_naturality e y a

theorem Map.ι_tauMap (u : A.Map f B k) (i j h) :
    (B.tau j).ι.composeLeft (u.tauMap i j h) = u.composeRight (A.tau i).ι :=
  rfl

theorem Pair.tauProj_naturality {C D : Sheaf X} (p : A.Pair C D) (i j x a c) :
    p.H x (A.tauProj i x a) (C.tauProj j x c) = D.tauProj (i+j) x (p.tau i j x a c) :=
  (p x).tauProj_naturality i j a c

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
