module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Convey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Compress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Pennant
public import OAI.NumberTheory.BirchSwinnertonDyer.ClassesHom


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex


section
variable {A : Type*} [Category* A] [Abelian A]
variable {t : Drawers A}

open scoped ZeroObject

variable {X U N : CochainComplex A ℤ} {xu : X ⟶ U} {xg : X ⟶ t.G} {up : U ⟶ t.P}
  (s : CommSq xu xg up t.fin) (hs : s.HCart)
  (entry : X ⟶ t.B ⊞ N) (a : U ⟶ N)
  (hb : xg ≫ t.arch = entry ≫ biprod.fst)
  (hn : xu ≫ a = entry ≫ biprod.snd)

private lemma replaceCorner {X Y Z W W' : CochainComplex A ℤ}
    {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {j : Z ⟶ W}
    {i' : Y ⟶ W'} {j' : Z ⟶ W'}
    {s : CommSq f g i j} (hs : s.HCart)
    (u : W ⟶ W') (hu : QuasiIso u) (s' : CommSq f g i' j')
    (hi : i ≫ u = i') (hj : j ≫ u = j') :
    s'.HCart :=
  (s.hCart_iff_of_quasiIso s' (a := 𝟙 _) (b := 𝟙 _) (c := 𝟙 _) (d := u)
    ⟨by simp⟩ ⟨by simp⟩ ⟨by simpa⟩ ⟨by simpa⟩
    (by infer_instance) (by infer_instance) (by infer_instance) hu).mp hs

include hs in
private lemma glue
    (sq : CommSq
      (mappingFiber.map _ _ _ _ hn)
      (mappingFiber.map _ _ _ _ hb)
      (mappingFiber.π _ ≫ up) t.loc) :
    sq.HCart := by
  let τ : CommSq (biprod.snd : t.B ⊞ N ⟶ N) biprod.fst (0 : N ⟶ 0) 0 := ⟨by simp⟩
  have hτ : τ.HCart :=
    (τ.hCart_iff_kernel (𝟙 _) (.biprod_inl ..) (.id_zero _) (by simp)).mpr (by infer_instance)
  let z : t.P ⟶ 0 := 0
  have h := s.hCart_fiberSquare τ (d := z) ⟨hn⟩ ⟨hb⟩ ⟨by simp [z]⟩ ⟨by simp [z]⟩ hs hτ
  refine replaceCorner h (mappingFiber.π z) (mappingFiber.quasiIso_π _ ?_) _ ?_ ?_
  · exact acyclic_of_isZero _ (isZero_zero _)
  · exact mappingFiber.map_π ..
  · exact mappingFiber.map_π ..
end

section
variable {A : Type*} [Category* A] [Abelian A] {J : Type}

/-- Archimedean lift at a column. -/
structure ArchLift (X : Plumb J A) (W : A) where
  extd : Plumb J A
  inc : X ⟶ extd
  betti : W ⟶ extd.B.X 0
  cycle : betti ≫ extd.B.d 0 (0+1) = 0

end

open Probe SharedCat
open Splice Landing


open Local P3.Paired

variable {P : Probe} {p : Nat.Primes} {J : Type} [Finite J]
  {A : Lines J P.RAb} {v : J} {R : CochainComplex P.RAb ℤ}
  {U : ∀ i, Slot p ((A.L v).complex.X i)} {c t : ℝ}
  (s : Press A v) (d : Seal (A.L v).complex U R c t)

local notation "Q" => Frac.functor (some (p : ℕ)) (C := P.RAb)
local notation "q" => CategoryTheory.Functor.map Q
local notation "𝒬" => CategoryTheory.Functor.obj Q

namespace Exit

abbrev loc := (Pair.complexFunctor P.RAb ℤ).map s.fin
abbrev arch := (Pair.complexFunctor P.RAb ℤ).map s.arch

abbrev K := d.KX (loc s) (arch s)
abbrev F := mappingFiber (down.map d.cross)
abbrev restrict : F d ⟶ A.plumb.L v :=
  mappingFiber.π _ ≫ down.map d.net_sub.ι

private lemma press_square :
    CommSq (down.map (loc s)) ((air P.RAb).map s.emb)
      ((air P.RAb).map s.pin) (A.plumb.tot.compress s.compress).fin := by
  unfold Drawers.compress
  dsimp only
  rw [s.compress_loc]
  exact s.square

private lemma press_cart (hs : s.Coverage) : (press_square s).HCart := by
  generalize press_square s = w
  revert w
  unfold Drawers.compress
  dsimp only
  rw [s.compress_loc]
  exact fun _ => hs.hCart


abbrev filling : F d ⟶ (air P.RAb).obj s.T :=
  restrict d ≫ A.plumb.incl v ≫ s.compress

lemma arch_sq :
    (down.map (d.globals (loc s)) ≫ (air P.RAb).map s.emb) ≫
      (A.plumb.tot.compress s.compress).arch =
    d.entry (loc s) (arch s) ≫ biprod.fst := by
  rw [d.entry_fst, Category.assoc]
  erw [← (air P.RAb).map_comp]
  rfl

abbrev kd : K s d ⟶ A.plumb.D :=
  mappingFiber.map _ _ _ _ (arch_sq s d)

abbrev kf : K s d ⟶ F d :=
  mappingFiber.map _ _ _ _ (d.entry_snd ..).symm

private lemma filling_eq :
    filling s d = mappingFiber.π _ ≫
      down.map d.net_sub.ι ≫ (air P.RAb).map s.pin := by
  rw [filling, s.compress_pin, restrict, Category.assoc]

lemma square : CommSq (kf s d) (kd s d) (filling s d)
    (A.plumb.tot.compress s.compress).loc := by
  rw [filling_eq]
  constructor
  simp only [kf,kd,Drawers.loc,mappingFiber.map_π_assoc]
  exact congrArg (mappingFiber.π _ ≫ ·)
    ((d.square (loc s)).vert_comp (press_square s)).w

lemma hCart (hs : s.Coverage) (hd : d.Covers (loc s)) :
    (square s d).HCart := by
  generalize square s d = w
  revert w
  rw [filling_eq]
  intro w
  exact glue ((d.square (loc s)).vert_comp (press_square s))
    (hd.hCart.vert_comp (press_cart s hs)) _ _
    (arch_sq s d) (d.entry_snd ..).symm w

variable {W : P.RAb}

/-- Projection of the column is a relative connecting class
for these target data in the archimedean fiber. -/
def Tied (a : ArchLift A.plumb W) (b : 𝒬 W ⟶ 𝒬 ((K s d).homology 1)) : Prop :=
  Glaze.Anchored Q a.inc.rail a.betti (b ≫ q (homologyMap (kd s d) 1))

end Exit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
