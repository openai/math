module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Clip

/-!
# Comparison through a zigzag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {J : Type} [Finite J]
  {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]

section Path
open Plumb

/-- Left and right legs at plumb level, with the compact
and low-degree comparison ranges. -/
structure Seam (X : Plumb J A) (Y : Plumb J B) where
  Z : Plumb J A
  left : Z ⟶ X
  right : (Plumb.map φ).obj Z ⟶ Y
  lqi (x) : QuasiIso ((port _ x).map left)
  rqi (x : Port J) (i) : x.Range i → QuasiIsoAt ((port _ x).map right) i

variable {φ} {X X' : Plumb J A} {Y Y' : Plumb J B}

namespace Seam
variable (e : Seam φ X Y) (e' : Seam φ X' Y')

attribute [local instance] Seam.lqi

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
lemma qi (x : Port J) (i) (h : x.Range i) :
    QuasiIsoAt (over φ e.right x) i :=
  (quasiIsoAt_over ..).mpr (e.rqi _ _ h)

/-- Comparison at a port. -/
def cmp (x : Port J) (i) (h : x.Range i) :
    φ.obj (((port A x).obj X).homology i) ≅ ((port B x).obj Y).homology i :=
  have := e.qi x i h
  have : IsIso (overH φ (over φ e.right x) i) := by unfold overH; infer_instance
  φ.mapIso (asIso (homologyMap ((port _ x).map e.left) i)).symm ≪≫
    asIso (overH φ (over φ e.right x) i)

@[reassoc]
lemma via (x : Port J) (i) (h : x.Range i) :
    φ.map (homologyMap ((port _ x).map e.left) i) ≫ (e.cmp x i h).hom =
      overH φ (over φ e.right x) i := by
  simp [cmp]

@[reassoc]
lemma move {x y : Port J} {i j} (m : Move x i y j) (h k) :
    φ.map (m.app X) ≫ (e.cmp y j k).hom = (e.cmp x i h).hom ≫ m.app Y := by
  rw [← cancel_epi (φ.map (homologyMap ((port _ x).map e.left) i)), via_assoc,
    ← Functor.map_comp_assoc, m.naturality, Functor.map_comp, Category.assoc, via]
  exact m.naturality_over φ e.right

@[reassoc]
lemma natural (f : X ⟶ X') (g : Y ⟶ Y') (d : e.Z ⟶ e'.Z)
    (l : d ≫ e'.left = e.left ≫ f)
    (r : (Plumb.map φ).map d ≫ e'.right = e.right ≫ g)
    (x : Port J) (i h) :
    φ.map (homologyMap ((port _ x).map f) i) ≫ (e'.cmp x i h).hom =
      (e.cmp x i h).hom ≫ homologyMap ((port _ x).map g) i := by
  rw [← cancel_epi (φ.map (homologyMap ((port _ x).map e.left) i)), via_assoc,
    ← Functor.map_comp_assoc, ← homologyMap_comp, ← Functor.map_comp, ← l,
    Functor.map_comp, homologyMap_comp, Functor.map_comp, Category.assoc, via]
  apply overH_square
  exact over_natural φ d g _ _ r x

end Seam
end Path

local notation "Φ" => φ.mapHomologicalComplex (ComplexShape.up ℤ)

namespace Socket

/-- Socket defined by a finite condition (clip). -/
abbrev cut {D P : CochainComplex A ℤ} {N : A} (d : D ⟶ P) (n : N ⟶ P.homology 1) :
    Socket A :=
  ⟨D, P, Clip n, d, Clip.ι n⟩

/-- Quasi-isomorphism of socket triangles extending given arrows at D and P. -/
structure Passage (S T : Socket A) (a : S.D ⟶ T.D) (b : S.P ⟶ T.P) where
  map : Hom S T
  d : map.D = a
  p : map.P = b
  compact : QuasiIso map.C
  local_qi : QuasiIso map.F

lemma Passage.qi {S T : Socket A} {a b} (e : Passage S T a b) : QuasiIso e.map.K :=
  e.map.quasiIso_K e.compact e.local_qi

section
variable {D P : CochainComplex A ℤ} {D' P' : CochainComplex B ℤ}
  {d : D ⟶ P} {d' : D' ⟶ P'}
  {N : A} {n : N ⟶ P.homology 1} [Mono n]

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] [Mono n] in
private lemma strict_cut :
    IsStrictlyLE ((Φ).obj (Clip n)) 1 :=
  (isStrictlyLE_iff ..).mpr fun i hi => φ.map_isZero ((Clip n).isZero_of_isStrictlyLE 1 i hi)

/-- Lift to a quasi-isomorphism on local conditions using comparison
on compact and punctured complexes. The p-adic selector and its
amplified image play the same role. -/
lemma passage {n' : φ.obj N ⟶ P'.homology 1} [Mono n']
    {a : (Φ).obj D ⟶ D'} {b : (Φ).obj P ⟶ P'}
    (sq : a ≫ d' = (Φ).map d ≫ b)
    (compact : QuasiIso (mappingFiber.map _ _ _ _ sq))
    (low : ∀ i : ℤ, i < 1 → QuasiIsoAt b i)
    (admitN : φ.map n ≫ overH φ b 1 = n') :
    Nonempty (Passage ((cut d n).send φ) (cut d' n') a b) := by
  have := strict_cut φ (n := n)
  let u := (Φ).map (Clip.ι n) ≫ b
  let e := (Clip n).mapHomologyIso φ 1 ≪≫ φ.mapIso (Clip.isoH n)
  have h : e.hom ≫ n' = homologyMap u 1 := by
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, ← admitN, Category.assoc]
    rw [← φ.map_comp_assoc, Clip.isoH_hom_r, overH_pre, overH, Iso.hom_inv_id_assoc]
  let t := Clip.lift n' u _ h
  have ht : t ≫ Clip.ι n' = u := Clip.lift_ι ..
  refine ⟨⟨⟨a, b, t, sq, ht⟩, rfl, rfl, compact, ?_⟩⟩
  change QuasiIso t
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]

  rcases lt_trichotomy i 1 with hi | rfl | hi
  · have : QuasiIsoAt (Clip.ι n) i := (quasiIsoAt_iff_isIso_homologyMap ..).mpr (Clip.isIsoH n i hi)
    have := low i hi
    have : IsIso (homologyMap t i ≫ homologyMap (Clip.ι n') i) := by
      rw [← homologyMap_comp, ht]
      dsimp only [u]
      infer_instance
    have := Clip.isIsoH n' i hi
    exact IsIso.of_isIso_comp_right _ (homologyMap (Clip.ι n') i)
  · rw [show homologyMap t 1 = e.hom ≫ (Clip.isoH n').inv by
      rw [Iso.eq_comp_inv, ← cancel_mono n', Category.assoc, Clip.isoH_hom_r,
        h, ← homologyMap_comp, ht]]
    infer_instance
  · exact (isZero_of_isLE ((Φ).obj (Clip n)) 1 i hi).isIso ((Clip n').isZero_of_isLE 1 i hi) _

end

lemma Passage.c {S T : Socket A} {a b} (e : Passage S T a b) (sq) :
    e.map.C = mappingFiber.map _ _ a b sq := by
  unfold Hom.C
  simp only [e.d, e.p]

/-- The actual pair of triangle maps for a comparison. -/
structure Stitch (O M : Socket A) (T : Socket B)
    (a : M.D ⟶ O.D) (b : M.P ⟶ O.P)
    (c : (Φ).obj M.D ⟶ T.D) (d : (Φ).obj M.P ⟶ T.P) where
  left : Passage M O a b
  right : Passage (M.send φ) T c d

namespace Stitch

variable {φ} {O M : Socket A} {T : Socket B} {a b c d}
    (g : Stitch φ O M T a b c d)

abbrev rightK : (Φ).obj M.K ⟶ T.K :=
  M.sendK φ ≫ g.right.map.K

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
lemma right_qi : QuasiIso g.rightK := by
  have := g.right.qi
  infer_instance

/-- Induced identification on cohomology. -/
def eqK (i : ℤ) : φ.obj (O.K.homology i) ≅ T.K.homology i :=
  have := g.left.qi
  have := g.right_qi
  φ.mapIso (asIso (homologyMap g.left.map.K i)).symm ≪≫
    asIso (overH φ g.rightK i)

@[reassoc]
lemma via (i) :
    φ.map (homologyMap g.left.map.K i) ≫ (g.eqK i).hom = overH φ g.rightK i := by
  simp [eqK]

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
lemma legD : g.rightK ≫ T.kd = (Φ).map M.kd ≫ c := by
  rw [rightK, Category.assoc, g.right.map.kd, ← Category.assoc, sendK_kd, g.right.d]

@[reassoc]
lemma kd (i) (t : φ.obj (O.D.homology i) ⟶ T.D.homology i)
    (h : φ.map (homologyMap a i) ≫ t = overH φ c i) :
    (g.eqK i).hom ≫ homologyMap T.kd i = φ.map (homologyMap O.kd i) ≫ t := by
  have := g.left.qi
  rw [← cancel_epi (φ.map (homologyMap g.left.map.K i)), via_assoc,
    overH_post, g.legD, ← overH_pre, ← h, ← Functor.map_comp_assoc, ← homologyMap_comp,
    ← Functor.map_comp_assoc, ← homologyMap_comp, g.left.map.kd, g.left.d]
end Stitch
end Socket

namespace Seam
open Plumb Socket
variable {φ} {X : Plumb J A} {Y : Plumb J B}
    (e : Seam φ X Y)

attribute [local instance] Seam.lqi
variable {N : A} (n : N ⟶ X.P.homology 1)
  {R : CochainComplex B ℤ} (q : Y.P ⟶ R)

/-- Transport the condition left along the left leg. -/
def ambN : N ⟶ e.Z.P.homology 1 :=
  have : QuasiIso e.left.P := e.lqi .P
  n ≫ inv (homologyMap e.left.P 1)

/-- Amplify and transport across the zigzag and compression. -/
def satN : φ.obj N ⟶ R.homology 1 :=
  φ.map n ≫ (e.cmp .P 1 le_rfl).hom ≫ homologyMap q 1

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
lemma amb_left :
    e.ambN n ≫ homologyMap e.left.P 1 = n :=
  have : QuasiIso e.left.P := e.lqi .P
  by simp [ambN]

lemma amb_right :
    φ.map (e.ambN n) ≫ overH φ (over φ e.right .P ≫ q) 1 = e.satN n q := by
  rw [← overH_post, ← e.via _ _ le_rfl, ← Category.assoc,
    ← Category.assoc, ← Functor.map_comp, e.amb_left, Category.assoc]
  rfl

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
instance [Mono n] : Mono (e.ambN n) :=
  mono_of_mono_fac (e.amb_left n)

instance [Mono n] [QuasiIso q] : Mono (e.satN n q) := by unfold satN; infer_instance

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
lemma square :
    over φ e.right .D ≫ (Y.tot.compress q).loc =
      (Φ).map e.Z.tot.loc ≫ over φ e.right .P ≫ q := by
  have L : (Y.tot.compress q).loc = Y.tot.loc ≫ q := (Category.assoc ..).symm
  rw [L, show over φ e.right .D = commD φ _ ≫ e.right.D from rfl,
    show over φ e.right .P = (commP φ _).hom ≫ e.right.P from rfl,
    Category.assoc, ← Category.assoc e.right.D, e.right.loc, Category.assoc,
    ← Category.assoc (commD ..), comm_loc]
  simp only [Category.assoc]

abbrev Change :=
  Stitch φ (cut X.tot.loc n) (cut e.Z.tot.loc (e.ambN n))
    (cut (Y.tot.compress q).loc (e.satN n q))
    e.left.D e.left.P (over φ e.right .D) (over φ e.right .P ≫ q)

omit [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
/-- On compact the right leg (postcomposed into the compression)
is exactly that of the given comparison. -/
lemma base :
    (cut e.Z.tot.loc (e.ambN n)).sendC φ ≫ mappingFiber.map _ _ _ _ (e.square q) =
      over φ e.right .C ≫ Y.tot.compressC q := by
  dsimp only [sendC, Plumb.over, commC, Plumb.Hom.C, Drawers.compressC]
  simp only [← Category.assoc, mappingFiber.mapOver_map, Category.id_comp, Category.comp_id]

theorem change_nonempty [Mono n] [QuasiIso q] : Nonempty (e.Change n q) := by
  have l : Nonempty (Passage (cut e.Z.tot.loc (e.ambN n)) (cut X.tot.loc n) e.left.D e.left.P) := by
    refine passage (𝟭 A) (d := e.Z.tot.loc) (d' := X.tot.loc) (n := e.ambN n) (n' := n)
      (a := e.left.D) (b := e.left.P) e.left.loc ?_ ?_ ?_
    · exact e.lqi .C
    · have : QuasiIso e.left.P := e.lqi .P
      exact fun _ _ => by infer_instance
    · rw [overH_identity]
      exact e.amb_left n
  have cb : QuasiIso (mappingFiber.map _ _ _ _ (e.square q)) := by
    have : QuasiIso (over φ e.right .C) :=
      (quasiIso_iff _).mpr fun i => e.qi _ i trivial
    rw [← quasiIso_iff_comp_left ((cut e.Z.tot.loc (e.ambN n)).sendC φ), e.base]
    infer_instance
  have low (i : ℤ) (h : i < 1) : QuasiIsoAt (over φ e.right .P ≫ q) i :=
    have := e.qi .P i h.le
    by infer_instance
  exact ⟨⟨l.some, (passage φ (e.square q) cb low (e.amb_right n q)).some⟩⟩

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
