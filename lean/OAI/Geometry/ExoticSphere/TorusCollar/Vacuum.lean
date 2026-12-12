import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.OppositeAdjunction
import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.CategoryTheory.BigradedDG.Morita.PointedKernels
import OAI.Geometry.ExoticSphere.TorusCollar.Compression

/-!
The torus action on the vacuum is compatible with reversal and passage to the opposite side.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

lemma nil_equiv {U V : Type} [Zero U] [Zero V]
    (g : U → V) (e : Bijective g) (z : g 0 = 0)
    {a : U → U} {d : V → V} (k : Semiconj g a d) :
    Morita.LocallyNilpotent a ↔ Morita.LocallyNilpotent d := by
  unfold Morita.LocallyNilpotent
  rw [e.surjective.forall]
  exact forall_congr' fun x => exists_congr fun n => by rw [← k.iterate_right n x, ← z, e.injective.eq_iff]

section
variable {I J K : Type} {D : Morita.IndexedCategory I} {E : Morita.IndexedCategory J}
  {F : Morita.IndexedCategory K}
variable {i i' : I} {j j' : J} {f : I → J}

lemma nil_left_iso (P : Morita.LeftModule D) (u : Morita.CohomologyIso D i i')
    {a : D.cohomHom i i} {d : D.cohomHom i' i'}
    (k : u.val ⋄ a = d ⋄ u.val) :
    Morita.LocallyNilpotent (fun x : P.cohomology i () => a ▷ x) ↔ Morita.LocallyNilpotent
      (fun x : P.cohomology i' () => d ▷ x) :=
  nil_equiv _ (u.leftAction_bijective P ()) (map_zero _)
    (fun x => by dsimp only; rw [← Morita.leftAction_assoc, k, Morita.leftAction_assoc])

variable (v : Morita.OppositeAdjunction D E f) (P : Morita.LeftModule E)

lemma place_bij (i : I) : Bijective (v.pullClass P (i := i)) :=
  v.rightAdjoint.enter_bij (Morita.oppositeModule P) () i

lemma place_even {a : D.cohomHom i i'} {d : E.cohomHom (f i') (f i)}
    (k : v.functor.mapCohomology a = Morita.opposite E d) {r} (hd : Morita.Homogeneous r d)
      (e : Even r.1)
    (x : P.cohomology (f i') ()) :
    v.pullClass P (d ▷ x) = v.pullClass P x ◁ a := by
  induction x using (P.c ..).coh.cx.toGrading.induction with
  | A _ _ g h => rw [map_add,map_add,map_add,map_add,LinearMap.add_apply,g,h]
  | H s x hx =>
    rw [v.pullClass_action P a hd hx k, koszulSign_comm s r, cross_eq e, one_smul]

lemma place_nil {a : D.cohomHom i i} {d : E.cohomHom (f i) (f i)}
    (k : v.functor.mapCohomology a = Morita.opposite E d) {r} (hd : Morita.Homogeneous r d)
      (e : Even r.1) :
    Morita.LocallyNilpotent (fun x : P.cohomology (f i) () => d ▷ x) ↔ Morita.LocallyNilpotent
      ((v.pullRight P).rightEndAction () a) :=
  nil_equiv _ (place_bij v P _) (map_zero _) (place_even v P k hd e)

variable {z : I × J → K}
variable (u : Morita.QuasiFunctor (D ⊠ E) F z) (Q : Morita.LeftModule F)

lemma out_right {d : E.cohomHom j j'} {r} (hd : Morita.Homogeneous r d) (e : Even r.1)
    (x : Q.cohomology (z (i, j)) ()) :
    u.intoPullback Q (u.mapCohomology₂ (D.one i) d ▷ x) = u.intoPullback Q x ◁ Morita.opposite E
      d := by
  induction x using (Q.c ..).coh.cx.toGrading.induction with
  | A _ _ g h => rw [map_add,map_add,map_add,map_add,LinearMap.add_apply,g,h]
  | H s x hx => rw [u.intoPullback_rightAction Q hd hx,cross_eq e,one_smul]

lemma intertwines_tensorRightAdjoint {G : Morita.QuasiFunctor D E f} (ad : Morita.RightAdjoint G)
    (ff : G.FullyFaithful)
    (P : Morita.Bimodule D F) {k : K} (d : D.cohomHom i i) (a : F.cohomHom k k)
    (he : ∀ x : P.cohomology i k, d ▷ x = x ◁ a)
    (w : (ad.bimodule ⊚ P).cohomology (f i) k) :
    G.mapCohomology d ▷ w = w ◁ a := by
  obtain ⟨x, rfl⟩ := (ad.enter_bij_left ff P i k).surjective w
  rw [Morita.barPairing_leftAction, ad.generator_turn, Morita.barPairing_balance, he,
      Morita.barPairing_rightAction]

end

variable {Y : Manifold.Collars.OrientedManifold 3} {V : OpenManifold 2}
  {L N : Manifold.Collars.OrientedBody V} (g : Manifold.Collars.OrientedCut Y L N)
variable {q : PhasedPoints .lifted V} (c : Gluing)
variable (H : PhasedComparison R A)
variable {i : EnhancedSewing.PhasedTangle (endAt L q)} {j : EnhancedSewing.PhasedTangle (endAt N q)}
variable (Q : Morita.LeftModule (R.closedCategory .lifted Y))

include H in
lemma out_right_slot {d : (R.C (endAt N q)).cohomHom j j} {r} (hd : Morita.Homogeneous r d)
    (e : Even r.1)
    (x : Q.cohomology (c.join g q i j) ()) :
    c.out g Q ((R.one ((c.pair g q).slotR i)).mapCohomology d ▷ x) =
      c.out g Q x ◁ Morita.opposite _ d := by
  rw [← H.freezeR]
  exact out_right (i := i) (c.gluingFunctor R g q) Q hd e x

include H in
lemma parse_nil {d : (R.C (endAt N q)).cohomHom j j} {r} (hd : Morita.Homogeneous r d)
    (e : Even r.1) :
    Morita.LocallyNilpotent (fun x : Q.cohomology (c.join g q i j) () =>
      (R.one ((c.pair g q).slotR i)).mapCohomology d ▷ x) ↔
      Morita.LocallyNilpotent ((c.restrictModule g q Q).rightEndAction i (Morita.opposite _ d)) :=
  nil_equiv (c.out g Q) ((c.gluingFunctor R g q).intoPullback_bij Q) (map_zero _)
    (out_right_slot g c H Q hd e)

include H in
lemma parse_intertwines
    {a : (R.C (endAt L q)).cohomHom i i}
    {d : (R.C (endAt N q)).cohomHom j j} {r} (hd : Morita.Homogeneous r d) (e : Even r.1)
    (tie : (R.one ((c.pair g q).slotL j)).mapCohomology a =
        (R.one ((c.pair g q).slotR i)).mapCohomology d)
    (x : (c.restrictModule g q Q).cohomology i j) :
    a ▷ x = x ◁ Morita.opposite _ d := by
  let z := c.glueMap g Q x
  rw [show x = c.out g Q z from ((c.gluingFunctor R g q).intoPullback_evalPullback Q x).symm]
  rw [← out_right_slot g c H Q hd e, ← tie, ← H.freezeL]
  exact (c.out_lact g Q a z).symm

lemma view_reflect (u : Sewing R) (s : PhasedSite .lifted) {d}
    (k : OppositeOrientation s d) :
    (u.orientationReversal s d k.symm).functor = R.reorientToOpposite k := by cases k; rfl

end TorusCollar

end

end OAI.Geometry.ExoticSphere
