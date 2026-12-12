import OAI.CategoryTheory.BigradedDG.Morita.TriangleCancellation
import OAI.Geometry.ExoticSphere.Disk.CrossingFactors

/-!
Two successive crossings determine the marked endomorphism of a turn by a splitting argument.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Geometry.ExoticSphere.Disk.Matching.PlanarRealization.DoubleCrossingLaws
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Barrel Skein.CylinderReparam
open AnnularWords (writheShift)
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.OrientedTriangle
open scoped Morita

variable {F : Skein.TangleOperad} {P : F.OperadLaws} {Q : PlanarRealization F P}
  (h : Q.DoubleCrossingLaws)
variable {l m n r : Barrel.Boundary} {e : Bool}

abbrev unmarkedCapCup := Coloring.capCup.erase

abbrev unmarkedCapCupThrough (u v : Bool) := (Coloring.capCupThrough u v).erase

lemma unmarkedCapCup_addCircle :
    (unmarkedCapCup.stack unmarkedCapCup).erase.Similar unmarkedCapCup.addCircle.erase := by
  have eq (i : (unmarkedCapCup.stack unmarkedCapCup).color) : i.l.2 = i.r.1 :=
    (List.cons.inj i.eq).1
  let g : (unmarkedCapCup.stack unmarkedCapCup).color ≃ unmarkedCapCup.addCircle.color :=
    ⟨fun i => ((i.l.1, i.r.2), i.l.2),
     fun j => ⟨(j.1.1, j.2), (j.2, j.1.2), rfl⟩,
     fun i => Coloring.CompatibleColors.ext rfl (Prod.ext (eq i) rfl),
     fun _ => rfl⟩
  exact ⟨⟨g, fun _ => rfl, fun _ => rfl, fun i => i.elim⟩⟩

section
variable (u v : Bool)

lemma unmarkedCapCupThrough_addCircle :
    ((unmarkedCapCupThrough u v).stack (unmarkedCapCupThrough v v)).erase.Similar
      (unmarkedCapCupThrough u v).addCircle.erase := by
  let X := (unmarkedCapCupThrough u v).stack (unmarkedCapCupThrough v v)
  have eq (i : X.color) : i.l.1.2 = i.r.1.1 ∧ i.l.2 = i.r.2 := by
    have he : capCupThroughRow i.l.1.2 i.l.2 v = capCupThroughRow i.r.1.1 i.r.2 v := i.eq
    cases v <;> simp [capCupThroughRow] at he <;> tauto
  let g : X.color ≃ (unmarkedCapCupThrough u v).addCircle.color :=
    ⟨fun i => (((i.l.1.1, i.r.1.2), i.l.2), i.l.1.2),
     fun j => ⟨((j.1.1.1, j.2), j.1.2), ((j.2, j.1.1.2), j.1.2), rfl⟩,
     fun i => Coloring.CompatibleColors.ext rfl (Prod.ext (Prod.ext (eq i).1 rfl) (eq i).2),
     fun _ => rfl⟩
  exact ⟨⟨g, fun _ => rfl, fun i =>
    congrArg (fun x => capCupThroughRow i.r.1.2 x v) (eq i).2, fun i => i.elim⟩⟩

lemma unmarkedCapCupThrough_slide :
    ((unmarkedCapCupThrough u v).stack (unmarkedCapCupThrough (!v) (!v))).erase.Similar
      (unmarkedCapCupThrough u (!v)) := by
  let X := (unmarkedCapCupThrough u v).stack (unmarkedCapCupThrough (!v) (!v))
  have eq (i : X.color) :
      i.l.2 = i.l.1.2 ∧ i.l.2 = i.r.1.1 ∧ i.l.2 = i.r.2 := by
    have he : capCupThroughRow _ _ v = capCupThroughRow _ _ (!v) := i.eq
    cases v <;> simp [capCupThroughRow] at he <;> grind

  have row (x : Bool) : capCupThroughRow x x v = capCupThroughRow x x (!v) := by cases v <;> rfl
  let g : X.color ≃ (unmarkedCapCupThrough u (!v)).color :=
    ⟨fun i => ((i.l.1.1, i.r.1.2), i.l.2),
     fun j => ⟨((j.1.1, j.2), j.2), ((j.2, j.1.2), j.2), row j.2⟩,
     fun i => Coloring.CompatibleColors.ext
       (Prod.ext (Prod.ext rfl (eq i).1) rfl)
       (Prod.ext (Prod.ext (eq i).2.1 rfl) (eq i).2.2),
     fun _ => rfl⟩
  exact ⟨⟨g, fun _ => rfl,
    fun i => congrArg (fun x => capCupThroughRow i.r.1.2 x (!v)) (eq i).2.2,
    fun i => i.elim⟩⟩

end

lemma plain_through {p q : ℕ} {b : Coloring Empty} (w : b.Width p q) :
    (b.stack (.through q)).erase.Similar b :=
  let t := w.stack_through.equivalence
  ⟨⟨t.e, t.west, t.east, fun i => i.elim⟩⟩

lemma bloom_pair {S : Morita.BundledCategory} {I : Type} {x : S.Dotted I} {y : S.Dotted (Option I)}
    {u v : S}
    (b : x.AdmitsDelooping y)
    (L : S.ShiftedIso x.obj u (0, -1))
    (H : S.ShiftedIso x.obj v (0, 1)) :
    Split u y.obj v := by
  obtain ⟨c⟩ := b
  refine ⟨⟨c.u ⋄ L.inv, L.val ⋄ c.v ⋄ y.dot none,
           (c.u_gr.mul L.grInv).of_degree_eq (by decide),
           (L.gr.mul c.bot_gr).of_degree_eq (by decide), ?_⟩,
          ⟨(y.dot none ⋄ c.u) ⋄ H.inv, H.val ⋄ c.v,
           (c.top_gr.mul H.grInv).of_degree_eq (by decide),
           (H.gr.mul c.v_gr).of_degree_eq (by decide), ?_⟩, ?_,?_,?_⟩
  · rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (c.v ⋄ _), Morita.cohomComp_assoc c.v,
        show _ = S.underlying.one _ from c.dottedComposite, Morita.id_cohomComp, L.cancel.1]
  · rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc c.v, show _ =
        S.underlying.one _ from c.dottedComposite, Morita.id_cohomComp, H.cancel.1]
  · change (L.val ⋄ c.v ⋄ _) ⋄ ((y.dot none ⋄ c.u) ⋄ H.inv) = _
    rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc c.v, Morita.cohomComp_assoc (y.dot none) c.u,
        ← Morita.cohomComp_assoc (y.dot none), y.dot_sq, map_zero,
        LinearMap.zero_apply, map_zero, map_zero]
  · change (H.val ⋄ c.v) ⋄ (c.u ⋄ L.inv) = _
    rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc c.v, c.composite_zero, map_zero,
        LinearMap.zero_apply, map_zero]

  · change (c.u ⋄ L.inv) ⋄ (L.val ⋄ c.v ⋄ y.dot none)
          + ((y.dot none ⋄ c.u) ⋄ H.inv) ⋄ (H.val ⋄ c.v) = _
    rw [Morita.cohomComp_assoc, L.crossing_after, Morita.cohomComp_assoc _ H.inv, H.crossing_after,
        Morita.cohomComp_assoc _ c.u, c.sum_eq_id]

def verticalDegree (e : Bool) : Degree := (0, Matching.sign e)

def bentDegree (e : Bool) : Degree := writheShift (-Matching.sign e)

lemma addCircle_fold {p : Ends} {b : Coloring Empty} {x : F.disk p} {d : Degree}
    (e : Bool)
    (fit : b.Fits p) (bubble : Q.Pure p b.addCircle.erase x d) :
    ∃ u v, Q.Pure p b u (d + verticalDegree e) ∧ Q.Pure p b v (d - verticalDegree e) ∧
      FormsTriangle e u x v := by
  obtain ⟨y, mark⟩ := Q.exists_pure fit d
  obtain ⟨z, label, bloom⟩ := mark.addCircle
  let L := (F.shift p.index).iso (0, -1) y
  let H := (F.shift p.index).iso (0, 1) y
  have lo := mark.pluggingDegree L
  have hi := mark.pluggingDegree H
  have t :=
    ((bloom_pair bloom L H).symm.formsTriangle (F.closedUnderConesAndRetracts p.index)).isomorphic
    (.refl ..) (label.erase.like bubble) (.refl ..)
  cases e
  · refine ⟨_, _, lo.cast ?_, hi.cast ?_, t⟩
    · exact add_comm ..
    · rw [sub_eq_add_neg]; exact add_comm ..
  · refine ⟨_, _, hi.cast ?_, lo.cast ?_, t⟩
    · exact add_comm ..
    · rw [sub_eq_add_neg]; exact add_comm ..

section
variable {p : Ends} {x y : F.disk p} {a b : Coloring Empty} {d g : Degree}
include h

lemma zeroDots
    (xa : Q.Pure p a x d) (yb : Q.Pure p b y g)
    (bound : g.1 ≤ d.1) :
    NoDegreeOneHom x y := by
  obtain ⟨x₀, X⟩ := Q.exists_pure xa.fits 0
  obtain ⟨y₀, Y⟩ := Q.exists_pure yb.fits 0
  let f := X.change xa
  let k := yb.change Y
  intro _ gr
  by_contra ne
  have := h.concentrated X Y ((k.gr.mul gr).mul f.gr)
    (f.crossing_right_ne (k.crossing_left_ne ne))
  have unit : step.1 = 1 := rfl
  simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_zero] at this
  omega

lemma cancel_shift
    {z u v : F.disk p}
    (X : Q.Pure p a x d) (Y : Q.Pure p b y g) (V : Q.Pure p a v (d + orientationShift e))
    (th : a.InjectiveBoundary)
    (spot : g.1 = (d + orientationShift e).1)
    (total : Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd z)
    (t : FormsTriangle e x z u)
    (s : FormsTriangle e y u v) :
    Q.Pure p b z g := by
  have yes : VanishingConnectingHom e v y := by
    cases e
    · exact h.zeroDots V Y spot.le
    · exact h.zeroDots Y V spot.ge
  have no : VanishingConnectingHom e y v := by
    cases e
    · exact h.zeroDots Y V spot.ge
    · exact h.zeroDots V Y spot.le

  have also : VanishingConnectingHom e v x := by
    cases e
    · exact h.zeroDots V X (by change d.1 ≤ d.1 + 1; omega)
    · exact h.zeroDots X V (by change d.1 + -1 ≤ d.1; omega)
  have delta : (F.disk p).ShiftedIso x v (orientationShift e) := by
    simpa using X.change V
  exact Y.via (t.cancel (F.closedUnderConesAndRetracts p.index) s delta
      (h.pure V th) total yes no also).symm

end

lemma pos_bentDegree (e : Bool) : (bentDegree e).1 = (orientationShift e).1 := by cases e <;> rfl

lemma low_bentDegree (e : Bool) : bentDegree e - verticalDegree e = orientationShift e := by
  cases e <;> decide

variable {b : Coloring Empty} {x : F.disk ⟨l, m⟩} {d : Degree}

section
variable {a : Coloring Empty} {y : F.disk ⟨m, r⟩}

lemma exists_stacked_realization (k : Q.CrossingFactor m r e a y)
    (X : Q.Pure ⟨l, m⟩ b x d) (g : OrderedPair) :
    ∃ i j, Q.Pure ⟨l, r⟩ b i d ∧
      Q.Pure ⟨l, r⟩ (b.stack a).erase j (d + bentDegree e) ∧
      FormsTriangle e i (F.composeDiskObjects l m r g x y) j := by
  obtain ⟨i, j, L, R, tr⟩ := k.pair
  exact ⟨_, _,
    ((Q.stitch_pure X L g).similar (plain_through X.width)).cast (add_zero d),
    Q.stitch_pure X R g,
    FormsTriangle.map ((P.composeDisks l m r g).right x) (show FormsTriangle e i y j from tr)⟩

include h in

lemma adjacent (k : Q.CrossingFactor m r e a y)
    (X : Q.Pure ⟨l, m⟩ b x d) (g : OrderedPair)
    (thin : b.InjectiveBoundary)
    (rule : (b.stack a).erase.Similar b.addCircle.erase) :
    Q.Pure ⟨l, r⟩ b (F.composeDiskObjects l m r g x y) (d + bentDegree e + verticalDegree e) := by

  obtain ⟨_, _, L, R, t⟩ := exists_stacked_realization k X g
  obtain ⟨_, _, Up, Dn, s⟩ := addCircle_fold e L.fits (R.similar rule)
  exact h.cancel_shift L Up (Dn.cast (by rw [← low_bentDegree]; abel)) thin
    (by simp [verticalDegree, pos_bentDegree]) (k.keeps X thin g) t s

end

variable {u v : Bool} {y : F.disk ⟨m, n⟩} {z : F.disk ⟨n, r⟩}

lemma unmarkedCapCup_injectiveBoundary : unmarkedCapCup.InjectiveBoundary :=
  Coloring.capCup_injectiveBoundary

lemma unmarkedCapCupThrough_injectiveBoundary (u v : Bool) :
    (unmarkedCapCupThrough u v).InjectiveBoundary :=
  Coloring.capCupThrough_injectiveBoundary ..

include h

lemma assoc (g : OrderedPair) (x : F.disk ⟨l, m⟩) (y : F.disk ⟨m, n⟩) (z : F.disk ⟨n, r⟩) :
    (F.disk ⟨l, r⟩).Isomorphic
      (F.composeDiskObjects l n r .half (F.composeDiskObjects l m n .half x y) z)
      (F.composeDiskObjects l m r g x (F.composeDiskObjects m n r .half y z)) :=
  (h.stable l m n r .half .half g .half (.unmarked x) y z).isomorphic

lemma cross_slide (first : Q.CrossingFactor m n e (unmarkedCapCupThrough (!v) (!v)) y)
    (second : Q.CrossingFactor n r e (unmarkedCapCupThrough v v) z)
    (keep : Q.Keeps m r (F.composeDiskObjects m n r .half y z))
    (X : Q.Pure ⟨l, m⟩ (unmarkedCapCupThrough u v) x d) (g : OrderedPair) :
    Q.Pure ⟨l, r⟩ (unmarkedCapCupThrough u (!v))
      (F.composeDiskObjects l m r g x (F.composeDiskObjects m n r .half y z))
        (d + bentDegree e) := by
  have move := h.assoc g x y z
  have total := (keep X (unmarkedCapCupThrough_injectiveBoundary ..) g).iso move.symm.some
  obtain ⟨_,_,L,R,t⟩ := exists_stacked_realization first X .half

  have t' := t.map ((P.composeDisks l n r .half).left z)
  have low :=
    h.adjacent second L .half (unmarkedCapCupThrough_injectiveBoundary ..)
      (unmarkedCapCupThrough_addCircle ..)
  obtain ⟨_, _, L', R', s⟩ :=
    exists_stacked_realization second (R.similar (unmarkedCapCupThrough_slide ..)) .half
  have rr :
      ((unmarkedCapCupThrough u (!v)).stack (unmarkedCapCupThrough v v)).erase.Similar
        (unmarkedCapCupThrough u v) := by
    simpa using unmarkedCapCupThrough_slide u (!v)
  obtain ⟨_, t'', s'⟩ := FormsTriangle.acc (F.closedUnderConesAndRetracts _) t' s
  have shift : orientationShift (!e) = verticalDegree e - bentDegree e := by cases e <;> decide
  exact (h.cancel_shift (R'.similar rr) L' (low.cast (by rw [shift]; abel)) (unmarkedCapCupThrough_injectiveBoundary ..)
    (by rw [shift]; simp only [Prod.fst_add, Prod.fst_sub, verticalDegree]; omega)
    total t''.invert s'.invert).via move

variable {t : F.disk ⟨m, r⟩} {D : Degree}

/-- Actual frame rotation (pair turn) upon factoring it through the normalized two crossings. -/
lemma degree_of_pair (c : Q.CrossingFactors m r e unmarkedCapCup unmarkedCapCup t D)
    (X : Q.Pure ⟨l, m⟩ unmarkedCapCup x d) (g : OrderedPair) :
    Q.Pure ⟨l, r⟩ unmarkedCapCup (F.composeDiskObjects l m r g x t)
      (D + (d + bentDegree e + verticalDegree e + bentDegree e + verticalDegree e)) := by
  obtain ⟨_, _, _, k, k', _, ⟨delta⟩⟩ := c.factors
  have A := h.adjacent k X .half unmarkedCapCup_injectiveBoundary unmarkedCapCup_addCircle
  have B := h.adjacent k' A .half unmarkedCapCup_injectiveBoundary unmarkedCapCup_addCircle
  exact (B.via (h.assoc g ..)).pluggingDegree (delta.map ((P.composeDisks l m r g).right x))

lemma degree_of_slide (c : Q.CrossingFactors m r e (unmarkedCapCupThrough (!v) (!v))
      (unmarkedCapCupThrough v v) t D)
    (X : Q.Pure ⟨l, m⟩ (unmarkedCapCupThrough u v) x d) (g : OrderedPair) :
    Q.Pure ⟨l, r⟩ (unmarkedCapCupThrough u (!v)) (F.composeDiskObjects l m r g x t)
      (D + (d + bentDegree e)) := by
  obtain ⟨_, _, _, k, k', keep, ⟨delta⟩⟩ := c.factors
  exact (h.cross_slide k k' keep X g).pluggingDegree (delta.map ((P.composeDisks l m r g).right x))

end Geometry.ExoticSphere.Disk.Matching.PlanarRealization.DoubleCrossingLaws

namespace Geometry.ExoticSphere.Disk.Matching.PlanarRealization.DoubleCrossingLaws
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Barrel Skein.CylinderReparam
open AnnularWords (writheShift)

variable {F : Skein.TangleOperad} {P : F.OperadLaws} {Q : PlanarRealization F P}
  (h : Q.DoubleCrossingLaws)

def Points (b : Coloring Unit) : Prop :=
  ∀ x i, (b.west x)[1]? = some (b.mark i x)

lemma capCup_points : Points .capCup := fun _ _ => rfl

lemma capCupThrough_points (u v) : Points (.capCupThrough u v) := by
  intro _ _
  cases u <;> rfl

variable {l m r : Barrel.Boundary} {a b : Coloring Unit} {d D : Degree}

lemma points_wide (h : a.Fits ⟨l, m⟩) (pt : Points a) : 1 < l.n := by
  obtain ⟨x⟩ := h.temperleyLieb.nonempty
  rw [← h.width.1 x]
  exact (List.getElem?_eq_some_iff.mp (pt x ())).choose

def indexPoint (n : ℕ) (g : 1 < n) : Coloring Unit where
  color := Fin n → Bool
  west := List.ofFn
  east := List.ofFn
  mark _ x := x ⟨1, g⟩

lemma indexPoint_fits (g : 1 < l.n) : (indexPoint l.n g).Fits ⟨l, l⟩ := by
  refine ⟨?_, ⟨fun _ => List.length_ofFn, fun _ => List.length_ofFn⟩, rfl⟩
  exact ⟨.through _ (fun _ => ⟨1, g⟩), Pairing.noncrossing_through _ _,
    ⟨⟨.refl _, fun _ => List.map_ofFn, fun _ => List.map_ofFn, fun _ _ => rfl⟩⟩⟩

lemma prepend {g : 1 < l.n} {w x} (W : Q.Realizes ⟨l, l⟩ (indexPoint l.n g) w 0)
    (X : Q.Pure ⟨l, m⟩ a.erase x d)
    (pt : Points a) :
    Q.Realizes ⟨l, m⟩ a (((P.composeDisks l l m .half).left x).dotted w) d := by
  refine ((Q.stitch_left W X .half).cast (zero_add _)).similar ?_
  have bij :
      Function.Bijective (Coloring.CompatibleColors.r (b := indexPoint l.n g) (c := a.erase)) := by
    constructor
    · intro x y e
      exact Coloring.CompatibleColors.ext (List.ofFn_injective (x.eq.trans (by rw [e]; exact y.eq.symm))) e
    · intro r
      suffices ∃ f : Fin l.n → Bool, List.ofFn f = a.west r from
        let ⟨_, eq⟩ := this; ⟨⟨_, r, eq⟩, rfl⟩

      rw [← show (a.west r).length = l.n from X.width.1 r]
      exact ⟨_, List.ofFn_get _⟩
  refine ⟨⟨.ofBijective _ bij, fun x => x.eq.symm, fun _ => rfl, ?_⟩⟩
  intro i x
  change a.mark i x.r = x.l ⟨1, g⟩
  apply Option.some.inj
  rw [← pt, ← show List.ofFn x.l = a.west x.r from x.eq]
  simp [g]

include h in
lemma tag
    {x : (F.disk ⟨l, m⟩).Dotted Unit} {z : F.disk ⟨m, r⟩} {g : OrderedPair}
    (X : Q.Realizes ⟨l, m⟩ a x d)
    (Y : Q.Pure ⟨l, r⟩ b.erase (F.composeDiskObjects l m r g x.obj z) D)
    (i : Points a) (j : Points b) :
    Q.Realizes ⟨l, r⟩ b (((P.composeDisks l m r g).left z).dotted x) D := by
  obtain ⟨w, W⟩ := Q.choose (indexPoint_fits (points_wide X.fits i))
  have L := prepend W X.erase i
  have R := prepend W Y j
  have a₁ := h.stable l l m r g .half .half g w x.obj z
  exact (R.copy a₁.symm).copy ((L.unique X).map ((P.composeDisks l m r g).left z))

def crossingLaws : CrossingLaws F P where
  toPlanarRealization := Q
  blue_turn := h.blue_turn
  single := h.single
  red_blue := by
    intro l m r w k s u v e mL rate sky x d X g
    have c := h.crossingOrder_read k mL rate sky
    have Y := h.degree_of_slide c X.erase g
    exact h.tag X
      (Y.cast (by ext <;> simp [bentDegree, writheShift] <;> omega))
      (capCupThrough_points _ _) (capCupThrough_points _ _)
  red_turn := by
    intro l m r w k e mL rate turn x d X g
    have c := h.turn_read k mL rate turn
    have Y := h.degree_of_pair c X.erase g
    exact h.tag X
      (Y.cast (by ext <;> simp [bentDegree, writheShift, verticalDegree] <;> omega))
      capCup_points capCup_points

end Geometry.ExoticSphere.Disk.Matching.PlanarRealization.DoubleCrossingLaws

namespace Geometry

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle ExoticSphere.Disk.Barrel
  Skein.CylinderReparam
open Skein.Cylinder

variable {F : Skein.TangleOperad} (P : F.OperadLaws) {I J : Type}
variable {l m n r : ExoticSphere.Disk.Barrel.Boundary}

lemma Skein.TangleOperad.OperadLaws.slide_composeDisks (x : (F.disk ⟨l, m⟩).Dotted I)
    (y : (F.disk ⟨m, r⟩).Dotted J) (g h : OrderedPair) :
    ((P.composeDisks l m r g).dotted₂ x y).DotIsomorphic
      ((P.composeDisks l m r h).dotted₂ x y) := by
  let Q := P.binary_apply (indices (bands l m r)) (Ends.index ⟨l, r⟩)
    (A := Bool.rec I J)
  erw [Q (stacking l m r g) x y, Q (stacking l m r h) x y]
  have slide := P.path_dotted (indices (bands l m r)) (Ends.index ⟨l, r⟩)
    _ (stacking_slide l m r g h) (A := Bool.rec I J)
  simp only [show (0 : unitInterval).val = 0 from rfl, show (1 : unitInterval).val = 1 from rfl,
    OrderedPair.slide_zero, OrderedPair.slide_one] at slide
  exact (slide _).reindexDots _

lemma Skein.TangleOperad.OperadLaws.slide_left (x : (F.disk ⟨l, m⟩).Dotted I)
    (y : F.disk ⟨m, r⟩) (g h : OrderedPair) :
    (((P.composeDisks l m r g).left y).dotted x).DotIsomorphic
      (((P.composeDisks l m r h).left y).dotted x) :=
  (P.slide_composeDisks x (.unmarked y) g h).reindexDots Sum.inl

namespace ExoticSphere.Disk.Matching.MarkedComparison

abbrev edge (p : Ends) : Skein.Cylinder.Boundary .bare Manifold.Collars.planeDisk :=
  .bare p.l.config p.r.config

lemma realizes_stacking (l m r : Barrel.Boundary) (g : OrderedPair) :
    Realizes (a := edge ∘ bands l m r) (b := edge ⟨l, r⟩)
      (ramp Manifold.Collars.planeDisk ∘ stackingIntervals g) 0 (stacking l m r g) := by
  have pile : OrderedStack (edge ∘ bands l m r) (edge ⟨l, r⟩) [false, true] (stackingIntervals g) := by
    rw [show edge ∘ bands l m r = Skein.Cylinder.both (edge ⟨l, m⟩) (edge ⟨m, r⟩) by
      funext b; cases b <;> rfl]
    exact OrderedStack.join (a := edge ⟨l, m⟩) (b := edge ⟨m, r⟩) rfl g
  exact pile.realizes

structure MarkedDisk (F : Skein.TangleOperad) (I : Type) where
  p : Ends
  d : (F.disk p).Dotted I

abbrev boundaries (w : J → MarkedDisk F I) := fun j => (w j).p

abbrev edges (w : J → MarkedDisk F I) := edge ∘ boundaries w

abbrev target (w : J → MarkedDisk F I) := indices (boundaries w)

variable [Finite J] {q : Ends}

abbrev placeMark (w : J → MarkedDisk F I) (j : J)
    (f : Insertion (ports (boundaries w)) q.sig) : (F.disk q).Dotted I :=
  (P.insertDots (target w) q.index f (A := fun _ => I) (fun j => (w j).d)).reindexDots
    (fun i => ⟨j, i⟩)

def RespectsDot (w : J → MarkedDisk F I) (s : J → Interval) (j : J)
    (z : (F.disk q).Dotted I) : Prop :=
  ∃ f : Insertion (ports (boundaries w)) q.sig,
    Realizes (a := edges w) (b := edge q) (ramp Manifold.Collars.planeDisk ∘ s) 0 f ∧
      (placeMark P w j f).DotIsomorphic z

namespace RespectsDot

lemma copies {P : F.OperadLaws} {w : J → MarkedDisk F I}
    {s j} {z z' : (F.disk q).Dotted I}
    (h : RespectsDot P w s j z) (k : RespectsDot P w s j z') :
    z.DotIsomorphic z' := by
  obtain ⟨_, t, c⟩ := h
  obtain ⟨_, u, d⟩ := k
  cases t.unique u
  exact c.symm.trans d

lemma unit {p : Ends} (x : (F.disk p).Dotted I) :
    RespectsDot P (fun _ : Unit => ⟨p, x⟩) (fun _ => 1) () x :=
  ⟨_, Realizes.unit _ () rfl, P.unit_dotted ..⟩

lemma two (x : (F.disk ⟨l, m⟩).Dotted I)
    (y : (F.disk ⟨m, r⟩).Dotted I)
    (g : OrderedPair) :
    RespectsDot P (Bool.rec ⟨_, x⟩ ⟨_, y⟩) (stackingIntervals g) false
      (((P.composeDisks l m r g).left y.obj).dotted x) := by
  have view (v : ∀ b, (F.disk (bands l m r b)).Dotted I) :
      RespectsDot P (fun b => ⟨_, v b⟩) (stackingIntervals g) false
        (((P.composeDisks l m r g).left (v true).obj).dotted (v false)) :=
    ⟨_, realizes_stacking l m r g, Morita.BundledCategory.Dotted.DotIsomorphic.of_eq
      (congrArg (Morita.BundledCategory.Dotted.reindexDots · Sum.inl)
        (P.two_dotted (indices (bands l m r)) (Ends.index ⟨l, r⟩) (stacking l m r g)
          (A := fun _ => I) v).symm)⟩
  have he := view (Bool.rec x y)
  convert he using 1
  funext b; cases b <;> rfl

private lemma through {g i j : Interval} (eq : i = g * j) :
    ramp Manifold.Collars.planeDisk i = (ramp Manifold.Collars.planeDisk j).seq
      (ramp Manifold.Collars.planeDisk g) := by
  rw [eq]
  rfl

lemma stack {P : F.OperadLaws} {w : J → MarkedDisk F I} (s : J → Interval) (g : OrderedPair)
    {K : Bool → Type} [∀ b, Finite (K b)] {a : ∀ b, K b → J}
    (part : InputPartition a)
    (t : ∀ b, K b → Interval)
    (line : ∀ b j, s (a b j) = stackingIntervals g b * t b j)
    {i : K false} {k : K true}
    {x : (F.disk ⟨l, m⟩).Dotted I}
    {y : (F.disk ⟨m, r⟩).Dotted I}
    (hx : RespectsDot P (w ∘ a false) (t false) i x)
    (hy : RespectsDot P (w ∘ a true) (t true) k y) :
    RespectsDot P w s (a false i)
      (((P.composeDisks l m r g).left y.obj).dotted x) := by
  obtain ⟨L, Lp, Lc⟩ := hx
  obtain ⟨R, Rp, Rc⟩ := hy
  let p := bands l m r
  let u := stacking l m r g
  let v : ∀ b, Insertion (ports (boundaries (w ∘ a b))) (p b).sig := Bool.rec L R
  refine ⟨u.subst _ part v, ?_, ?_⟩
  · exact Realizes.subst (a := edges w) (k := a) (r := ramp Manifold.Collars.planeDisk ∘ s) (K := 0)
      (G := v)
      (realizes_stacking l m r g)
      (t := fun b => ramp Manifold.Collars.planeDisk ∘ t b) (M := fun _ => 0)
      (by rintro (_|_); exact Lp; exact Rp)
      part (fun b j => through (line b j)) (by simp)

  have nest := (P.subst_dotted (indices p) (Ends.index ⟨l, r⟩) u (target w)
      part v (A := fun _ => I) (fun j => (w j).d)).reindexDots
    (fun e => ⟨false, i, e⟩)
  let inner : ∀ b, (F.disk (p b)).Dotted (Σ _ : K b, I) := fun b =>
    P.insertDots (target (w ∘ a b)) (p b).index (v b) (A := fun _ => I)
      (fun j => (w (a b j)).d)
  have vanish := congrArg (Morita.BundledCategory.Dotted.reindexDots · (fun e => Sum.inl ⟨i, e⟩))
    (P.two_dotted (indices p) (Ends.index ⟨l, r⟩) u inner).symm
  have carry := ((P.composeDisks l m r g).dotIsomorphic₂ Lc Rc).reindexDots Sum.inl
  exact nest.trans ((Morita.BundledCategory.Dotted.DotIsomorphic.of_eq vanish).trans carry)

end RespectsDot

open Skein.CylinderReparam.OrderedPair

namespace Thirds

def slot : Fin 3 → Interval := ![early.l, late.l * half.r, late.r]

abbrev LeftIndex : Bool → Type := Bool.rec Bool Unit
local instance (b : Bool) : Finite (LeftIndex b) := by
  cases b
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite Unit)

abbrev left : (b : Bool) → LeftIndex b → Fin 3
  | false => Bool.rec 0 1
  | true => fun _ => 2

lemma part_left : InputPartition left := by
  constructor
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩
    all_goals cases x <;> cases y <;> intro h <;> first | rfl | contradiction
  · intro i
    fin_cases i
    · exact ⟨⟨false, false⟩, rfl⟩
    · exact ⟨⟨false, true⟩, rfl⟩
    · exact ⟨⟨true, ()⟩, rfl⟩

def stack_left : (b : Bool) → LeftIndex b → Interval
  | false => stackingIntervals half
  | true => fun _ => 1

lemma line_left : ∀ b j, slot (left b j) = stackingIntervals late b * stack_left b j := by
  rintro (_|_)
  · rintro (_|_)
    · exact alignL.symm
    · rfl
  · intro _; exact (mul_one (stackingIntervals late true)).symm

abbrev RightIndex : Bool → Type := Bool.rec Unit Bool
local instance (b : Bool) : Finite (RightIndex b) := by
  cases b
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Bool)

abbrev right : (b : Bool) → RightIndex b → Fin 3
  | false => fun _ => 0
  | true => Bool.rec 1 2

lemma part_right : InputPartition right := by
  constructor
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩
    all_goals cases x <;> cases y <;> intro h <;> first | rfl | contradiction
  · intro i
    fin_cases i
    · exact ⟨⟨false, ()⟩, rfl⟩
    · exact ⟨⟨true, false⟩, rfl⟩
    · exact ⟨⟨true, true⟩, rfl⟩

def stack_right : (b : Bool) → RightIndex b → Interval
  | false => fun _ => 1
  | true => stackingIntervals half

lemma line_right : ∀ b j, slot (right b j) = stackingIntervals early b * stack_right b j := by
  rintro (_|_)
  · intro _; exact (mul_one (stackingIntervals early false)).symm
  · rintro (_|_)
    · exact alignM
    · exact alignR

variable (x : (F.disk ⟨l, m⟩).Dotted I)
    (y : (F.disk ⟨m, n⟩).Dotted I)
    (z : (F.disk ⟨n, r⟩).Dotted I)

lemma aligned :
    (((P.composeDisks l n r late).left z.obj).dotted
      (((P.composeDisks l m n half).left y.obj).dotted x)).DotIsomorphic
    (((P.composeDisks l m r early).left (F.composeDiskObjects m n r half y.obj z.obj)).dotted
        x) := by
  let w : Fin 3 → MarkedDisk F I := ![⟨_, x⟩, ⟨_, y⟩, ⟨_, z⟩]
  refine RespectsDot.copies (w := w) (s := slot) (j := 0) (P := P) ?_ ?_
  · refine RespectsDot.stack slot late part_left _ line_left
      (i := false) (k := ()) (y := z) ?_ ?_
    · rw [show w ∘ left false = Bool.rec ⟨_, x⟩ ⟨_, y⟩ by funext b; cases b <;> rfl]
      exact RespectsDot.two P x y half
    · exact RespectsDot.unit P z
  · refine RespectsDot.stack slot early part_right _ line_right
      (i := ()) (k := false) (y := (((P.composeDisks m n r half).left z.obj).dotted y)) ?_ ?_
    · exact RespectsDot.unit P x
    · rw [show w ∘ right true = Bool.rec ⟨_, y⟩ ⟨_, z⟩ by funext b; cases b <;> rfl]
      exact RespectsDot.two P y z half

end Thirds

private def zeroDots {S : Morita.BundledCategory} (y : S) : S.Dotted I :=
  ⟨y, fun _ => 0, fun _ => .zero, fun _ => map_zero _, fun _ _ => rfl⟩

lemma stable : AssociativeStack P := by
  intro l m n r g h i j I x y z
  have a := Thirds.aligned P x (zeroDots y) (zeroDots z)
  have aL := P.slide_left x y h half
  have aR := P.slide_left (zeroDots (I := I) y) z half j
  refine (P.slide_left _ z g late).trans ((aL.map _).trans (a.trans ?_))
  refine (P.slide_left x _ early i).trans ?_
  exact ((P.composeDisks l m r i).dotIsomorphic₂ (.refl x) aR).reindexDots Sum.inl

end ExoticSphere.Disk.Matching.MarkedComparison

lemma Skein.TangleOperad.OperadLaws.stable_crossing :
    ExoticSphere.Disk.Matching.AssociativeStack P :=
  ExoticSphere.Disk.Matching.MarkedComparison.stable P

end Geometry

end

end OAI
