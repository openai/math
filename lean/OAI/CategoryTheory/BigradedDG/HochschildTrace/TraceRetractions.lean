import OAI.CategoryTheory.BigradedDG.HochschildTrace.TangleAction
import OAI.CategoryTheory.BigradedDG.HochschildTrace.TraceVanishing

/-!
A deformation retract at each generator induces a lift on low-degree trace classes. The bar length
filtration controls the homotopy correction.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j : I} {x y z : C} {w v s : Degree}
open OAI.Algebra.BigradedComplex (totalDegree)

variable {F U : DGFunctor C C} {k : ℤ}

structure GeneratorRetract (w : Algebra.Graded.KoszulDuality.Degree) (F U : DGFunctor C C) where
  vanishing : TraceVanishing U
  r : ∀ i, DeformationRetract w (F (C.generator i)) (U (C.generator i))

namespace GeneratorRetract
variable (b : GeneratorRetract s F U)
include b

def homotopy (i) := (b.r i).homotopy.choose

lemma homotopy_homogeneous (i) : Homogeneous (-homShift) (b.homotopy i) := by
  exact ((b.r i).homotopy.choose_spec.left).retag (by abel)

lemma d_homotopy (i) : differential (b.homotopy i) = id _ - (b.r i).i ◆ (b.r i).p :=
  (b.r i).homotopy.choose_spec.right

def includeChains := mapCoefficients (fun i => (b.r i).i)

def projectChains := mapCoefficients (fun i => (b.r i).p)

def chainHomotopy := mapCoefficients b.homotopy

def reduce (d : Chains F) := d - (barD (b.chainHomotopy d) + b.chainHomotopy (barD d))

lemma includeChains_signedWord (p : Path A i j) (a : Coefficient U i j) :
    b.includeChains (signedWord U p a) = signedWord F p ((b.r j).i ◆ a) :=
      mapCoefficients_signedWord ..

lemma projectChains_signedWord (p : Path A i j) (a : Coefficient F i j) :
    b.projectChains (signedWord F p a) = signedWord U p ((b.r j).p ◆ a) :=
      mapCoefficients_signedWord ..

lemma chainHomotopy_signedWord (p : Path A i j) (a : Coefficient F i j) :
    b.chainHomotopy (signedWord F p a) = signedWord F p (b.homotopy j ◆ a) :=
      mapCoefficients_signedWord ..

lemma projectChains_includeChains (d : Chains U) : b.projectChains (b.includeChains d) = d := by
  induction d using chains_ind U with
  | piece => rw [includeChains_signedWord,projectChains_signedWord,←comp_assoc,(b.r _).left_inv,id_comp]
  | _ => simp [*]

lemma includeChains_barLength {d : Chains U} (l : LengthLE k d) : LengthLE k (b.includeChains d) :=
  mapCoefficients_barLength _ l

lemma includeChains_normalized {d : Chains U} (n : Normalized d) : Normalized (b.includeChains d) :=
  mapCoefficients_normalized _ n

lemma includeChains_degree {d : Chains U} (g : (traceComplex U).IsHomogeneous w d) :
    (traceComplex F).IsHomogeneous (s+w) (b.includeChains d) :=
  mapCoefficients_degree _ (fun i => (b.r i).closed_i.homogeneous) g

lemma projectChains_barLength {d : Chains F} (l : LengthLE k d) : LengthLE k (b.projectChains d) :=
  mapCoefficients_barLength _ l

lemma projectChains_normalized {d : Chains F} (n : Normalized d) : Normalized (b.projectChains d) :=
  mapCoefficients_normalized _ n

lemma projectChains_degree {d : Chains F} (g : (traceComplex F).IsHomogeneous w d) :
    (traceComplex U).IsHomogeneous (-s+w) (b.projectChains d) :=
  mapCoefficients_degree _ (fun i => (b.r i).closed_p.homogeneous) g

lemma chainHomotopy_barLength {d : Chains F} (l : LengthLE k d) : LengthLE k (b.chainHomotopy d) :=
  mapCoefficients_barLength _ l

lemma chainHomotopy_normalized {d : Chains F} (n : Normalized d) : Normalized (b.chainHomotopy d) :=
  mapCoefficients_normalized _ n

lemma chainHomotopy_degree {d : Chains F} (g : (traceComplex F).IsHomogeneous w d) :
    (traceComplex F).IsHomogeneous (-homShift+w) (b.chainHomotopy d) :=
  mapCoefficients_degree _ (fun i => b.homotopy_homogeneous i) g

lemma projectChains_lower {d : Chains F} (l : LengthLE k d) :
    LengthLE (k-1) (b.projectChains (barD d)) := by
  have e (d : Chains F) : b.projectChains (vertical d) = 0 := by
    induction d using chains_ind F with
    | @piece i j _ p a _ =>
      have e := (C.concentrated i).closed (b.vanishing.preservesConcentration j) ((b.r j).p ◆ a)
      rw [differential_comp (b.r j).closed_p.homogeneous, (b.r j).closed_p.closed, zero_comp,
          zero_add] at e
      rw [vertical_signedWord, projectChains_signedWord, show (b.r j).p ◆ differential a = 0 from by
        rw [←one_smul ℂ ((b.r j).p ◆ _), ←paritySign_sq (-s), mul_smul, e, smul_zero], map_zero]
    | _ => simp [*]
  have h := b.projectChains_barLength (barD_look l)
  rwa [map_sub, e, sub_zero] at h

lemma chainHomotopy_vertical (d : Chains F) :
    vertical (b.chainHomotopy d) + b.chainHomotopy (vertical d) = d - b.includeChains
      (b.projectChains d) := by
  induction d using chains_ind F with
  | zero => simp
  | add _ _ l r =>
    simp only [map_add]
    rw [add_add_add_comm, l, r]; abel
  | piece =>
    rw [chainHomotopy_signedWord, vertical_signedWord, vertical_signedWord,
        chainHomotopy_signedWord, projectChains_signedWord, includeChains_signedWord,
      differential_comp (b.homotopy_homogeneous _), b.d_homotopy, paritySign_neg, paritySign_up]
    simp

lemma reduce_lower {d : Chains F} (l : LengthLE k d) :
    LengthLE (k-1) (b.reduce d - b.includeChains (b.projectChains d)) := by
  rw [show b.reduce d - b.includeChains (b.projectChains d) = -(
    (barD (b.chainHomotopy d) - vertical (b.chainHomotopy d)) + b.chainHomotopy (barD d - vertical d)
    ) by
      rw [map_sub, sub_add_sub_comm, b.chainHomotopy_vertical, reduce]
      abel]
  exact ((barD_look (b.chainHomotopy_barLength l)).add (b.chainHomotopy_barLength
        (barD_look l))).neg

lemma reduce_safe {d : Chains U} (l : LengthLE 0 d) :
    b.reduce (b.includeChains d) = b.includeChains d := by
  have h := (b.reduce_lower (b.includeChains_barLength l)).vanish (by decide)
  rwa [b.projectChains_includeChains, sub_eq_zero] at h

lemma reduce_degree {d : Chains F} (g : (traceComplex F).IsHomogeneous w d) :
    (traceComplex F).IsHomogeneous w (b.reduce d) := by
  have l := barD_at (b.chainHomotopy_degree g)
  have r := b.chainHomotopy_degree (barD_at g)
  rw [show -homShift+w+homShift = w by abel] at l
  rw [show -homShift+(w+homShift) = w by abel] at r
  exact g.sub (l.add r)

lemma reduce_normalized {d : Chains F} (n : Normalized d) : Normalized (b.reduce d) :=
  n.sub ((b.chainHomotopy_normalized n).barD.add (b.chainHomotopy_normalized n.barD))

lemma barD_reduce (d : Chains F) : barD (b.reduce d) = b.reduce (barD d) := by
  rw [reduce, reduce, map_sub, map_add, barD_sq, barD_sq, map_zero, zero_add, add_zero]

lemma reduce_closed {d : Chains F} (c : barD d = 0) : barD (b.reduce d) = 0 := by
  rw [barD_reduce, c]
  simp [reduce]

lemma reduce_classMap {d : Chains F} (c : barD d = 0) : classMap (b.reduce d) = classMap d := by
  rw [reduce, c, map_zero, add_zero, map_sub, classMap_barD, sub_zero]

lemma reduce_low {d : Chains F} (l : LengthLE k d) (g : (traceComplex F).IsHomogeneous w d)
    (n : Normalized d) (h : totalDegree w < totalDegree s) :
    LengthLE (k-1) (b.reduce d) := by
  have e := b.reduce_lower l
  rwa [b.vanishing.negative_chains (b.projectChains_degree g) (b.projectChains_normalized n) (by rw [sum_weight, neg_weight]; omega),
    map_zero, sub_zero] at e

lemma vanishesBelow : VanishesBelow (totalDegree s) F := by
  intro w h m g
  have aux (j : ℕ) (d : Chains F) (l : LengthLE ((j : ℤ)-1) d)
      (c : barD d = 0) (f : (traceComplex F).IsHomogeneous w d) (n : Normalized d) :
      classMap d = 0 := by
    induction j generalizing d with
    | zero => rw [l.vanish (by decide),map_zero]
    | succ j ih =>
      rw [←b.reduce_classMap c]
      exact ih _ ((b.reduce_low l f n h).mono (by omega))
        (b.reduce_closed c) (b.reduce_degree f) (b.reduce_normalized n)
  obtain ⟨k, l⟩ := barLength_bound (normalizedRep m)
  rw [←classMap_normalizedRep m]
  exact aux (k.toNat+1) _ (l.mono (by omega)) (normalizedRep_closed m)
    (normalizedRep_degree g) (normalizedRep_normalized m)

def liftTrace : Trace U →ₗ[ℂ] Trace F := classMap ∘ₗ b.includeChains ∘ₗ normalizedRep

lemma includeChains_survivor {d : Chains U} (g : (traceComplex U).IsHomogeneous 0 d) :
    (traceComplex F).IsHomogeneous s (b.includeChains d) := by have := b.includeChains_degree g; rwa [add_zero] at this

lemma includeChains_closed {d : Chains U} (g : (traceComplex U).IsHomogeneous 0 d) :
    barD (b.includeChains d) = 0 := by
  refine chains_degreeZero d b.vanishing.preservesConcentration g (by simp)
    (fun _ _ l r => by simp [l, r]) ?_
  intro i a c
  rw [includeChains_signedWord]
  exact barD_nil_eq ((b.r i).closed_i.comp ⟨c, (C.concentrated i).closed
        (b.vanishing.preservesConcentration i) a⟩)

lemma liftTrace_gr {m : Trace U} (g : Morita.Homogeneous 0 m) :
    Morita.Homogeneous s (b.liftTrace m) :=
  classMap_gr (b.includeChains_closed (normalizedRep_degree g)) (b.includeChains_survivor
      (normalizedRep_degree g))

lemma liftTrace_detect {m : Trace U} (g : Morita.Homogeneous 0 m) (h : b.liftTrace m = 0) :
    m = 0 := by
  have l : LengthLE 0 (normalizedRep m) :=
    b.vanishing.preservesConcentration.lengthLE (normalizedRep_degree g)
  have aux (j : ℕ) (d : Chains F) (t : LengthLE ((j : ℤ)-1) d)
      (f : (traceComplex F).IsHomogeneous (s-homShift) d) (n : Normalized d) (e : barD d = b.includeChains (normalizedRep m)) :
      m = 0 := by
    induction j generalizing d with
    | zero =>
      rw [←classMap_normalizedRep m, ←b.projectChains_includeChains (normalizedRep m), ←e,
          t.vanish (by decide), map_zero, map_zero, map_zero]
    | succ j ih =>
      exact ih _
        ((b.reduce_low t f n (by simp [totalDegree, homShift])).mono (by omega))
        (b.reduce_degree f) (b.reduce_normalized n)
        (by rw [barD_reduce, e, b.reduce_safe l])
  obtain ⟨d, f, n, e⟩ :=
    exists_normalized_primitive (b.includeChains_closed (normalizedRep_degree g))
    (b.includeChains_survivor (normalizedRep_degree g)) (b.includeChains_normalized (normalizedRep_normalized m)) h
  obtain ⟨k, t⟩ := barLength_bound d
  exact aux (k.toNat+1) _ (t.mono (by omega)) f n e

lemma liftTrace_call {d : Chains U} (c : barD d = 0) (g : (traceComplex U).IsHomogeneous 0 d)
    (n : Normalized d) :
    b.liftTrace (classMap d) = classMap (b.includeChains d) := by
  simp only [liftTrace, LinearMap.comp_apply, b.vanishing.normalized_eq c g n]

lemma liftTrace_vertex {a : Coefficient U i i} (h : ClosedHom 0 a) :
    b.liftTrace (traceClass U a) = traceClass F ((b.r i).i ◆ a) := by
  rw [traceClass_vertex h, traceClass_vertex ((b.r i).closed_i.comp h),
    b.liftTrace_call (barD_nil_eq h) (nil_degree h.homogeneous) (signedWord_normalized (by trivial) a),
    b.includeChains_signedWord]

end GeneratorRetract

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j : I} {x y z : C} {w v s : Degree}
open OAI.Algebra.BigradedComplex (totalDegree)

variable {F U : DGFunctor C C} {k : ℤ}

namespace GeneratorRetract
variable (b : GeneratorRetract s F U)
include b

def Compatible : Prop :=
  ∀ {i j} (a : hom (C.generator i) (C.generator j)),
    (b.r j).p ◆ F.map a ◆ (b.r i).i = U.map a

lemma projectChains_barD_includeChains (h : b.Compatible) (d : Chains U) :
    b.projectChains (barD (b.includeChains d)) = paritySign s • barD d := by
  induction d using chains_ind U with
  | zero => simp
  | add => simp [*,smul_add]
  | @piece i j w p a c =>
    have ha : ClosedHom w a :=
      ⟨c, (C.concentrated i).closed (b.vanishing.preservesConcentration j) a⟩
    have hi := (b.r j).closed_i.comp ha
    rw [includeChains_signedWord, signedWord_barD _ _ hi.homogeneous, hi.closed, map_zero, zero_add,
        map_smul, extend_post,
      signedWord_barD _ _ c, ha.closed, map_zero, zero_add, smul_smul, paritySign_add]
    congr 1
    refine extend_congr fun f _ => ?_
    rw [projectChains_signedWord]
    unfold actFace actCoefficient
    rw [comp_assoc, more% h]

-- At expected top length the vertex projection of a cycle is a cycle.
lemma projectChains_closed (h : b.Compatible)
    {d : Chains F} (c : barD d = 0) (g : (traceComplex F).IsHomogeneous w d)
    (l : LengthLE (-(-s+w).1) d) :
    barD (b.projectChains d) = 0 := by
  have p := b.projectChains_lower (b.reduce_lower l)
  rw [map_sub, map_sub, b.reduce_closed c, map_zero, b.projectChains_barD_includeChains h,
      zero_sub] at p
  have len := (p.neg.smul (paritySign s))
  rw [neg_neg, smul_smul, paritySign_sq, one_smul] at len
  exact b.vanishing.preservesConcentration.eq_zero_of_length_lt (barD_at (b.projectChains_degree g))
    len (by
    simp only [Prod.fst_add, homShift]
    omega)

lemma liftTrace_surjective (h : b.Compatible) {m : Trace F} (g : Morita.Homogeneous w m)
    (tilt : totalDegree w = totalDegree s)
    (ne : m ≠ 0) :
    w = s ∧ ∃ n : Trace U, Morita.Homogeneous 0 n ∧ b.liftTrace n = m := by
  obtain ⟨k, l⟩ := barLength_bound (normalizedRep m)
  suffices aux : ∀ (j : ℕ) (d : Chains F), LengthLE ((j : ℤ)-1) d →
      barD d = 0 → (traceComplex F).IsHomogeneous w d → Normalized d → classMap d = m →
      w = s ∧ ∃ n : Trace U, Morita.Homogeneous 0 n ∧ b.liftTrace n = m from
    aux (k.toNat+1) _ (l.mono (by omega)) (normalizedRep_closed m) (normalizedRep_degree g)
      (normalizedRep_normalized m) (classMap_normalizedRep m)
  clear l k
  intro j
  induction j with
  | zero =>
    intro d l _ _ _ e
    rw [l.vanish (by decide), map_zero] at e
    exact absurd e.symm ne
  | succ j ih =>
    intro d l c f n e
    have lower := b.reduce_lower l
    by_cases cut : LengthLE ((j : ℤ)-1) (b.projectChains d)
    · refine ih _ ?_ (b.reduce_closed c) (b.reduce_degree f) (b.reduce_normalized n)
        ((b.reduce_classMap c).trans e)
      rw [← sub_add_cancel (b.reduce d) (b.includeChains (b.projectChains d))]
      exact (lower.mono (by omega)).add (b.includeChains_barLength cut)
    have bound : ((j+1 : ℕ) : ℤ)-1 ≤ -(-s+w).1 := by
      by_contra over
      exact cut ((b.vanishing.preservesConcentration.lengthLE (b.projectChains_degree f)).mono
          (by omega))
    have pc := b.projectChains_closed h c f (l.mono bound)
    have e0 : -s+w = 0 := by
      by_contra off
      have z :=
        b.vanishing.eq_zero_of_vanishing pc (b.projectChains_degree f)
          (b.projectChains_normalized n)
        (by rw [sum_weight, neg_weight, tilt]; omega) off
      exact cut (by rw [z]; exact LengthLE.zero)
    have pg := b.projectChains_degree f
    rw [e0] at pg bound
    refine ⟨(neg_add_eq_zero.mp e0).symm, _, classMap_gr pc pg, ?_⟩
    change _ ≤ (0 : ℤ) at bound
    rw [b.liftTrace_call pc pg (b.projectChains_normalized n),
      ← sub_eq_zero.mp (lower.vanish (by omega)), b.reduce_classMap c,e]

end GeneratorRetract

namespace NaturalRetract
variable (r : NaturalRetract s F U)
include r

def generatorRetract (q : TraceVanishing U) : GeneratorRetract s F U := ⟨q, r.onGenerator⟩

lemma compatible (q : TraceVanishing U) : (r.generatorRetract q).Compatible :=
  fun _ => r.natural (C.concentrated _) (C.concentrated _) _

lemma liftTrace_traceClass (q : TraceVanishing U) (sx : Concentrated x)
    {a : hom x (U x)} (c : ClosedHom 0 a) :
    (r.generatorRetract q).liftTrace (traceClass U a) =
      traceClass F ((r.retract sx).i ◆ a) := by
  let m := (C.presentation x).decomposition
  conv => rhs; rw [←m.openR ((r.retract sx).i ◆ a)]
  conv => lhs; rw [←m.openR a]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let i := (C.presentation x).label k
  have mi : ClosedHom _ (m.i k) := ⟨m.deg_i k, (C.concentrated i).closed sx _⟩
  have mp : ClosedHom _ (m.p k) := ⟨m.deg_p k, sx.closed (C.concentrated i) _⟩
  rw [←comp_assoc a, ←comp_assoc ((r.retract sx).i ◆ a),
    traceClass_turn (C.concentrated i) sx (c.comp mi),
    traceClass_turn (C.concentrated i) sx (((r.retract sx).closed_i.comp c).comp mi),
    (r.generatorRetract q).liftTrace_vertex (((mp.map U).comp (c.comp mi)).retag (by abel)), comp_assoc]
  have e := traceClass_boundary (C.concentrated i)
    ((r.retract (C.concentrated i)).homotopic_proj
      ((mp.map F).comp ((r.retract sx).closed_i.comp (c.comp mi))))
  rw [map_sub, more% (r.natural sx (C.concentrated i)), sub_eq_zero] at e
  exact e.symm

end NaturalRetract

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}
open OAI.Algebra.BigradedComplex (totalDegree)
variable {J : Type} {B : PositiveCategory J} {D : BasedCompletion B}

/-- Transfer on traces with identity coefficients. -/
def mapFunctor (U : DGFunctor C D) := mapTrace (idFunctor C) (idFunctor D) U (idTrans U)

lemma mapFunctor_gr {U : DGFunctor C D} (su : PreservesConcentration U) {m : Trace (idFunctor C)}
    (g : Morita.Homogeneous w m) :
    Morita.Homogeneous w (mapFunctor U m) :=
  mapTrace_at _ _ su (show ClosedHom 0 (idTrans U) from ClosedHom.id _) g

lemma mapFunctor_idClass {U : DGFunctor C D} (su : PreservesConcentration U) (sx : Concentrated x) :
    mapFunctor U (idClass x) = idClass (U x) := by
  rw [mapFunctor, idClass, mapTrace_traceClass (F := idFunctor C) (G := idFunctor D) su
    (show ClosedHom 0 (idTrans U) from ClosedHom.id _) sx (ClosedHom.id _), map_id]
  erw [comp_id]
  rfl

lemma traceClass_rename {F : DGFunctor C C} (sx : Concentrated x) (sy : Concentrated y)
    (r : ShiftedIso v x y) {a : hom x (F x)} (c : ClosedHom w a) :
    traceClass F a = traceClass F (F.map r.p ◆ a ◆ r.i) := by
  rw [← traceClass_turn sy sx (c.comp r.closed_i), comp_assoc, r.right_inv, comp_id]

structure LeadingTwist (K : TwistData C.cat D.cat) (F : DGFunctor D D)
    (s : Algebra.Graded.KoszulDuality.Degree) where
  high : VanishesBelow 2 (K.twist ◇ F)
  retract : NaturalRetract s (F ◇ K.cup) K.cup
  cap_static : PreservesConcentration K.cap
  traceVanishing : TraceVanishing (idFunctor C)
  diagonal_shift : totalDegree s = 1

namespace LeadingTwist
variable {K : TwistData C.cat D.cat} {F : DGFunctor D D} (t : LeadingTwist K F s)
include t

lemma cup_static : PreservesConcentration K.cup := t.retract.preservesConcentration

def capCupRetract : NaturalRetract s (K.capCup F) (K.cap ◇ K.cup) :=
  t.retract.postcompose t.cap_static

lemma capCup_vanishing : TraceVanishing (K.cap ◇ K.cup) :=
  K.loop.traceVanishing (t.cap_static.compFunctor t.cup_static) t.traceVanishing

lemma low {n : Trace F} (g : Morita.Homogeneous w n) (l : totalDegree w < 2) :
    ∃ m, Morita.Homogeneous w m ∧ K.traceCounit F m = n :=
  K.kernel _ t.cup_static t.cap_static g (t.high l (mapTrans_pure
        (K.entrance_closed.whiskerSource F) g))

lemma vanishesBelow : VanishesBelow 1 F := by
  intro w l n g
  obtain ⟨m, gm, rfl⟩ := t.low g (by omega)
  rw [(t.capCupRetract.generatorRetract t.capCup_vanishing).vanishesBelow
      (by rwa [t.diagonal_shift]) gm, map_zero]

def lift : Trace (idFunctor C) →ₗ[ℂ] Trace F :=
  K.traceCounit F ∘ₗ (t.capCupRetract.generatorRetract t.capCup_vanishing).liftTrace ∘ₗ mapTrans
    K.loop.i

lemma detect {m : Trace (idFunctor C)} (g : Morita.Homogeneous 0 m) (e : t.lift m = 0) : m = 0 :=
  K.loop.low_detect m ((t.capCupRetract.generatorRetract t.capCup_vanishing).liftTrace_detect
    (mapTrans_pure K.loop.inclusion_closed g) (K.detect F t.cup_static t.cap_static
      (fun _ hx => t.high (w := s-homShift) (by have h := t.diagonal_shift; simp [totalDegree, homShift]; unfold totalDegree at h; omega) hx)
      ((t.capCupRetract.generatorRetract t.capCup_vanishing).liftTrace_gr (mapTrans_pure K.loop.inclusion_closed g)) e))

lemma degree_eq_and_exists_lift {n : Trace F} (g : Morita.Homogeneous w n) (l : totalDegree w = 1)
    (ne : n ≠ 0) :
    w = s ∧ ∃ m, Morita.Homogeneous 0 m ∧ t.lift m = n := by
  obtain ⟨m, gm, rfl⟩ := t.low g (by omega)
  obtain ⟨e, p, gp, rfl⟩ :=
    (t.capCupRetract.generatorRetract t.capCup_vanishing).liftTrace_surjective
    (t.capCupRetract.compatible t.capCup_vanishing) gm (by rw [l, t.diagonal_shift]) (by rintro rfl; simp at ne)
  obtain ⟨a, ga, rfl⟩ := K.loop.exists_tracePreimage t.traceVanishing.vanishesBelow gp (by decide)
  exact ⟨e, a, ga, rfl⟩

lemma lift_idClass (sx : Concentrated x) :
    t.lift (idClass x) = traceClass F (t.retract.retract sx).i := by
  let a := t.retract.retract sx
  have c : ClosedHom (s+0)
      ((t.capCupRetract.retract sx).i ◆ app K.loop.i x) :=
    (t.capCupRetract.retract sx).closed_i.comp (K.loop.inclusion_closed.app x)
  rw [lift, LinearMap.comp_apply, LinearMap.comp_apply,
    idClass, mapTrans_traceClass K.loop.inclusion_closed sx (ClosedHom.id _), comp_id,
    t.capCupRetract.liftTrace_traceClass t.capCup_vanishing sx (K.loop.inclusion_closed.app _),
    TwistData.traceCounit, mapTrace_traceClass (F := K.capCup F) t.cup_static (K.cupAdj.counit_closed.whiskerSource (F ◇ K.cup)) sx c]
  have e := K.cupAdj.counit_closed.homogeneous.natQ a.i
  change app K.cupAdj.counit _ ◆ K.cup.map (K.cap.map a.i) =
    a.i ◆ app K.cupAdj.counit _ at e
  change traceClass F (app K.cupAdj.counit _ ◆ K.cup.map (K.cap.map a.i ◆ app K.loop.i x)) = _
  erw [map_comp, more% e, K.counit_loop_inclusion x, comp_id]

variable {I' J' : Type} {A' : PositiveCategory I'} {B' : PositiveCategory J'}
  {C' : BasedCompletion A'} {D' : BasedCompletion B'}
variable {K' : TwistData C'.cat D'.cat} {F' : DGFunctor D' D'}
  {s' : Algebra.Graded.KoszulDuality.Degree} (t' : LeadingTwist K' F' s')
variable {U : DGFunctor C C'} {V : DGFunctor D D'}

lemma transfer
    (hu : PreservesConcentration U) (hv : PreservesConcentration V)
    (a : ShiftedNatIso 0 (V ◇ K.cup) (K'.cup ◇ U))
    (rigid : ScalarNatEnd (K'.cup ◇ U))
    (r : FunctorRetract w (V ◇ F) (F' ◇ V))
    (cost : w+s' = s) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ {m : Trace (idFunctor C)}, Morita.Homogeneous 0 m →
      mapTrace F F' V r.p (t.lift m) = k • t'.lift (mapFunctor U m) := by
  let s₁ : NaturalRetract s (V ◇ F ◇ K.cup) (K'.cup ◇ U) :=
    ((t.retract.postcompose hv).posttrans a (t'.cup_static.compFunctor hu)).reTag (add_zero s)
  let s₂ : NaturalRetract s (V ◇ F ◇ K.cup) (K'.cup ◇ U) :=
    (((t'.retract.precompose hu).pretrans (a.postcompose F').deformationRetract).pretrans
      (r.precompose K.cup)).reTag (by rw [zero_add,cost])
  obtain ⟨k, nz, h⟩ := s₁.proportional s₂ rigid
  refine ⟨k, nz, ?_⟩
  intro m g
  refine degreeZero_trace_induction m g (by simp) (fun _ _ l j => by simp [l, j, smul_add]) ?_ ?_
  · intro c m ih; simp [ih, smul_comm c k]
  intro i
  let d := t'.retract.retract (hu i)
  let x := C.generator i
  have c := (r.closed_p.app (K.cup x)).comp ((t.retract.onGenerator i).closed_i.map V)
  rw [t.lift_idClass (C.concentrated i),
    mapTrace_traceClass hv r.closed_p (t.cup_static i) (t.retract.retract _).closed_i,
    mapFunctor_idClass hu (C.concentrated i), t'.lift_idClass (hu i)]
  erw [traceClass_rename (hv.obj (t.cup_static i)) (t'.cup_static.obj (hu i)) (a.app x) c]
  have cs := ((a.closed_p.app x).map F').comp (c.comp (a.closed_i.app x))
  have e := traceClass_boundary (F := F') (t'.cup_static.obj (hu i)) (d.homotopic_proj cs)
  rw [map_sub, sub_eq_zero] at e
  have factor : d.p ◆ F'.map (app a.p x) ◆
      (app r.p (K.cup x) ◆ V.map (t.retract.onGenerator i).i) ◆ app a.i x = k • id _ := by
    have g := h i
    change (((d.p ◆ F'.map (app a.p x)) ◆ app r.p (K.cup x)) ◆
      V.map (t.retract.onGenerator i).i ◆ app a.i x) = _ at g
    rw [comp_assoc, comp_assoc] at g
    rwa [comp_assoc]
  erw [factor, comp_smul, comp_id, map_smul] at e
  exact e

end LeadingTwist

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Representation on traces through any number of crossings. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
open OAI.Algebra.BigradedComplex (totalDegree)
open PointedSequence

variable {I J L : Type} {A₀ : PositiveCategory I} {B₀ : PositiveCategory J}
  {E₀ : PositiveCategory L}
variable {C : BasedCompletion A₀} {D : BasedCompletion B₀} {E : BasedCompletion E₀}
variable {h : ℕ} {w : Algebra.Graded.KoszulDuality.Degree}

section

variable {F : DGFunctor C C} {G : DGFunctor D D} {U V : DGFunctor C D}

lemma mapTrace_split (m : DirectSum (asFunctorObj V) (asFunctorObj V) (asFunctorObj U) (intShift 2))
    (su : PreservesConcentration U) (sv : PreservesConcentration V)
    {a : U ◇ F ⇉ₛ G ◇ U} {b : V ◇ F ⇉ₛ G ◇ V}
    (c : ClosedHom 0 a)
    (lo : G ⋙ₛ m.i ◆ b = a ◆ m.i ⋘ₛ F)
    (hi : G ⋙ₛ m.q ◆ a = b ◆ m.q ⋘ₛ F)
    (n : Trace F) :
    mapTrace F G U a n = mapTrace F G V b n + mapTrace F G V b n := by
  -- Insert span to right.
  have e : a =
      ((a ◆ m.i ⋘ₛ F) ◆ m.p ⋘ₛ F) + ((a ◆ m.j ⋘ₛ F) ◆ m.q ⋘ₛ F) := by
    rw [comp_assoc, comp_assoc, ←whiskerSource_comp, ←whiskerSource_comp, ←comp_add,
        ←whiskerSource_add,
      m.span, whiskerSource_id, comp_id]
  rw [e, mapTrace_add, mapTrace_slide (F := F) (G := G) su sv (q := 0) m.deg_p
      (c.comp (m.inclusion_closed.whiskerSource F)),
    mapTrace_slide (F := F) (G := G) su sv (q := -2) m.deg_q (c.comp (m.sj.whiskerSource F)),
    ←lo, ←comp_assoc, ←whiskerTarget_comp, m.pi, whiskerTarget_id, id_comp, more% hi,
    ←whiskerSource_comp, m.qj, whiskerSource_id, comp_id]
end

def transitionMap (A : PointedSequence C.cat) (h) : Trace (run A h) →ₗ[ℂ] Trace (run A (h+1)) :=
  mapTrans (transition A h)

lemma transitionMap_gr (A : PointedSequence C.cat) (h) {n} (g : Morita.Homogeneous w n) :
    Morita.Homogeneous w (transitionMap A h n) :=
  mapTrans_pure (transition_degree A h) g

namespace SequenceMap
variable {A : PointedSequence C.cat} {B : PointedSequence D.cat} {Z : PointedSequence E.cat}
variable {U V : DGFunctor C D} {W : DGFunctor D E}

def traceMap (p : SequenceMap A B U) (h) :=
  mapTrace (run A h) (run B h) U (p.iterated h)

lemma traceMap_identity (A : PointedSequence C.cat) (h) (n) :
    (identity A).traceMap h n = n := by
  rw [traceMap, identity_iterated]
  exact mapTrans_id n

structure CompatibleOnGenerators (p : SequenceMap A B U) (h : ℕ) : Prop where
  preservesConcentration : PreservesConcentration U
  compatible : p.Compatible h

lemma compatibleOnGenerators_identity (A : PointedSequence C.cat) (h) :
    (identity A).CompatibleOnGenerators h :=
  ⟨PreservesConcentration.idFunctor C, compatible_identity _ _⟩

namespace CompatibleOnGenerators

variable {p : SequenceMap A B U} {q : SequenceMap A B V} {d : SequenceMap B Z W}

lemma compFunctor (f : d.CompatibleOnGenerators h) (g : p.CompatibleOnGenerators h) :
    (d.compFunctor p).CompatibleOnGenerators h :=
      ⟨f.preservesConcentration.compFunctor g.preservesConcentration,
        f.compatible.compFunctor g.compatible⟩

lemma gr (g : p.CompatibleOnGenerators h) {n} (c : Morita.Homogeneous w n) :
    Morita.Homogeneous w (p.traceMap h n) := mapTrace_at _ _ g.preservesConcentration
      g.compatible.closedHom c

lemma transition (g : p.CompatibleOnGenerators (h+1)) (n) :
    transitionMap B h (p.traceMap h n) = p.traceMap (h+1) (transitionMap A h n) := by
  rw [transitionMap, transitionMap, traceMap, traceMap, mapTrace_mapTrans g.preservesConcentration
      g.compatible.closedHom (transition_degree A h),
    mapTrans_mapTrace g.preservesConcentration (transition_degree B h) g.compatible.lower.closedHom, g.compatible.transition]

lemma comp (f : d.CompatibleOnGenerators h) (g : p.CompatibleOnGenerators h) (n) :
    d.traceMap h (p.traceMap h n) = (d.compFunctor p).traceMap h n := by
  rw [traceMap, traceMap, traceMap,
    mapTrace_comp f.preservesConcentration g.preservesConcentration f.compatible.closedHom g.compatible.closedHom,
    iterated_compFunctor f.compatible g.compatible]

lemma shiftedIso (g : p.CompatibleOnGenerators h) (f : q.CompatibleOnGenerators h)
    (k : DetectsEnd B h V) {d : ℤ} (r : ShiftedNatIso (intShift d) V U) (n) :
    p.traceMap h n = q.traceMap h n :=
  mapTrace_same r g.preservesConcentration f.preservesConcentration g.compatible.closedHom
    (square fun i l => (f.compatible i l).shiftedIso (g.compatible i l) (k i l) r) n

lemma flat_shiftedIso (g : p.CompatibleOnGenerators h) (f : q.CompatibleOnGenerators h)
    (k : DetectsEnd B h V) (r : ShiftedNatIso 0 V U) (n) :
    p.traceMap h n = q.traceMap h n :=
  g.shiftedIso f k (d := 0) r n

lemma split (g : p.CompatibleOnGenerators h) (f : q.CompatibleOnGenerators h)
    (k : DetectsEnd B h V)
    (m : DirectSum (asFunctorObj V) (asFunctorObj V) (asFunctorObj U) (intShift 2)) (n) :
    p.traceMap h n = q.traceMap h n + q.traceMap h n :=
  mapTrace_split m g.preservesConcentration f.preservesConcentration g.compatible.closedHom
    (square fun i l => (f.compatible i l).low (g.compatible i l) (k i l) m)
    (square fun i l => (f.compatible i l).high (g.compatible i l) (k i l) m)
    n

end CompatibleOnGenerators
end SequenceMap

namespace TwistData

lemma zero_kernel (K : TwistData C.cat D.cat)
    (su : PreservesConcentration K.cup) (sv : PreservesConcentration K.cap)
    (low : VanishesBelow 0 (idFunctor C))
    {n : Trace (idFunctor D)} (g : Morita.Homogeneous w n) (tilt : totalDegree w < 2)
    (z : mapTrans K.entrance n = 0) :
    ∃ m, Morita.Homogeneous w m ∧ mapFunctor K.cup m = n := by
  obtain ⟨a, ga, rfl⟩ := K.kernel (idFunctor D) su sv g z
  obtain ⟨m, gm, e⟩ := K.loop.exists_tracePreimage low ga tilt
  refine ⟨m, gm, ?_⟩
  erw [←e, K.traceCounit_mapTrans (idFunctor D) su K.loop.inclusion_closed, ←K.unit_eq_inclusion,
      K.cupAdj.cup_triangle]
  rfl

lemma neighbor_kernel (K H : TwistData C.cat D.cat)
    (su : PreservesConcentration K.cup) (sv : PreservesConcentration K.cap) (p : Adjacent K H)
    (F : DGFunctor D D) (G : DGFunctor C C)
    {a : K.cup ◇ G ⇉ₛ F ◇ K.cup} (cr : IsClosedIso a)
    {n : Trace (H.twist ◇ F)} (g : Morita.Homogeneous w n)
    (z : mapTrans (K.entrance ⋘ₛ (H.twist ◇ F)) n = 0) :
    ∃ m, Morita.Homogeneous w m ∧ mapTrans (H.entrance ⋘ₛ F) (mapTrace G F K.cup a m) = n := by
  obtain ⟨b, rfl⟩ := cr
  let r : FunctorRetract 0 (K.capCup (H.twist ◇ F)) G :=
    (b.postcompose (K.cap ◇ H.twist)).deformationRetract.trans (p.sandwichedTwist.precompose G)
  let d : K.cup ◇ G ⇉ₛ (H.twist ◇ F) ◇ K.cup :=
    H.entrance ⋘ₛ (F ◇ K.cup) ◆ b.i
  have cd : Homogeneous 0 d :=
    ((H.entrance_closed.homogeneous.whiskerSource _).comp b.closed_i.homogeneous).retag (by abel)
  have swap : H.twist ⋙ₛ b.i ◆ H.entrance ⋘ₛ (K.cup ◇ G) = d :=
    (H.entrance_closed.homogeneous.interchange_zero b.closed_i.homogeneous).symm

  have ei : r.i = K.cupAdj.mateTrans d := by
    change K.cap ⋙ₛ H.twist ⋙ₛ b.i ◆ p.sandwichedTwist.i ⋘ₛ G = _
    erw [p.sandwichedTwist_i, whiskerSource_comp]
    change _ ◆ K.cap ⋙ₛ H.entrance ⋘ₛ (K.cup ◇ G) ◆ _ = _
    erw [←comp_assoc, ←whiskerTarget_comp, swap]
    rfl
  obtain ⟨x, gx, rfl⟩ := K.kernel _ su sv g z
  refine ⟨mapTrans r.p x, mapTrans_pure (r.closed_p.retag (by abel)) gx, ?_⟩
  conv => rhs; rw [←r.mapTrans_back x]
  erw [K.traceCounit_mapTrans _ su r.closed_i, mapTrans_mapTrace su
      (H.entrance_closed.whiskerSource F) b.closed_i, ei]
  have e : K.cupAdj.counit ⋘ₛ ((H.twist ◇ F) ◇ K.cup) ◆ K.cup ⋙ₛ K.cupAdj.mateTrans d = d :=
    K.cupAdj.unmateTrans_mateTrans cd
  rw [e]
  rfl

end TwistData

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
