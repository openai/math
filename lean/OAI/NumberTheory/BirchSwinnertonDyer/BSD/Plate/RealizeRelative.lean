module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta

/-!
# Realizations on relative cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

private theorem hom_seat_eval {D E : Dia (QP R)} {k}
    (f : D.Hom E k) (b : R →+* Qbar)
    {g : ((E.pt (arch b)).eval (Sing ℚ)).Hom ((D.pt (arch b)).eval (Sing ℚ)) k}
    (h : f.eval ((Sing ℚ).pre (QP.ptFunctor (arch b))) = g) :
    (E.realize b).Hom (D.realize b) g.H.overQ (seat b) := by
  subst g
  exact f.hom_seat b

namespace QP.Hom

variable {X Y : QP R} (j : Y ⟶ X) (b : R →+* Qbar)

/-- Realization on total relative cohomology. -/
abbrev realizeRel : Rzn (j.relB (arch b) ℚ) :=
  (Dia.pair j).realize b

theorem graded_realizeRel : (j.realizeRel b).Graded :=
  (Dia.pair j).graded_realize b

/-- Realization on degree `i` relative cohomology. -/
abbrev realizeRelN (i : ℤ) : Rzn ((j.relB (arch b) ℚ).slice i) :=
  (j.graded_realizeRel b).slice i

theorem realizeRelN_eq (i) : j.realizeRelN b i = (Dia.pair j).realizeN b i := rfl

theorem hom_in_seat :
    (Y.realize b).Hom (j.realizeRel b)
      (bRelIn (j.cont (arch b)) ℚ).overQ (seat b) :=
  hom_seat_eval (Dia.pairπ j) b (Dia.eval_pairπ j _)

theorem hom_out_seat :
    (j.realizeRel b).Hom (X.realize b)
      (bRelOut (j.cont (arch b)) ℚ).overQ (seat b) :=
  hom_seat_eval (Dia.pairι j) b (Dia.eval_pairι j _)

private theorem hom_intermediate (a : R →+* S) (t : S →+* Qbar) :
    ((j.bc a).realizeRel t).Hom (((Dia.pair j).bc a).realize t)
      LinearMap.id (seat t) := by
  have h := hom_seat_eval (Dia.mapPairIso j (baseChange a)).hom t
    (Dia.eval_mapPairIso ..)
  erw [DG.Hom.H_id] at h
  exact h

theorem hom_rel_bc_seat (a : R →+* S) (t : S →+* Qbar) :
    (j.realizeRel (t.comp a)).Hom ((j.bc a).realizeRel t)
      LinearMap.id (seat t) :=
  (hom_intermediate j a t).cancel_inj injective_id ((Dia.pair j).hom_bc_seat a t)

theorem realizeRel_acts_fixer : (j.realizeRel b).Acts (fixer b) :=
  (Dia.pair j).realize_acts_fixer b

section conjugation

theorem ptConj_square {b b' : R →+* ℂ} (hb : (starRingEnd ℂ).comp b = b')
    (x : Y.pt b) :
    (ptConj hb).hom.app X (j.pt b x) = j.pt b' ((ptConj hb).hom.app Y x) :=
  congrArg (fun f : Y.pt b ⟶ X.pt b' => f x) ((ptConj hb).hom.naturality j)

/-- Conjugation on relative cohomology. -/
abbrev relConj {b b' : R →+* ℂ} (hb : (starRingEnd ℂ).comp b = b')
    (M : Type) [AddCommGroup M] :
    (j.relB b' M).Hom (j.relB b M) :=
  bRelPull (j.cont b) (j.cont b')
    ((ptConj hb).hom.app Y).hom.continuous ((ptConj hb).hom.app X).hom.continuous
    (j.ptConj_square hb) M

theorem isRealOp_relConj (hb : (starRingEnd ℂ).comp (arch b) = arch b) :
    (j.realizeRel b).IsRealOp (j.relConj hb ℚ).overQ :=
  (Dia.pair j).isRealOp_conj b hb

end conjugation

theorem realizeRelN_acts_fixer (i) : (j.realizeRelN b i).Acts (fixer b) :=
  (j.graded_realizeRel b).acts (j.realizeRel_acts_fixer b) i

theorem hom_rel_bc_seatN (a : R →+* S) (t : S →+* Qbar) (i) :
    (j.realizeRelN (t.comp a) i).Hom ((j.bc a).realizeRelN t i)
      LinearMap.id (seat t) :=
  (j.hom_rel_bc_seat a t).slice_id
    (j.graded_realizeRel _) ((j.bc a).graded_realizeRel _) i

theorem isRealOp_relConjN (hb : (starRingEnd ℂ).comp (arch b) = arch b) (i) :
    (j.realizeRelN b i).IsRealOp ((j.relConj hb ℚ).sliceQ i) :=
  (j.graded_realizeRel b).isRealOp (j.isRealOp_relConj b hb) i

theorem hom_in_seat_slice (m n : ℤ) (h : m+1=n) :
    (Y.realizeN b m).Hom (j.realizeRelN b n)
      ((bRelIn (j.cont (arch b)) ℚ).sliceMapQ m n h) (seat b) :=
  (j.hom_in_seat b).sliceMapQ (Y.graded_realize _) (j.graded_realizeRel _) m n h

theorem hom_out_seat_slice (i) :
    (j.realizeRelN b i).Hom (X.realizeN b i)
      ((bRelOut (j.cont (arch b)) ℚ).sliceQ i) (seat b) :=
  (j.hom_out_seat b).sliceQ (j.graded_realizeRel _) (X.graded_realize _) i

theorem hom_rel_sliceIn (i) {l : Filter (GalAbs ℚ)} :
    (j.realizeRelN b i).Hom (j.realizeRel b)
      ((j.relB (arch b) ℚ).sliceIn ℚ i) l :=
  (j.graded_realizeRel b).hom_in i

theorem hom_rel_sliceProj (i) {l : Filter (GalAbs ℚ)} :
    (j.realizeRel b).Hom (j.realizeRelN b i)
      ((j.relB (arch b) ℚ).sliceProjLinear ℚ i) l :=
  (j.graded_realizeRel b).hom_proj i

section

variable {X Y : QP ℚ} (j : Y ⟶ X) (b : ℚ →+* Qbar)

theorem realizeRel_acts : (j.realizeRel b).Acts ⊤ := by
  rw [←fixer_rat b]
  exact j.realizeRel_acts_fixer b

theorem realizeRelN_acts (i) : (j.realizeRelN b i).Acts ⊤ := by
  rw [←fixer_rat b]
  exact j.realizeRelN_acts_fixer b i

theorem realizeRel_realGood : (j.realizeRel b).RealGood :=
  ⟨_,j.isRealOp_relConj b (Subsingleton.elim ..)⟩

theorem realizeRelN_realGood (i) : (j.realizeRelN b i).RealGood :=
  (j.graded_realizeRel b).realGood (j.realizeRel_realGood b) i

end

end QP.Hom

namespace QP

variable {X X' Y Y' : QP R}
    {j : Y ⟶ X} {j' : Y' ⟶ X'} {x : X ⟶ X'} {y : Y ⟶ Y'}

theorem hom_rel_seat (sq : j ≫ x = y ≫ j') (b : R →+* Qbar) :
    (j'.realizeRel b).Hom (j.realizeRel b)
      (relBMap sq (arch b) ℚ).overQ (seat b) :=
  (Dia.pairMap y x sq).hom_seat b

theorem hom_rel_seat_slice (sq : j ≫ x = y ≫ j') (b : R →+* Qbar) (i) :
    (j'.realizeRelN b i).Hom (j.realizeRelN b i)
      ((relBMap sq (arch b) ℚ).sliceQ i) (seat b) :=
  (hom_rel_seat sq b).sliceQ (j'.graded_realizeRel _) (j.graded_realizeRel _) i

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
