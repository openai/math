module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.SatMonoReduce

/-!
# Singular numbers at one place: proofs
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped Ac

namespace ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : R.Place) [v.Central] (e : v.Eval)

namespace LocalSingular

open Probability.Langlands

variable {X Y Z : R.B}

public lemma win_rank (X : R.B) :
    e.length (win 1 (v.formalF X)) = Bundle.rank X := by
  change e.length (v.tailT 1 (R.obj X)) = _
  rw [eval_tailT, max_eq_left zero_le_one, one_mul]
  exact (Bundle.rank_eq_rk X).symm

lemma atL (f : Mor X Y) (t) :
    v.singCall e (v.atL.map f) t =
      e.length.rk ((v.tailT (-t)).map (R.obj.map f)) :=
  BF.singCall_bd e.length (v.formalF.map f) t

omit [v.Central] in
lemma len_rk {A B : v.Tors} (f : Mor A B) :
    e.length.rk f = e.len (v.forget.map f).range.obj := by
  let g := v.forget.map f
  let M : v.Tors := ⟨g.range.obj, (v.forget_local _).of_monic g.range.incl_monic⟩
  let p : Mor A M := g.factor
  let i : Mor M B := g.range.incl
  change _ = e.length M
  rw [show f = p ≫ₐ i from g.factor_incl.symm,
    e.length.rk_epic_seq (show p.Epic from g.factor_epic),
    e.length.rk_monic (show i.Monic from g.range.incl_monic)]

lemma atL_len (f : Mor X Y) (t) :
    v.singCall e (v.atL.map f) t =
      e.len (((v.reduce t 0).map (R.obj.map f)).range.obj) := by
  rw [atL, len_rk]
  exact congrArg (fun r => e.len (((v.reduce r 0).map (R.obj.map f)).range.obj)) (neg_neg t)

lemma capped {A B : v.L} (f : Mor A B) : Capped (v.singLaw e f) :=
  BF.singLaw_capped ..

lemma identity (A : v.L) :
    v.singLaw e (aid A) =
      ENNReal.ofReal (Bundle.rank (v.ofL A)) • Measure.dirac 0 := by
  rw [← win_rank v e]
  exact BF.singLaw_aid e.length (v.bounded A)

lemma strict (p : Mor X Y) (i : Mor Y Z) (hp : (R.obj.map p).Epic) (hi : (R.obj.map i).SatMono) :
    v.singLaw e (v.atL.map (p ≫ₐ i)) =
      ENNReal.ofReal (Bundle.rank Y) • Measure.dirac 0 := by
  refine Eq.trans ?_ (identity v e (v.atL Y))
  rw [← v.atL.map_aid Y]
  refine (capped ..).ext (capped ..) fun t => ?_
  have he : ((v.tailT (-t)).map (R.obj.map p)).Epic :=
    (v.reduce_rightExact ..).map_epic hp
  have hm : ((v.tailT (-t)).map (R.obj.map i)).Monic := hi.reduce_monic v _ _
  change v.singCall _ _ _ = v.singCall _ _ _
  rw [atL, atL, AF.map_seq, AF.map_seq, AF.map_aid, AF.map_aid,
    e.length.rk_epic_seq he, e.length.rk_monic hm, e.length.rk_aid]

lemma neutral (hX : Bundle.Neutral X) (hY : Bundle.Neutral Y) (f : Mor X Y) :
    v.singLaw e (v.atL.map f) =
      ENNReal.ofReal (R.rank (R.gen.map f).range.obj) • Measure.dirac 0 := by
  let g := R.obj.map f
  have : IsBundle g.range.obj := (hX.obj.range hY.obj g).isBundle
  let M := (Bundle.of g.range.obj).inB
  let p : Mor X M := g.factor
  let i : Mor M Y := g.range.incl
  have hi : g.range.incl.SatMono := by
    refine ⟨Sb.incl_monic _, ?_⟩
    rw [Sb.range_incl]
    exact (hX.obj.coker hY.obj g).isBundle
  have r : R.rank (R.gen.map f).range.obj = Bundle.rank M := by
    change R.rank (Bundle.map X Y g).range.obj = _
    erw [← Bundle.fiber_range, Bundle.rank_fiber, Bundle.rank_eq_rk]
    rfl
  rw [r, show f = p ≫ₐ i from g.factor_incl.symm, strict _ _ _ _ g.factor_epic hi]

variable {A B D E : v.L}

lemma tensor [SlopeTensor R] (f : Mor A B) (g : Mor D E) :
    v.singLaw e (f ⊗ₐ g) = v.singLaw e f ∗ v.singLaw e g := by
  unfold Place.singLaw
  rw [bounded_tensor]
  let m (X Y : v.L) := v.formalT.mul (v.ofL X) (v.ofL Y)
  refine (BF.singLaw_iso_left _ _ (m A D).symm).trans ?_
  refine (BF.singLaw_iso _ _ (m B E)).trans ?_
  exact BF.singLaw_tensor e.asLocal (v.bounded.map f) (v.bounded.map g)

lemma islaw (f : Mor A B) :
    BF.IsSingLaw (A := v.formalF (v.ofL A)) (B := v.formalF (v.ofL B)) e.length
      (v.bounded.map f) (v.singLaw e f) :=
  BF.isSingLaw ..

lemma bnd (f : Mor A B) (t) : v.HasBound f t ↔ ∀ e, v.singCall e f t = 0 :=
  BF.bound_iff_singCall ..

lemma cont (f : Mor A B) (t) : Continuous fun e => v.singCall e f t := by
  obtain ⟨b,h⟩ := v.exists_hasBound f
  unfold Place.singCall
  rw [funext fun e => (islaw v e f).call h t]
  exact Eval.continuous_len v _

lemma vt (f : Mor A B) (b) :
    v.bounded.map (f ≫ₐ (tauIso b _).hom) =
      v.bounded.map f ≫ₐ (tauIso b _).hom := by
  rw [AF.map_seq, AF.map_tauIso _ (fun _ _ => rfl)]

abbrev r (A : v.L) := v.formalF (v.ofL A)

lemma iso (f : Mor A B) (i : IsoA B D) {s} (hi : v.HasBound i.hom s) (hj : v.HasBound i.inv (-s))
    (t) :
    v.singCall e (f ≫ₐ i.hom) t = v.singCall e f (t-s) :=
  BF.singCall_iso (A := r v A) (B := r v B) (D := r v D) e.length
    (v.bounded.map f) (v.bounded.iso i) hi hj t

lemma isol (f : Mor B D) (i : IsoA A B) {s} (hi : v.HasBound i.hom s) (hj : v.HasBound i.inv (-s))
    (t) :
    v.singCall e (i.hom ≫ₐ f) t = v.singCall e f (t-s) :=
  BF.singCall_iso_left (A := r v A) (B := r v B) (D := r v D) e.length
    (v.bounded.map f) (v.bounded.iso i) hi hj t

end LocalSingular

open LocalSingular

public instance localSingAPI : LocalSingAPI R where
  singLaw_ceiling v _ e _ _ f _ h := (islaw v e f).ceiling h
  singCall_win v _ e _ _ f _ h := (islaw v e f).call h
  singCall_win_eq v _ e _ _ f _ _ h t := by
    rw [vt] at h
    rw [singCall, (islaw v e f).raw]
    exact BF.raw_window _ _ _ _ h _
  singCall_atL := atL_len
  continuous_singCall := cont
  singCall_eq_zero_iff _ _ _ _ _ _ _ := (capped ..).call_eq_zero
  hasBound_iff_singCall := bnd
  singCall_add v _ e _ _ f g :=
    BF.singCall_add e.length (v.bounded.map f) (v.bounded.map g)
  singCall_seq v _ e _ _ _ f g :=
    BF.singCall_seq e.length (v.bounded.map f) (v.bounded.map g)
  singCall_shift v _ e _ _ f s t := by
    unfold singCall singLaw
    rw [vt]
    exact BF.singCall_shift ..
  singCall_iso := iso
  singCall_iso_left := isol
  singLaw_mass_le v _ e _ _ _ f g := by
    rw [← win_rank v e]
    exact BF.singLaw_mass_le e.length (v.bounded.map f) (v.bounded.map g)
  singLaw_zero v _ e A B := BF.singLaw_zero e.length (v.bounded A) (v.bounded B)
  singLaw_aid := identity
  singLaw_neg v _ e _ _ f := BF.singLaw_neg e.length (v.bounded.map f)
  singLaw_strict := strict
  singLaw_neutral := neutral
  singLaw_tensor v _ e _ _ _ _ := tensor v e

end ArithmeticIntersections.Arith.Place
end OAI.NumberTheory.Langlands
