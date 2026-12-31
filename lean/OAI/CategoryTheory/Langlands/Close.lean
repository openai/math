module

public import OAI.NumberTheory.Langlands.GenerationGraph
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.RankEmb
import OAI.NumberTheory.Langlands.RankPP.Emb.RankEmbHom
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.DensityExtension
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
import OAI.NumberTheory.Langlands.RealizationRank
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULHom
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.AF.SubquotDense.DenseScale
import OAI.CategoryTheory.Langlands.OfCategoryComplete
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.PreRange
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AI.AIRank

/-!
Derive generation theorems from the subquotient toolkit.
-/

public section

open OAI.NumberTheory.Langlands

namespace OAI.CategoryTheory.Langlands

class GenTools : Prop where
  realize {C : Ac.{0}} (S : RankPP C) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (i : AF C D)
      (e : i.rankPP.Emb S), i.SubquotDense ∧ (S.Complete → LengthComplete D) ∧
        ∀ X, Function.Surjective (e.app (X := X))
  extend {C D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]
      {i : AF C D} {j : AF C E} (hi : i.SubquotDense)
      (e : i.rankPP.Hom j.rankPP) {r : ℝ} (hr : 0 ≤ r)
      (h : ∀ ⦃X⦄ (p : i.rankPP.pred X),
        j.rankPP.len (e p) = r * i.rankPP.len p) :
    ∃ (f : AF D E) (d : AI (i.seq f) j), f.Scales r ∧
      ∀ X (p : Sb (i X)), (d.app X).hom.push (f.sub p) = e (X := X) p
  naturals {C D E : Ac.{0}} [Abel D] [Abel E] {i : AF C D}
      (hi : i.SubquotDense) {P : AF D E → Prop}
      (he : ∀ f, P f → f.Exact)
      (hs : ∀ f g, P f → P g → ∀ (α : AT (i.seq f) (i.seq g)) X (p : Sb (i X)),
        (α.app X).Sends (f.sub p) (g.sub p)) :
    i.ExtendsNaturals P
  embedComplete (C : Ac.{0}) [Abel C] [Measured C] :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
      (i : AF C D), i.Scales 1

namespace GenTools

variable [GenTools]

private theorem subsystem {C E : Ac.{0}} [Abel E] [Measured E] (p : AF C E)
    (U : p.rankPP.Closed) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D)
      (i : AF C D) (j : AF D E) (d : AI (i.seq j) p),
      (U.rankPP.Free → i.Generates) ∧
      (U.rankPP.DenseCore → i.RankGenerates) ∧
      (U.rankPP.Complete → LengthComplete D) ∧
      j.Scales 1 ∧
      ∀ (X) (q : Sb (p X)), U.mem (X := X) q → ∃ r, (d.app X).hom.push (j.sub r) = q := by
  obtain ⟨D, _, _, i, e, hi, hc, he⟩ := realize U.rankPP
  let m := U.emb.comp e
  obtain ⟨j, d, hj, hd⟩ := extend hi m.toHom zero_le_one
    (fun _ q => (m.len_app q).trans (one_mul _).symm)
  refine ⟨D, _, _, i, j, d, fun hf => ?_, fun hf => ?_, hc, hj, ?_⟩
  · exact i.generates_iff_free.mpr ⟨hi, hf.of_injective e.toHom (fun h => e.injective h)⟩
  · exact i.rankGenerates_iff_core.mpr ⟨hi, RankPP.denseCore_of_emb e.toHom
      (fun _ => e.dist_app) (fun _ _ => hf _)⟩
  · intro X q hq
    obtain ⟨r,hr⟩ := he X ⟨q,hq⟩
    exact ⟨r, (hd X r).trans (congrArg (U.emb.app) hr)⟩


omit [GenTools] in
private theorem rank {C D : Ac.{0}} [Abel D] [Measured D] (i : AF C D) {X Y : C}
    (f : Mor X Y) : i.rankPP.len.rank f = (len D).rk (i.map f) :=
  i.ppLength_rank (len D) f

theorem generation : GenerationAPI where
  factor f := by
    obtain ⟨D, _, _, i, j, e, hi, -, -, hj, -⟩ := subsystem f f.rankPP.coreClosed
    exact ⟨D, _, _, i, j, hi f.rankPP.corePP_free, hj, ⟨e⟩⟩
  lift {C D E} _ _ _ _ {i} hi f r hr hf := by
    obtain ⟨h, hh⟩ := i.rankPP.len.exists_hom_of_rank_mul f.rankPP.len f.rankPP.strict
      (i.generates_iff_free.mp hi).2 r (fun a => by rw [rank, rank, hf])
    obtain ⟨j, d, hj, -⟩ := extend hi.subquot h hr (@hh)
    exact ⟨j,hj,⟨d⟩⟩
  naturals hi _ _ := naturals hi.subquot (fun _ h => h) (fun _ _ hf hg α _ => hi.sends hf hg α)

theorem capture : CaptureAPI where
  factor f := by
    obtain ⟨D, _, _, i, j, e, -, hi, -, hj, he⟩ := subsystem f f.rankPP.coreClosed.rankClosure
    refine ⟨D, _, _, i, j, e, hi f.rankPP.closure_denseCore, hj, fun X q hq => he X q ?_⟩
    exact (f.rankPP.coreClosed.mem_rankClosure _).mpr ((f.approximable_iff_closure _).mp hq)


private theorem rank_factor {C E : Ac.{0}} [Abel E] [Measured E] [LengthComplete E] (f : AF C E) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
      (i : AF C D) (j : AF D E), i.RankGenerates ∧ j.Scales 1 ∧ Nonempty (AI (i.seq j) f) := by
  obtain ⟨D, _, _, i, j, e, -, hi, hc, hj, -⟩ := subsystem f f.rankPP.coreClosed.rankClosure
  exact ⟨D, _, _, hc f.rankPP.coreClosed.rankClosure_complete, i, j,
    hi f.rankPP.closure_denseCore, hj, ⟨e⟩⟩

theorem rankGeneration : RankGenerationAPI where
  completion C _ _ := by
    obtain ⟨E, _, _, _, f, hf⟩ := embedComplete C
    obtain ⟨D, _, _, hc, i, j, hi, hj, ⟨e⟩⟩ := rank_factor f
    exact ⟨D, _, _, hc, i, hi, AF.scales_one_iff_rk.mpr
      (fun _ _ a => (hj.rk_eq (i.map a)).symm.trans ((e.rk_eq a).trans (hf.rk_eq a)))⟩
  factor := rank_factor
  lift {C D E} _ _ _ _ _ {i} hi f r hr hf := by
    obtain ⟨h, hh⟩ := (i.rankGenerates_iff_core.mp hi).2.exists_hom_of_rank
      (T := f.rankPP) hr (fun _ _ a => by rw [rank, rank, hf])
    obtain ⟨j, d, hj, -⟩ := extend hi.subquot h hr hh
    exact ⟨j,hj,⟨d⟩⟩
  naturals hi _ _ _ := by
    refine naturals hi.subquot (fun _ h => h.elim fun _ hf => hf.exact) ?_
    rintro f g ⟨_,hf⟩ ⟨_,hg⟩ α X p
    exact (hi.approx p).sends hf hg α

end GenTools
end OAI.CategoryTheory.Langlands

namespace OAI.CategoryTheory.Langlands

private theorem rank_eq {C : Ac.{0}} {S T : RankPP C} (m : S.Hom T)
    (h : ∀ ⦃X⦄ (p : S.pred X), T.len (m p) = S.len p) {X Y : C} (f : Mor X Y) :
    T.len.rank f = S.len.rank f := by
  unfold RawPP.Length.rank
  rw [← h, m.app_map, m.app_top]

theorem genTools [HasRealizations.{0}] [HasDenseExtensions.{0}] [RankQuotients.{0}] :
    GenTools where
  realize S := by
    obtain ⟨D, _, _, i, R, hi⟩ := S.exists_measured_realization
    exact ⟨D, _, _, i, ⟨R.inv,hi.len_read⟩,R.dense,fun _ => hi.lengthComplete,
      fun _ p => ⟨R.cut p, R.read_cut p⟩⟩
  extend hi := hi.exists_scaling_extension
  naturals hi _ he hs := {
    ext := fun _ _ hf hg _ _ => hi.at_ext (he _ hf) (he _ hg)
    lift := fun _ _ hf hg α => hi.exists_at (he _ hf) (he _ hg) α (hs _ _ hf hg α _)
  }
  embedComplete C _ _ := by
    let S := (AF.id C).rankPP
    obtain ⟨T,⟨q⟩⟩ := (RankPP.Bdd.const UFrame.omega S).exists_ul
    have : T.Complete := q.complete
    obtain ⟨D, _, _, i, R, hi⟩ := T.exists_measured_realization
    refine ⟨D, _, _, hi.lengthComplete, i, AF.scales_one_iff_rk.mpr (fun _ _ f => ?_)⟩
    calc
      _ = i.rankPP.len.rank f := (GenTools.rank i f).symm
      _ = T.len.rank f := rank_eq R.hom (fun _ p => hi.sb_cut p) _
      _ = S.len.rank f := rank_eq q.diag (fun _ p => q.len_diag p) _
      _ = _ := GenTools.rank (AF.id C) f

end OAI.CategoryTheory.Langlands
