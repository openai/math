module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Subrealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Voyage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.StrongMoves
import OAI.NumberTheory.Langlands.VoyageKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.ArithEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.Dilational
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Voyage as subrealization, and upgrade

Also interface `PortAPI` for upgrading a subrealization via trimmed ultrapowers.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith LMS

public class PortAPI : Prop where
  upgrade [CompletionTheory.{0}] {R E : Arith} [Full R] [Full E]
      [Trimmed R] [Trimmed E] [BsClosed R] (hr : R.Abounds) (p : Subrealization R E) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧
    ∃ (m : Map R S) (n : Map E S), m.Strong ∧ n.Strong ∧
      Nonempty (TI (p.F.seq n.bundleR).toTFun (R.bs.inclR.seq m.bundleR).toTFun)

namespace Voyage

private theorem nullity {R : Arith} [Coherent R] (A : R.Bundle)
    (h : A.rank ≤ 0) : A.deg = 0 ∧ ∀ t, A.degree.profit t = 0 := by
  have e : (⊥ : A.Cut) = ⊤ := by
    apply rdist_eq_zero.mp
    refine le_antisymm ?_ (rdist_nonneg ..)
    rw [rdist_of_le bot_le, Sb.rk_bot, Sb.rk_top, sub_zero]
    exact h
  constructor
  · apply EReal.coe_eq_coe_iff.mp
    rw [← Bundle.d_top, ← e, Bundle.d_bot, EReal.coe_zero]
  intro t
  refine le_antisymm (A.degree.profit_le fun x => ?_) (A.degree.profit_nonneg t)
  rw [show x = ⊥ from le_antisymm (le_top.trans_eq e.symm) bot_le,
    Degree.net, Degree.bot, Sb.rk_bot, mul_zero, EReal.coe_zero, sub_zero]

private theorem strip_zero [CompletionTheory.{0}] {R : Arith} {v : R.Place}
    (s : Specialization v) [s.Good] (A : Row R.B) (X : A.bdl.Cut) :
    (s.strip 0 0 A.bdl X).pt = (0 : v.system A) := by
  have e : s.strip 0 0 A.bdl X = v.scalarLat A.bdl 0 :=
    le_antisymm (s.strip_upper _ _ _ _) (by simpa using s.strip_lower 0 0 A.bdl X)
  rw [e, show v.scalarLat A.bdl 0 = 0 by ext; simp]
  simp

variable [CompletionTheory.{0}] [HaveCanSpec]
  {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} [Fintype I]
  {T : I → LMS C} {w : I → ℝ}
  {c : Conductor T w} {R E S : Arith} [Full R] [BsClosed R] [Full E]
  {u : I → E.Place} (f : Voyage c u) (o : Origin c R)

private theorem financial_row (A : Row R.Bs) :
    ((o.r.seq f.F).row A).bdl.deg = A.asB.bdl.deg ∧
    ∀ t, ((o.r.seq f.F).row A).bdl.degree.profit t ≤ A.asB.bdl.degree.profit t := by
  have hd : (o.r.row A).dim = A.dim := o.r.dim A
  constructor
  · refine (f.deg (o.r.row A)).trans ?_
    rw [o.k, hd, ← R.hnSection_deg A]
    exact congrArg (A.dim * ·) (o.gen.rk_map _)
  intro t
  refine (f.profit (o.r.row A) t).trans_eq ?_
  rw [o.k, hd, ← R.hnSection_profit A t]
  have h := o.gen.gap_map (R.hnSection A) (shift 0 t)
  rw [o.gen.map_shift, o.gen.map_zero] at h
  exact congrArg (A.dim * ·) h

private theorem subrealization (i : I) : ∃ p : Subrealization R E, p.F = o.r.seq f.F := by
  let F := o.r.seq f.F
  let g := o.gen.transPull f.gen
  let l := (o.loc i).transPull (f.loc i)
  obtain ⟨e, he⟩ := Linearize.arithEmb g
  have fin (A : R.Bs) :
      (F.bundle A).deg = (bsBundle A).deg ∧
      ∀ t, (F.bundle A).degree.profit t ≤ (bsBundle A).degree.profit t := by
    rcases lt_or_ge 0 (bsBundle A).rank with ha|ha
    · exact f.financial_row o (((bsBundle A).row ha).asBs (bs_boundedSlopes A))
    · have hr : (F.bundle A).rank = (bsBundle A).rank := by
        have h := e.rk_app (X := A) ⊤
        rw [e.app_top] at h
        change rk (⊤ : (F.bundle A).Cut) = rk (⊤ : (bsBundle A).Cut) at h
        rwa [Sb.rk_top, Sb.rk_top] at h
      obtain ⟨d, p⟩ := nullity _ ha
      obtain ⟨d', p'⟩ := nullity _ (hr.trans_le ha)
      exact ⟨d'.trans d.symm, fun t => ((p' t).trans (p t).symm).le⟩
  refine ⟨{
    F := F
    wire := e
    deg := fun A => (fin A).1
    profit_le := fun A => (fin A).2
    v := o.v i
    w := u i
    weight := (f.weight i).trans (o.weight i).symm
    src := (o.v i).canSpec
    tgt := (u i).canSpec
    sgood := inferInstance
    tgood := inferInstance
    loc := l
    loc_strip := ?_
  }, rfl⟩
  intro A X t ht
  let B := F.row A
  rcases ht.eq_or_lt with rfl|ht
  · rw [strip_zero _ A.asB, strip_zero _ B]
    exact l.map_zero A
  let x := A.asB.ofScore (Score2.ind X)
  have hx : g x = B.ofScore (Score2.ind (e X)) := by
    apply B.toScore.injective
    rw [Row.toScore_ofScore]
    apply Score2.ext
    ext b : 1
    have h := he x b
    rw [show (R.bs.inclR.row A).toScore x = Score2.ind X from Row.toScore_ofScore _] at h
    refine h.symm.trans ?_
    rw [Score2.toScore_ind, Score2.toScore_ind, Score.ge_ind, Score.ge_ind]
    split_ifs
    · exact e.app_top
    · rfl
    · exact e.app_bot
  have sun (z : R.generic.pull R.bs.inclR A) :
      l ((o.v i).canSun z) = (u i).canSun (g z) := by
    change f.loc i (o.loc i _) = _
    rw [← o.sun, f.sun]
    rfl
  have h := sun (dilate t x)
  rw [g.map_dilate, hx] at h
  rw [← Specialization.app_dilate_ind _ A.asB ht, ← Specialization.app_dilate_ind _ B ht]
  exact h

private noncomputable def carry [StrongMoves] [Full S] [Trimmed E] [Trimmed S]
    (n : Map E S) (h : n.Strong) :
    Voyage c (fun i => n.place (u i)) where
  F := f.F.seq n.bundleR
  weight := f.weight
  gen := f.gen.transPull n.generic
  loc i := (f.loc i).transPull (n.loc rfl)
  sun i _ x := by
    rw [Embedding.transPull_apply, Embedding.transPull_apply, f.sun]
    exact (StrongMoves.spec h rfl _).symm
  deg A := (n.deg_eq _).trans (f.deg A)
  profit A t := (congrFun (h.profit _) t).trans_le (f.profit A t)
  cost {A} hk _ _ hx := (StrongMoves.cost h (f.neutral A hk) _).trans_le (f.cost hk hx)

end Voyage

public theorem overVoyage [VoyageAPI] [PortAPI] [StrongMoves] : VoyageOverAPI where
  over := by
    intro _ _ C _ _ _ _ I _ _ T w c R _ _ _ hr o
    obtain ⟨E, _, _, u, ⟨f⟩⟩ :=
      VoyageAPI.voyage c (fun i => (o.v i).weight_pos.trans_eq (o.weight i))
    obtain ⟨p, hp⟩ := f.subrealization o (Classical.arbitrary I)
    obtain ⟨S, _, ht, m, n, hm, hn, j⟩ := PortAPI.upgrade hr p
    let b := f.carry n hn
    rw [hp] at j
    change Nonempty (TI ((o.r.toTFun.seq f.F.toTFun).seq n.bundleR.toTFun) _) at j
    rw [TFun.seq_assoc] at j
    refine ⟨S, inferInstance, ht, m, hm, ?_⟩
    rw [funext (b.agrees_place o m j.some)]
    exact ⟨b, j⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
