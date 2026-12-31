module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.StageGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowAxisUnary
public import OAI.NumberTheory.Langlands.TermSubst
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.Recover
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# Comparing readings via shared unary data

Stage germ data produce two diagonal length functions:

* The original trial, in the original tower.
* In the realized tower, trial with rows and columns realized,
  rows in i and columns in y.

We prove they agree, by computing both sets of sector ranks via
S. We use also a singleton active realization r throughout (on
the same extension) for the base change calculations on columns.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

open ArithmeticIntersections
open scoped Ac

section

variable {C D : Ac.{0}} [Tensor C] [Tensor D] {F : TFun C D}
variable {S U : WireSys C} {S' U' : WireSys D}
  (j : S.Emb U) (e : S.EmbOver F S') (k : S'.Emb U')
  (Z : C)

/-- The middle embedding on tensor wires (auxiliary). -/
private def pairHom :
    (S.toRawPP.pull (tRight Z)).Hom
      ((S'.toRawPP.pull (tRight (F Z))).pull F.toAF) where
  app {X} := e.pair X Z
  app_top {X} := (e.pair X Z).map_top'
  app_bot {X} := (e.pair X Z).map_bot'
  app_sup := map_sup _
  app_inf := map_inf _
  app_map g := e.pair_map_r g Z
  app_pre g := e.pair_pre_r g Z

/-- Via `S` we can compare trial ranks on tensor wires (provided every
input pair has a common preimage). -/
private theorem paired {V : C → Type} {V' : D → Type} {X : C}
    (f : ∀ {Y}, V Y → V' (F Y))
    (t : PPTerm V X)
    (a : ∀ {Y}, V Y → U.pred (Y ⊗ₒ Z))
    (b : ∀ {Y}, V' Y → U'.pred (Y ⊗ₒ F Z))
    (h : ∀ {Y} (i : V Y), ∃ p : S.pred (Y ⊗ₒ Z),
      j p = a i ∧ k (e.pair Y Z p) = b (f i)) :
    rk (α := U.pred (X ⊗ₒ Z)) (t.eval (S := U.toRawPP.pull (tRight Z)) a) =
      rk (α := U'.pred (F X ⊗ₒ F Z))
        ((t.renameAlong F.toAF f).eval (S := U'.toRawPP.pull (tRight (F Z))) b) := by
  let left := j.toHom.pull (tRight Z)
  let right := ((k.toHom.pull (tRight (F Z))).pull F.toAF).comp (pairHom e Z)
  choose p pa pb using @h
  have l {Y} (i : V Y) : left (p i) = a i := pa i
  have r {Y} (i : V Y) : right (p i) = b (f i) := pb i
  have hl := left.app_eval_term p t
  have hr := right.app_eval_term p t
  simp only [l] at hl
  simp only [r] at hr
  rw [PPTerm.eval_renameAlong, ← hl, ← hr]
  generalize t.eval (S := S.toRawPP.pull (tRight Z)) p = u
  change rk (j u) = rk (k (e.pair X Z u))
  rw [j.rk_app, k.rk_app, e.pair_rk]

end

open Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J] {N : Subgroup T.Z}
  {X : B.R.N} {I : Type} {y i : J}

variable (r : T.Active ()) [r.Valid]
  {S : WireSys B.R.N} (j : S.Emb (T.prod J))
  (e : S.EmbOver r.port r.tower.unary)

@[expose] public section

/-- The base change on columns, as read through r. -/
def col (b : T.unary.pred X) : r.tower.unary.pred (r.port X) :=
  r.liftUnary (T.axis () b)

theorem col_val (b : T.unary.pred X) :
    (col r b).val = r.m.g.sub b.val :=
  r.axis b

end

variable [ActiveWindowCore] [B.Valid] [T.Valid]

attribute [local instance] Active.tower_valid Realization.atlas_valid

@[expose] public section

theorem col_act (b : T.unary.pred X) (z) :
    r.tower.D.action.act z (col r b) = col r (T.D.action.act z b) :=
  (r.lift_act _ z).symm.trans (congrArg _ (T.actAt_axis () z b))

/-- New row via e; new column via base change. -/
def recast : RowsCols T N S X → RowsCols r.tower N r.tower.unary (r.port X) :=
  Sum.map (fun x => e x)
    (fun b => ⟨col r b.val, fun z hz => by rw [col_act, b.property z hz]⟩)

def transported (t : PPTrial (RowsCols T N S) I X) :
    PPTrial (RowsCols r.tower N r.tower.unary) I (r.port X) :=
  t.renameAlong r.port.toAF (Sum.map (recast r e) id)

end

variable [SecondCountableTopology T.K] [HaveAxisUnary] [HaveDiagLength]
variable (A : T.Atlas) [A.Valid]
variable (hi : i ≠ y)
  (hj : ∀ {Y} (x : S.pred Y), (T.const y).mem (j x))
  (he : ∀ {Y} (b : T.unary.pred Y), (∀ z ∈ N, T.D.action.act z b = b) →
    ∃ x : S.pred Y, j x = T.axis i b ∧ (e x).val = r.m.g.sub b.val)

attribute [local implicit_reducible] NNReal.toReal

include hi he in
/-- Key step: on column inputs, the diagonal window predicates both come
from unary jet data, which can be transported through a singleton active
realization. They come from one common predicate upstairs in S because
the request profile is invariant by N. -/
private theorem pair_col (b : T.unary.pred X) (w : NNReal) (f : Profile T.K)
    (hf : f.mass ≤ w) (hn : ∀ z ∈ N, f.right z = f) :
    ∃ p : S.pred (X ⊗ₒ A.tapeWire w),
      j p = (A.arc y i).wCut w f (T.axis y b) ∧
      r.tower.axis i (e.pair X _ p) =
        ((r.atlas A).arc y i).wCut w f (r.tower.axis y (col r b)) := by
  rw [(A.diagArcLaws hi).axis hf, ← (A.axisUnary i).jet hf,
    ((r.atlas A).diagArcLaws hi).axis hf, ← ((r.atlas A).axisUnary i).jet hf]
  let x := A.isTape.jet w f b
  have nx (z) (hz : z ∈ N) : T.D.action.act z x = x := by
    apply (T.axis i).injective
    rw [← T.actAt_axis, (A.axisUnary i).jet hf, (A.verticalLaws i).act_y hf, hn z hz]
  obtain ⟨p, jp, ep⟩ := he x nx
  refine ⟨p, jp, ?_⟩
  apply congrArg
  have ep' : e p = col r x :=
    r.tower.D.sub.incl.injective (ep.trans (col_val r x).symm)
  rw [e.pair_apply, ep', col, (A.axisUnary ()).jet hf]
  exact r.lift_jet A hf _

include hi hj he in
private theorem score_eq (s : ℝ)
    (t : PPTrial (RowsCols T N S) I X) (a : I → ℝ) (ha : ∀ k, a k ∈ Set.Icc 0 s)
    (U : Profile.Cell T.K) (nu : ∀ z ∈ N, U.right z = U) :
    sectorScore A j y i s t a U =
      sectorScore (r.atlas A) (r.tower.axis i) y i s (transported r e t) a U := by
  let w := fit U s
  have hw : (U.layer s).mass ≤ w := le_rfl
  have nu' (d : ℝ) (z) (hz : z ∈ N) : (U.layer d).right z = U.layer d := by
    rw [← U.layer_right, nu z hz]
  apply congrArg (· / A.tape.mult)
  unfold transported PPTerm.read
  refine paired j e (r.tower.axis i) (A.tapeWire w) _ t _ _ ?_
  rintro Y ((x | b) | k)
  · -- rows give horizontal cuts on both sides
    refine ⟨S.ten.cyl _ x, ?_, ?_⟩
    · change _ = (A.arc y i).wCut w (U.layer s) (j x)
      rw [(A.diagArcLaws hi).clear hw (hj x),
        ((A.diagArcLaws hi).ready hw).den_bot (by rfl), sup_bot_eq, j.app_cyl]
    · change _ = ((r.atlas A).arc y i).wCut w (U.layer s) (r.tower.axis i (e x))
      rw [((r.atlas A).diagArcLaws hi).clear hw (r.tower.axis_const hi.symm _),
        (((r.atlas A).diagArcLaws hi).ready hw).den_bot (by rfl), sup_bot_eq,
        e.pair_cyl, (r.tower.axis i).app_cyl]
      rfl
  · exact pair_col r j e A hi he b.val w _ hw (nu' s)
  · -- markers come from earlier denominators (jet of ⊥)
    have hk : (U.layer (a k)).mass ≤ w :=
      (Profile.mass_le_mass (Profile.Cell.layer_mono le_rfl (ha k).2)).trans hw
    have h := pair_col (X := Y) r j e A hi he ⊥ w _ hk (nu' _)
    rw [col, (T.axis ()).app_bot, r.liftUnary.app_bot,
      (T.axis y).app_bot, (r.tower.axis y).app_bot,
      ((A.diagArcLaws hi).ready hk).wCut_bot,
      (((r.atlas A).diagArcLaws hi).ready hk).wCut_bot] at h
    exact h

include hi hj he A in
public theorem length_compare [N.Normal] (hn : ∀ z ∈ N, z.1 = 1)
    (z : T.Z) {s : ℝ} (hs : 0 ≤ s)
    (t : PPTrial (RowsCols T N S) I X) (a : I → ℝ) (ha : ∀ k, a k ∈ Set.Icc 0 s) :
    (T.diagRead y i z s).val t (inputs y j) a =
      (r.tower.diagRead y i z s).val (transported r e t) (inputs y (r.tower.axis i)) a :=
  (sector_report A j hn hi hj hs t a ha).unique
    (sector_report (r.atlas A) (r.tower.axis i) hn hi (r.tower.axis_const hi.symm) hs _ a ha)
    hn (score_eq r j e A hi hj he s t a ha) z

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint
