module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.Intrinsic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.TrialContinuity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.TrialBasic

/-!
# Trial comparison from rational inputs
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {R S : Arith}
    {F : TFun C R.B} {G : TFun C S.B} (m : BasedMap F G)
    {v : Place R} {w : Place S} (h : m.place v = w)
    (s : Specialization w) [s.Good] (e : w.Eval)
    {V : C → Type} {I : Type} {X : C}
    (t : PPTrial V I X) (d : ℝ) (a : I → ℝ)

private def raw (v : Place R) : Specialization v := ⟨v.spRat⟩

/-- Comparison of wire reductions. -/
private def cmp (h : m.place v = w) (a b : ℝ) :
    AI ((F.toAF.seq (v.red a b)).seq m.c) (G.toAF.seq (w.red a b)) where
  app Y := (m.reshape h).reduceCmp rfl rfl (m.ciso Y)
  natural {Y Z} f := ((m.reshape h).carries_reduce (Eq.refl a) (Eq.refl b)
    (show m.c.Carries (m.ciso Y) (m.ciso Z) _ _ from m.cAI.natural f)).comm

@[implicit_reducible]
private def carry (h : m.place v = w) (a b : ℝ) :
    ((v.redPP a b).toRawPP.pull F.toAF).Hom ((w.redPP a b).toRawPP.pull G.toAF) :=
  (cmp m h a b).across m.exactC

private theorem mark (a b r : ℝ) (Y : C) :
    carry m h a b (v.redMark a b r (F Y)) = w.redMark a b r (G Y) :=
  ((m.reshape h).carries_slide m.faithfulC (Eq.refl a) (Eq.refl (b - max r 0))
    (Eq.refl a) (Eq.refl b) (m.ciso Y)).subVia_range m.exactC

private theorem sp (a b : ℝ) {p : (F.bundle X).Cut} (hp : (F.bundle X).Rational p) :
    carry m h a b ((raw v).ppSp a b p) = s.ppSp a b (m.cut p) := by
  have hs : m.c.subVia (m.ciso X) ((F.bundle X).sat p) =
      (G.bundle X).sat (m.cut p) := m.sub_sat hp
  obtain ⟨_, k⟩ := m.exactC.carries_incl hs
  exact (((m.reshape h).carries_reduce (Eq.refl a) (Eq.refl b) k).subVia_range m.exactC).trans
    (s.sp_of_sat a b (m.rational_cut hp)).symm

include h in
/-- On rational inputs the trial itself is transported from downstairs. -/
private theorem rat (x : ∀ {Y}, V Y → (F.bundle Y).Cut)
    (hx : ∀ {Y} j, (F.bundle Y).Rational (x j)) :
    e.trialLen s d G.toAF t (fun j => m.cut (x j)) a =
      e.len (m.c (Sb.obj ((raw v).trial (-d) 0 F.toAF t x a))) := by
  have compare : m.c.subVia ((cmp m h (-d) 0).app X) ((raw v).trial (-d) 0 F.toAF t x a) =
      s.trial (-d) 0 G.toAF t (fun j => m.cut (x j)) a :=
    (carry m h (-d) 0).app_read_of t
      (fun j => sp m h s _ _ (hx j)) (fun _ => mark m h ..)
  obtain ⟨i, _⟩ := m.exactC.carries_incl compare
  exact (e.len_iso_aux ((w.isLocal_reduce ..).of_monic (Sb.incl_monic _)) i).symm

section
variable [RankQuotients.{0}] [ChamberGrade] [EvalRank]

private theorem cont :
    Continuous fun x : ∀ Y, V Y → (F.bundle Y).Cut =>
      e.trialLen s d G.toAF t (fun j => m.cut (x _ j)) a := by
  refine Place.Eval.continuous_trialLen s _ t continuous_const continuous_const ?_
    (fun _ => continuous_const)
  intro Y j
  have k : Continuous (m.cut (X := Y)) := m.emb.continuous
  exact k.comp ((continuous_apply j).comp (continuous_apply Y))

end

public theorem IntrinsicTrials.proof [RankQuotients.{0}] [ChamberGrade] [EvalRank] :
    IntrinsicTrials := by
  intro C _ R S S' _ F G G' m m' v w w' h h' s s' _ _ e e' he V I X t x d a
  have hd : Dense (Set.univ.pi fun Y => Set.univ.pi fun _ : V Y =>
      {p | (F.bundle Y).Rational p}) :=
    dense_pi _ (fun _ _ => dense_pi _ fun _ _ => Bundle.dense _)
  refine congrFun (Continuous.ext_on hd (cont m s e t d a) (cont m' s' e' t d a) ?_) @x
  intro y hy
  have hy' {Y} (j : V Y) : (F.bundle Y).Rational (y Y j) :=
    hy Y (Set.mem_univ Y) j (Set.mem_univ j)
  refine (rat m h s e t d a @y hy').trans ((he _ ?_).trans (rat m' h' s' e' t d a @y hy').symm)
  exact (v.isLocal_reduce ..).of_monic (Sb.incl_monic _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint
