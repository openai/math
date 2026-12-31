module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Slip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Show
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Bolt
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ListenUL
import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Far crossing existence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open LatticeModifications FundamentalCurve FieldSetup _root_.Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {K : LabelKit} {L : T.Lock} {R : RateAtlas K} {P : Pit g.setup L R}
  {gear : Gears} {I : Type} {U : UFrame I}

variable [GenericKit.{0}] [T.ProductLaws]

open WireSys

omit [GenericKit] in
private lemma late_escapes : Lags.Escapes Night (fun i (_ : Unit) => i) :=
  ⟨fun _ => tendsto_id'.mpr night_late,
    fun _ _ h => (h rfl).elim⟩

lemma bolt_lags (d : P.Mic) (b : Bolt L) (k : ℤ) :
    d.r.Lags 1 (fun _ : Unit => k) (b.cast d.r.F d.r.still k) := by
  intro j X x
  change d.r.still ((b.pin _).sp _) = _
  cases j with
  | none => rw [b.none_eq]; simp [Recording.turn]
  | some _ => rw [b.some_eq]; simp [Recording.turn]

lemma exists_slip [RankQuotients.{0}] [T.SecantLaws]
    (d : P.Mic) [Subsingleton (Eval d.C)]
    (b : Bolt L) (e : T.unary.Emb (d.outpost gear).sys)
    (he : ∀ {Y} (x : L.unary.pred Y), e (L.unarySub.incl x) = d.r.still x) :
    ∃ s : Slip (L.prod (Option Unit)) (d.outpost gear),
      s.Aligns b.tie e ∧ s.sight = b.cast d.r.F d.r.still := by
  obtain ⟨D,⟨Q⟩⟩ := (bdd_const Night (d.outpost gear).sys).exists_ul
  obtain ⟨f,_,a⟩ := d.r.lags_UL 1 late_escapes Q
  refine ⟨⟨b.cast d.r.F d.r.still, .into Q f⟩,?_,rfl⟩
  exact ⟨Junction.valid_into Q f,
    fun x => (a _ (bolt_lags d b) x).symm,b.cast_zero _ _ _ he⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
