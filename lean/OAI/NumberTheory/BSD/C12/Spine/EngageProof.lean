module

public import OAI.NumberTheory.BSD.C12.Spine.Engage
public import OAI.NumberTheory.BSD.C12.Spine.Seed
public import OAI.NumberTheory.BSD.C08.Scale.API
public import OAI.NumberTheory.BSD.Central.UltraSplit.Rules
public import OAI.NumberTheory.BSD.C08.Split.UltraSplitGap
public import OAI.NumberTheory.BSD.C07.Persist
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
import OAI.NumberTheory.BSD.Central.Arith.Diag
import OAI.NumberTheory.BSD.C03.Strong.HN

/-!
Preparing the two-step plot and all compatibility. Includes
transporting concentrated-slope code spectators along the plot.
-/

namespace OAI.NumberTheory.BSD.C12

open HeckeWeil.AR

variable {G : PhaseGroup}

/-- Code in a neutral object, nearly full, concentrated near slope −1. -/
private def Filled (D : Deck G) (ε : ℝ) (p : D.A.N.Obj) : Prop :=
  ∃ U : (D.A.nb p).Cut,
    D.Code (D.A.nb p) U ∧ p.vol - len U ≤ ε ∧
    (((D.A.nb p).D.lawOn U).shift 1).absMean ≤ ε

private theorem Filled.map {D D' : Deck G} {ε : ℝ} {p} (h : Filled D ε p)
    (e : D.Ext D') : Filled D' ε (e.F.N.obj p) := by
  let l := e.F.nbLink (e.F.N.root p)
  obtain ⟨U, hu, hv, hm⟩ := h
  refine ⟨_, e.code l hu, ?_, ?_⟩
  · rwa [l.fiber.len_cut, e.F.N.vol_obj]
  · have he := l.lawBetween_eq (D.A.nb p).good_bot (bot_le (a := U))
    rw [l.fiber.cut_bot, Degree.lawBetween_bot, Degree.lawBetween_bot] at he
    rwa [he]

private theorem canPad_aux {D P : Deck G} (t : D.Plot P)
    (h : ∀ ε, 0 < ε → ∃ p : D.A.N.Obj, p.vol = 1 ∧ Filled D ε p) :
    C11.CanPad t.story := by
  intro ε hε
  obtain ⟨p, hp, hf⟩ := h ε hε
  exact ⟨p, _, ⟨t.story.old.root p⟩, show |p.vol - 1| ≤ ε by simpa [hp] using hε.le,
    (hf.map t.e).map t.z⟩

private theorem canPad [ScaleAPI] {A : AC} [A.Tensor] [A.Ambient] [A.Scalable]
    {k : A.KLin Kalg} {v : A.Place} {hv : v.n = 1}
    {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {R : Rot V G} {hr : R.IsLawful} [R.Rich]
    {P : Deck G} (t : (R.deck k v hv hr).Plot P) :
    C11.CanPad t.story := by
  obtain ⟨C, hC, hp, h⟩ := R.exists_aux
  apply canPad_aux
  intro ε hε
  obtain ⟨U, hu, hU, hm⟩ := h 1 zero_lt_one ε hε
  have ha : (C.nobj hC).vol - len U ≤ ε := by
    change C.rank - len U ≤ ε
    rw [hp]
    exact hU.le
  exact ⟨C.nobj hC, hp, U, hu, ha, hm.le⟩

open Filter RankCircuits.EC
variable [RFClosed] [CoreAPI] [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]

/-- A persistence link gives an extension of decks along the same functor. -/
@[implicit_reducible] private noncomputable def deckExt {S A : ArithSys} {E : Geo}
    {p : C07.Payload S E G} {q : C07.Payload A E G}
    {h : p.r.IsLawful} {h' : q.r.IsLawful} {e : S.Ext A}
    (l : C07.Payload.Link e p q) :
    (p.deck h).Ext (q.deck h') where
  F := e.F
  linear := e.linear
  place := e.rat none
  code b _ hx := by
    change p.r.Code _ _ at hx
    change q.r.Code _ _
    rw [l.r]
    exact hx.persist (e.persists_eMap _) b
  tr b _ hx z := by
    have := p.eqDist
    change p.r.Code _ _ at hx
    change q.r.tr _ _ _ = _
    rw [l.r]
    exact hx.core.persist_tr (e.persists_eMap _) b z

public theorem engage [Seed] [Deck.Rotation] [C07.Persist] [ScaleAPI]
    [C08.Split.UltraSplitGap] [UltraSplitRules]
    [ArithSys.Build] [AC.TestsWith.Transfer] : Engage where
  plot {S} _ _ p h ht := fun K => fun hK => by
    obtain ⟨B, _, _, e, hs⟩ := C08.Split.UltraSplitGap.exists_ultraSplit S K hK
    obtain ⟨S', P, hP⟩ := ArithSys.exists_limit (hyperfilter ℕ) (fun _ => B)
    obtain ⟨q, ⟨l⟩⟩ := C07.Persist.step p e
    obtain ⟨p', ⟨l'⟩⟩ := C07.Persist.step q P.diagId
    have := p.rich
    have := q.rich
    have := p'.rich
    let t : (p.deck h).Plot (p'.deck p'.r.isLawful) := {
      B := q.deck q.r.isLawful
      e := deckExt l
      z := deckExt l'
      tr := P.F
      linear := P.linear
      diag := P.diagIdAccompanies }
    exact ⟨_, _, _, t, (ht.map e).map P.diagId, hs.post P.diagId.F.N, canPad t⟩

end OAI.NumberTheory.BSD.C12
