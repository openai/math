module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Radio.RadioPlay

/-!
# The detector, mask and ordinary-token year conclusions
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
open LatticeModifications FundamentalCurve EN FieldSetup Supply _root_.Filter Compression

variable {F : Type} [Field F] [NumberField F]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
  [GenericKit.{0}] [VelocityKit.{0}]

variable {P : Pit S L R} {E : Set P.Mic} {gear : Gears} {t : Tuner}
variable [BT.AptAPI.{0}] [ThermalAPI] [ThermalNaturalAPI]

@[expose] public def Ample (gear : Gears) (E : Set P.Mic) : Prop :=
  ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] y,
    Speaker.Amplifies (d.outpost gear) d.scope y

public lemma Tuned.uniform (tuned : P.Tuned gear E t) (ample : Ample gear E)
    {Q : Micro → Prop} (hq : ∀ᶠ m in comap Micro.M atTop, Q m) :
    ∃ N D H, (∀ m : Micro, N ≤ m.M → Q m) ∧
    ∀ {W : WireSys B.R.N} [W.Complete] [W.Independent] {f}
      (r : Radio S (P.backdrop gear) W f),
      ∃ s : Speaker S (P.backdrop gear) W f t,
        s.token = r.token t H ∧
        ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] {y}
          {x : Mission W (d.outpost gear) d.scope y} {c}, r.Live x c N → s.Plays x c D := by
  obtain ⟨serve, hs, sponsor⟩ := tuned.sponsor
  obtain ⟨H, hH⟩ := tuned.const
  obtain ⟨N, hN⟩ := (atTop_basis.comap Micro.M).eventually_iff.mp (hq.and Micro.whispers)
  obtain ⟨D, s⟩ := sponsor N
  refine ⟨N, max N D, H, fun _ h => (hN.2 h).1, ?_⟩
  intro W _ _ f r
  obtain ⟨sp, eq, hsp⟩ := r.speaker s (fun _ h => (hN.2 h).2) H
  refine ⟨sp, eq, ?_⟩
  intro d hd _ y x c
  have v := tuned.valid d hd
  exact hsp (hs d hd) ⟨s.tuner (hs d hd), hH d hd, v.choir, v.vocal⟩ (ample d hd y)

variable [HaveTrajectory] [HaveLocale] [∀ p : Nat.Primes, Fr.DegreeAPI p.val]
  [ShellAPI] [IsEmpty S.clock.Aux]

public theorem play (law : S.RingLaw) (cert : P.Certified E)
    (tuned : P.Tuned gear E t) (ample : Ample gear E) :
    P.YearShow gear E t ∧ P.BriefShow gear E t := by
  constructor
  swap
  · obtain ⟨N, D, H, brief, speaker⟩ := tuned.uniform ample cert.laws.brief
    use D
    intro f b step W _ _ μ
    obtain ⟨r, live⟩ := cert.brief gear brief b step
    obtain ⟨sp, -, hsp⟩ := speaker (r.along μ)
    exact ⟨sp, fun d hd _ _ x c bet => hsp d hd (live μ d hd x c bet)⟩
  intro J _ _ _
  obtain ⟨N, D, H, direct, speaker⟩ := tuned.uniform ample (cert.laws.direct J)
  use D
  intro M f α ok still
  choose r live using cert.annual gear (fun d hd => (tuned.valid d hd).choir) direct law ok still
  have lobby {W : WireSys B.R.N} [W.Complete] [W.Independent]
      (μ : (L.prod (Option J)).Spec W) :
      ∃ c : Lobby S (P.backdrop gear) W f t, P.Serves E D M f α μ c ∧
        ∀ h w off, (c h).token w off = μ.sp ((r h).token t H w off) := by
    choose c eq hc using fun h => speaker ((r h).along μ)
    refine ⟨c, ?_, ?_⟩
    · intro d hd _ _ _ _ _ meets ready h write A
      exact hc h d hd (live h write μ d hd meets ready A)
    · intro h w off
      rw [eq, (r h).sp_token]
  obtain ⟨c, serve, tok⟩ := lobby (.id _)
  refine ⟨c, serve, ?_⟩
  intro W _ _ μ
  obtain ⟨c', serve', tok'⟩ := lobby μ
  refine ⟨c', fun h w off => ?_, serve'⟩
  rw [tok, tok', WireSys.Spec.id_sp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
