module

public import OAI.NumberTheory.Langlands.LatticeModifications.MaxThrough
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YearLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented

/-!
# Mixed year play in subsystems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve EN FieldSetup Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
  [GenericKit.{0}] [VelocityKit.{0}]
variable (P : Pit S L R)
  {W : WireSys B.R.N} [W.Complete]

def Reinforcement (gear : Gears) (E : Set P.Mic) (t : Tuner)
    (i : W.Emb L.unary) : Prop :=
  ∃ D : ℝ, ∀ {f} (pool : ∀ b : S.clock.Summand, Trigger S f → S.Viol (S.Idx b)),
    (∀ b τ, (pool b τ).Step) →
    ∃ s : Speaker S (P.backdrop gear) W f t,
      ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] {y}
        (x : Mission L.unary (d.outpost gear) d.scope y) (c : x.Seat f),
      x.Valid →
      (∀ {X} (q : L.unary.pred X), x.crossing.rel q (fun _ => d.r.still.app q)) →
      (∀ b τ, ∀ᶠ j in x.U.f, (pool b τ).Reads d.scope (τ.path (c j) b)) →
        s.Plays (x.through i) c D

def Reception (gear : Gears) (E : Set P.Mic) (t : Tuner)
    (i : W.Emb (L.prod (Option Unit))) : Prop :=
  ∃ D : ℝ, ∀ {M : S.Maple Unit} {f} {α}, M.OK → M.Still f α →
    ∀ (pool : ∀ b : S.clock.Aux, Trigger S f → S.Viol (S.Idx (some b))),
    (∀ b τ, (pool b τ).Step) →
    ∃ c : Lobby S (P.backdrop gear) W f t,
      ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] {I : Type}
        {r : d.scope.Rigging Unit I} {k : I}
        {x : Mission (L.prod (Option Unit)) (d.outpost gear) d.scope (fun _ => r.nest.shape)},
        d.Meets (.id _) M f α r k x → ∀ (hr : r.nest.Ready) h, S.Writable P.ban h →
        ∀ (seat : x.Seat f) (A : Tori.Stave S.aux ℤ),
        (∀ τ : Trigger S f, ∀ᶠ j in x.U.f,
          τ.path (seat j) none = τ.path (x.center hr (r.label M k h) A j) none) →
        (∀ b τ, ∀ᶠ j in x.U.f, (pool b τ).Reads d.scope (τ.path (seat j) (some b))) →
          (c h).Plays (x.through i) seat D

/-! Recording hypotheses for the Year.Max statements. -/

variable (G : Subgroup T.K)

abbrev CoversUnary (i : W.Emb L.unary) : Prop :=
  ∀ {X} (x : L.unary.Flag X), fixed G x → ∃ q, i.flag q = x

abbrev CoversAxes (i : W.Emb (L.prod (Option Unit))) : Prop :=
  ∀ {X} (x : (L.prod (Option Unit)).Flag X), fixedAxes G x → ∃ q, i.flag q = x

abbrev CoversLow {V : WireSys B.R.N} [V.Complete] (i : W.Emb V) (axis : L.unary.Emb V) : Prop :=
  ∀ {X} (x : L.unary.Flag X), fixed G x → ∃ q, i.flag q = axis.flag x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
