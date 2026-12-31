module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Show

/-!
# Brief show

Batten-seeded variant of the CM year theorem. One speaker
serves every static mission (no lag specialization required)
that reads the given plan through a system over the root.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve EN FieldSetup Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable {P : Pit S L R} [GenericKit.{0}] [T.ProductLaws]

structure Mic.Bets (d : P.Mic) [Subsingleton (Eval d.C)] {gear : Gears}
    {W : WireSys B.R.N} (μ : L.unary.Spec W)
    {f : Face} (b : Trigger S f → S.Batten)
    {y} (x : Mission W (d.outpost gear) d.scope y) (c : x.Seat f) : Prop where
  valid : x.Valid
  still {N} (q : L.unary.pred N) : x.crossing.rel (μ.sp q) (fun _ => d.r.still.app q)
  reads (r) : ∀ᶠ j in x.U.f, (b r).Reads d.scope (r.path (c j) none)

def BriefShow (P : Pit S L R) [VelocityKit.{0}] (gear : Gears) (E : Set P.Mic) (t : Tuner) : Prop :=
  ∃ D : ℝ, ∀ f (b : Trigger S f → S.Batten), (∀ r, (b r).Step) →
    ∀ {W : WireSys B.R.N} [W.Complete] [W.Independent] (μ : L.unary.Spec W),
    ∃ s : Speaker S (P.backdrop gear) W f t,
      ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] {y}
        (x : Mission W (d.outpost gear) d.scope y) (c : x.Seat f),
        d.Bets μ b x c → s.Plays x c D

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
