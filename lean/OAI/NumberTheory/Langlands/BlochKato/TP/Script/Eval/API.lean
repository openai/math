module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
public import OAI.NumberTheory.Langlands.Base.StageCat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.GD
public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.SbSize
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Realized

/-!
# Arithmetic stage for Script

A rising family with elliptic pigments satisfying GD and the unary
and paired laws.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
variable [Division] [TorsionData] {B : Base} [B.Valid] {T : Tower B} {d : Type} [Fintype d]
variable [SecondCountableTopology T.K] [Stabilizers T.K] [HasContact T.K]

variable {I : Type}

structure Outfit (R : Rates T.K) (χ : Chime T.K d)
    (U : UFrame I) (D : I → Desire T) (y : ∀ i, Deck (D i).q)
    (γ : ∀ i, ℕ → Pigment (d → GaussRat) ((D i).raw (y i)).Y) : Prop where
  ci : U.CI
  rises : Desire.Rises U.f D
  width (i) : (y i).w = Pole.width (D i).M
  length (i) : (y i).L = 1 / 50
  pigment (j : ℕ) : Raw.PigmentLaw (C := fun _ => B.stageCat.cat) U.f
    Poles.width χ.weight (fun i => (D i).raw (y i)) (fun i => γ i j)
  gd : GD (C := fun _ => B.stageCat.cat) U (fun i => (D i).raw (y i)) γ
  mixed (ℓ : Bool ↪ ℕ) :
    let A := fun i => (D i).raw (y i)
    R.catalog.RawMixed (R.mix χ) U.f (fun _ => Spike.sbSize)
      (fun i f p => {x | x ∈ (y i).J (y i) f ⊓ (Raw.layout A .pair i).w (Pole.large ∘ p)})
      (fun i k l p => {x | bipro.tuple x ∈ (Raw.palette A γ .pair ℓ i k).clip l
        ((Raw.layout A .pair i).w (Pole.large ∘ p))})

def API : Prop :=
  ∀ [PriorAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [Stabilizers T.K] [HasContact T.K]
    {R : Rates T.K} [R.Valid], TicketBook R →
  ∀ {d : Type} [Fintype d] (χ : Chime T.K d), χ.Realized T → χ.Sound →
    ∃ (I : Type) (U : UFrame I), ∃ D y γ, Outfit R χ U D y γ

lemma Outfit.reindex
    {R : Rates T.K} {χ : Chime T.K d} {U : UFrame I}
    {D : I → Desire T} {y γ} (h : Outfit R χ U D y γ)
    {I' : Type} {U' : UFrame I'} (r : U'.Reindex U) :
    Outfit R χ U' (fun i => D (r i)) (fun i => y (r i)) (fun i => γ (r i)) where
  ci := by let := h.ci; exact r.ci
  rises := h.rises.comp r.tendsto
  width i := h.width _
  length i := h.length _
  pigment j := {
    rank p l hl := ((h.pigment j).rank p l hl).comp r.tendsto
    trace _ _ hl ha := r.tendsto.eventually ((h.pigment j).trace _ _ hl ha)
    detect _ hl := r.tendsto.eventually ((h.pigment j).detect _ hl)
    vanish _ hl := r.tendsto.eventually ((h.pigment j).vanish _ hl)
    hit _ _ hl ha := r.tendsto.eventually ((h.pigment j).hit _ _ hl ha)
  }
  gd m ℓ _ _ _ _ a ha p u ε he := r.tendsto.eventually (h.gd m ℓ a ha p u ε he)
  mixed ℓ := fun ht => r.tendsto.eventually (h.mixed ℓ ht)

omit [Division] [TorsionData] [Stabilizers T.K] [HasContact T.K] in
lemma deckLengths [T.Valid] [MasterAPI] {q : LieQuotient T.K} (x : Deck q) :
    AllLengths B.R.G where
  exists_len r hr := ⟨_, (Sb.rk_top (x.resize r).space).symm.trans ((x.resize r).top_rk hr)⟩

lemma Outfit.allLengths [T.Valid] [MasterAPI]
    {R : Rates T.K} {χ : Chime T.K d} {U : UFrame I}
    {D : I → Desire T} {y γ} (_ : Outfit R χ U D y γ) :
    AllLengths B.R.G :=
  deckLengths (y U.nonempty.some)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
