module

public import OAI.NumberTheory.BSD.MRP.StencilLaw
public import OAI.NumberTheory.BSD.MRP.ApproxDefs
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.MRP.Join

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj

namespace OAI.NumberTheory.BSD.MRP

namespace Record

variable {ι Ω : Type}

instance [Finite ι] [Finite Ω] : Fintype (Record ι Ω) :=
  Fintype.ofFinite _

instance (r : Record ι Ω) (π : Equiv.Perm ι) : Decidable (r.Compat π) :=
  Classical.propDecidable _

end Record

namespace Bank

variable {C : Stage} [C.Tensor] {ι Ω : Type} {B : Bank C ι}

/-- Local filtrations, one per possible pair. -/
abbrev Spans (B : Bank C ι) (Ω : Type) :=
  ∀ i j, SpanFil (B.pair i j) Ω

namespace Spans

variable (D : B.Spans Ω)

/-- The local hypotheses (exact part). -/
structure Valid [C.Full] [Preorder Ω] : Prop where
  valid : ∀ i j, (D i j).Valid
  chain : ∀ i j, (D i j).Chain

/-- The prefixes. -/
def prefixCut (k : Ω) : B.Cut :=
  fun i j => ((D i j).incl k).range

variable [Finite ι]

/-- Matched product for a single sector. -/
@[implicit_reducible]
def matched (π : Equiv.Perm ι) :
    SpanFil B.obj {r : Record ι Ω // r.Compat π} where
  pre r := tensor fun i => (D i (π i)).pre (r.val.left i)
  layer r := tensor fun i => (D i (π i)).layer (r.val.left i)
  incl r := (B.join π).hom ∘ₒ Hom.tensor (fun i => (D i (π i)).incl (r.val.left i))
  proj r := Hom.tensor fun i => (D i (π i)).proj (r.val.left i)

variable {S : Type} (X : S → C.Obj) (π : S → Equiv.Perm ι)

/-- Sector-dependent stencil. -/
@[implicit_reducible]
def stencil : Stencil B.obj (fun (r : Record ι Ω) s => r.Compat (π s)) where
  sector s := D.matched (π s)

lemma sources_eq (r : Record ι Ω) (a : r.Compatible π) :
    (D.stencil π).sources X r a =
      X a ⊗ₒ tensor (fun i => (D i (π a i)).pre (r.left i)) :=
  rfl

lemma lanes_eq (r : Record ι Ω) (a : r.Compatible π) :
    (D.stencil π).lanes X r a =
      X a ⊗ₒ tensor (fun i => (D i (π a i)).layer (r.left i)) :=
  rfl

variable [Finite S]

/-- Overall record filtration, presented by spans. -/
abbrev record : SpanFil (C.pi X ⊗ₒ B.obj) (Record ι Ω) :=
  (D.stencil π).span X

lemma record_pre (r : Record ι Ω) :
    (D.record X π).pre r = C.pi ((D.stencil π).sources X r) :=
  rfl

lemma record_layer (r : Record ι Ω) :
    (D.record X π).layer r = C.pi ((D.stencil π).lanes X r) :=
  rfl

lemma record_incl [DecidableEq S] (r : Record ι Ω) :
    (D.record X π).incl r =
      Hom.descPi (fun a : r.Compatible π =>
        single X a.val ⊗ₕ ((B.join (π a)).hom ∘ₒ
          Hom.tensor (fun i => (D i (π a i)).incl (r.left i)))) :=
  (D.stencil π).span_incl X r

lemma record_proj (r : Record ι Ω) :
    (D.record X π).proj r =
      Hom.piMap (fun a : r.Compatible π =>
        (X a).id ⊗ₕ Hom.tensor (fun i => (D i (π a i)).proj (r.left i))) :=
  rfl

end Spans
end Bank

open HeckeWeil.AR

/-- Preservation under recording.

In the quantitative part, the parameters are uniform in all data except
the finite set of outcomes. Given target accuracy `ε` one gets required
pair approximation accuracy `δ`. Once a bound on the *size* of those
approximations is given, one gets the admissible threshold `σ` for the
bit-permutation cost.

The scale unit is `w` (e.g. a constant times √n). Thus a bounded shift `L`
in the units `w/√card`, and bit cost small in the units of squared scale
times volume, give error small in the units of `w`.
-/
class Recording : Prop where
  valid {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
      {ι Ω S : Type} [Fintype ι] [Fintype Ω] [LinearOrder Ω] [Fintype S]
      {B : Bank C ι} {D : B.Spans Ω}
      (hD : D.Valid) (π : S → Equiv.Perm ι) :
    (D.stencil π).Valid
  estimate (Ω : Type) [Fintype Ω] [LinearOrder Ω] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, δ > 0 ∧ ∀ m : ℕ, ∃ σ : ℝ, σ > 0 ∧
      ∀ {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
        [C.Rational] [Catalyst C]
        {ι S : Type} [Fintype ι] [Fintype S]
        {B : Bank C ι} {D : B.Spans Ω} {X : S → C.Obj}
        {π : S → Equiv.Perm ι} {F : (C.pi X).Flt} {L w : ℝ},
        D.Valid →
        (∀ k, Approximates B.left B.right (D.prefixCut k) m δ) →
        0 < (C.pi X).vol →
        0 < L → 0 < w → L * Real.sqrt (Fintype.card ι) ≤ w →
        (∀ i j t, (maskHom X {s | π s i = j}).map (cut F t) ≤ cut F (t - L)) →
        permCost π F ≤ σ ^ 2 * w ^ 2 * (C.pi X).vol →
        (D.stencil π).Bounds F (ε * w)

end OAI.NumberTheory.BSD.MRP
