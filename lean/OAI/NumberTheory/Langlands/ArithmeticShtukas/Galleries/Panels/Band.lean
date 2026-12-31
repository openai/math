module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Panels
public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-!
# Comparison for window subplans

Limit band category embeds fully faithfully, image all subquotients
of windows. Canonical embedding: same representing sequences and
points on arrows coming from sequences. Thus using a larger plan for
also treating multiple/all window widths at once does not affect a
fixed width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Panels

open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {P : ULPlan U C} {N : Ac.{0}} (p : Panels P N)

instance [P.FiniteMass] : p.band.FiniteMass :=
  ⟨fun _ h => P.mass_ne_top (p.included _ h)⟩

lemma passes : p.band.Pass P (fun i => p.band.eval i) := by
  exact p.band.pass_reindex (show U.Reindex U from ⟨id, Filter.tendsto_id⟩)
    P (fun _ => rfl) p.included

variable [Serre.Available.{0}]

/-- Embedding by same component representatives. -/
def push : AF p.band.cat P.cat :=
  p.band.send P (fun i => p.band.eval i) p.passes

structure Transparent : Prop where
  objects (x : p.band.cat) (i : I) : (p.push x).rep i = x.rep i
  maps (x y : p.band.cat) (f : ∀ i, Mor (x.rep i) (y.rep i)) :
    p.push.map (p.band.map x y f) = P.map (p.push x) (p.push y) f
  subs (x : p.band.cat) (s : ∀ i, Sb (x.rep i)) :
    p.push.sub (p.band.sub x s) = P.sub (p.push x) s
  length (x : p.band.cat) : elen P.cat (p.push x) = elen p.band.cat x
  exact : p.push.Exact
  full : p.push.Full
  faithful : p.push.Faithful
  image (x : P.cat) :
    (∃ y : p.band.cat, Nonempty (IsoA (p.push y) x)) ↔
      ∃ X : N, Subq (p.glassObj X) x

theorem transparent : p.Transparent where
  objects _ _ := rfl
  maps := p.band.send_eval_map id P p.passes
  subs := p.band.send_eval_sub id P p.passes
  length := p.band.elen_send P _ p.passes
  exact := p.band.send_exact P _ p.passes
  faithful := p.band.send_faithful P _ p.passes
  full := by
    apply (p.band.send_faithful P _ p.passes).full_of_sub_surjective
    intro x S
    obtain ⟨s, hs⟩ := P.sub_surjective _ S
    exact ⟨p.band.sub x s, (p.band.send_eval_sub id P p.passes x s).trans hs⟩
  image x := by
    constructor
    · rintro ⟨y, ⟨e⟩⟩
      obtain ⟨X, hX⟩ := p.band.ok_rep y
      obtain ⟨z, a, b, ma, eb⟩ := p.subq (p.push y) X hX
      exact ⟨X, z, a, _, ma, eb.seq e.hom_epic⟩
    · rintro ⟨X, hX⟩
      obtain ⟨y, e, hy⟩ := p.lift_subq x X hX
      exact ⟨p.band.obj y.rep ⟨X,hy⟩, e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Panels
