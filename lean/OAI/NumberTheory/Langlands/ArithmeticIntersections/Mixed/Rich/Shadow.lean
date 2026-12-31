module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallHull

/-!
# A precise diagram realization principle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich
open Arith
open scoped Ac

/-- Request an isomorphism or naturality condition (identifying a
returned diagram with the old one). Compatible with additional
requests; the return chooses comparison components simultaneously. -/
inductive Pin (R : Arith) where
  | isoC (X : R.C)
  | isoG (X : R.G)
  | naturalC {X Y : R.C} (f : Mor X Y)
  | naturalG {X Y : R.G} (f : Mor X Y)
  | mulC (X Y : R.C)
  | mulG (X Y : R.G)
  | unitC
  | unitG
  | fiber (X : R.C)

variable {R S : Arith}

def pinned {m : Map R S} (r : Return m) : Pin R → Prop
  | .isoC X => (r.backC X).IsIso
  | .naturalC (X := X) (Y := Y) f =>
    r.c.map (m.c.map f) ≫ₐ r.backC Y = r.backC X ≫ₐ f
  | .mulC X Y => (r.tc.mul _ _).hom ≫ₐ r.c.map (m.tc.mul X Y).hom ≫ₐ
    r.backC _ = r.backC X ⊗ₐ r.backC Y
  | .unitC => r.tc.unit.hom ≫ₐ r.c.map m.tc.unit.hom ≫ₐ r.backC _ = aid _
  | .isoG X => (r.backG X).IsIso
  | .naturalG (X := X) (Y := Y) f =>
    r.g.map (m.g.map f) ≫ₐ r.backG Y = r.backG X ≫ₐ f
  | .mulG X Y => (r.tg.mul _ _).hom ≫ₐ r.g.map (m.tg.mul X Y).hom ≫ₐ
    r.backG _ = r.backG X ⊗ₐ r.backG Y
  | .unitG => r.tg.unit.hom ≫ₐ r.g.map m.tg.unit.hom ≫ₐ r.backG _ = aid _
  | .fiber X => (r.fiber.app _).hom ≫ₐ r.g.map (m.fiber.app X).hom ≫ₐ
    r.backG _ = R.η.map (r.backC X)

/-- Every countable amount of token data over the old arithmetic is realized
back in that arithmetic, over countably many parameters (up to coherent
isomorphism). Specifically one even obtains the realization as a strong map
on a subarithmetic containing the **entire** old arithmetic as well as the
tokens in question. This also makes clear what happens to diagram relations
(supplied via the maps themselves, not quantifying over syntax for them).
The token embedding to S is injective; coherence of the two maps out of R
is encoded on tokens as well. -/
def Casts (f : Map R S) : Prop :=
  ∀ (request : ℕ → S.Token) (pins : ℕ → Pin R),
    ∃ (T : Arith) (g : Map R T) (h : Map T S) (r : Return g),
      Full T ∧ Trimmed T ∧ h.Strong ∧ g.Strong ∧ Function.Injective h.token ∧
      (∀ t, h.token (g.token t) = f.token t) ∧
      (∀ n, request n ∈ Set.range h.token) ∧ (∀ n, pinned r (pins n))

open Filter Cardinal
private theorem eventually_pinned {Λ} {m : Map R S} (w : ReturnFilter m Λ) (p : Pin R) :
    ∀ᶠ r in w.l, pinned r p := by
  cases p with
  | isoC => exact w.isoC _
  | isoG => exact w.isoG _
  | naturalC => exact w.naturalC _
  | naturalG => exact w.naturalG _
  | mulC => exact w.mulC ..
  | mulG => exact w.mulG ..
  | unitC => exact w.unitC
  | unitG => exact w.unitG
  | fiber => exact w.fiber _

theorem casts [HullAPI] [Full S] [Trimmed S] {Λ} (ec : R.EC Λ)
    {f : Map R S} (hf : f.Strong) : Casts f := by
  intro request pins
  have := SmallHull.neBot S ec.large
  have eh := SmallHull.eventually_forall'
    (by simp : #ℕ ≤ max Λ ℵ₀)
    (fun n => SmallHull.eventually_token Λ (request n))
  obtain ⟨h,hits,g,hg,ht⟩ :=
    (eh.and (SmallHull.eventually_lift_tokens ec.size f hf)).exists
  obtain ⟨w⟩ := ec.returns g hg h.trimmed h.size
  have e : #ℕ < Λ.ord.cof := by
    simpa using aleph0_lt_continuum.trans ec.large.cof_gt
  obtain ⟨r,hr⟩ := ((eventually_cardinal_forall e).mpr
    (fun n => eventually_pinned w (pins n))).exists
  exact ⟨_,_,_,_,h.full,h.trimmed,h.strong,hg,h.inj,ht,hits,hr⟩

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
