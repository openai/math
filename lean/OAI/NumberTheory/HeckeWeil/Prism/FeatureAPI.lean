module

public import OAI.NumberTheory.HeckeWeil.Prism.Feature

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

variable {S A K : Type} [Field K]

/-- Valuation (in price units). Real representative, for nonzero coefficients only. -/
def shade (T : Tariff K) (x : K) : ℝ := -T.lam * Real.log (T.abv x)

/-- Lift a WithBot price. -/
def costEmb (x : WithBot ℝ) : EReal := WithBot.recBotCoe ⊥ (fun r => (r : EReal)) x

/-- Restricting to matched support. -/
structure MatchFeatures [Zero A] (F G : Feature S A)
    {I : Type} (f : I → F.X) (g : I → G.X) : Prop where
  rel : ∀ a i j, F.v.rel a (f i) (f j) ↔ G.v.rel a (g i) (g j)
  fst : ∀ x, F.val x ≠ 0 → x ∈ Set.range f
  snd : ∀ x, G.val x ≠ 0 → x ∈ Set.range g
  val : ∀ i, F.val (f i) = G.val (g i)
  s : ∀ i, F.val (f i) ≠ 0 → F.s (f i) = G.s (g i)

/-- Site-local partial map push, weighted at one site.

The surviving inputs are indexed via `f`. They must be selected by
a box (only considered on nonzero words). Each surviving input x
is deterministically routed to a single output g, with coefficient
c computable on *surviving inputs* at site a. May take a box
containing zero-words not covered by f. -/
structure Routes (T : Tariff K) [AddCommGroup A] [Module K A] (F G : Feature S A)
    (fee : ℝ) {I : Type} (f : I → F.X) (g : I → G.X) (a : S) (c : I → K) : Prop where
  inj : Function.Injective f
  box : ∀ x, F.val x ≠ 0 → (∀ b, ∃ i, F.v.rel b x (f i)) → x ∈ Set.range f
  send : ∀ ⦃b i j⦄, F.v.rel b (f i) (f j) → G.v.rel b (g i) (g j)
  has : ∀ ⦃i j⦄, F.v.rel a (f i) (f j) → c i = c j
  fin : ∀ y, {i | g i = y ∧ c i ≠ 0 ∧ F.val (f i) ≠ 0}.Finite
  eqn : ∀ y, G.val y = ∑ᶠ i : {i // g i = y}, c i.val • F.val (f i.val)
  le : ∀ i, c i ≠ 0 → F.val (f i) ≠ 0 →
    G.s (g i) ≤ F.s (f i) + shade T (c i) + fee

namespace Feature

/-- Restrict values to weight zero. -/
@[reducible] def face [Zero A] (F : Feature S A) (w : F.X → ℝ) :=
  F.set fun x => if w x = 0 then F.val x else 0

/-- Replace scores. -/
@[reducible] def rescore (F : Feature S A) (s : F.X → ℝ) (h : F.v.Score s) :=
  { F with s := s, hs := h }

end Feature

/-- Sale laws. -/
class SaleRules {T : Tariff K} (P : Price Site T) : Prop where
  sale_finite (F : Feat K) [Finite F.X] :
    sale P F = costEmb (F.score P)
  sale_bot (F : Feat K) : sale P F = ⊥ ↔ F.val = 0
  sale_one : sale P 1 = 0
  sale_shift (F : Feat K) (r : ℝ) : sale P (F.shift r) = sale P F + r
  sale_mul (F G : Feat K) : sale P (F * G) = sale P F + sale P G
  sale_prod {I : Type} [Fintype I] (F : I → Feat K) :
    sale P (Feature.prod F) = ∑ i, sale P (F i)
  sale_atom {I : Type} (a : Site) (s : I → ℝ) (f : I → K) :
    sale P (.atom a s f) = ⨆ i : {i // f i ≠ 0}, ((s i.val - shade T (f i.val) : ℝ) : EReal)
  sale_match {F G : Feat K} {I : Type} (f : I → F.X) (g : I → G.X)
      (h : MatchFeatures F G f g) : sale P F = sale P G
  sale_push {F G : Feat K} {I : Type} {f : I → F.X} {g : I → G.X} {a : Site}
      {c : I → K} {fee : ℝ} (h : Routes T F G fee f g a c) :
    sale P G ≤ sale P F + fee
  sale_face {F : Feat K} {w : F.X → ℝ} (hw : F.v.Score w)
      (hn : ∀ x, F.val x ≠ 0 → 0 ≤ w x) :
    sale P (F.face w) ≤ sale P F
  sale_cut {F : Feat K} {t : Set F.X} (h : Box F.v t) :
    sale P (F.cut t) ≤ sale P F
  sale_sum_le {F : Feat K} {I : Type} [Fintype I] {u : Finset Site}
      (hu : u.Nonempty) (supp : F.v.supp ⊆ (u : Set Site)) (a : I → F.X → K) :
    sale P (F.set (∑ i, a i)) ≤
      (⨆ i, sale P (F.set (a i))) + (width u * Real.log (Nat.card I) : ℝ)
  sale_chord {S : Type} (F : Feature S K) {s t : F.X → ℝ} (hs : F.v.Score s) (ht : F.v.Score t)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (e : ∀ x, F.s x = a * s x + b * t x) (f g : S → Site) :
    sale P (F.move (fun x => a • f x + b • g x)) ≤
      a * sale P ((F.rescore s hs).move f) + b * sale P ((F.rescore t ht).move g)

export SaleRules (sale_finite sale_bot sale_one sale_shift sale_mul sale_prod sale_atom
  sale_match sale_push sale_face sale_cut sale_sum_le sale_chord)

/-- Sale laws globally. -/
class SaleAPI : Prop where
  rules {K : Type} [Field K] {T : Tariff K} [Quiet T] (P : Price Site T) : SaleRules P

attribute [instance] SaleAPI.rules

end OAI.NumberTheory.HeckeWeil.Prism
