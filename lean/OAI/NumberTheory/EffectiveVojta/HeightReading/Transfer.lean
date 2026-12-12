module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightTest
public import OAI.NumberTheory.EffectiveVojta.FinitePresentations
public import OAI.NumberTheory.EffectiveVojta.Geometry.HeightCosts
public import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuotationTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TupleTransfer

/-!
# Transferring height bounds

Transfer of the coordinate recipes and their realization promise
identify the local maxima with costs on generated line bundles.
Subtraction and descent from the proper lift give an adelic bound for
the specified line bundle at the external point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.HeightReading

open AlgebraicGeometry CategoryTheory
open ManySortedModel Geometry

universe u
variable {C : Type u} (F : Fam C)
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)]

/-- A test in a many-sorted model using internal lists and costs. -/
def Test (M : ManySortedModel C) {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]
    (r : M.ty (.quote Recipe)) (β : M.ty F) (xs : M.ty F.list) (h : M.R) : Prop :=
  ∃ vs, M.evalRecipe r β xs vs ∧ ∃ μ : M.Cost F, h = M.mean μ ∧
    ∀ v : M.Place F,
      (∀ z, M.lmem z vs → z ≠ 0 → M.logAbs z v ≤ μ v) ∧
      ∃ z, M.lmem z vs ∧ z ≠ 0 ∧ M.logAbs z v = μ v

/-- Unpack a successful reading into two tests, by transfer. -/
def unpack : Event fun M : ManySortedModel C =>
    ∀ (r s : M.ty (.quote Recipe)) (β : M.ty F) (xs : M.ty F.list) (h : M.R),
      M.heightReading (M.pair r s) β xs h →
      ∃ p n, Test M r β xs p ∧ Test M s β xs n ∧ h = p - n := by
  transfer
  exact fun _ _ _ _ _ _ hp => hp

/-- A test at coherent coordinates gives the price. -/
def test_price : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] {Y : Scheme.{0}} {G : Generator Y}
      {r : Recipe} {β : M.ty F} {xs : List (M.ty F)} {y : Y.pt (M.ty F)} {h : M.R},
      r.eval β xs ⊆ G.valueLists y →
      Test M (M.quote r) β (M.list xs) h → Price y G.L h := by
  event_upwards [Recipe.shadow F, mem_list F] with M heval hlist
  rintro _ _ Y G r β xs y h hval ⟨vs, he, μ, rfl, hμ⟩ L ⟨e⟩
  obtain ⟨ys, he', rfl⟩ := (heval _ _ _ _).mp he
  have hv := hval he'
  rw [G.valueLists_eq e] at hv
  obtain ⟨u, rfl⟩ := hv
  refine AdelicPrice.generated _ (G.generates e).reg (G.generates e).exists_isUnit
    u.val u.ne_zero μ fun v => ?_
  obtain ⟨hub, z, hz, hn, hmax⟩ := hμ v
  constructor
  · rw [hlist, List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact ⟨i, right_ne_zero_of_mul hn, hmax⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact hub _ ((hlist _ _).mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)) (mul_ne_zero u.ne_zero hi)

-- large code ValidCode instance
set_option synthInstance.maxSize 2000 in
/-- The price certificate for a reading from source patch coordinates, given
a geometric realization and a lift. -/
def shadow : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] {K : Type} [Field K] [Algebra K (M.ty F)]
      {Y X : Scheme.{0}} {π : X ⟶ Sp K} {L : X.Modules} {f : Y ⟶ X} [IsProper f]
      {a : Patch π} {α : K} {d : HeightCode} {P : Presentation (OAI.NumberTheory.Vojta.pb f L)},
      P.Realizes f a α d →
      ∀ (y : Y.pt (M.ty F)), π.pt (f.pt y) = Sp.pt (algebraMap K (M.ty F)) →
      (f.pt y).support ∈ a.U → ∀ {h : M.R},
      M.heightReading (M.quote d) (algebraMap K (M.ty F) α) (M.list (a.coord (f.pt y))) h →
      Price (f.pt y) L h := by
  event_upwards [unpack F, test_price F, quote_prod Recipe Recipe] with M split price pair
  rintro _ _ K _ _ Y X π L f _ a α ⟨r, s⟩ P hP y hy hx h hr
  rw [pair] at hr
  obtain ⟨p, n, hp, hn, rfl⟩ := split _ _ _ _ _ hr
  have pp : Price y P.pos.L p := price (hP.1 y hy hx).2 hp
  have pn : Price y P.neg.L n := price (hP.2 y hy hx).2 hn
  intro A hrep
  exact Price.descend f (Price.cancel pp pn P.neg.line P.presents) hrep

end OAI.NumberTheory.EffectiveVojta.HeightReading
