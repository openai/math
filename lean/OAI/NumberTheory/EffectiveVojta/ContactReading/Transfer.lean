module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ContactTest
public import OAI.NumberTheory.EffectiveVojta.Contact.CountingFunction
public import OAI.NumberTheory.EffectiveVojta.Geometry.GenericPointInequality
public import OAI.NumberTheory.EffectiveVojta.FinitePresentations
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TupleTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuotationTransfer

/-!
# Transferring contact costs

Transfer of the formula for `ContactReading` gives an internal cost
bound. For quoted data and a tuple of externally finite length, the
external contact test implies the internal condition. If an extension
to the valuation ring specializes into the divisor, the test succeeds.
These implications give `Geometry.ContactCost` at the external point.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.EffectiveVojta.ContactReading

open ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C}
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]

namespace Internal

-- Partial application of the multiplication symbol.
def times (a : M.ty F) : M.ty (F ⟶ₛ F) :=
  M.fn (F ⟶ₛ F ⟶ₛ F) (tag% "mul") (fun c (x y : F c) => x * y) a

def Adjust (proj : M.ty (.quote Bool)) (ys zs : M.ty F.list) : Prop :=
  (proj = M.boolTrue → ∃ a : M.ty F, a ≠ 0 ∧ zs = M.lmap (times a) ys ∧ M.lmem 1 zs) ∧
  (proj ≠ M.boolTrue → zs = ys)

abbrev Piece := Recipe × List Poly

variable (v : M.Place F)

def Whole (x : M.ty F) : Prop := v.value x ≤ 1

def UnitAt (x : M.ty F) : Prop := x ≠ 0 ∧ Whole v x ∧ Whole v x⁻¹

def Integral (ys : M.ty F.list) : Prop := ∀ y, M.lmem y ys → Whole v y

def Check (proj : M.ty (.quote Bool)) (β : M.ty F) (zs : M.ty F.list)
    (b : M.ty (.quote Poly)) : Prop :=
  ∀ y : M.ty F, y = M.evalPoly b β zs →
    (Whole v y ∧ ¬ UnitAt v y) ∧
    (proj = M.boolTrue → y ≠ 0 →
      ∃ ws : M.ty F.list,
        M.llength ws = M.llength zs ∧ Integral v ws ∧ UnitAt v (M.evalPoly b β ws))

def Test (gs : M.ty (.quote (List Coeff))) (proj : M.ty (.quote Bool))
    (ps : M.ty (.quote (List Piece))) (β : M.ty F) (xs : M.ty F.list) : Prop :=
  (∀ g : M.ty (.quote Coeff), M.lmem g gs → ∀ y : M.ty F, y = M.evalCoeff g β →
    y = 0 ∨ UnitAt v y) ∧
  ∃ (r : M.ty (.quote Recipe)) (bs : M.ty (.quote (List Poly))),
    M.lmem (M.pair r bs) ps ∧
    ∃ ys : M.ty F.list, M.evalRecipe r β xs ys ∧
      ∃ zs, Adjust proj ys zs ∧ Integral v zs ∧
        ∀ b, M.lmem b bs → Check v proj β zs b

variable (F)

def cost : Event fun M : ManySortedModel C =>
    ∀ gs proj ps (β : M.ty F) xs h,
      M.contactReading (M.pair gs (M.pair proj ps)) β xs h →
        ∃ c : M.Cost F, h = M.mean c ∧ 0 ≤ c ∧
          ∀ v : M.Place F, Test v gs proj ps β xs → v.step ≤ c v := by
  transfer
  rintro _ gs proj ps β xs h ⟨c, rfl, hc, hpay⟩
  refine ⟨c, rfl, hc, ?_⟩
  rintro v ⟨pass, r, bs, hp, ys, hy, zs, ha, hz, hb⟩
  apply hpay
  refine ⟨fun g hg => pass g hg _ rfl,
    (r, bs), hp, ys, hy, zs, ?_, hz, fun b h => hb b h _ rfl⟩
  change ContactCode.Adjust proj ys zs
  unfold ContactCode.Adjust
  split
  · exact ha.1 ‹_›
  · exact ha.2 ‹_›

def bool : Event fun M : ManySortedModel C =>
    ∀ b : Bool, M.quote b = M.boolTrue ↔ b = true := by
  event_upwards [quote_true, quote_false,
    show Event (fun M : ManySortedModel C => M.boolFalse ≠ M.boolTrue) by transfer; simp]
    with M ht hf hne
  rintro (_ | _) <;> simp [ht, hf, hne]

def adjust : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] {proj : Bool} {ys zs : List (M.ty F)},
      ContactCode.Adjust proj ys zs → Adjust (M.quote proj) (M.list ys) (M.list zs) := by
  event_upwards [bool, mem_list F, map_list F F] with M hb mem map _ _ proj ys zs h
  constructor
  · intro hp
    rw [ContactCode.Adjust, ite_eq_left ((hb proj).mp hp)] at h
    obtain ⟨a, ha, e, h1⟩ := h
    refine ⟨a, ha, ?_, (mem ..).mpr h1⟩
    rw [map, e]
    rfl
  · intro hp
    rw [ContactCode.Adjust, ite_eq_right (mt (hb proj).mpr hp)] at h
    exact congrArg M.list h

def integral : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] (v : M.Place F) {ys : List (M.ty F)},
      ContactCode.Integral (Whole v) ys → Integral v (M.list ys) := by
  event_upwards [mem_list F] with M mem _ _ v ys h y hy
  exact h y ((mem ..).mp hy)

def check : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] (v : M.Place F)
      {proj : Bool} {β : M.ty F} {zs : List (M.ty F)} {b : Poly},
      ContactCode.Check proj β (Whole v) zs b →
        Check v (M.quote proj) β (M.list zs) (M.quote b) := by
  event_upwards [bool, Poly.shadow F, length_list F, integral F]
    with M hb poly len int _ _ v proj β zs b h y he
  rw [he, poly]
  refine ⟨h.1, fun hp hne => ?_⟩
  obtain ⟨ws, hl, hi, hu⟩ := h.2 ((hb proj).mp hp) hne
  exact ⟨M.list ws, by rw [len, len, hl], int _ hi, by rw [poly]; exact hu⟩

set_option synthInstance.maxSize 4096 in -- ValidCode instance tree
def test : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] (v : M.Place F) {gs proj ps} {β : M.ty F} {xs : List (M.ty F)},
      ContactCode.Test (gs, proj, ps) β xs (Whole v) →
        Test v (M.quote gs) (M.quote proj) (M.quote ps) β (M.list xs) := by
  event_upwards [mem_quote Coeff, mem_quote Piece, quote_prod Recipe (List Poly),
    mem_quote Poly, Coeff.shadow F, Recipe.shadow F, adjust F, integral F, check F]
    with M memG memP quoteP memB coeff recipe adj int ck _ _ v gs proj ps β xs ht
  obtain ⟨pass, ⟨r, bs⟩, hp, ys, hy, zs, ha, hz, hb⟩ := ht
  constructor
  · intro G hG y he
    obtain ⟨g, hg, rfl⟩ := (memG ..).mp hG
    rw [he, coeff]
    exact pass g hg
  · refine ⟨M.quote r, M.quote bs, (memP ..).mpr ⟨(r, bs), hp, (quoteP ..).symm⟩,
      M.list ys, (recipe ..).mpr ⟨ys, hy, rfl⟩,
      M.list zs, adj ha, int _ hz, ?_⟩
    intro B hB
    obtain ⟨b, hb', rfl⟩ := (memB ..).mp hB
    exact ck _ (hb _ hb')

end Internal

variable (F)

set_option synthInstance.maxSize 4096 in -- ValidCode instance tree
/-- Cost paying at all places where the external test is positive. -/
def for_test : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] {d : ContactCode} {β : M.ty F} {xs : List (M.ty F)} {h : M.R},
      M.contactReading (M.quote d) β (M.list xs) h →
        ∃ c : M.Cost F, h = M.mean c ∧ 0 ≤ c ∧
          ∀ v : M.Place F, d.Test β xs (fun x => v.abv x ≤ 1) → v.step ≤ c v := by
  event_upwards [quote_prod (List Coeff) (Bool × List Internal.Piece),
    quote_prod Bool (List Internal.Piece), Internal.cost F, Internal.test F]
    with M q1 q2 cost test _ _ d β xs h hr
  obtain ⟨gs, proj, ps⟩ := d
  rw [q1, q2] at hr
  obtain ⟨c, he, hc, hp⟩ := cost _ _ _ _ _ _ hr
  exact ⟨c, he, hc, fun v ht => hp v (test v ht)⟩

/-- Extract the contact bound at the external point. -/
def shadow : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] {k : Type} [Field k] [NumberField k] [Algebra k (M.ty F)]
      {X : Scheme.{0}} {π : X ⟶ Sp k} {D : Set X} {t : Contact π D}
      {α : k} {a : Patch π} {d : ContactCode}, t.Presented α a d →
      ∀ (x : X.pt (M.ty F)), π.pt x = Sp.pt (algebraMap k (M.ty F)) →
        x.support ∈ a.U → ∀ {h : M.R},
        M.contactReading (M.quote d) (algebraMap k (M.ty F) α) (M.list (a.coord x)) h →
          ∃ c : M.Cost F, Geometry.ContactCost x D c ∧ h = M.mean c := by
  event_upwards [for_test F] with M cost _ _ k _ _ _ X π D t α a d hp x hx hs h hr
  obtain ⟨c, he, hc, hpay⟩ := cost hr
  refine ⟨c, ⟨hc, fun v hv y hy hD => hpay v ?_⟩, he⟩
  have ht := hp.testCorrect.val x hs v.O y hy hD
  have hO : (fun z => z ∈ v.O) = (fun z => v.abv z ≤ 1) :=
    funext fun _ => propext (v.mem_O_moving hv)
  rwa [hx, Sp.toRingHom_pt, hO] at ht

end OAI.NumberTheory.EffectiveVojta.ContactReading
