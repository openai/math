module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Reflection of slot properties along an inclusion of fabrics

The migration arrow will not necessarily give an isomorphism on slots.
Nevertheless on regular slots (regularity only assumed on the outside!)
we expect it to be strictly injective and a quasi-isomorphism; see
`Goes.Emulates` and criterion below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Goes

open DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G : Fabric R D} {f : F.A ⟶d G.A}

structure Emulates (hf : F.Goes G f) : Prop where
  quasi {c : Set D} : c.Finite → G.Reg c → ∀ d, (hf.map c d).Quasi
  strict {c : Set D} : c.Finite → G.Reg c → ∀ d, Injective (hf.map c d).f

variable {hf : F.Goes G f} {c : Set D} {a : D}

lemma monic_of_inj (hf : F.Goes G f) (hi : ∀ d, Injective (hf.map c d).f)
    (ha : G.Monic c a) : F.Monic c a where
  nonneg := ha.nonneg
  inj d := by
    intro x y he
    apply hi
    apply ha.inj d
    rw [← map_up, ← map_up, he]

lemma Emulates.monic (h : hf.Emulates) (hc : c.Finite) (hr : G.Reg c)
    (ha : G.Monic c a) : F.Monic c a :=
  hf.monic_of_inj (h.strict hc hr) ha

lemma Emulates.reg (h : hf.Emulates) (hc : c.Finite) (hr : G.Reg c) : F.Reg c :=
  fun _ ha _ hl hn => h.monic (hc.subset hl) (hr.subset hl) (hr ha hl hn)

lemma Emulates.den (h : hf.Emulates) (hc : c.Finite) (hr : G.Reg c) {d : D}
    {x : F.A} (hx : x ∈ (F.w d).space) (hd : f.f x ∈ (G.den c d).space) :
    x ∈ (F.den c d).space := by
  apply (F.rf_zero c d ⟨x,hx⟩).mp
  apply h.strict hc hr
  rw [map_rf, map_zero, G.rf_zero]
  exact hd

lemma Emulates.guard (h : hf.Emulates) (hc : c.Finite) (hr : G.Reg c)
    (ha : G.Guard c a) : F.Guard c a where
  nonneg := ha.nonneg
  le d _ hx := h.den hc hr (F.mono (le_add_of_nonneg_right ha.nonneg) hx)
    (ha.le d (hf d hx))

omit [IsOrderedAddMonoid D] in
lemma quasi_empty (hf : F.Goes G f) (d : D) : (hf.map ∅ d).Quasi ↔ (hf.atW d).Quasi :=
  (Hom.quasi_congr _ _ (F.rf ∅ d) (G.rf ∅ d) (hf.map_rf ∅ d)
    (Hom.quasi_of_bijective _ (F.rf_empty_bij d))
    (Hom.quasi_of_bijective _ (G.rf_empty_bij d))).symm

lemma Emulates.quasi_w (h : hf.Emulates) (d : D) : (hf.atW d).Quasi :=
  (hf.quasi_empty d).mp (h.quasi Set.finite_empty (fun _ e => e.elim) d)

/-- To prove emulation one only needs to check strict injectivity on slots
for which we already know the quasi-isomorphism. -/
theorem emulates (hf : F.Goes G f) (hw : ∀ d, (hf.atW d).Quasi)
    (step : ∀ c : Set D, c.Finite → G.Reg c →
      (∀ d, (hf.map c d).Quasi) → ∀ d, Injective (hf.map c d).f) :
    hf.Emulates := by
  have q (c : Set D) (hc : c.Finite) (hr : G.Reg c) : ∀ d, (hf.map c d).Quasi := by
    induction c, hc using Set.Finite.induction_on with
    | empty => exact fun d => (hf.quasi_empty d).mpr (hw d)
    | @insert a c ha hc ih =>
      have r := hr.subset (Set.subset_insert a c)
      have g := hr.monic ha
      have h := hf.monic_of_inj (step c hc r (ih r)) g
      intro d
      exact (h.short d).compare_quasi_right (g.short d) _ _ _ (hf.map_up c _)
        (hf.map_cut c a d) (ih r _) (ih r _)
  exact ⟨q _, fun h r => step _ h r (q _ h r)⟩

omit [IsOrderedAddMonoid D] in
lemma Wden_of_quasi (hf : F.Goes G f) (pos : F.Pos) {d : D}
    (q : (hf.map c d).Quasi) {x} (hx : x ∈ F.W d) (hd : f.f x ∈ (G.den c d).space) :
    x ∈ (F.den c d).space := by
  let y := F.Wcycles d ⟨x, hx⟩
  let z := (F.rf c d).cycles 0 y
  have hz : (hf.map c d).cycles 0 z = 0 := by
    apply Subtype.ext
    change (hf.map c d).f ((F.rf c d).f y.val) = 0
    rw [map_rf, G.rf_zero]
    exact hd
  have h : z = 0 := by
    apply (pos.slot c d).inj
    apply (q 0).1
    rw [Hom.H_mkH, hz, map_zero, map_zero, map_zero]
  exact (F.rf_zero c d y.val).mp (congrArg Subtype.val h)

omit [IsOrderedAddMonoid D] in
lemma injective_of_den (hf : F.Goes G f) {d : D}
    (h : ∀ x ∈ (F.w d).space, f.f x ∈ (G.den c d).space → x ∈ (F.den c d).space) :
    Injective (hf.map c d).f := by
  intro x y he
  obtain ⟨z, hz⟩ := F.rf_surj c d (x-y)
  rw [← sub_eq_zero, ← hz, F.rf_zero]
  apply h _ z.property
  apply (G.rf_zero c d ((hf.atW d).f z)).mp
  rw [← map_rf, hz, map_sub, he, sub_self]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Goes
