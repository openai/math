module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs

/-!
# Elementary tap rules

Functoriality of taps under embeddings, coefficient maps and label pullbacks,
and elementary closure properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}

/-! ## Functoriality -/

section transport

variable {V : Bose S L' Y}

/-- Transport tap derivations when primitive taps can be transported. -/
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h

lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h

end transport

lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)

lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps

lemma Embeds.tapped {e : X → Y} (h : T.Embeds U e) (hx : T.Tapped x f) :
    U.Tapped (Signal.rename e x) f :=
  ⟨hx.1, fun _ ha => h.taps (hx.2 _ ha)⟩

lemma Taps.map (hx : T.Taps x a) (φ : R →+* S) :
    (T.map φ).Taps (Signal.map φ x) a := by
  refine hx.transport _ (fun i => Taps.tap (T := T.map φ) i) (fun u => ?_) (fun hz => ?_)
  · rw [Signal.map_var]
    exact Taps.row (T := T.map φ) u
  · rw [Signal.map_C]
    exact .has fun _ _ hr => congrArg φ (hz hr)

lemma Read.map (hx : T.Read x f) (φ : R →+* S) :
    (T.map φ).Read (Signal.map φ x) f :=
  hx.transport (Signal.map φ).toAddMonoidHom fun h => h.map φ

lemma Taps.comap (hx : T.Taps x a) (c : L' → L) :
    (T.comap c).Taps (Signal.comap c x) a := by
  refine hx.transport (Signal.comap c).toRingHom
    (fun i => Taps.tap (T := T.comap c) i) (fun u => Taps.row (T := T.comap c) u)
    (fun {z s} hz => ?_)
  change (T.comap c).Taps (Signal.C (z ∘ c)) _
  exact .has fun _ _ hr => hz ⟨hr.1, fun e => congrArg c (hr.2 e)⟩

lemma Read.comap (hx : T.Read x f) (c : L' → L) :
    (T.comap c).Read (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toAddMonoidHom fun h => h.comap c

/-! ## Embeddings -/

lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i

lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap

lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)

lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i

lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i

section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)

lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)

lemma taps_addTaps (j : J) : (T.addTaps b z).Taps (z j) (b j) :=
  Taps.tap (T := T.addTaps b z) (Sum.inr j)

end

lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j

lemma embeds_setLabel {V : View Plane L} (h : T.label.center ≤ V.center) :
    T.Embeds (T.setLabel V) id :=
  embeds_id h rfl fun i => Taps.tap (T := T.setLabel V) i

/-! ## Linear operations -/

lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)

lemma Taps.smul (hx : T.Taps x a) (r : R) : T.Taps (r • x) a := by
  have h : T.Taps (algebraMap R (Signal R L X) r) ⟨a.site, 0⟩ :=
    Taps.has (z := fun _ => r) (fun _ _ _ => rfl)
  rw [Algebra.smul_def]
  simpa only [zero_add] using Taps.mul (b := a.b) h hx

lemma Taps.neg (hx : T.Taps x a) : T.Taps (-x) a := by
  simpa using hx.smul (-1 : R)

lemma Taps.sub (hx : T.Taps x a) (hy : T.Taps y a) : T.Taps (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Taps.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Taps (z i) a) : T.Taps (∑ i ∈ s, z i) a :=
  Finset.sum_induction _ (fun x => T.Taps x a) (fun _ _ => Taps.add) (.zero _) h

lemma Taps.lin {ι : Type} [Fintype ι] (c : ι → R) {z : ι → Signal R L X}
    (h : ∀ i, T.Taps (z i) a) : T.Taps (Signal.lin c z) a :=
  Taps.sum fun _ _ => (h _).smul _

lemma Read.smul (hx : T.Read x f) (r : R) : T.Read (r • x) f :=
  hx.transport (DistribSMul.toAddMonoidHom _ r) fun h => h.smul r

lemma Read.neg (hx : T.Read x f) : T.Read (-x) f := by
  simpa using hx.smul (-1 : R)

lemma Read.sub (hx : T.Read x f) (hy : T.Read y g) : T.Read (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
