module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Narrow
public import OAI.NumberTheory.BirchSwinnertonDyer.Blocks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume

/-! Block cylinders on wires.

* `Wire.cyl`: move to a larger rectangle, possibly adding spectators,
  along an injection of axis sets.
* Preservation of sensors, composition, sizes and independence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
variable [SymmetricCategory C] [TensorExact C]
variable {ι κ τ σ : Type*} [Finite ι] [Finite κ] [Finite τ]

section Inflate
variable [Length C] [Length.Multiplicative C]
variable (f : ι ↪ κ) (X : κ → C)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.size_inflate (A) :
    size (Subobject.inflate f X A) = size A * len (tensorPi.rest f X) := by
  rw [Subobject.inflate, size_push_of_mono, size_tensor, size_top]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.dist_inflate (A B) :
    dist (Subobject.inflate f X A) (Subobject.inflate f X B) =
      dist A B * len (tensorPi.rest f X) := by
  rw [Subobject.inflate, Subobject.inflate, dist_push_of_mono, dist_tensor_right, size_top]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.continuous_inflate : Continuous (Subobject.inflate f X) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨len (tensorPi.rest f X),len_nonneg _⟩)
    (fun A B => by rw [dist_inflate, mul_comm]; rfl)).continuous

variable [Length.Complete C]

lemma isMap_inflate : Score.IsMap (Subobject.inflate f X) :=
  .of_continuous (Subobject.inflate_mono f X) (continuous_inflate f X) (by simp) (by simp)

variable {α : Type*}
variable (v : ∀ j, α → Score (Subobject (X j)))

lemma Sensor.inflate_rect (a : ι × α) :
    (rect (fun i => X (f i)) (fun i => v (f i)) a).map _ (isMap_inflate f X) =
      rect X v (f a.1, a.2) :=
  Score.ext fun _ => Subobject.inflate_cylinder ..

lemma Sensor.inflate_eval (e : Term (ι × α)) :
    (e.eval (rect (fun i => X (f i)) (fun i => v (f i)))).map _ (isMap_inflate f X) =
      (e.rename (Prod.map f id)).eval (rect X v) := by
  rw [e.map_eval _ _ _ (Subobject.inflate_inf f X) (Subobject.inflate_sup f X),
    Term.eval_rename]
  simp_rw [inflate_rect]
  rfl

lemma Sensor.inflate_eval_level (e : Term (ι × α)) (t) :
    Subobject.inflate f X ((e.eval (rect (fun i => X (f i)) (fun i => v (f i)))).level t) =
      ((e.rename (Prod.map f id)).eval (rect X v)).level t := by
  rw [← inflate_eval]
  rfl

lemma IsGate.inflate {A} (h : IsGate (Sensor.rect (fun i => X (f i)) (fun i => v (f i))) A) :
    IsGate (Sensor.rect X v) (Subobject.inflate f X A) := by
  obtain ⟨e,rfl⟩ := h
  rw [Sensor.inflate_eval_level]
  exact .level ..

lemma IsSensor.inflate {A} (h : IsSensor (Sensor.rect (fun i => X (f i)) (fun i => v (f i))) A) :
    IsSensor (Sensor.rect X v) (Subobject.inflate f X A) :=
  h.map_of_gate (continuous_inflate f X) fun _ hg => (hg.inflate f X v).isSensor

end Inflate

namespace Wire

variable (W : Wire C)

abbrev axes (D : ι → Pole) : ι → C := fun i => W.obj (D i)

abbrev boxObj (D : ι → Pole) : C := tensorPi (W.axes D)

variable (f : ι ↪ κ) {D : ι → Pole} {E : κ → Pole}

/-- Cylinder of a subobject from a (possibly smaller) rectangle on a block. -/
def cyl (E : κ → Pole) (h : D ≤ fun i => E (f i)) (A : Subobject (W.boxObj D)) : Subobject (W.boxObj E) :=
  Subobject.inflate f (W.axes E) (A.push ((W.rect ι).incl h))

lemma cyl_mono (h : D ≤ fun i => E (f i)) : Monotone (W.cyl f E h) :=
  fun _ _ h' => Subobject.inflate_mono f (W.axes E) (Subobject.push_mono _ h')

lemma cyl_bot (h : D ≤ fun i => E (f i)) : W.cyl f E h ⊥ = ⊥ := by
  rw [cyl, Subobject.push_bot, Subobject.inflate_bot]

lemma cyl_inf (h : D ≤ fun i => E (f i)) (A B) :
    W.cyl f E h (A ⊓ B) = W.cyl f E h A ⊓ W.cyl f E h B := by
  simp only [cyl, Subobject.push_inf, Subobject.inflate_inf]

lemma cyl_sup (h : D ≤ fun i => E (f i)) (A B) :
    W.cyl f E h (A ⊔ B) = W.cyl f E h A ⊔ W.cyl f E h B := by
  simp only [cyl, Subobject.push_sup, Subobject.inflate_sup]

lemma cyl_top (h : D ≤ fun i => E (f i)) :
    W.cyl f E h ⊤ = Subobject.inflate f (W.axes E) ((W.rect ι).cut h) := by
  rw [cyl, Subobject.push_top]
  rfl

lemma cyl_full (E : κ → Pole) (A) :
    W.cyl f E le_rfl A = Subobject.inflate f (W.axes E) A := by
  rw [cyl, Sheet.incl_refl, Subobject.push_id]

lemma cyl_full_top (E : κ → Pole) : W.cyl f E le_rfl ⊤ = ⊤ := by
  rw [cyl_full, Subobject.inflate_top]

lemma cyl_refl {D' : ι → Pole} (h : D ≤ D') (A) :
    W.cyl (.refl _) D' h A = A.push ((W.rect ι).incl h) :=
  Subobject.inflate_refl ..

lemma cyl_equiv (e : ι ≃ κ) (h : D ≤ fun i => E (e i)) (A) :
    W.cyl e.toEmbedding E h A =
      (A.push ((W.rect ι).incl h)).push (tensorPi.reindex e (W.axes E)).hom :=
  Subobject.inflate_equiv ..

lemma cyl_push {D' : ι → Pole} (h : D ≤ D') (h' : D' ≤ fun i => E (f i)) (A : Subobject (W.boxObj D)) :
    W.cyl f E h' (A.push ((W.rect ι).incl h)) = W.cyl f E (h.trans h') A := by
  rw [cyl, cyl, ← Subobject.push_comp, Sheet.incl_trans]

lemma push_cyl {E' : κ → Pole} (h : D ≤ fun i => E (f i)) (h' : E ≤ E') (A) :
    (W.cyl f E h A).push ((W.rect κ).incl h') =
      (W.rect κ).cut h' ⊓ W.cyl f E' (fun i => (h i).trans (h' _)) A := by
  have hh : (fun i => E (f i)) ≤ (fun i => E' (f i)) := fun i => h' (f i)
  rw [← W.cyl_push f h hh]
  exact Subobject.push_inflate f (fun j => W.incl (h' j)) _

lemma pull_cyl {E' : κ → Pole} (h : D ≤ fun i => E (f i)) (h' : E ≤ E') (A) :
    (W.cyl f E' (fun i => (h i).trans (h' _)) A).pull ((W.rect κ).incl h') =
      W.cyl f E h A := by
  apply Subobject.push_injective ((W.rect κ).incl h')
  rw [Subobject.push_pull, W.push_cyl f h h']
  rfl

lemma cyl_cyl (g : κ ↪ τ) (F : τ → Pole)
    (h : D ≤ fun i => E (f i)) (h' : E ≤ fun j => F (g j)) (A) :
    W.cyl g F h' (W.cyl f E h A) =
      W.cyl g F h' ⊤ ⊓ W.cyl (f.trans g) F (fun i => (h i).trans (h' _)) A := by
  rw [W.cyl_top, cyl, push_cyl, Subobject.inflate_inf]
  exact congrArg (_ ⊓ ·) (Subobject.inflate_trans f g (W.axes F) _).symm

lemma cyl_top_eq_cut (h : D ≤ fun i => E (f i)) {R : κ → Pole} (h' : R ≤ E)
    (hd : ∀ i, R (f i) = D i) (hr : ∀ j ∉ Set.range f, R j = E j) :
    W.cyl f E h ⊤ = (W.rect κ).cut h' := by
  have : D = fun i => R (f i) := funext hd |>.symm
  subst D
  rw [W.cyl_top, W.rect_cut, W.rect_cut]
  apply Subobject.inflate_tensorAll f (fun i => W.cut (h' i))
  intro j hj
  rw [← W.cut_refl]
  exact W.cut_congr _ _ (hr j hj)

lemma cyl_singleton [Subsingleton ι] (h : D ≤ fun i => E (f i)) (i : ι) (A) :
    W.cyl f E h A =
      Subobject.cylinder (W.axes E) (f i)
        (A.push ((tensorPi.singleton i (W.axes D)).hom ≫ W.incl (h i))) := by
  rw [cyl, Subobject.inflate_singleton _ _ i, ← Subobject.push_comp, W.rect_incl,
    tensorPi.singleton_naturality]

variable [Length C] [Length.Multiplicative C]

lemma size_cyl (h : D ≤ fun i => E (f i)) (A) :
    size (W.cyl f E h A) = size A * len (tensorPi.rest f (W.axes E)) := by
  rw [cyl, size_inflate, size_push_of_mono]

lemma dist_cyl (h : D ≤ fun i => E (f i)) (A B) :
    dist (W.cyl f E h A) (W.cyl f E h B) = dist A B * len (tensorPi.rest f (W.axes E)) := by
  rw [cyl, cyl, dist_inflate, dist_push_of_mono]

lemma continuous_cyl (h : D ≤ fun i => E (f i)) :
    Continuous (W.cyl f E h) :=
  (continuous_inflate f _).comp (continuous_push _)

lemma size_inf_cyl (u : ι ↪ τ) (v : κ ↪ τ)
    (he : Function.Bijective (Sum.elim u v)) (F : τ → Pole)
    (h : D ≤ fun i => F (u i)) (k : E ≤ fun j => F (v j)) (A B) :
    size (W.cyl u F h A ⊓ W.cyl v F k B) = size A * size B := by
  let e := Equiv.ofBijective _ he
  have eq : (W.cyl u F h A ⊓ W.cyl v F k B).push (tensorPi.byTwo e (W.axes F)).hom =
      (A.push ((W.rect ι).incl h)).tensor (B.push ((W.rect κ).incl k)) :=
    Subobject.push_inter_byTwo e (W.axes F) _ _
  rw [← size_push_of_mono (tensorPi.byTwo e (W.axes F)).hom, eq]
  change size ((A.push ((W.rect ι).incl h)).tensor (B.push ((W.rect κ).incl k))) = _
  rw [size_tensor, size_push_of_mono, size_push_of_mono]

variable [Length.Complete C]

lemma size_iInf_cyl [Fintype σ] {I : σ → Type*} [∀ j, Finite (I j)]
    (g : ∀ j, I j ↪ κ) (he : Function.Bijective (fun z : Σ j, I j => g z.1 z.2))
    (E : κ → Pole) {D : ∀ j, I j → Pole} (h : ∀ j, D j ≤ fun i => E (g j i))
    (A : ∀ j, Subobject (W.boxObj (D j))) :
    size (⨅ j, W.cyl (g j) E (h j) (A j)) = ∏ j, size (A j) := by
  let e := Equiv.ofBijective _ he
  let B j := (A j).push ((W.rect _).incl (h j))
  have eq : Subobject.push (tensorPi.byBlocks e (W.axes E)).hom
      (⨅ j, W.cyl (g j) E (h j) (A j)) = Subobject.tensorAll B :=
    Subobject.push_inter_byBlocks e (W.axes E) B
  rw [← size_push_of_mono (tensorPi.byBlocks e (W.axes E)).hom, eq]
  change size (Subobject.tensorAll B) = _
  exact (size_tensorAll B).trans (Finset.prod_congr rfl fun j _ => size_push_of_mono _ (A j))

variable {J : Type*} (jets : ∀ p, J → Score (Subobject (W.obj p)))

lemma cyl_eval_level (h : D ≤ fun i => E (f i))
    (he : D = fun i => E (f i)) (e : Term (ι × (Cell ⊕ J))) (t) :
    W.cyl f E h ((e.eval (W.onRect jets D)).level t) =
      ((e.rename (Prod.map f id)).eval (W.onRect jets E)).level t := by
  subst D
  rw [W.cyl_full]
  exact Sensor.inflate_eval_level f (W.axes E) (fun i => W.readout (E i) (jets (E i))) e t

variable {W jets} {r : ℝ}

lemma cyl_sensorBelow (h : D ≤ fun i => E (f i))
    (hw : ∀ i, W.HasLengthsBelow r (E (f i)))
    (hj : ∀ i, W.RestrictsBelow jets (E (f i)))
    {A} (hs : IsSensor (W.onRect jets D) A) :
    IsSensor (W.onRect jets E) (W.cyl f E h A) :=
  (hs.push_onRectBelow hw hj h).inflate f (W.axes E) (fun i => W.readout (E i) (jets (E i)))

lemma cyl_sensor (h : D ≤ fun i => E (f i))
    (hw : W.HasLengths r) (hj : W.Restricts jets)
    {A} (hs : IsSensor (W.onRect jets D) A) :
    IsSensor (W.onRect jets E) (W.cyl f E h A) :=
  cyl_sensorBelow f h (fun _ => hw.below _) (fun _ => hj.below _) hs

end Wire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
