module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-! Readouts on rectangles.

* `Score.cylinder` on one specified axis, commuting with expressions.
* `Sensor.rect` family of cylinders of scores.
* `Wire.onRect` scores on a rectangular tensor of wire tops. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [TensorExact C] [SymmetricCategory C]
variable [Length C] [Length.Multiplicative C] [Length.Complete C]
variable {ι : Type*} [Finite ι]

attribute [local instance 2000] Preorder.smallCategory


variable {X Y : ι → C} {σ : Type*}

omit [SymmetricCategory C] [Length C] [Length.Multiplicative C] [Length.Complete C] in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.pull_cylinder_mono
    (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] (i : ι) (A : Subobject (Y i)) :
    (Subobject.cylinder Y i A).pull (tensorPi.map f) =
    Subobject.cylinder X i (A.pull (f i)) := by
  classical
  rw [Subobject.cylinder_def, Subobject.pull_tensorAll,
    Subobject.kernel_eq_bot_iff.mpr (by infer_instance), bot_sup_eq]
  symm
  refine Subobject.cylinder_eq _ _ _ (by simp) ?_
  intro j h
  simp [h]

namespace Score

variable (X) (i : ι)

omit [Length.Complete C] in
lemma continuous_cylinder : Continuous (Subobject.cylinder X i) := by
  let B : Subobject (tensorPi (fun j : {j // j ≠ i} => X j.1)) := ⊤
  let k : NNReal := ⟨size B, size_nonneg B⟩
  have hs (A) : size (Subobject.cylinder X i A) = size A * k := by
    rw [← size_push_of_mono (tensorPi.extract i X).hom, Subobject.push_cylinder_extract]
    exact (len_iso (asIso (A.tensorπ B))).symm.trans (Length.Multiplicative.len_tensor _ _)
  apply LipschitzWith.continuous (K := k)
  rw [lipschitzWith_iff_dist_le_mul]
  intro A B
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq,
    ← Subobject.cylinder_sup, ← Subobject.cylinder_inf, hs, hs, ← sub_mul, mul_comm]


lemma isMap_cylinder : IsMap (Subobject.cylinder X i) :=
  .of_continuous (Monotone.of_map_inf (Subobject.cylinder_inf i))
    (continuous_cylinder X i) (Subobject.cylinder_bot X i) (Subobject.cylinder_top X i)

/-- Score in one coordinate. -/
def cylinder (f : Score (Subobject (X i))) : Score (Subobject (tensorPi X)) :=
  f.map _ (isMap_cylinder X i)

variable (f g : Score (Subobject (X i)))

@[simp] lemma level_cylinder (t) :
    (f.cylinder X i).level t = Subobject.cylinder X i (f.level t) := rfl

@[simp] lemma strict_cylinder (t) :
    (f.cylinder X i).strict t = Subobject.cylinder X i (f.strict t) :=
  strict_map ..

@[simp] lemma cylinder_const (c) : cylinder X i (const c) = const c :=
  map_const ..

@[simp] lemma cylinder_zero : cylinder X i 0 = 0 := cylinder_const _ _ _

lemma cylinder_shift (c) : (f.shift c).cylinder X i = (f.cylinder X i).shift c :=
  map_shift ..

lemma cylinder_scale (c) : (f.scale c).cylinder X i = (f.cylinder X i).scale c :=
  map_scale ..

lemma cylinder_inf : (f ⊓ g).cylinder X i = f.cylinder X i ⊓ g.cylinder X i :=
  map_inf_of _ _ _ _ (Subobject.cylinder_inf i)

lemma cylinder_sup : (f ⊔ g).cylinder X i = f.cylinder X i ⊔ g.cylinder X i :=
  map_sup_of _ _ _ _ (Subobject.cylinder_sup i)

lemma cylinder_add : (f + g).cylinder X i = f.cylinder X i + g.cylinder X i :=
  map_add_of _ _ _ _ (Subobject.cylinder_inf i) (Subobject.cylinder_sup i)


lemma cylinder_eval (v : σ → Score (Subobject (X i))) (e : Term σ) :
    (e.eval v).cylinder X i = e.eval (fun a => (v a).cylinder X i) :=
  e.map_eval v _ _ (Subobject.cylinder_inf i) (Subobject.cylinder_sup i)

lemma cylinder_mono : Monotone (cylinder X i) :=
  Monotone.of_map_inf (cylinder_inf X i)

lemma Bounded.cylinder {f : Score (Subobject (X i))} (hf : f.Bounded) :
    (f.cylinder X i).Bounded := hf.map _

end Score

namespace Sensor

variable (X) (v : ∀ i, σ → Score (Subobject (X i)))

/-- The combined scores on the rectangle. -/
def rect (a : ι × σ) : Score (Subobject (tensorPi X)) :=
  (v a.1 a.2).cylinder X a.1

lemma rect_apply (a) : rect X v a = (v a.1 a.2).cylinder X a.1 := rfl

lemma level_rect (a t) :
    (rect X v a).level t = Subobject.cylinder X a.1 ((v a.1 a.2).level t) := rfl

lemma bounded_rect (hv : ∀ i a, (v i a).Bounded) (a) : (rect X v a).Bounded :=
  (hv _ _).cylinder _ _

lemma eval_rect (i) (e : Term σ) :
    (e.eval (v i)).cylinder X i = (e.rename (Prod.mk i)).eval (rect X v) := by
  rw [Score.cylinder_eval, Term.eval_rename]; rfl

end Sensor


section
variable (X) (v : ∀ i, σ → Score (Subobject (X i))) (i : ι)

lemma Readable.cylinder {f} (hf : Readable (v i) f) :
    Readable (Sensor.rect X v) (f.cylinder X i) := by
  obtain ⟨e,rfl⟩ := hf
  rw [Sensor.eval_rect]; exact .eval ..

lemma IsGate.cylinder {A} (h : IsGate (v i) A) :
    IsGate (Sensor.rect X v) (Subobject.cylinder X i A) := by
  obtain ⟨e,rfl⟩ := h
  exact ((Readable.eval _ e).cylinder X v i).level 0

lemma IsSensor.cylinder {A} (h : IsSensor (v i) A) :
    IsSensor (Sensor.rect X v) (Subobject.cylinder X i A) :=
  h.map_of_gate (Score.continuous_cylinder X i) fun _ g => (g.cylinder X v i).isSensor

variable {A : ∀ i, Subobject (X i)}

lemma IsGate.tensorAll (h : ∀ i, IsGate (v i) (A i)) :
    IsGate (Sensor.rect X v) (Subobject.tensorAll A) := by
  rw [Subobject.tensorAll_eq_iInf]
  exact .iInf (fun i => (h i).cylinder X v i)

lemma IsSensor.tensorAll (h : ∀ i, IsSensor (v i) (A i)) :
    IsSensor (Sensor.rect X v) (Subobject.tensorAll A) := by
  rw [Subobject.tensorAll_eq_iInf]
  exact .iInf (fun i => (h i).cylinder X v i)

end


namespace Wire

variable {J : Type*} (W : Wire C) (j : ∀ p, J → Score (Subobject (W.obj p)))
variable (R : ι → Pole)

/-- Rectangular readout: depths and jets on all axes.
Note the target object is definitionally `(W.rect ι).obj R`. -/
abbrev onRect : (ι × (Cell ⊕ J)) → Score (Subobject (tensorPi (fun i => W.obj (R i)))) :=
  Sensor.rect _ (fun i => W.readout (R i) (j (R i)))

lemma onRect_apply (a) : W.onRect j R a =
    (W.readout (R a.1) (j (R a.1)) a.2).cylinder (fun i => W.obj (R i)) a.1 := rfl

lemma onRect_inl (i : ι) (c : Cell) :
    W.onRect j R (i, .inl c) = (W.depth (R i) c.pole).cylinder (fun i => W.obj (R i)) i :=
  rfl

lemma onRect_inr (i : ι) (x : J) :
    W.onRect j R (i, .inr x) = (j (R i) x).cylinder (fun i => W.obj (R i)) i :=
  rfl

lemma onRect_eval (i : ι) (e : Term (Cell ⊕ J)) :
    (e.rename (Prod.mk i)).eval (W.onRect j R) =
    (e.eval (W.readout (R i) (j (R i)))).cylinder (fun i => W.obj (R i)) i :=
  (Sensor.eval_rect ..).symm


variable {W j}

lemma Restricts.onRect_bounded (hj : W.Restricts j) (a) :
    (W.onRect j R a).Bounded :=
  Sensor.bounded_rect _ _ (fun _ => hj.readout_bounded _) _

lemma onRect_bounded (hj : ∀ i, W.RestrictsBelow j (R i)) (a) :
    (W.onRect j R a).Bounded :=
  Sensor.bounded_rect _ _ (fun i => (hj i).readout_bounded) _

end Wire

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
