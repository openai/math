module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Decompose
public import OAI.NumberTheory.BirchSwinnertonDyer.OnRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Topology

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {α β ι : Type*} [Finite ι]

section Mono

variable {X Y : C} (i : X ⟶ Y) [Mono i]
variable {v : α → Score (Subobject X)} {w : β → Score (Subobject Y)}

lemma isEnlargement_push : IsEnlargement (Subobject.push i) where
  bot := Subobject.push_bot i
  inf := Subobject.push_inf i
  sup := Subobject.push_sup i
  continuous := continuous_push i

lemma Term.masked_push_maskWith (e : Term α)
    {Z : Term β} (hz : (Z.eval w).level 0 = imageSubobject i)
    {k : α → Term β} (hb : ∀ a ∈ e.vars, ((k a).eval w).Bounded)
    (hk : ∀ a ∈ e.vars, ∀ t, (((k a).eval w).level t).pull i = (v a).level t) :
    Score.Masked (Subobject.push i) (e.eval v) (fun n => (Z.maskWith k e n).eval w) := by
  refine e.masked_maskWith (isEnlargement_push i) (by rw [hz, Subobject.push_top]) hb ?_
  intro a ha t
  rw [← hk a ha, Subobject.push_pull, Subobject.push_top, inf_comm]

variable {i}

lemma Score.Masked.tendsto_size
    {f : Score (Subobject X)} {F : ℕ → Score (Subobject Y)}
    (h : Masked (Subobject.push i) f F) (t : ℝ) :
    Tendsto (fun n => size ((F n).level t)) atTop (𝓝 (size (f.level t))) := by
  rw [← size_push_of_mono i (f.level t)]
  exact (continuous_size.tendsto _).comp (h.tendsto t)

end Mono

/-- Recipe for evaluating inside a smaller top. -/
structure Narrow (α β : Type*) where
  gate : Term β
  lift : α → Term β

namespace Narrow

def mask (k : Narrow α β) (e : Term α) := k.gate.maskWith k.lift e

section
variable {X Y : C}

/-- Correctness criterion for narrowing. -/
structure Valid (k : Narrow α β) (i : X ⟶ Y)
    (v : α → Score (Subobject X)) (w : β → Score (Subobject Y)) : Prop where
  image : (k.gate.eval w).level 0 = imageSubobject i
  bounded_big : ∀ a, (w a).Bounded
  pull : ∀ a t, (((k.lift a).eval w).level t).pull i = (v a).level t

variable {i : X ⟶ Y} {k : Narrow α β}
variable {v : α → Score (Subobject X)} {w : β → Score (Subobject Y)}

variable [Mono i]

lemma Valid.masked (h : k.Valid i v w) (e : Term α) :
    Score.Masked (Subobject.push i) (e.eval v) (fun n => (k.mask e n).eval w) :=
  e.masked_push_maskWith i h.image (fun _ _ => Term.bounded_eval _ h.bounded_big)
    (fun a _ => h.pull a)

lemma Valid.sensor (h : k.Valid i v w) {A} (hs : IsSensor v A) : IsSensor w (A.push i) := by
  apply hs.map_of_gate (continuous_push i)
  rintro _ ⟨e,rfl⟩
  exact IsSensor.of_tendsto ((h.masked e).tendsto 0) (.of_forall fun _ => .level _ _ _)

lemma Valid.tendsto_size (h : k.Valid i v w) (e : Term α) (t) :
    Tendsto (fun n => size (((k.mask e n).eval w).level t))
      atTop (𝓝 (size ((e.eval v).level t))) := (h.masked e).tendsto_size t

variable {D : Type*} [Category* D] [Abelian D] [Length D] [Length.Complete D]
variable {X' Y' : D} {i' : X' ⟶ Y'} [Mono i']
variable {v' : α → Score (Subobject X')} {w' : β → Score (Subobject Y')}

/-- Comparison of readouts passes to smaller systems. -/
lemma Valid.compare (h : k.Valid i v w) (h' : k.Valid i' v' w') {c : ℝ}
    (big : ∀ (e : Term β) t, size ((e.eval w).level t) = c * size ((e.eval w').level t))
    (e : Term α) (t) :
    size ((e.eval v).level t) = c * size ((e.eval v').level t) :=
  tendsto_nhds_unique (h.tendsto_size e t)
    (((h'.tendsto_size e t).const_mul c).congr (fun _ => (big _ _).symm))

end

end Narrow

namespace Term

/-- Combined gate of a finite family of gates, also for the empty family. -/
def gateAll (Z : ι → Term α) : Term α :=
  letI := Fintype.ofFinite (Option ι)
  infFinset Finset.univ_nonempty (fun i => Option.elim i (.const 0) Z)

lemma level_gateAll {L : Type*} [CompleteLattice L] [Score.HasGap L]
    (Z : ι → Term α) (v : α → Score L) :
    ((gateAll Z).eval v).level 0 = ⨅ i, ((Z i).eval v).level 0 := by
  simp only [gateAll, eval_infFinset, Score.level_inf', Finset.inf'_eq_inf, Finset.inf_eq_iInf]
  simp [iInf_option]

lemma mem_vars_gateAll (Z : ι → Term α) (a) :
    a ∈ (gateAll Z).vars ↔ ∃ i, a ∈ (Z i).vars := by
  simp [gateAll, mem_vars_infFinset, Option.exists]

end Term

namespace Narrow

/-- Rectangle of narrowing recipes. -/
def rect (k : ι → Narrow α β) : Narrow (ι × α) (ι × β) where
  gate := Term.gateAll (fun i => (k i).gate.rename (Prod.mk i))
  lift a := ((k a.1).lift a.2).rename (Prod.mk a.1)

variable [MonoidalCategory C] [TensorExact C] [SymmetricCategory C] [Length.Multiplicative C]
variable {X Y : ι → C} {f : ∀ i, X i ⟶ Y i} [∀ i, Mono (f i)]
variable {v : ∀ i, α → Score (Subobject (X i))} {w : ∀ i, β → Score (Subobject (Y i))}

lemma valid_rect {k : ι → Narrow α β} (h : ∀ i, (k i).Valid (f i) (v i) (w i)) :
    (rect k).Valid (tensorPi.map f) (Sensor.rect X v) (Sensor.rect Y w) where
  image := by
    simp only [rect, Term.level_gateAll, ← Sensor.eval_rect, Score.level_cylinder,
      fun i => (h i).image]
    rw [← Subobject.tensorAll_eq_iInf, Subobject.tensorAll_image]
  bounded_big := Sensor.bounded_rect Y w (fun i => (h i).bounded_big)
  pull a t := by
    simp only [rect, ← Sensor.eval_rect, Score.level_cylinder]
    rw [Subobject.pull_cylinder_mono, (h _).pull, Sensor.level_rect]

end Narrow

variable {W : Wire C} {r : ℝ} {J : Type*}
variable {j : ∀ p, J → Score (Subobject (W.obj p))}
variable {p q : Pole}

namespace Wire

/-- Recipe for a drop in the pole, independent of the wire. -/
def narrow (d : Pole) : Narrow (Cell ⊕ J) (Cell ⊕ J) where
  gate := (cutRecipe d).rename Sum.inl
  lift := liftRecipe d

lemma valid_narrow (hw : W.HasLengthsBelow r q)
    (hj : W.RestrictsBelow j q) (hp : p ≤ q) :
    (narrow (q-p)).Valid (W.incl hp) (W.readout p (j p)) (W.readout q (j q)) where
  image := by
    simp only [narrow, Term.eval_rename]
    exact hw.cutRecipe_level hp
  bounded_big := hj.readout_bounded
  pull := hw.pull_liftRecipe hj hp

end Wire

lemma IsSensor.push_readout {A} (h : IsSensor (W.readout p (j p)) A)
    (hw : W.HasLengthsBelow r q) (hj : W.RestrictsBelow j q) (hp : p ≤ q) :
    IsSensor (W.readout q (j q)) (A.push (W.incl hp)) :=
  (Wire.valid_narrow hw hj hp).sensor h

variable [MonoidalCategory C] [TensorExact C] [SymmetricCategory C] [Length.Multiplicative C]
variable {P Q : ι → Pole}

namespace Wire

def narrowRect (d : ι → Pole) : Narrow (ι × (Cell ⊕ J)) (ι × (Cell ⊕ J)) :=
  Narrow.rect (fun i => narrow (d i))

lemma valid_narrowRect (hw : ∀ i, W.HasLengthsBelow r (Q i))
    (hj : ∀ i, W.RestrictsBelow j (Q i)) (h : P ≤ Q) :
    (narrowRect (Q-P)).Valid ((W.rect ι).incl h) (W.onRect j P) (W.onRect j Q) :=
  Narrow.valid_rect (fun i => valid_narrow (hw i) (hj i) (h i))

lemma isGate_rect_cut (hw : ∀ i, W.HasLengthsBelow r (Q i)) (h : P ≤ Q) :
    IsGate (W.onRect j Q) ((W.rect ι).cut h) := by
  rw [W.rect_cut]
  exact IsGate.tensorAll _ _ fun i => (hw i).isGate_cut _ (h i)

lemma narrow_mask_inr (d : Pole) (e : Term (Cell ⊕ J)) (n : ℕ) (x : J) :
    .inr x ∈ ((narrow d).mask e n).vars ↔ .inr x ∈ e.vars := by
  simp [narrow, Narrow.mask, Term.mem_vars_maskWith, Sum.exists, Wire.liftRecipe,
    Term.mem_vars_rename]

lemma narrowRect_mask_inr (d : ι → Pole) (e : Term (ι × (Cell ⊕ J)))
    (n : ℕ) (i : ι) (x : J) :
    (i, .inr x) ∈ ((narrowRect d).mask e n).vars ↔ (i, .inr x) ∈ e.vars := by
  simp [narrowRect, Narrow.rect, narrow, Narrow.mask, Term.mem_vars_maskWith,
    Term.mem_vars_gateAll, Sum.exists, Wire.liftRecipe, Term.mem_vars_rename]

end Wire

lemma IsSensor.push_onRectBelow {A} (hs : IsSensor (W.onRect j P) A)
    (hw : ∀ i, W.HasLengthsBelow r (Q i)) (hj : ∀ i, W.RestrictsBelow j (Q i))
    (h : P ≤ Q) :
    IsSensor (W.onRect j Q) (A.push ((W.rect ι).incl h)) :=
  (Wire.valid_narrowRect hw hj h).sensor hs

/-- Sensors remain sensors on larger rectangles. -/
lemma IsSensor.push_onRect {A} (hs : IsSensor (W.onRect j P) A)
    (hw : W.HasLengths r) (hj : W.Restricts j) (h : P ≤ Q) :
    IsSensor (W.onRect j Q) (A.push ((W.rect ι).incl h)) :=
  hs.push_onRectBelow (fun _ => hw.below _) (fun _ => hj.below _) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
