module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore

/-! Cell evaluations and elementary facts about poles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory

variable {F L M : Level}

namespace AbsPlace

@[simp] theorem measure_base (v : Place ℚ) : μ {x | x.base = v} = 1 :=
  massSpec.measure_base v

@[simp] theorem measure_res (F : Level) (v : Place F) :
    μ {x | x.res F = v} = ENNReal.ofReal (F.mass v) := massSpec.measure_res F v

lemma surjective_base : Function.Surjective base :=
  fun v => show {x : AbsPlace | x.base = v}.Nonempty from nonempty_of_measure_ne_zero <|
    (measure_base v).trans_ne one_ne_zero

lemma surjective_res (F : Level) : Function.Surjective (fun x : AbsPlace => x.res F) :=
  fun v => show {x : AbsPlace | x.res F = v}.Nonempty from nonempty_of_measure_ne_zero <|
    (measure_res F v).trans_ne (ENNReal.ofReal_pos.mpr (F.mass_pos v)).ne'

instance : Nonempty AbsPlace := (surjective_base (.infinite ratInf)).nonempty

end AbsPlace

namespace Level

def above (F : Level) (v : Place F) : AbsPlace := (AbsPlace.surjective_res F v).choose

@[simp] lemma res_above (v : Place F) : (F.above v).res F = v :=
  (AbsPlace.surjective_res F v).choose_spec

@[simp] lemma base_above (v : Place F) : (F.above v).base = v.below ℚ := by
  rw [← (F.above v).below F, res_above]

@[simp] lemma below_base (h : F ≤ L) (w : Place L) :
    (below h w).below ℚ = w.below ℚ := by
  obtain ⟨x, rfl⟩ := AbsPlace.surjective_res L w
  simp

@[simp] lemma below_rfl (h : F ≤ F) (w : Place F) : below h w = w := by
  obtain ⟨x, rfl⟩ := AbsPlace.surjective_res F w
  simp

@[simp] lemma below_trans (h : F ≤ L) (h' : L ≤ M) (w : Place M) :
    below h (below h' w) = below (h.trans h') w := by
  obtain ⟨x, rfl⟩ := AbsPlace.surjective_res M w
  simp

lemma finite_below (h : F ≤ L) (v : Place F) :
    {w | below h w = v}.Finite :=
  (L.finite_base (v.below ℚ)).subset (by rintro w (rfl : below h w = _); exact (below_base h w).symm)

lemma surjective_below (h : F ≤ L) : Function.Surjective (below h) :=
  fun v => ⟨(F.above v).res L, by simp⟩

open IntermediateField in
lemma primitive (F : Level) : ∃ x : Qbar, ℚ⟮x⟯ = F.toIntermediateField := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ F.toIntermediateField
  have h := congrArg IntermediateField.lift ha
  exact ⟨a, (lift_adjoin_simple ℚ F.toIntermediateField a).symm.trans (h.trans (lift_top ℚ _))⟩

instance : Countable Level := by
  choose a ha using primitive
  have : Function.Injective a := fun F L h => by
    have he : F.toIntermediateField = L.toIntermediateField := by rw [← ha, h, ha]
    exact le_antisymm (le_iff.mpr he.le) (le_iff.mpr he.ge)
  exact this.countable

end Level

namespace Cell

variable (c : Cell) (F : Level) (v : Place F) (t : TimeCell)

@[simp] lemma place_F : (place F v).F = F := rfl
@[simp] lemma time_F : (time t).F = t.F := rfl
@[simp] lemma place_mass : (place F v).mass = F.mass v := rfl
@[simp] lemma time_mass : (time t).mass = t.mass := rfl
@[simp] lemma place_dur : (place F v).dur = 0 := rfl
@[simp] lemma time_dur : (time t).dur = t.dur := rfl
@[simp] lemma isPlace_place : (place F v).IsPlace := trivial
@[simp] lemma isTime_time : (time t).IsTime := trivial
@[simp] lemma not_isPlace_time : ¬(time t).IsPlace := id
@[simp] lemma not_isTime_place : ¬(place F v).IsTime := id

lemma mass_pos : 0 < c.mass := by
  cases c with
  | place => apply Level.mass_pos
  | time t => exact t.mass_pos

@[simp] lemma inl_mem_place (x) : Sum.inl x ∈ (place F v).set ↔ x.res F = v := by
  simp [set]

@[simp] lemma inr_mem_place (z) : Sum.inr z ∉ (place F v).set := by simp [set]

@[simp] lemma inl_mem_time (x) : Sum.inl x ∉ (time t).set := by simp [set]

@[simp] lemma inr_mem_time (z) : Sum.inr z ∈ (time t).set ↔ z ∈ t.set := by simp [set]

def center : Cell → Label
  | place F v => .inl (F.above v)
  | time t => .inr t.center

@[simp] lemma center_mem : c.center ∈ c.set := by
  cases c with
  | place => simp [center]
  | time t =>
    simp [center, TimeCell.mem_set, TimeCell.mid]
    constructor <;> linarith [t.lt]

lemma nonempty : c.set.Nonempty := ⟨_, c.center_mem⟩

open Classical in
lemma pole_apply (x) : c.pole x = if x ∈ c.set then 1 else 0 := rfl

@[simp] lemma pole_apply_mem {x} (h : x ∈ c.set) : c.pole x = 1 := by simp [pole_apply, h]
@[simp] lemma pole_apply_notMem {x} (h : x ∉ c.set) : c.pole x = 0 := by simp [pole_apply, h]
@[simp] lemma pole_center : c.pole c.center = 1 := by simp

lemma pole_nonneg : 0 ≤ c.pole := by
  intro x
  simp only [Pole.zero_apply, pole_apply]
  split <;> simp

lemma pole_pos : 0 < c.pole := lt_of_le_of_ne c.pole_nonneg fun h =>
  (zero_ne_one (α := ℝ)) (by simpa using congrArg (Pole.eval c.center) h)

lemma pole_le_pole {c d : Cell} : c.pole ≤ d.pole ↔ c.set ⊆ d.set := by
  constructor
  · intro h x hx
    by_contra hd
    exact not_le_of_gt (zero_lt_one (α := ℝ)) (by simpa [hx, hd] using h x)
  · intro h x
    by_cases hx : x ∈ c.set
    · simp [hx, h hx]
    · simpa [hx] using d.pole_nonneg x

lemma atLevel : c.pole.AtLevel c.F := by
  classical
  cases c
  · rw [place_F]
    constructor
    · intro x y h
      simp [pole_apply, h]
    · simp
  · rw [time_F]
    constructor
    · simp
    · intro x y h
      have ht := congrArg TimeType.t h
      have hg := congrArg TimeType.g h
      simp only [Level.resTime_t, Level.resTime_g] at ht hg
      simp [pole_apply, TimeCell.mem_set, ht, hg]

@[simp] lemma isPin_place : (place F v).pole.IsPin := by intro z; simp
@[simp] lemma isAnchor_time : (time t).pole.IsAnchor := by intro x; simp

open Classical in
lemma place_pole_inl (x) : (place F v).pole (.inl x) = if x.res F = v then 1 else 0 := by
  simp [pole_apply]

@[simp] lemma refines_refl : c.Refines c := ⟨le_rfl, le_rfl⟩

lemma Refines.trans {a b c : Cell} (h : a.Refines b) (h' : b.Refines c) : a.Refines c :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩

@[simp] lemma time_refines (a b) : (time a).Refines (time b) ↔ a.Refines b := by
  simp [Refines, set, TimeCell.Refines, Set.image_subset_image_iff Sum.inr_injective]

end Cell

namespace TimeCell

variable (t : TimeCell)

lemma pole_eq : t.pole = (Cell.time t).pole := rfl
lemma pole_nonneg : 0 ≤ t.pole := (Cell.time t).pole_nonneg
lemma pole_pos : 0 < t.pole := (Cell.time t).pole_pos
lemma atLevel : t.pole.AtLevel t.F := (Cell.time t).atLevel
@[simp] lemma isAnchor : t.pole.IsAnchor := Cell.isAnchor_time t
@[simp] lemma pole_inl (x) : t.pole (.inl x) = 0 := t.isAnchor _

open Classical in
lemma pole_inr (z) : t.pole (.inr z) = if z ∈ t.set then 1 else 0 := by
  simp [pole_eq, Cell.pole_apply]

end TimeCell

@[simp] lemma Label.inl_mem_baseSet (x v) : Sum.inl x ∈ Label.baseSet v ↔ x.base = v := by
  simp [Label.baseSet]

@[simp] lemma Label.inr_mem_baseSet (z v) : Sum.inr z ∉ Label.baseSet v := by
  simp [Label.baseSet]

namespace Pole

variable {p q : Pole}

lemma ext' (hx : ∀ x, p (.inl x) = q (.inl x)) (hz : ∀ z, p (.inr z) = q (.inr z)) : p = q :=
  ext (Sum.rec hx hz)

lemma lt_iff : p < q ↔ p ≤ q ∧ ∃ x, p x < q x := by
  rw [lt_iff_le_not_ge, q.le_iff]
  simp only [not_forall, not_le]

@[gcongr] lemma apply_mono (h : p ≤ q) (x : Label) : p x ≤ q x := h x

@[simp] lemma ofFun_toFun (p : Pole) : ofFun p = p := by simp [ofFun, p.generated]

lemma ofFun_eq {f : Label → ℝ} (p : Pole) (h : ∀ x, p x = f x) : ofFun f = p := by
  rw [← funext h, ofFun_toFun]

namespace AtLevel

lemma mono (hp : p.AtLevel F) (h : F ≤ L) : p.AtLevel L where
  place x y hxy := hp.place (by simpa using congrArg (Level.below h) hxy)
  time _ _ ht := hp.time (by simpa using congrArg (Level.restrTime h) ht)

lemma map₂ (hp : p.AtLevel F) (hq : q.AtLevel F) (f : ℝ → ℝ → ℝ) (hf) :
    (p.map₂ f hf q).AtLevel F where
  place _ _ h := by rw [map₂_apply, map₂_apply, hp.place h, hq.place h]
  time _ _ h := by rw [map₂_apply, map₂_apply, hp.time h, hq.time h]

lemma pin (hp : p.AtLevel F) : p.pin.AtLevel F := ⟨fun _ _ h => hp.place h, fun _ _ _ => rfl⟩

lemma anchor (hp : p.AtLevel F) : p.anchor.AtLevel F := ⟨fun _ _ _ => rfl, fun _ _ h => hp.time h⟩

@[simp] lemma zero (F : Level) : (0 : Pole).AtLevel F := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable (hp : p.AtLevel F) (hq : q.AtLevel F)
include hp

lemma map (f : ℝ → ℝ) (hf) : (p.map f hf).AtLevel F := hp.map₂ hp _ hf
lemma neg : (-p).AtLevel F := hp.map _ neg_zero
lemma smul (a : ℝ) : (a • p).AtLevel F := hp.map _ (smul_zero _)

include hq

lemma add : (p + q).AtLevel F := hp.map₂ hq _ (add_zero _)
lemma sub : (p - q).AtLevel F := hp.map₂ hq _ (sub_zero _)
lemma mul : (p * q).AtLevel F := hp.map₂ hq _ (mul_zero _)
lemma inf : (p ⊓ q).AtLevel F := hp.map₂ hq _ (min_self _)
lemma sup : (p ⊔ q).AtLevel F := hp.map₂ hq _ (max_self _)

omit hp hq

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Pole} (h : ∀ i ∈ s, (f i).AtLevel F) :
    (∑ i ∈ s, f i).AtLevel F :=
  Finset.sum_induction _ (fun x : Pole => x.AtLevel F) (fun _ _ => add) (zero F) h

end AtLevel

lemma down_eq (p : Pole) (F : Level) (v : Place F) :
    p.down F v = p (.inl (F.above v)) := by
  simp [down, AbsPlace.surjective_res F v, Level.above]

@[simp] lemma AtLevel.down_res (hp : p.AtLevel F) (x : AbsPlace) :
    p.down F (x.res F) = p (.inl x) := by rw [down_eq]; exact hp.place (Level.res_above _)

@[simp] lemma AtLevel.downTime_resTime (hp : p.AtLevel F) (z : TimeAxis) :
    p.downTime F (F.resTime z) = p (.inr z) :=
  hp.time (F.surjective_resTime _).choose_spec

lemma AtLevel.down_of_le (hp : p.AtLevel F) (h : F ≤ L) (w : Place L) :
    p.down L w = p.down F (Level.below h w) := by
  obtain ⟨x, rfl⟩ := AbsPlace.surjective_res L w
  rw [(hp.mono h).down_res, AbsPlace.below_res, hp.down_res]

lemma AtLevel.le_iff (hp : p.AtLevel F) (hq : q.AtLevel F) :
    p ≤ q ↔ (∀ v, p.down F v ≤ q.down F v) ∧
      (∀ z, p.downTime F z ≤ q.downTime F z) := by
  constructor
  · intro h
    exact ⟨fun v => by rw [down_eq, down_eq]; apply h, fun _ => h _⟩
  · rintro ⟨h, h'⟩ (x|z)
    · rw [← hp.down_res, ← hq.down_res]; apply h
    · rw [← hp.downTime_resTime, ← hq.downTime_resTime]; apply h'

section base

variable (v : Place ℚ)

open Classical in
lemma atBase_apply (x) : atBase v x = if x ∈ Label.baseSet v then 1 else 0 := rfl

open Classical in
lemma atBase_inl (x) : atBase v (.inl x) = if x.base = v then 1 else 0 := by
  simp [atBase_apply]

@[simp] lemma atBase_inr (z) : atBase v (.inr z) = 0 := by simp [atBase_apply]

@[simp] lemma isPin_atBase : (atBase v).IsPin := atBase_inr v

@[simp] lemma atLevel_atBase (F) : (atBase v).AtLevel F where
  place x y h := by
    classical
    have e : x.base = y.base := by rw [← x.below F, h, AbsPlace.below]
    simp [atBase_inl, e]
  time _ _ _ := by simp

lemma atBase_nonneg : 0 ≤ atBase v := by
  intro x
  rw [zero_apply, atBase_apply]
  split <;> simp

lemma atBase_pos : 0 < atBase v := by
  obtain ⟨x,rfl⟩ := AbsPlace.surjective_base v
  exact lt_iff.mpr ⟨atBase_nonneg _, .inl x, by simp [atBase_inl]⟩

lemma H_nonneg : 0 ≤ H := atBase_nonneg _
lemma H_pos : 0 < H := atBase_pos _
@[simp] lemma isPin_H : H.IsPin := isPin_atBase _
@[simp] lemma atLevel_H (F) : H.AtLevel F := atLevel_atBase _ F

end base

instance : Nontrivial Pole := ⟨0, H, H_pos.ne⟩

/-- Induction along the generators of the vector lattice. -/
@[elab_as_elim]
theorem induction_gen {motive : Pole → Prop}
    (zero : motive 0)
    (cell : ∀ c : Cell, motive c.pole)
    (base : ∀ v, motive (atBase v))
    (pin : ∀ p, motive p → motive p.pin)
    (anchor : ∀ p, motive p → motive p.anchor)
    (map₂ : ∀ f hf p q, motive p → motive q → motive (Pole.map₂ f hf p q))
    (p : Pole) : motive p := by
  suffices ∀ f, Generated f → ∀ h : Generated f, motive ⟨f, h⟩ from this p p.generated p.generated
  intro f h
  induction h with
  | zero => exact fun _ => zero
  | cell c => exact fun _ => cell c
  | base v => exact fun _ => base v
  | pin h ih => exact fun _ => pin _ (ih h)
  | anchor h ih => exact fun _ => anchor _ (ih h)
  | map₂ f hf h k ih ik => exact fun _ => map₂ f hf _ _ (ih h) (ik k)

lemma exists_atLevel (p : Pole) : ∃ F, p.AtLevel F := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  induction p using induction_gen with
  | zero => exact ⟨F, .zero F⟩
  | cell c => exact ⟨c.F, c.atLevel⟩
  | base v => exact ⟨F, atLevel_atBase v F⟩
  | pin _ ih => exact ⟨_, ih.choose_spec.pin⟩
  | anchor _ ih => exact ⟨_, ih.choose_spec.anchor⟩
  | map₂ f hf p q ih ik =>
    obtain ⟨F, h⟩ := ih
    obtain ⟨L, k⟩ := ik
    exact ⟨F ⊔ L, (h.mono le_sup_left).map₂ (k.mono le_sup_right) f hf⟩

lemma eventually_atLevel (p : Pole) : ∀ᶠ F in Filter.atTop, p.AtLevel F := by
  obtain ⟨F, h⟩ := p.exists_atLevel
  exact (Filter.eventually_ge_atTop F).mono (fun _ => h.mono)

end Pole

namespace Label

lemma measurableEmbedding_inl : MeasurableEmbedding (Sum.inl : _ → Label) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩

lemma measurableEmbedding_inr : MeasurableEmbedding (Sum.inr : _ → Label) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩

open MeasureTheory in
lemma measure (s : Set Label) : μ s = AbsPlace.μ (Sum.inl ⁻¹' s) + volume (Sum.inr ⁻¹' s) := by
  rw [μ, Measure.add_apply, measurableEmbedding_inl.map_apply, measurableEmbedding_inr.map_apply]

end Label

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
