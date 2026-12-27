module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-! Pin/anchor calculus, poles built at a finite level. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Pole

variable {p q : Pole}

lemma pin_add_anchor (p : Pole) : p.pin + p.anchor = p := by
  apply ext' <;> simp

lemma anchor_eq (p : Pole) : p.anchor = p - p.pin :=
  eq_sub_of_add_eq' (pin_add_anchor p)

@[simp] lemma isPin_pin (p : Pole) : p.pin.IsPin := fun _ => rfl
@[simp] lemma isAnchor_anchor (p : Pole) : p.anchor.IsAnchor := fun _ => rfl

lemma IsPin.pin_eq (h : p.IsPin) : p.pin = p := ext' (fun _ => rfl) (fun z => (h z).symm)
lemma IsAnchor.anchor_eq (h : p.IsAnchor) : p.anchor = p :=
  ext' (fun x => (h x).symm) (fun _ => rfl)
lemma IsPin.anchor_eq (h : p.IsPin) : p.anchor = 0 := ext' (fun _ => rfl) (fun z => h z)
lemma IsAnchor.pin_eq (h : p.IsAnchor) : p.pin = 0 := ext' (fun x => h x) (fun _ => rfl)

namespace IsPin

@[simp] lemma zero : (0 : Pole).IsPin := fun _ => rfl

lemma map₂ (hp : p.IsPin) (hq : q.IsPin) (f hf) : (p.map₂ f hf q).IsPin :=
  fun _ => by rw [map₂_apply, hp _, hq _, hf]

variable (hp : p.IsPin) (hq : q.IsPin)
include hp

lemma map (f : ℝ → ℝ) (hf) : (p.map f hf).IsPin := hp.map₂ hp _ hf
lemma neg : (-p).IsPin := hp.map _ neg_zero
lemma smul (a : ℝ) : (a • p).IsPin := hp.map _ (smul_zero _)

include hq

lemma add : (p + q).IsPin := hp.map₂ hq _ (add_zero _)
lemma sub : (p - q).IsPin := hp.map₂ hq _ (sub_zero _)
lemma mul : (p * q).IsPin := hp.map₂ hq _ (mul_zero _)
lemma inf : (p ⊓ q).IsPin := hp.map₂ hq _ (min_self _)
lemma sup : (p ⊔ q).IsPin := hp.map₂ hq _ (max_self _)

omit hp hq

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Pole} (h : ∀ i ∈ s, (f i).IsPin) :
    (∑ i ∈ s, f i).IsPin :=
  Finset.sum_induction _ (fun x : Pole => x.IsPin) (fun _ _ => add) zero h

end IsPin

namespace IsAnchor

@[simp] lemma zero : (0 : Pole).IsAnchor := fun _ => rfl

lemma map₂ (hp : p.IsAnchor) (hq : q.IsAnchor) (f hf) : (p.map₂ f hf q).IsAnchor :=
  fun _ => by rw [map₂_apply, hp _, hq _, hf]

variable (hp : p.IsAnchor) (hq : q.IsAnchor)
include hp

lemma map (f : ℝ → ℝ) (hf) : (p.map f hf).IsAnchor := hp.map₂ hp _ hf
lemma neg : (-p).IsAnchor := hp.map _ neg_zero
lemma smul (a : ℝ) : (a • p).IsAnchor := hp.map _ (smul_zero _)

include hq

lemma add : (p + q).IsAnchor := hp.map₂ hq _ (add_zero _)
lemma sub : (p - q).IsAnchor := hp.map₂ hq _ (sub_zero _)
lemma mul : (p * q).IsAnchor := hp.map₂ hq _ (mul_zero _)
lemma inf : (p ⊓ q).IsAnchor := hp.map₂ hq _ (min_self _)
lemma sup : (p ⊔ q).IsAnchor := hp.map₂ hq _ (max_self _)

omit hp hq

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Pole} (h : ∀ i ∈ s, (f i).IsAnchor) :
    (∑ i ∈ s, f i).IsAnchor :=
  Finset.sum_induction _ (fun x : Pole => x.IsAnchor) (fun _ _ => add) zero h

end IsAnchor

section

variable (p q)

@[simp] lemma pin_zero : (0 : Pole).pin = 0 := by apply ext' <;> simp
@[simp] lemma pin_neg : (-p).pin = -p.pin := by apply ext' <;> simp
@[simp] lemma pin_smul (a : ℝ) : (a • p).pin = a • p.pin := by apply ext' <;> simp
@[simp] lemma pin_add : (p + q).pin = p.pin + q.pin := by apply ext' <;> simp
@[simp] lemma pin_sub : (p - q).pin = p.pin - q.pin := by apply ext' <;> simp
@[simp] lemma pin_mul : (p * q).pin = p.pin * q.pin := by apply ext' <;> simp
@[simp] lemma pin_inf : (p ⊓ q).pin = p.pin ⊓ q.pin := by apply ext' <;> simp
@[simp] lemma pin_sup : (p ⊔ q).pin = p.pin ⊔ q.pin := by apply ext' <;> simp
@[simp] lemma pin_sum {ι : Type*} (s : Finset ι) (f : ι → Pole) :
    (∑ i ∈ s, f i).pin = ∑ i ∈ s, (f i).pin := by apply ext' <;> simp

@[simp] lemma pin_pin : p.pin.pin = p.pin := by apply ext' <;> simp
@[simp] lemma anchor_pin : p.pin.anchor = 0 := by apply ext' <;> simp

@[simp] lemma anchor_zero : (0 : Pole).anchor = 0 := by apply ext' <;> simp
@[simp] lemma anchor_neg : (-p).anchor = -p.anchor := by apply ext' <;> simp
@[simp] lemma anchor_smul (a : ℝ) : (a • p).anchor = a • p.anchor := by apply ext' <;> simp
@[simp] lemma anchor_add : (p + q).anchor = p.anchor + q.anchor := by apply ext' <;> simp
@[simp] lemma anchor_sub : (p - q).anchor = p.anchor - q.anchor := by apply ext' <;> simp
@[simp] lemma anchor_mul : (p * q).anchor = p.anchor * q.anchor := by apply ext' <;> simp
@[simp] lemma anchor_inf : (p ⊓ q).anchor = p.anchor ⊓ q.anchor := by apply ext' <;> simp
@[simp] lemma anchor_sup : (p ⊔ q).anchor = p.anchor ⊔ q.anchor := by apply ext' <;> simp
@[simp] lemma anchor_sum {ι : Type*} (s : Finset ι) (f : ι → Pole) :
    (∑ i ∈ s, f i).anchor = ∑ i ∈ s, (f i).anchor := by apply ext' <;> simp

@[simp] lemma pin_anchor : p.anchor.pin = 0 := by apply ext' <;> simp
@[simp] lemma anchor_anchor : p.anchor.anchor = p.anchor := by apply ext' <;> simp

end

lemma pin_mono : Monotone pin := Monotone.of_map_inf pin_inf
lemma anchor_mono : Monotone anchor := Monotone.of_map_inf anchor_inf

lemma pin_nonneg (hp : 0 ≤ p) : 0 ≤ p.pin := by simpa using pin_mono hp
lemma anchor_nonneg (hp : 0 ≤ p) : 0 ≤ p.anchor := by simpa using anchor_mono hp

lemma le_parts : p ≤ q ↔ p.pin ≤ q.pin ∧ p.anchor ≤ q.anchor :=
  ⟨fun h => ⟨pin_mono h, anchor_mono h⟩, fun ⟨hp,hq⟩ => by
    rw [← p.pin_add_anchor, ← q.pin_add_anchor]; exact add_le_add hp hq⟩

lemma pin_le (hp : 0 ≤ p) : p.pin ≤ p := le_parts.mpr (by simp [anchor_nonneg hp])
lemma anchor_le (hp : 0 ≤ p) : p.anchor ≤ p := le_parts.mpr (by simp [pin_nonneg hp])

section down

variable (p q) (F : Level) (v : Place F)

@[gcongr] lemma down_mono (h : p ≤ q) : p.down F v ≤ q.down F v := by
  rw [down_eq, down_eq]; apply h

@[simp] lemma down_zero : (0 : Pole).down F v = 0 := by rw [down_eq]; rfl
@[simp] lemma down_neg : (-p).down F v = -p.down F v := by simp [down_eq]
@[simp] lemma down_add : (p + q).down F v = p.down F v + q.down F v := by simp [down_eq]
@[simp] lemma down_sub : (p - q).down F v = p.down F v - q.down F v := by simp [down_eq]
@[simp] lemma down_smul (r : ℝ) : (r • p).down F v = r * p.down F v := by simp [down_eq]
@[simp] lemma down_mul : (p * q).down F v = p.down F v * q.down F v := by simp [down_eq]
@[simp] lemma down_inf : (p ⊓ q).down F v = p.down F v ⊓ q.down F v := by simp [down_eq]
@[simp] lemma down_sup : (p ⊔ q).down F v = p.down F v ⊔ q.down F v := by simp [down_eq]
@[simp] lemma down_sum {ι : Type*} (s : Finset ι) (f : ι → Pole) :
    (∑ i ∈ s, f i).down F v = ∑ i ∈ s, (f i).down F v := by simp [down_eq]

@[simp] lemma down_pin : p.pin.down F v = p.down F v := by simp [down_eq]
@[simp] lemma down_anchor : p.anchor.down F v = 0 := by simp [down_eq]

open Classical in
lemma down_atBase (w : Place ℚ) :
    (atBase w).down F v = if v.below ℚ = w then 1 else 0 := by
  simp [down_eq, atBase_inl]

open Classical in
lemma down_place (w : Place F) :
    (Cell.place F w).pole.down F v = if v = w then 1 else 0 := by
  simp [down_eq, Cell.place_pole_inl]

end down

lemma down_nonneg {F : Level} (hp : 0 ≤ p) (v : Place F) : 0 ≤ p.down F v := by
  rw [down_eq]; apply hp

section level

variable (F : Level) (f : Place F →₀ ℝ)

@[simp] lemma isPin_ofPlaces : (ofPlaces F f).IsPin :=
  IsPin.sum (fun _ _ => (Cell.isPin_place _ _).smul _)

@[simp] lemma atLevel_ofPlaces : (ofPlaces F f).AtLevel F :=
  AtLevel.sum (fun _ _ => (Cell.atLevel _).smul _)

@[simp] lemma width_ofPlaces :
    (ofPlaces F f).width = f.sum (fun v r => r * F.mass v) := by
  simp [ofPlaces, Finsupp.sum]

@[simp] lemma down_ofPlaces (v) : (ofPlaces F f).down F v = f v := by
  classical
  simp [ofPlaces, Finsupp.sum, down_place]

  exact Eq.symm

@[simp] lemma ofPlaces_inl (x) : ofPlaces F f (.inl x) = f (x.res F) := by
  rw [← (atLevel_ofPlaces F f).down_res, down_ofPlaces]

@[simp] lemma ofPlaces_inr (z) : ofPlaces F f (.inr z) = 0 := isPin_ofPlaces F f z

lemma ofPlaces_le {f g : Place F →₀ ℝ} :
    ofPlaces F f ≤ ofPlaces F g ↔ ∀ v, f v ≤ g v := by
  constructor
  · intro h v
    simpa using h (.inl (F.above v))
  · rintro h (x|z)
    · simpa using h (x.res F)
    · simp

@[simp] lemma ofPlaces_single (v : Place F) (r : ℝ) :
    ofPlaces F (Finsupp.single v r) = r • (Cell.place F v).pole := by
  simp [ofPlaces]

end level

section uniform

variable (f : Place ℚ →₀ ℝ)

@[simp] lemma isPin_uniform : (uniform f).IsPin :=
  IsPin.sum (fun _ _ => (isPin_atBase _).smul _)

@[simp] lemma atLevel_uniform (F) : (uniform f).AtLevel F :=
  AtLevel.sum (fun _ _ => (atLevel_atBase _ _).smul _)

@[simp] lemma width_uniform : (uniform f).width = f.sum (fun _ r => r) := by
  simp [uniform, Finsupp.sum]

@[simp] lemma uniform_inl (x) : uniform f (.inl x) = f x.base := by
  classical
  simp [uniform, Finsupp.sum, atBase_inl]
  exact Eq.symm

@[simp] lemma uniform_inr (z) : uniform f (.inr z) = 0 := isPin_uniform f z

@[simp] lemma down_uniform (F : Level) (v : Place F) :
    (uniform f).down F v = f (v.below ℚ) := by simp [down_eq]

lemma uniform_le {f g : Place ℚ →₀ ℝ} :
    uniform f ≤ uniform g ↔ ∀ v, f v ≤ g v := by
  constructor
  · intro h v
    obtain ⟨x,rfl⟩ := AbsPlace.surjective_base v
    simpa using h (.inl x)
  · rintro h (x|z)
    · simpa using h x.base
    · simp

@[simp] lemma uniform_single (v : Place ℚ) (r : ℝ) :
    uniform (Finsupp.single v r) = r • atBase v := by simp [uniform]

@[simp] lemma uniform_zero : uniform 0 = 0 := by simp [uniform]

variable (g : Place ℚ →₀ ℝ)

@[simp] lemma uniform_add : uniform (f + g) = uniform f + uniform g := by apply ext' <;> simp
@[simp] lemma uniform_neg : uniform (-f) = -uniform f := by apply ext' <;> simp
@[simp] lemma uniform_sub : uniform (f - g) = uniform f - uniform g := by apply ext' <;> simp
@[simp] lemma uniform_smul (r : ℝ) : uniform (r • f) = r • uniform f := by apply ext' <;> simp

end uniform

/-- Finite set of rational places hit by the support. -/
def baseSupport (p : Pole) : Set (Place ℚ) :=
  AbsPlace.base '' {x | p (.inl x) ≠ 0}

lemma mem_baseSupport {x} (h : p (.inl x) ≠ 0) : x.base ∈ p.baseSupport :=
  ⟨x, h, rfl⟩

lemma finite_baseSupport (p : Pole) : p.baseSupport.Finite := by
  induction p using induction with
  | zero => simp [baseSupport]
  | cell c r =>
    cases c with
    | time => simp [baseSupport]
    | place F v =>
      apply (Set.finite_singleton (v.below ℚ)).subset
      rintro _ ⟨x, hx, rfl⟩
      by_cases h : x.res F = v
      · subst v; simp
      · exact (hx (by simp [h])).elim
  | add p q hp hq =>
    apply (hp.union hq).subset
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : p (.inl x) = 0
    · right; exact mem_baseSupport (by simpa [h] using hx)
    · left; exact mem_baseSupport h

lemma finite_support_down (p : Pole) (F : Level) :
    (Function.support (p.down F)).Finite := by
  apply (p.finite_baseSupport.biUnion (fun v _ => F.finite_base v)).subset
  intro v hv
  have h : p (.inl (F.above v)) ≠ 0 := by rw [← down_eq]; exact hv
  exact Set.mem_biUnion (mem_baseSupport h) (by simp)

def downFinsupp (p : Pole) (F : Level) : Place F →₀ ℝ :=
  Finsupp.ofSupportFinite _ (p.finite_support_down F)

@[simp] lemma downFinsupp_apply (p : Pole) (F : Level) (v) :
    p.downFinsupp F v = p.down F v := rfl

lemma AtLevel.pin_eq_ofPlaces {F} (hp : p.AtLevel F) :
    p.pin = ofPlaces F (p.downFinsupp F) := by
  apply ext' <;> simp [hp.down_res]

lemma AtLevel.width_pin {F} (hp : p.AtLevel F) :
    p.pin.width = ∑ᶠ v : Place F, p.down F v * F.mass v := by
  rw [hp.pin_eq_ofPlaces, width_ofPlaces]

  rw [Finsupp.sum]
  simp only [downFinsupp_apply]
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro v hv
  rw [Finset.mem_coe, Finsupp.mem_support_iff, downFinsupp_apply]
  exact left_ne_zero_of_mul hv

end Pole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
