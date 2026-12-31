module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Staff
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.GField
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.LFieldGroup
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Pin poles

A pin assigns signed durations to pin points. Finite rational support, cylindrical.

* `PinPoint`: normalized absolute value.
* `Pin`: vector lattice, see `Voice` for general operations.
* Read at every sufficiently high finite level (`Pin.Through`).
* `Pin.width`: weighted sum at any reading level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

/-- A place of the algebraic closure. -/
structure PinPoint where
  abv : AbsoluteValue (AlgClosure ℚ) ℝ
  rational : Place ℚ
  abv_rat (x : ℚ) : abv (algebraMap ℚ _ x) = rational.abv x

namespace PinPoint

attribute [simp] abv_rat

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (x : PinPoint) (j : K →+* AlgClosure ℚ)

@[ext] lemma ext {x y : PinPoint} (h : x.abv = y.abv) : x = y := by
  have : x.rational = y.rational := Place.ext fun r ↦ by rw [← abv_rat, h, abv_rat]
  cases x; cases y; congr

lemma exists_restrict : ∃ v : Place K, ∀ y, v.abv y = x.abv (j y) := by
  obtain ⟨v, h, _⟩ := x.rational.exists_of_abv (algebraMap ℚ K) (x.abv.comp j.injective)
    (fun r ↦ by change x.abv (j.toRatAlgHom _) = _; rw [j.toRatAlgHom.commutes, abv_rat])
  exact ⟨v, fun y ↦ by rw [h]; rfl⟩

/-- Restriction along an arbitrary embedding of a number field. -/
def restrict : Place K := (x.exists_restrict j).choose

lemma abv_restrict (y : K) : (x.restrict j).abv y = x.abv (j y) :=
  (x.exists_restrict j).choose_spec _

@[simp] lemma restrict_rat : x.restrict (algebraMap ℚ _) = x.rational :=
  Place.ext fun r ↦ by rw [abv_restrict, abv_rat]

lemma rational_restrict : (x.restrict j).restrict (algebraMap ℚ _) = x.rational :=
  Place.ext fun r ↦ by
    rw [Place.abv_restrict, abv_restrict]
    change x.abv (j.toRatAlgHom _) = _
    rw [j.toRatAlgHom.commutes, abv_rat]

lemma restrict_comp (i : L →+* K) : x.restrict (j.comp i) = (x.restrict j).restrict i :=
  Place.ext fun _ ↦ by rw [abv_restrict, Place.abv_restrict, abv_restrict]; rfl

lemma restrict_surjective : Surjective (fun x : PinPoint ↦ x.restrict j) := by
  intro v
  let f := ClosureHom.ofEmb (algebraMap ℚ K) j j.toRatAlgHom.commutes
  let a := (IsAbsoluteValue.toAbsoluteValue norm).comp (v.loc.bar.comp f.bar).injective
  have hf : f.emb f.finite = j := ClosureHom.ofEmb_emb ..
  have he (y : K) : a (j y) = v.abv y := by
    change ‖v.loc.bar (f.bar _)‖ = _
    have : f.bar (j y) = algebraMap K _ y := by simpa only [hf] using f.bar_emb f.finite y
    rw [this, v.loc.commutes, v.loc_base, norm_algebraMap', v.norm_algebraMap]
  refine ⟨⟨a, v.restrict (algebraMap ℚ _), fun r ↦ ?_⟩, Place.ext fun y ↦
    (abv_restrict ..).trans (he y)⟩
  rw [← j.toRatAlgHom.commutes r, Place.abv_restrict]
  exact he _

/-- Restriction along a located field embedding. -/
def place (F : LField) : Place F := x.restrict F.emb

lemma place_surjective (F : LField) : Surjective (fun x : PinPoint ↦ x.place F) :=
  restrict_surjective _

lemma abv_place (F : LField) (y : F) : (x.place F).abv y = x.abv (F.emb y) :=
  abv_restrict ..

@[simp] lemma rational_place (F : LField) :
    (x.place F).restrict (algebraMap ℚ _) = x.rational := rational_restrict ..

lemma restrict_place {F E : LField} (h : F ≤ E) :
    (x.place E).restrict (LField.incl h) = x.place F :=
  Place.ext fun _ ↦ by rw [Place.abv_restrict, abv_place, LField.emb_incl, abv_place]

lemma restrict_mapEmb {F : LField} (h : LField.ofEmb j ≤ F) :
    (x.place F).restrict (LField.mapEmb h) = x.restrict j :=
  Place.ext fun _ ↦ by rw [Place.abv_restrict, abv_place, LField.emb_mapEmb, abv_restrict]

lemma rational_surjective : Surjective rational := by
  intro v
  obtain ⟨x, hx⟩ := restrict_surjective (algebraMap ℚ _) v
  exact ⟨x, x.restrict_rat.symm.trans hx⟩

instance : Nonempty PinPoint := rational_surjective.nonempty

instance : MulAction (AbsGal ℚ) PinPoint where
  smul σ x := {
    abv := x.abv.comp (σ⁻¹).toRingEquiv.toRingHom.injective
    rational := x.rational
    abv_rat r := by
      change x.abv (σ⁻¹ _) = _
      rw [(σ⁻¹).commutes, abv_rat]
  }
  one_smul _ := ext (by ext; rfl)
  mul_smul _ _ _ := ext (by ext; rfl)

lemma abv_smul (σ : AbsGal ℚ) (a : AlgClosure ℚ) :
    (σ • x).abv a = x.abv (σ⁻¹ a) := rfl

@[simp] lemma rational_smul (σ : AbsGal ℚ) : (σ • x).rational = x.rational := rfl

end PinPoint

lemma cofinal_galois (F : LField) : ∃ G : GField, F ≤ G.toLField := by
  obtain ⟨H, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    F.U.isOpen (F.U.one_mem)
  exact ⟨.fixed H.toOpenSubgroup inferInstance, by rw [← LField.U_le, GField.U_fixed]; exact h⟩

open Filter

namespace Pin

structure Good (f : PinPoint → ℝ) : Prop where
  finite : ∀ᶠ v in cofinite, ∀ x : PinPoint, x.rational = v → f x = 0
  factors : ∀ᶠ F in atTop, FactorsThrough f (fun x ↦ x.place F)

def staff : Staff PinPoint where
  test := Good
  zero := ⟨Eventually.of_forall (by simp), Eventually.of_forall (fun _ _ _ _ ↦ rfl)⟩
  add h k := {
    finite := by
      filter_upwards [h.finite, k.finite] with _ a b x hx
      simp [a x hx, b x hx]
    factors := by
      filter_upwards [h.factors, k.factors] with _ a b x y hx
      simp [a hx, b hx]
  }
  sup h k := {
    finite := by
      filter_upwards [h.finite, k.finite] with _ a b x hx
      simp [a x hx, b x hx]
    factors := by
      filter_upwards [h.factors, k.factors] with _ a b x y hx
      simp [a hx, b hx]
  }
  smul _ _ h := {
    finite := by
      filter_upwards [h.finite] with _ a x hx
      simp [a x hx]
    factors := by
      filter_upwards [h.factors] with _ a x y hx
      simp [a hx]
  }

end Pin

/-- Finite-level pin description. -/
abbrev Pin := Voice Pin.staff

namespace Pin

variable {F E : LField}

lemma good (p : Pin) : Good p := p.valid

lemma finite (p : Pin) : ∀ᶠ v in cofinite, ∀ x : PinPoint, x.rational = v → p x = 0 :=
  p.good.finite

/-- Finite level condition. -/
def Through (p : Pin) (F : LField) : Prop := FactorsThrough p (fun x ↦ x.place F)

lemma eventually_through (p : Pin) : ∀ᶠ F in atTop, p.Through F :=
  p.good.factors

lemma Through.mono {p : Pin} (h : p.Through F) (hFE : F ≤ E) : p.Through E := by
  intro x y e
  apply h
  dsimp only at e ⊢
  rw [← x.restrict_place hFE, ← y.restrict_place hFE, e]

lemma eventually_galois (p : Pin) : ∀ᶠ E : GField in atTop, p.Through E := by
  obtain ⟨F, h⟩ := p.eventually_through.exists
  obtain ⟨E, hE⟩ := cofinal_galois F
  filter_upwards [eventually_ge_atTop E] with _ h'
  exact h.mono (hE.trans h')

lemma through_zero : Through 0 F := fun _ _ _ ↦ rfl

namespace Through

variable {p q : Pin}

lemma add (hp : p.Through F) (hq : q.Through F) : (p + q).Through F :=
  fun _ _ h ↦ by simp [hp h, hq h]

lemma smul (hp : p.Through F) (r : ℝ) : (r • p).Through F :=
  fun _ _ h ↦ by simp [hp h]

lemma sup (hp : p.Through F) (hq : q.Through F) : (p ⊔ q).Through F :=
  fun _ _ h ↦ by simp [hp h, hq h]

lemma inf (hp : p.Through F) (hq : q.Through F) : (p ⊓ q).Through F :=
  fun _ _ h ↦ by simp [hp h, hq h]

lemma neg (hp : p.Through F) : (-p).Through F := fun _ _ h ↦ by simp [hp h]

lemma sub (hp : p.Through F) (hq : q.Through F) : (p - q).Through F :=
  fun _ _ h ↦ by simp [hp h, hq h]

end Through

/-- A point over a given place. -/
def over (F : LField) (v : Place F) : PinPoint := ((PinPoint.place_surjective F) v).choose

@[simp] lemma place_over (F : LField) (v : Place F) : (over F v).place F = v :=
  ((PinPoint.place_surjective F) v).choose_spec

lemma finite_over (p : Pin) (F : LField) : (support (fun v ↦ p (over F v))).Finite := by
  have h : Tendsto (fun v : Place F ↦ v.restrict (algebraMap ℚ F)) cofinite cofinite := by
    apply le_cofinite_iff_eventually_ne.mpr
    intro v
    rw [eventually_map, eventually_cofinite]
    simpa using (Place.finite_fiber (algebraMap ℚ F) v)
  change ∀ᶠ v in cofinite, p (over F v) = 0
  filter_upwards [h.eventually p.finite] with v hv
  exact hv _ (by rw [← PinPoint.rational_place _ F, place_over])

/-- Durations at chosen points over the level; meaningful when factoring through the level. -/
def down (p : Pin) (F : LField) : Place F →₀ ℝ := .ofSupportFinite _ (p.finite_over F)

lemma down_apply (p : Pin) (F : LField) (v : Place F) : p.down F v = p (over F v) := rfl

lemma Through.down {p : Pin} (h : p.Through F) (x : PinPoint) : p.down F (x.place F) = p x :=
  h (place_over ..)

variable {K : Type} [Field K] [NumberField K] (j : K →+* AlgClosure ℚ)

/-- Pin at explicit embedded field places. -/
def atField : (Place K →₀ ℝ) →ₗ[ℝ] Pin where
  toFun f := ⟨fun x ↦ f (x.restrict j), show Good _ from {
    finite := by
      filter_upwards [(f.support.finite_toSet.image
        (fun v ↦ v.restrict (algebraMap ℚ K))).eventually_cofinite_notMem] with v hv x hx
      by_contra h
      exact hv ⟨x.restrict j, Finsupp.mem_support_iff.mpr h, (x.rational_restrict j).trans hx⟩
    factors := by
      filter_upwards [eventually_ge_atTop (LField.ofEmb j)] with F h x y e
      dsimp only at e ⊢
      rw [← x.restrict_mapEmb j h, ← y.restrict_mapEmb j h, e]
  }⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma atField_apply (f : Place K →₀ ℝ) (x : PinPoint) :
    atField j f x = f (x.restrict j) := rfl

lemma through_atField (f : Place K →₀ ℝ) (h : LField.ofEmb j ≤ F) :
    (atField j f).Through F := by
  intro x y e
  dsimp only at e
  simp [← x.restrict_mapEmb j h, ← y.restrict_mapEmb j h, e]

@[simp] lemma atField_le (f g : Place K →₀ ℝ) :
    atField j f ≤ atField j g ↔ (∀ v, f v ≤ g v) :=
  by rw [(PinPoint.restrict_surjective j).forall]; rfl

/-- Lift pins from a level. -/
def up (F : LField) : (Place F →₀ ℝ) →ₗ[ℝ] Pin := atField F.emb

@[simp] lemma up_apply (f : Place F →₀ ℝ) (x : PinPoint) :
    up F f x = f (x.place F) := rfl

lemma through_up (F : LField) (f : Place F →₀ ℝ) : (up F f).Through F :=
  fun _ _ h ↦ congrArg f h

lemma Through.up_down {p : Pin} (h : p.Through F) : up F (p.down F) = p :=
  Voice.ext h.down

@[simp] lemma down_up (f : Place F →₀ ℝ) : (up F f).down F = f :=
  Finsupp.ext fun _ ↦ by simp [down_apply]

/-- Weighted sum with absolute local-degree weights. -/
def charge : (Place K →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ Place.weight

lemma charge_single (v : Place K) (c : ℝ) :
    charge (Finsupp.single v c) = c * v.weight := Finsupp.linearCombination_single ..

lemma charge_eq (f : Place K →₀ ℝ) :
    charge f = ∑ᶠ v, v.weight * f v := by
  rw [charge, Finsupp.linearCombination_apply,
    finsum_eq_sum_of_support_subset _ (s := f.support)]
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
  · intro v hv
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv)

/-- Level estimate (exact if the level suffices). -/
def amount (F : LField) : Pin →ₗ[ℝ] ℝ :=
  charge.comp
    ({ toFun := (·.down F)
       map_add' := fun _ _ ↦ Finsupp.ext (fun _ ↦ rfl)
       map_smul' := fun _ _ ↦ Finsupp.ext (fun _ ↦ rfl) } :
       Pin →ₗ[ℝ] (Place F →₀ ℝ))

lemma amount_atField (f : Place K →₀ ℝ) (h : LField.ofEmb j ≤ F) :
    amount F (atField j f) = charge f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hf hg => simp [hf, hg]
  | single v c =>
    rw [charge_single]
    change charge ((atField j _).down F) = _
    rw [charge_eq]
    simp only [down_apply, atField_apply, ← PinPoint.restrict_mapEmb _ j h, place_over]
    rw [finsum_eq_sum_of_support_subset _ (s := v.over (LField.mapEmb h))]
    · rw [← Place.sum_weight_over v (LField.mapEmb h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun w hw ↦ by rw [(Place.mem_over ..).mp hw, Finsupp.single_eq_same,
        mul_comm]
    · intro w hw
      rw [mem_support] at hw
      exact (Place.mem_over ..).mpr (by by_contra e; simp [Ne.symm e] at hw)

lemma exists_final (p : Pin) : ∃ r, ∀ᶠ F in atTop, amount F p = r := by
  obtain ⟨F, h⟩ := p.eventually_through.exists
  rw [← h.up_down]
  refine ⟨charge (p.down F), ?_⟩
  filter_upwards [eventually_ge_atTop (LField.ofEmb F.emb)] with E hE
  exact amount_atField _ _ hE

/-- Width of a pin. Computed using place weights. -/
def width : Pin →ₗ[ℝ] ℝ where
  toFun p := (exists_final p).choose
  map_add' p q := by
    obtain ⟨_, h, h₁, h₂⟩ := ((exists_final (p + q)).choose_spec.and
      ((exists_final p).choose_spec.and (exists_final q).choose_spec)).exists
    rw [← h, map_add, h₁, h₂]
  map_smul' r p := by
    obtain ⟨_, h, h₁⟩ := ((exists_final (r • p)).choose_spec.and (exists_final p).choose_spec).exists
    rw [← h, map_smul, h₁]; rfl

lemma width_atField (f : Place K →₀ ℝ) :
    width (atField j f) = charge f := by
  obtain ⟨F, h, hF⟩ := ((exists_final (atField j f)).choose_spec.and
    (eventually_ge_atTop (LField.ofEmb j))).exists
  exact h.symm.trans (amount_atField _ _ hF)

lemma width_up (F : LField) (f : Place F →₀ ℝ) : width (up F f) = charge f :=
  width_atField _ _

lemma Through.width {p : Pin} (h : p.Through F) : Pin.width p = charge (p.down F) :=
  (congrArg Pin.width h.up_down).symm.trans (width_up ..)

lemma width_eq {p : Pin} (h : p.Through F) :
    width p = ∑ᶠ v, v.weight * p.down F v := h.width.trans (charge_eq _)

lemma width_nonneg {p : Pin} (hp : 0 ≤ p) : 0 ≤ width p := by
  obtain ⟨F, h⟩ := p.eventually_through.exists
  rw [width_eq h]
  exact finsum_nonneg fun v ↦ mul_nonneg v.weight_pos.le (hp _)

lemma width_mono : Monotone width := fun _ _ h ↦ by
  rw [← sub_nonneg, ← map_sub]; exact width_nonneg (sub_nonneg.mpr h)

open scoped Classical

/-- Unit duration at the given place. -/
def stud (F : LField) (v : Place F) : Pin := up F (Finsupp.single v 1)

@[simp] lemma stud_apply (F : LField) (v : Place F) (x : PinPoint) :
    stud F v x = if x.place F = v then 1 else 0 := by
  simp [stud, Finsupp.single_apply, eq_comm]

lemma through_stud (F : LField) (v : Place F) : (stud F v).Through F :=
  through_up _ _

@[simp] lemma width_stud (F : LField) (v : Place F) : width (stud F v) = v.weight := by
  rw [stud, width_up, charge_single, one_mul]

lemma stud_nonneg (F : LField) (v : Place F) : 0 ≤ stud F v := by
  intro x
  simp
  split <;> simp

lemma Through.stud_le {p : Pin} (h : p.Through F) (hp : 0 ≤ p) (x : PinPoint) :
    p x • stud F (x.place F) ≤ p := by
  intro y
  simp only [Voice.smul_apply, stud_apply]
  split
  · rename_i e; exact (mul_one _).le.trans (h e).ge
  · rw [mul_zero]; exact hp _

lemma width_pos {p : Pin} (hp : 0 < p) : 0 < width p := by
  obtain ⟨F, h⟩ := p.eventually_through.exists
  obtain ⟨x, hx⟩ := not_forall.mp hp.not_ge
  apply lt_of_lt_of_le _ (width_mono (h.stud_le hp.le x))
  rw [map_smul, width_stud]
  exact mul_pos (lt_of_not_ge hx) (Place.weight_pos _)

lemma Through.expand {p : Pin} (h : p.Through F) :
    ∑ v ∈ (p.down F).support, p.down F v • stud F v = p := by
  ext x
  simp [mul_ite, h.down]
  exact Eq.symm

/-- Unit duration at a rational place. -/
def base (v : Place ℚ) : Pin := atField (algebraMap ℚ _) (Finsupp.single v 1)

@[simp] lemma base_apply (v : Place ℚ) (x : PinPoint) :
    base v x = if x.rational = v then 1 else 0 := by
  simp [base, Finsupp.single_apply, eq_comm]

lemma through_base (v : Place ℚ) (F : LField) : (base v).Through F := by
  intro x y e
  dsimp only at e
  rw [base_apply, base_apply, ← x.rational_place F, ← y.rational_place F, e]

@[simp] lemma width_base (v : Place ℚ) : width (base v) = 1 := by
  rw [base, width_atField, charge_single, one_mul, Place.weight_rat]

lemma base_nonneg (v : Place ℚ) : 0 ≤ base v := by
  intro x; simp; split <;> simp

lemma finite_range (p : Pin) : (Set.range p).Finite := by
  obtain ⟨F, h⟩ := p.eventually_through.exists
  rw [← h.up_down]
  let f := p.down F
  refine ((f.support.finite_toSet.image f).insert 0).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases h : f (x.place F) = 0
  · exact .inl h
  · exact .inr ⟨_, Finsupp.mem_support_iff.mpr h, rfl⟩

lemma bdd (p : Pin) : ∃ C, ∀ x, |p x| ≤ C := by
  obtain ⟨C, h⟩ := (p.finite_range.image abs).bddAbove
  exact ⟨C, fun x ↦ h ⟨_, Set.mem_range_self x, rfl⟩⟩

/-- Cut by a set of rational places. -/
def cut (s : Set (Place ℚ)) : Pin →ₗ[ℝ] Pin where
  toFun p := ⟨fun x ↦ if x.rational ∈ s then p x else 0, show Good _ from {
    finite := by
      filter_upwards [p.finite] with _ hv x hx
      simp [hv _ hx]
    factors := by
      filter_upwards [p.eventually_through] with F h x y e
      dsimp only at e ⊢
      rw [h e, ← x.rational_place F, ← y.rational_place F, e]
  }⟩
  map_add' _ _ := Voice.ext fun x ↦ by simp; split <;> simp
  map_smul' _ _ := Voice.ext fun x ↦ by simp

@[simp] lemma cut_apply (s : Set (Place ℚ)) (p : Pin) (x : PinPoint) :
    cut s p x = if x.rational ∈ s then p x else 0 := rfl

lemma Through.cut {p : Pin} (h : p.Through F) (s : Set (Place ℚ)) : (Pin.cut s p).Through F := by
  intro x y e
  dsimp only at e
  rw [cut_apply, cut_apply, h e, ← x.rational_place F, ← y.rational_place F, e]

lemma exists_smul (σ : AbsGal ℚ) (p : Pin) :
    ∃ q : Pin, (∀ x, q x = p (σ⁻¹ • x)) ∧ width q = width p := by
  obtain ⟨F, h⟩ := p.eventually_through.exists
  let k := σ.toRingEquiv.toRingHom.comp F.emb
  refine ⟨atField k (p.down F), fun x ↦ ?_, (width_atField _ _).trans h.width.symm⟩
  have e : x.restrict k = (σ⁻¹ • x).place F := by
    apply Place.ext
    intro y
    rw [PinPoint.abv_restrict, PinPoint.abv_place, PinPoint.abv_smul, inv_inv]
    rfl
  rw [atField_apply, e, h.down]

instance : SMul (AbsGal ℚ) Pin := ⟨fun σ p ↦ (exists_smul σ p).choose⟩

@[simp] lemma galois_apply (σ : AbsGal ℚ) (p : Pin) (x : PinPoint) :
    (σ • p) x = p (σ⁻¹ • x) := (exists_smul σ p).choose_spec.1 x

@[simp] lemma width_galois (σ : AbsGal ℚ) (p : Pin) : width (σ • p) = width p :=
  (exists_smul σ p).choose_spec.2

instance : DistribMulAction (AbsGal ℚ) Pin where
  one_smul _ := Voice.ext fun x ↦ by simp
  mul_smul _ _ _ := Voice.ext fun x ↦ by simp [mul_smul]
  smul_zero _ := Voice.ext fun x ↦ by simp
  smul_add _ _ _ := Voice.ext fun x ↦ by simp

/-- The pin at infinity. -/
def H : Pin := base (.infinite default)

lemma H_nonneg : 0 ≤ H := base_nonneg _

@[simp] lemma width_H : width H = 1 := width_base _

end Pin

end OAI.NumberTheory.Langlands.BlochKato.TP
