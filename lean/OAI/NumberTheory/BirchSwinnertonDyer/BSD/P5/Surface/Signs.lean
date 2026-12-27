module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Discriminants

/-! Signatures and units for the cubic example. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open Module NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

namespace BaseField

variable (s : BaseField K)

private lemma rad : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- The place with b positive. -/
def pos : K →+* ℝ := (s.embed (-1 + Real.sqrt 2) (by nlinarith [rad])).choose

/-- The place with b negative. -/
def neg : K →+* ℝ := (s.embed (-1 - Real.sqrt 2) (by nlinarith [rad])).choose

lemma pos_b : s.pos s.b = -1 + Real.sqrt 2 :=
  (s.embed (-1 + Real.sqrt 2) (by nlinarith [rad])).choose_spec
lemma neg_b : s.neg s.b = -1 - Real.sqrt 2 :=
  (s.embed (-1 - Real.sqrt 2) (by nlinarith [rad])).choose_spec

lemma pos_b_pos : 0 < s.pos s.b := by rw [s.pos_b]; nlinarith [rad, Real.sqrt_nonneg 2]
lemma neg_b_neg : s.neg s.b < 0 := by rw [s.neg_b]; linarith [Real.sqrt_nonneg 2]
lemma pos_b_lt_one : s.pos s.b < 1 := by rw [s.pos_b]; nlinarith [rad]

lemma pos_ne_neg : s.pos ≠ s.neg := by
  intro e
  have := s.pos_b_pos
  rw [e] at this
  exact (not_lt_of_ge this.le) s.neg_b_neg

end BaseField

namespace Fields

lemma real_card_le (K : Type) [Field K] [NumberField K] :
    Nat.card (K →+* ℝ) ≤ nrRealPlaces K := by
  classical
  rw [← card_real_embeddings, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun f =>
    ⟨Complex.ofRealHom.comp f, ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => ?_)⟩) ?_
  · exact Complex.conj_ofReal _
  · intro f g h
    exact RingHom.ext fun x => Complex.ofReal_inj.mp
      (RingHom.congr_fun (congr_arg Subtype.val h) x)

/-- All singleton negative signs realized on units. -/
@[expose] def AllSigns (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ i : K →+* ℝ, ∃ x : (𝓞 K)ˣ, ∀ j : K →+* ℝ, j x < 0 ↔ j = i

end Fields

namespace BaseField

variable (s : BaseField K)

include s in
lemma signature : nrRealPlaces K = 2 ∧ nrComplexPlaces K = 0 := by
  have : Nontrivial (K →+* ℝ) := ⟨s.pos, s.neg, s.pos_ne_neg⟩
  have h := Fields.real_card_le K
  have : 1 < Nat.card (K →+* ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have := card_add_two_mul_card_eq_rank K
  have := s.degree
  omega

lemma pos_or_neg (i : K →+* ℝ) : i = s.pos ∨ i = s.neg := by
  classical
  have hall : ({s.pos, s.neg} : Finset _) = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [Finset.card_pair s.pos_ne_neg, ← Nat.card_eq_fintype_card, ← s.signature.1]
    exact Fields.real_card_le K
  simpa using show i ∈ ({s.pos, s.neg} : Finset _) by rw [hall]; exact Finset.mem_univ _

lemma unit : IsUnit s.integer := by
  refine isUnit_iff_exists_inv.mpr ⟨2 + s.integer, ?_⟩
  apply Subtype.ext
  change s.b * (2 + s.b) = 1
  linear_combination s.eqn

include s in
lemma signs : Fields.AllSigns K := by
  intro i
  rcases s.pos_or_neg i with rfl | rfl
  · refine ⟨-s.unit.unit, fun j => ?_⟩
    push_cast
    rw [map_neg, neg_neg_iff_pos]
    rcases s.pos_or_neg j with rfl | rfl
    · exact iff_of_true s.pos_b_pos rfl
    · exact iff_of_false (not_lt_of_ge s.neg_b_neg.le) s.pos_ne_neg.symm
  · refine ⟨s.unit.unit, fun j => ?_⟩
    rcases s.pos_or_neg j with rfl | rfl
    · exact iff_of_false (not_lt_of_ge s.pos_b_pos.le) s.pos_ne_neg
    · exact iff_of_true s.neg_b_neg rfl

end BaseField

namespace Fields

lemma square_value {R : Type} [CommRing R] (b : R) (hb : b ^ 2 = 1 - 2 * b) :
    b ^ 2 * (b ^ 2 - 1) * (b ^ 2 - b) = b ^ 4 + b ^ 6 := by
  linear_combination (-(b ^ 3)) * hb

private def f (b x : ℝ) := x * (x - 1) * (x - b)

private lemma up (b : ℝ) (hb : b ^ 2 = 1 - 2 * b) (h : b ≠ 0) :
    b ^ 4 < f b (b ^ 2) := by
  unfold f
  rw [square_value b hb]
  exact lt_add_of_pos_right _ (by positivity)

private lemma positive (b : ℝ) (hb : b ^ 2 = 1 - 2 * b) (h : 0 < b) (h' : b < 1) :
    (∃ x ∈ Set.Ioo 0 (b ^ 2), f b x = b ^ 4) ∧
    (∃ x ∈ Set.Ioo (b ^ 2) b, f b x = b ^ 4) ∧
    ∃ x ∈ Set.Ioo 1 2, f b x = b ^ 4 := by
  have hc : Continuous (f b) := by unfold f; fun_prop
  have h4 := pow_pos h 4
  have hu := up b hb h.ne'
  refine ⟨intermediate_value_Ioo (sq_nonneg _) hc.continuousOn ⟨by simpa [f] using h4, hu⟩, ?_, ?_⟩
  · exact intermediate_value_Ioo' (by nlinarith) hc.continuousOn ⟨by simpa [f] using h4, hu⟩
  · refine intermediate_value_Ioo (by norm_num) hc.continuousOn ⟨by simpa [f] using h4, ?_⟩
    unfold f
    linarith [pow_le_one₀ h.le h'.le (n := 4)]

private lemma negative (b : ℝ) (hb : b ^ 2 = 1 - 2 * b) (h : b < 0) :
    ∃ x ∈ Set.Ioo 1 (b ^ 2), f b x = b ^ 4 := by
  have hc : Continuous (f b) := by unfold f; fun_prop
  have h4 : 0 < b ^ 4 := by have := h.ne; positivity
  exact intermediate_value_Ioo (by linarith) hc.continuousOn
    ⟨by simpa [f] using h4, up b hb h.ne⟩

end Fields

namespace Intersection

variable {s : BaseField K}

omit [NumberField M] in
/-- Exhibits the four real embeddings in the order of the signature computation. -/
structure Chart (t : Intersection s M) where
  v : Fin 4 → M →+* ℝ
  v_comp (i) : (v i).comp (algebraMap K M) = if i = 3 then s.neg else s.pos
  v0 : v 0 t.α ∈ Set.Ioo 0 (s.pos s.b ^ 2)
  v1 : v 1 t.α ∈ Set.Ioo (s.pos s.b ^ 2) (s.pos s.b)
  v2 : v 2 t.α ∈ Set.Ioo 1 2
  v3 : v 3 t.α ∈ Set.Ioo 1 (s.neg s.b ^ 2)

lemma chart (t : Intersection s M) : Nonempty (Chart t) := by
  have hq (f : K →+* ℝ) : f s.b ^ 2 = 1 - 2 * f s.b := by
    simpa [map_ofNat] using congr_arg f s.eqn
  obtain ⟨⟨x, hx, fx⟩, ⟨y, hy, fy⟩, ⟨z, hz, fz⟩⟩ :=
    Fields.positive _ (hq s.pos) s.pos_b_pos s.pos_b_lt_one
  obtain ⟨u, hu, fu⟩ := Fields.negative _ (hq s.neg) s.neg_b_neg
  obtain ⟨v₀, e₀, rfl⟩ := t.embed _ _ _ fx
  obtain ⟨v₁, e₁, rfl⟩ := t.embed _ _ _ fy
  obtain ⟨v₂, e₂, rfl⟩ := t.embed _ _ _ fz
  obtain ⟨v₃, e₃, rfl⟩ := t.embed _ _ _ fu
  exact ⟨![v₀, v₁, v₂, v₃], by intro i; fin_cases i <;> assumption, hx, hy, hz, hu⟩

namespace Chart

variable {t : Intersection s M} (c : Chart t)

omit [NumberField M] in
lemma inj : Function.Injective c.v := by
  intro i j e
  have k := c.v_comp i
  rw [e, c.v_comp] at k
  have : i = 3 ↔ j = 3 := by
    split_ifs at k <;> simp_all [s.pos_ne_neg, s.pos_ne_neg.symm]
  by_cases hi : i = 3
  · exact hi.trans ((this.mp hi).symm)
  have hj := mt this.mpr hi
  have h₁ := c.v0.2.trans c.v1.1
  have h₂ := (c.v1.2.trans s.pos_b_lt_one).trans c.v2.1
  have ee := RingHom.congr_fun e t.α
  clear k this
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals first | contradiction | linarith! only [ee, h₁, h₂]

end Chart

lemma signature (t : Intersection s M) : nrRealPlaces M = 4 ∧ nrComplexPlaces M = 1 := by
  obtain ⟨c⟩ := t.chart
  have h := (Nat.card_le_card_of_injective _ c.inj).trans (Fields.real_card_le M)
  rw [Nat.card_fin] at h
  have he := card_add_two_mul_card_eq_rank M
  rw [t.absolute_degree] at he
  have : nrComplexPlaces M ≠ 0 := by
    intro e
    have d := sign_discr M
    rw [t.discr_value, e] at d
    rw [Int.sign_eq_neg_one_of_neg (by norm_num)] at d
    norm_num at d
  omega

lemma Chart.surj {t : Intersection s M} (c : Chart t) : Function.Surjective c.v := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨c.inj, le_antisymm
    (Fintype.card_le_of_injective _ c.inj) ?_⟩).2
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← t.signature.1]
  exact Fields.real_card_le M

lemma card_pos (t : Intersection s M) :
    Nat.card {v : M →+* ℝ // v.comp (algebraMap K M) = s.pos} = 3 := by
  obtain ⟨c⟩ := t.chart
  refine (Nat.card_congr ((Equiv.ofBijective _ ⟨c.inj, c.surj⟩).subtypeEquiv
    (p := (· ≠ 3)) ?_).symm).trans ?_
  · intro i
    simp [c.v_comp, s.pos_ne_neg.symm]
  · rw [Nat.card_eq_fintype_card]; decide

lemma card_neg (t : Intersection s M) :
    Nat.card {v : M →+* ℝ // v.comp (algebraMap K M) = s.neg} = 1 := by
  obtain ⟨c⟩ := t.chart
  refine (Nat.card_congr ((Equiv.ofBijective _ ⟨c.inj, c.surj⟩).subtypeEquiv
    (p := (· = 3)) ?_).symm).trans ?_
  · intro i
    simp [c.v_comp, s.pos_ne_neg]
  · rw [Nat.card_eq_fintype_card]; decide

private lemma difference_units {R : Type} [CommRing R] {a b : R} (hb : b ^ 2 = 1 - 2 * b)
    (ha : a * (a - 1) * (a - b) = b ^ 4) (hu : IsUnit b) : IsUnit (a - 1) ∧ IsUnit (a - b ^ 2) := by
  constructor
  · have : IsUnit (a * (a - 1) * (a - b)) := ha.symm ▸ hu.pow _
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp this).1).2
  · let c := b ^ 2
    have he : (a - c) * ((a + c - 1) * (a - b) + c * (c - 1)) = -(b ^ 6) := by
      dsimp only [c]
      linear_combination ha - Fields.square_value b hb
    exact (IsUnit.mul_iff.mp (he.symm ▸ (hu.pow 6).neg :
      IsUnit ((a - c) * ((a + c - 1) * (a - b) + c * (c - 1))))).1

namespace Chart

variable {t : Intersection s M} (c : Chart t)

private def Has (p : Fin 4 → Prop) : Prop :=
  ∃ x : 𝓞 M, IsUnit x ∧ ∀ i, c.v i x < 0 ↔ p i

omit [NumberField M] in
private lemma toggle {p q r : Fin 4 → Prop} (hp : c.Has p) (hq : c.Has q)
    (h : ∀ i, (¬(p i ↔ q i)) ↔ r i) : c.Has r := by
  obtain ⟨x, hx, vx⟩ := hp
  obtain ⟨y, hy, vy⟩ := hq
  refine ⟨_, hx.mul hy, fun i => ?_⟩
  change c.v i ((x : M) * y) < 0 ↔ _
  rw [map_mul, ← h, ← vx, ← vy, mul_neg_iff]
  have e (z : 𝓞 M) (hz : IsUnit z) : 0 < c.v i z ↔ ¬ c.v i z < 0 := by
    have hne : c.v i z ≠ 0 := (hz.map ((c.v i).comp (algebraMap (𝓞 M) M))).ne_zero
    constructor <;> intro h <;> order
  rw [e x hx, e y hy]
  tauto

-- The signature vectors of -1,b,α-1,α-b² and row operations (toggle)
private lemma signs (i : Fin 4) : c.Has (· = i) := by
  let b := algebraMap (𝓞 K) (𝓞 M) s.integer
  let a : 𝓞 M := ⟨t.α, t.integral_α⟩
  have bu : IsUnit b := s.unit.map _
  have be (j) : c.v j b = if j = 3 then s.neg s.b else s.pos s.b := by
    change ((c.v j).comp (algebraMap K M)) s.b = _
    rw [c.v_comp]
    split <;> rfl
  have hb : b ^ 2 = 1 - 2 * b := by
    apply Subtype.ext
    change (algebraMap K M s.b) ^ 2 = 1 - 2 * algebraMap K M s.b
    simpa [map_ofNat] using congr_arg (algebraMap K M) s.eqn
  obtain ⟨au, du⟩ := difference_units (a := a) hb (Subtype.ext t.eqn) bu
  have hs : c.Has (fun _ => True) := by
    refine ⟨-1, isUnit_one.neg, fun j => ?_⟩
    change c.v j (-1) < 0 ↔ _
    simp
  have bs : c.Has (· = 3) := by
    refine ⟨_, bu, fun j => ?_⟩
    rw [be]
    split
    · exact iff_of_true s.neg_b_neg ‹_›
    · exact iff_of_false (not_lt_of_ge s.pos_b_pos.le) ‹_›
  have hq : s.pos s.b ^ 2 < 1 := by nlinarith [s.pos_b_pos, s.pos_b_lt_one]
  have as' : c.Has (· < 2) := by
    refine ⟨_, au, fun j => ?_⟩
    change c.v j (t.α - 1) < 0 ↔ _
    rw [map_sub, map_one, sub_neg]
    fin_cases j
    · exact iff_of_true (c.v0.2.trans hq) (by decide)
    · exact iff_of_true (c.v1.2.trans s.pos_b_lt_one) (by decide)
    · exact iff_of_false (not_lt_of_ge c.v2.1.le) (by decide)
    · exact iff_of_false (not_lt_of_ge c.v3.1.le) (by decide)
  have ds : c.Has (fun j => j = 0 ∨ j = 3) := by
    refine ⟨_, du, fun j => ?_⟩
    change c.v j (t.α - (b : M) ^ 2) < 0 ↔ _
    rw [map_sub, map_pow, be, sub_neg]
    fin_cases j
    · exact iff_of_true c.v0.2 (by decide)
    · exact iff_of_false (not_lt_of_ge c.v1.1.le) (by decide)
    · exact iff_of_false (not_lt_of_ge (hq.trans c.v2.1).le) (by decide)
    · exact iff_of_true c.v3.2 (by decide)
  have a0 : c.Has (· = 0) := c.toggle bs ds (by decide)
  have g : c.Has (· ≥ 2) := c.toggle hs as' (by decide)
  fin_cases i
  · exact a0
  · exact c.toggle a0 as' (by decide)
  · exact c.toggle g bs (by decide)
  · exact bs

end Chart

lemma signs (t : Intersection s M) : Fields.AllSigns M := by
  obtain ⟨c⟩ := t.chart
  intro i
  obtain ⟨k, rfl⟩ := c.surj i
  obtain ⟨x, hx, h⟩ := c.signs k
  refine ⟨hx.unit, fun j => ?_⟩
  obtain ⟨b, rfl⟩ := c.surj j
  exact (h b).trans c.inj.eq_iff.symm

end Intersection

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
