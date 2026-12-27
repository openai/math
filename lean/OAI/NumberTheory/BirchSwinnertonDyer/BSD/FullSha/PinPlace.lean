module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl

/-!
# Places for slots

Common indexing of vertical places (`Pins K p`), horizontal places
(`Pins K' p`, or `Fiber K' b` at any base place), and branches
(`Branch h` for `h : K₀ ≤ K`) in FullSha arguments.

The Galois convention is: on branch `σ` horizontal place `u` sees
vertical place `σ.target (u.down h')`, namely `σ⁻¹` applied to the
restriction to `K` of `u`. (Thus `σ` as used here is *inverse* to
the color convention.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 MeasureTheory

abbrev Fiber (K : Level) (b : Place ℚ) :=
  {v : Place K // v.below ℚ = b}

abbrev Pins (K : Level) (p : Nat.Primes) :=
  Fiber K (.finite (ratPlace p))

/-- Use `open Classical` to synthesize the `Fintype`. -/
abbrev Branch {K₀ K : Level} (h : K₀ ≤ K) :=
  ↥(Level.restr h).ker

variable {K₀ K L M : Level} {b : Place ℚ} {p : Nat.Primes}

namespace Fiber

abbrev mass (v : Fiber K b) : ℝ := K.mass v.1

def res (K : Level) (x : PlaceOver b) : Fiber K b :=
  ⟨x.1.res K, (x.1.below _).trans x.2⟩

def move (g : K.G) (v : Fiber K b) : Fiber K b :=
  ⟨g • v.1, by rw [Place.below_smul, v.2]⟩

lemma mass_eq (v : Fiber K b) :
    v.mass = (Nat.card (Fiber K b) : ℝ)⁻¹ := by
  rw [mass, Level.mass_eq_card, v.2]

lemma mass_pos (v : Fiber K b) : 0 < v.mass := by
  rw [mass_eq, inv_pos]
  exact_mod_cast (Nat.card_pos (α := Fiber K b))

lemma sum_mass (K : Level) (b : Place ℚ) :
    ∑ v : Fiber K b, v.mass = 1 :=
  K.sum_mass_base b

def down (h : K ≤ L) (v : Fiber L b) : Fiber K b :=
  ⟨Level.below h v.1, by
    let : Algebra K L := (Level.incl h).toAlgebra
    exact (v.1.below_below ℚ K).trans v.2⟩

lemma val_down (h : K ≤ L) (v : Fiber L b) :
    (v.down h).1 = Level.below h v.1 := rfl

lemma val_move (g : K.G) (v : Fiber K b) :
    (v.move g).1 = g • v.1 := rfl

@[simp] lemma down_res (h : K ≤ L) (x : PlaceOver b) :
    (res L x).down h = res K x :=
  Subtype.ext (AbsPlace.AbsoluteImpl.below_res x.1 h)

lemma res_smul (K : Level) (g : GQ) (x : PlaceOver b) :
    res K (g • x) = (res K x).move (K.res g) :=
  rfl

lemma down_move (h : K ≤ L) (u : Fiber L b) (g : L.G) :
    (u.move g).down h = (u.down h).move (Level.restr h g) :=
  Subtype.ext (Level.below_smul h g u.1)

@[simp] lemma move_one (v : Fiber K b) : v.move (1 : K.G) = v :=
  Subtype.ext (one_smul K.G v.1)

lemma move_mul (g h : K.G) (v : Fiber K b) :
    v.move (g * h) = (v.move h).move g :=
  Subtype.ext (mul_smul ..)

@[simp] lemma move_inv_move (g : K.G) (v : Fiber K b) :
    (v.move g).move g⁻¹ = v := by simp [← move_mul]

@[simp] lemma move_move_inv (g : K.G) (v : Fiber K b) :
    (v.move g⁻¹).move g = v := by simp [← move_mul]

def moveEquiv (g : K.G) : Equiv.Perm (Fiber K b) where
  toFun := move g
  invFun := move g⁻¹
  left_inv := move_inv_move g
  right_inv := move_move_inv g

lemma move_bijective (g : K.G) : Function.Bijective (move (b := b) g) :=
  (moveEquiv g).bijective

@[simp] lemma mass_move (v : Fiber K b) (g : K.G) :
    (v.move g).mass = v.mass :=
  Level.mass_smul _ _

lemma sum_mass_move (g : K.G) (f : Fiber K b → ℝ) :
    ∑ v : Fiber K b, v.mass * f (v.move g) = ∑ v, v.mass * f v := by
  nth_rw 2 [← Equiv.sum_comp (moveEquiv g)]
  simp only [moveEquiv, Equiv.coe_fn_mk, mass_move]

lemma measurable_res (K : Level) : Measurable (res (b := b) K) :=
  (((AbsPlace.continuous_res K).comp continuous_subtype_val).subtype_mk _).measurable

lemma measureReal_res (v : Fiber K b) :
    (PlaceOver.μ b).real (res K ⁻¹' {v}) = v.mass := by
  convert PlaceOver.measureReal_res v.2 using 2
  ext
  exact Subtype.ext_iff

lemma integral_res (f : Fiber K b → ℝ) :
    (∫ x, f (res K x) ∂(PlaceOver.μ b)) = ∑ v, v.mass * f v := by
  rw [← integral_map (measurable_res K).aemeasurable
      ((measurable_of_countable f).aestronglyMeasurable),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul, ← measureReal_res]
  unfold Measure.real
  rw [Measure.map_apply (measurable_res K) (measurableSet_singleton _)]

lemma prob_res (e : Fiber K b → Prop) [DecidablePred e] :
    (PlaceOver.μ b).real {x | e (res K x)} =
      ∑ v, if e v then v.mass else 0 := by
  let S := {v | e v}
  have h := measurable_res K (b := b) (Set.to_countable S).measurableSet
  have g := integral_indicator_const (μ := PlaceOver.μ b) (1 : ℝ) h
  rw [smul_eq_mul, mul_one] at g
  refine g.symm.trans ?_
  convert integral_res (S.indicator fun _ => (1 : ℝ)) using 2 <;>
    simp [S, Set.indicator]

lemma sum_mass_down (h : K ≤ L) (f : Fiber K b → ℝ) :
    ∑ v : Fiber L b, v.mass * f (v.down h) = ∑ w, w.mass * f w := by
  rw [← integral_res (fun v : Fiber L b => f (v.down h)), ← integral_res]
  simp_rw [down_res]

lemma res_surjective (K : Level) : Function.Surjective (res (b := b) K) := by
  intro v
  by_contra hn
  have : res K ⁻¹' {v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => hn ⟨x, hx⟩
  have he := measureReal_res v
  rw [this, measureReal_empty] at he
  exact v.mass_pos.ne he

lemma down_surjective (h : K ≤ L) : Function.Surjective (down (b := b) h) := by
  intro v
  obtain ⟨x, rfl⟩ := res_surjective K v
  exact ⟨res L x, down_res h x⟩

@[simp] lemma down_refl (v : Fiber K b) : v.down le_rfl = v := by
  obtain ⟨x, rfl⟩ := res_surjective K v
  exact down_res _ _

@[simp] lemma down_trans (h : K ≤ L) (h' : L ≤ M) (v : Fiber M b) :
    (v.down h').down h = v.down (h.trans h') := by
  obtain ⟨x, rfl⟩ := res_surjective M v
  simp only [down_res]

def finite (v : Pins K p) : FPlace K :=
  ((Place.finiteFiberEquiv K (ratPlace p)).symm v).1

@[simp] lemma finite_mk (v : Pins K p) :
    Place.finite v.finite = v.1 :=
  congrArg Subtype.val ((Place.finiteFiberEquiv K _).apply_symm_apply v)

@[simp] lemma finite_p (v : Pins K p) :
    v.finite.p = p := by
  change ratPlace v.finite.p = ratPlace p
  rw [← FPlace.below_rat]
  exact ((Place.finiteFiberEquiv K _).symm v).2

def mkFinite (v : FPlace K) (h : v.p = p) : Pins K p :=
  ⟨.finite v, congrArg Place.finite ((FPlace.below_rat v).trans (congrArg ratPlace h))⟩

@[simp] lemma mkFinite_finite (v : Pins K p) :
    mkFinite v.finite v.finite_p = v := Subtype.ext v.finite_mk

@[simp] lemma finite_mkFinite (v : FPlace K) (h : v.p = p) :
    (mkFinite v h).finite = v := Place.finite.inj (finite_mk _)

end Fiber

namespace Branch

variable {h : K₀ ≤ K}

/-- Color corresponding to branch `σ`. -/
def color (σ : Branch h) : K.G := σ.1⁻¹

lemma restr (σ : Branch h) : Level.restr h σ.1 = 1 := σ.2

lemma restr_color (σ : Branch h) : Level.restr h σ.color = 1 := by
  rw [color, map_inv, restr, inv_one]

/-- Going from horizontal to vertical. -/
def target (σ : Branch h) (v : Fiber K b) : Fiber K b := v.move σ.color

lemma target_val (σ : Branch h) (v : Fiber K b) :
    (σ.target v).1 = σ.color • v.1 := rfl

lemma target_down (σ : Branch h) (v : Fiber K b) :
    (σ.target v).down h = v.down h := by
  rw [target, Fiber.down_move, restr_color, Fiber.move_one]

lemma target_mul (σ τ : Branch h) (v : Fiber K b) :
    (σ * τ).target v = τ.target (σ.target v) := by
  rw [target, color, Subgroup.coe_mul, mul_inv_rev, Fiber.move_mul]
  rfl

lemma target_bijective (σ : Branch h) : Function.Bijective (σ.target (b := b)) :=
  Fiber.move_bijective _

@[simp] lemma target_mass (σ : Branch h) (v : Fiber K b) :
    (σ.target v).mass = v.mass :=
  Fiber.mass_move _ _

lemma sum_target (σ : Branch h) (h' : K ≤ L) (f : Fiber K b → ℝ) :
    ∑ u, u.mass * f (σ.target (Fiber.down h' u)) = ∑ v, v.mass * f v :=
  (Fiber.sum_mass_down h' (fun v => f (σ.target v))).trans (Fiber.sum_mass_move _ _)

lemma card_mul_degree (h : K₀ ≤ K) :
    Nat.card (Branch h) * K₀.degree = K.degree := by
  have hf := (Level.restr h).ker.card_mul_index
  rw [Subgroup.index_eq_card, Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective _ (Level.surjective_restr h)).toEquiv,
    Level.card_G, Level.card_G] at hf
  exact hf

def res (h : K₀ ≤ K) : K₀.res.ker →* Branch h :=
  (K.res.comp K₀.res.ker.subtype).codRestrict _ fun g => show Level.restr h (K.res g.1) = 1 by
    rw [Level.restr_res]; exact g.2

lemma val_res (h : K₀ ≤ K) (g : K₀.res.ker) :
    (res h g).1 = K.res g.1 := rfl

lemma res_surjective (h : K₀ ≤ K) : Function.Surjective (res h) := by
  intro σ
  obtain ⟨g, hg⟩ := K.surjective_res σ.1
  have hb : K₀.res g = 1 := by rw [← Level.restr_res h g, hg, restr]
  exact ⟨⟨g, hb⟩, Subtype.ext hg⟩

lemma target_res (h : K₀ ≤ K) (g : K₀.res.ker) (x : PlaceOver b) :
    (res h g).target (Fiber.res K x) = Fiber.res K ((g.1)⁻¹ • x) := by
  rw [target, color, val_res, Fiber.res_smul, map_inv]

end Branch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
