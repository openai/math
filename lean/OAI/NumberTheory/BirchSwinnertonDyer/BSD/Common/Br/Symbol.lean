module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.Classes

/-!
# Cyclic symbols

Explicit cocycles for the symbol pairing between finite-order Galois
characters and field units. Functoriality for restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function Topology

variable {F E : Type} [Field F] [Field E]


/-- A finite order Galois character. -/
structure Char (F : Type) [Field F] where
  hom : GalAbs F →* Multiplicative QModZ
  open_ker : IsOpen (hom.ker : Set (GalAbs F))

namespace Char
variable (χ : Char F)

def val (g : GalAbs F) : QModZ := (χ.hom g).toAdd

lemma val_one : χ.val 1 = 0 := congrArg Multiplicative.toAdd (map_one χ.hom)
lemma val_mul (g h : GalAbs F) : χ.val (g * h) = χ.val g + χ.val h :=
  congrArg Multiplicative.toAdd (map_mul χ.hom g h)

lemma mem_ker (g : GalAbs F) : g ∈ χ.hom.ker ↔ χ.val g = 0 := Iff.rfl

lemma eventual (g : GalAbs F) : ∀ᶠ g' in 𝓝 g, χ.val g' = χ.val g := by
  have hc : Continuous (· / g) := continuous_id.div' continuous_const
  filter_upwards [hc.continuousAt (χ.open_ker.mem_nhds
    (show g / g ∈ χ.hom.ker by rw [div_self']; exact χ.hom.ker.one_mem))]
    with g' hg
  change χ.hom (g' / g) = 1 at hg
  rw [map_div, div_eq_one] at hg
  exact congrArg Multiplicative.toAdd hg

lemma ext {χ ψ : Char F} (h : ∀ g, χ.val g = ψ.val g) : χ = ψ := by
  have he : χ.hom = ψ.hom := DFunLike.ext _ _ h
  cases χ; cases ψ; cases he; rfl

instance [PerfectField F] : Finite χ.hom.range := by
  have := χ.hom.ker.quotient_finite_of_isOpen χ.open_ker
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ.hom).toEquiv

variable [Algebra F E] (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

/-- Restriction along prolongation `i`. -/
def restrict : Char E where
  hom := χ.hom.comp (GalAbs.restrict i).toMonoidHom
  open_ker := χ.open_ker.preimage (GalAbs.restrict i).continuous

lemma val_restrict (g : GalAbs E) :
    (χ.restrict i).val g = χ.val (GalAbs.restrict i g) := rfl

end Char

def rep (t : QModZ) : ℚ := Quotient.out t
lemma coe_rep (t : QModZ) : (rep t : QModZ) = t := Quotient.out_eq _

lemma int_of_coe_zero {q : ℚ} (h : (q : QModZ) = 0) : ∃ i : ℤ, (i : ℚ) = q := by
  obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff q).mp h)
  exact ⟨i, by simpa [zsmul_eq_mul] using hi⟩

lemma exists_carry (s t : QModZ) :
    ∃ i : ℤ, (i : ℚ) = rep s + rep t - rep (s + t) :=
  int_of_coe_zero (by rw [AddCircle.coe_sub, AddCircle.coe_add, coe_rep, coe_rep, coe_rep, sub_self])

def carry (s t : QModZ) : ℤ := (exists_carry s t).choose

lemma cast_carry (s t : QModZ) :
    (carry s t : ℚ) = rep s + rep t - rep (s + t) :=
  (exists_carry s t).choose_spec

lemma carry_cocycle (r s t : QModZ) :
    carry s t - carry (r+s) t + carry r (s+t) = carry r s := by
  apply_fun ((↑) : ℤ → ℚ)
  · rw [Int.cast_add, Int.cast_sub, cast_carry, cast_carry, cast_carry, cast_carry, add_assoc]
    abel
  · exact Int.cast_injective

lemma carry_comm (s t : QModZ) : carry s t = carry t s := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_carry, cast_carry, add_comm s, add_comm (rep s)]

namespace Char

variable (χ : Char F)

open unitsRep
lemma continuous_eventual {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x =>
    continuousAt_const.congr_of_eventuallyEq (hf x)

def cycle (x : Fˣ) : (unitsRep F).cochains.X 2 :=
  (⟨fun g => carry (χ.val (g 0)) (χ.val (g 1)) • includeBase (.ofMul x),
    continuous_eventual fun g => by
      filter_upwards [(continuous_apply (0 : Fin 2)).continuousAt.eventually (χ.eventual (g 0)),
        (continuous_apply (1 : Fin 2)).continuousAt.eventually (χ.eventual (g 1))]
        with h h0 h1
      rw [h0,h1]⟩ : (unitsRep F).Cochain 2)

lemma cycle_apply (x : Fˣ) (g) :
    χ.cycle x g = carry (χ.val (g 0)) (χ.val (g 1)) • includeBase (.ofMul x) := rfl

lemma d_cycle (x : Fˣ) :
    (unitsRep F).cochains.d 2 (2+1) (χ.cycle x) = 0 := by
  rw [show (unitsRep F).cochains.d 2 (2+1) = ModuleCat.ofHom ((unitsRep F).d 2)
      from (unitsRep F).cochains_d 2]
  refine ContinuousMap.ext fun g => (CRep.d_apply _ g).trans ?_
  have eq : (fun y => (unitsRep F).ρ (y 0)⁻¹ ((χ.cycle x : (unitsRep F).Cochain 2) (CRep.steps y))) =
      fun y => carry (χ.val (CRep.steps y 0)) (χ.val (CRep.steps y 1)) • includeBase (.ofMul x) := by
    funext y
    change (unitsRep F).ρ _ (carry _ _ • includeBase (.ofMul x)) = _
    rw [map_zsmul, fixed_includeBase]
  rw [eq, Simplex.δ, Fin.sum_univ_four]
  generalize CRep.walk 1 g = y
  let d (i j : Fin 4) := χ.val (y i * (y j)⁻¹)
  let u := includeBase (.ofMul x)
  change (1 : ℤ) • carry (d 1 2) (d 2 3) • u + (-1 : ℤ) • carry (d 0 2) (d 2 3) • u +
    (1 : ℤ) • carry (d 0 1) (d 1 3) • u + (-1 : ℤ) • carry (d 0 1) (d 1 2) • u = 0
  have hd (i j k : Fin 4) : d i j + d j k = d i k := by
    unfold d
    rw [← χ.val_mul, mul_assoc, inv_mul_cancel_left]
  rw [one_smul, neg_one_zsmul, one_smul, neg_one_zsmul, ← sub_zsmul,
    ← add_zsmul, ← hd 0 1 2, ← hd 1 2 3, carry_cocycle, add_neg_cancel]

/-- The cyclic symbol for a character, evaluated at a field element. -/
def symbol (x : Fˣ) : Br F :=
  (unitsRep F).cochains.cls 2 (χ.cycle x) (χ.d_cycle x)

lemma symbol_mul (x y : Fˣ) : χ.symbol (x * y) = χ.symbol x + χ.symbol y := by
  unfold symbol
  rw [← CochainComplex.cls_add]
  refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun g => ?_)
  change χ.cycle _ g = χ.cycle _ g + χ.cycle _ g
  rw [cycle_apply, cycle_apply, cycle_apply, ofMul_mul, map_add, zsmul_add]

lemma symbol_one : χ.symbol 1 = 0 := by
  have h := χ.symbol_mul 1 1
  rwa [mul_one, left_eq_add] at h

def symbolHom : Fˣ →* Multiplicative (Br F) where
  toFun x := .ofAdd (χ.symbol x)
  map_one' := congrArg Multiplicative.ofAdd χ.symbol_one
  map_mul' x y := congrArg Multiplicative.ofAdd (χ.symbol_mul x y)

lemma symbol_div (x y : Fˣ) : χ.symbol (x/y) = χ.symbol x - χ.symbol y :=
  congrArg Multiplicative.toAdd (map_div χ.symbolHom x y)

lemma symbol_zpow (x : Fˣ) (i : ℤ) : χ.symbol (x ^ i) = i • χ.symbol x :=
  congrArg Multiplicative.toAdd (map_zpow χ.symbolHom x i)

lemma symbol_pow (x : Fˣ) (n : ℕ) : χ.symbol (x ^ n) = n • χ.symbol x :=
  congrArg Multiplicative.toAdd (map_pow χ.symbolHom x n)

lemma res_symbol [Algebra F E] (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    (x : Fˣ) :
    res i (χ.symbol x) =
      (χ.restrict i).symbol (Units.map (algebraMap F E).toMonoidHom x) := by
  unfold symbol
  rw [res_apply, CochainComplex.homologyMap_cls, CochainComplex.homologyMap_cls]
  refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun g => ?_)
  change (along i).hom (χ.cycle x (GalAbs.restrict i ∘ g)) =
    (χ.restrict i).cycle _ g
  rw [cycle_apply, cycle_apply, map_zsmul, along_includeBase]
  rfl

private lemma carry_square (r s t u : QModZ) :
    carry s u - carry (r+s) (t+u) + carry r t =
      carry r s + carry t u - carry (r+t) (s+u) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_sub, cast_carry]
  rw [add_add_add_comm r s]
  abel

lemma add_symbol (χ₁ χ₂ : Char F) (h : ∀ g, χ.val g = χ₁.val g + χ₂.val g) (x : Fˣ) :
    χ.symbol x = χ₁.symbol x + χ₂.symbol x := by
  symm
  unfold symbol
  rw [← CochainComplex.cls_add, ← sub_eq_zero, ← CochainComplex.cls_sub,
      CochainComplex.cls_eq_zero_iff' _ 2 1 rfl]
  let u := includeBase (.ofMul x)
  let k (g : GalAbs F) := carry (χ₁.val g) (χ₂.val g)
  let z : (unitsRep F).Cochain 1 :=
    ⟨fun g => k (g 0) • u, continuous_eventual fun g => by
      filter_upwards [(continuous_apply (0 : Fin 1)).continuousAt.eventually (χ₁.eventual (g 0)),
        (continuous_apply (0 : Fin 1)).continuousAt.eventually (χ₂.eventual (g 0))]
        with g' h₁ h₂
      unfold k
      rw [h₁,h₂]⟩
  refine ⟨z, ?_⟩
  rw [show (unitsRep F).cochains.d 1 2 = ModuleCat.ofHom ((unitsRep F).d 1)
    from (unitsRep F).cochains_d 1]
  refine ContinuousMap.ext fun g => (CRep.d_one z g).trans ?_
  change (unitsRep F).ρ (g 0) (k (g 1) • u) - k (_ * _) • u + k (g 0) • u =
    χ₁.cycle x g + χ₂.cycle x g - χ.cycle x g
  unfold k u
  rw [map_zsmul, fixed_includeBase, sub_eq_add_neg, ← sub_zsmul, ← add_zsmul,
      val_mul, val_mul, carry_square, cycle_apply, cycle_apply, cycle_apply,
      sub_zsmul, add_zsmul, h, h, sub_eq_add_neg]

lemma symbol_trivial (h : ∀ g, χ.val g = 0) (x : Fˣ) : χ.symbol x = 0 :=
  left_eq_add.mp (χ.add_symbol χ χ (fun g => by rw [h,add_zero]) x)

end Char

lemma eq_torsion (A : AddSubgroup QModZ) [Finite A] :
    A = QModZ.torsion (Nat.card A) := by
  have h : A ≤ QModZ.torsion (Nat.card A) := by
    intro x hx
    rw [QModZ.mem_torsion]
    have t := KilledBy.card A (⟨x,hx⟩ : A)
    exact congrArg Subtype.val t
  exact AddSubgroup.eq_of_le_of_card_ge h (QModZ.card_torsion _).le

namespace Char
variable (χ : Char F)

/-- Order (size of the image). -/
def order : ℕ := Nat.card χ.hom.range

variable [PerfectField F]

instance : NeZero χ.order := ⟨Nat.card_pos.ne'⟩

lemma mem_range (t : QModZ) :
    Multiplicative.ofAdd t ∈ χ.hom.range ↔ χ.order • t = 0 := by
  let A : AddSubgroup QModZ := Subgroup.toAddSubgroup χ.hom.range
  have : Finite A := inferInstanceAs (Finite χ.hom.range)
  change t ∈ A ↔ _
  rw [eq_torsion A, QModZ.mem_torsion]
  rfl

lemma order_val (g : GalAbs F) : χ.order • χ.val g = 0 :=
  (χ.mem_range _).mp ⟨g,rfl⟩

/-- Label set for the cyclic permutation representation. -/
def Label := ↥(QModZ.torsion χ.order)
deriving AddCommGroup

instance : Fintype χ.Label := by
  unfold Label
  exact Fintype.ofFinite _

lemma card_label : Fintype.card χ.Label = χ.order :=
  Nat.card_eq_fintype_card.symm.trans (QModZ.card_torsion _)

def weight : χ.Label →+ QModZ := (QModZ.torsion χ.order).subtype
omit [PerfectField F] in
lemma weight_injective : Injective χ.weight := fun _ _ => Subtype.ext

def gen : χ.Label := ⟨QModZ.generator χ.order, by
  rw [QModZ.torsion_eq]
  exact AddSubgroup.mem_zmultiples _⟩

lemma gen_spans (t : χ.Label) : ∃ m : ℤ, m • χ.gen = t := by
  have h : χ.weight t ∈ QModZ.torsion χ.order := t.2
  rw [QModZ.torsion_eq] at h
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  exact ⟨m, χ.weight_injective ((map_zsmul χ.weight m χ.gen).trans hm)⟩

def label (g : GalAbs F) : χ.Label := ⟨χ.val g, χ.order_val g⟩

lemma weight_label (g : GalAbs F) : χ.weight (χ.label g) = χ.val g := rfl

lemma label_surjective : Surjective χ.label := by
  rintro ⟨t,ht⟩
  obtain ⟨g,hg⟩ := (χ.mem_range t).mpr ht
  exact ⟨g, χ.weight_injective (congrArg Multiplicative.toAdd hg)⟩

lemma label_one : χ.label 1 = 0 := χ.weight_injective χ.val_one
lemma label_mul (g h : GalAbs F) : χ.label (g * h) = χ.label g + χ.label h :=
  χ.weight_injective (χ.val_mul g h)
lemma label_inv (g : GalAbs F) : χ.label g⁻¹ = - χ.label g := by
  rw [eq_neg_iff_add_eq_zero, ← label_mul, inv_mul_cancel, label_one]

lemma exists_offset :
    ∃ i : ℤ, (i : ℚ) = 1/(χ.order : ℚ) - rep (χ.weight χ.gen) :=
  int_of_coe_zero (by rw [AddCircle.coe_sub, coe_rep, sub_eq_zero]; rfl)

def notch (t : χ.Label) : ℤ :=
  carry (χ.weight t) (χ.weight χ.gen) + χ.exists_offset.choose

lemma sum_notch : ∑ t : χ.Label, χ.notch t = 1 := by
  let r (t : χ.Label) := rep (χ.weight t)
  have h (t : χ.Label) :
      (χ.notch t : ℚ) = 1/χ.order + (r t - r (t+χ.gen)) := by
    unfold notch r
    rw [Int.cast_add, cast_carry, χ.exists_offset.choose_spec, map_add]
    abel
  have hs : ∑ t : χ.Label, r (t+χ.gen) = ∑ t : χ.Label, r t :=
    Equiv.sum_comp (Equiv.addRight χ.gen) r
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_one]
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, sub_self, add_zero,
    Finset.sum_const, Finset.card_univ, card_label, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne χ.order))]

lemma notch_diff (t : χ.Label) (g : GalAbs F) :
    carry (χ.weight (t + χ.gen)) (χ.val g) - carry (χ.weight t) (χ.val g) =
      χ.notch (t + χ.label g) - χ.notch t := by
  unfold notch
  rw [add_sub_add_right_eq_sub, map_add, map_add, weight_label]
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sub, cast_carry]
  rw [add_right_comm (χ.weight t) (χ.weight χ.gen) (χ.val g)]
  abel

end Char

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
