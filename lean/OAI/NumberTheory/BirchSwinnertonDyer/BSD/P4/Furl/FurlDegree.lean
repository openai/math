module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.Furl

/-! # The Laurent degree and its sign -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl

open P2 P3 Patch Common.Hodge _root_.MeasureTheory MeasureTheory

variable {p : Nat.Primes}

abbrev K (p) := (phasePeriod p 1).L

/-- Phasewise integrality. -/
def Sound (x : K p) : Prop :=
  ∀ q : Phase p, x q ∈ WLoc.ι.range

namespace Sound

variable {x y : K p}

lemma zero : Sound (0 : K p) := fun _ => zero_mem _

lemma add (hx : Sound x) (hy : Sound y) : Sound (x+y) :=
  fun q => add_mem (hx q) (hy q)

lemma mul (hx : Sound x) (hy : Sound y) : Sound (x*y) :=
  fun q => mul_mem (hx q) (hy q)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → K p}
    (h : ∀ i ∈ s, Sound (f i)) :
    Sound (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma incl (x) : Sound ((phasePeriod p 1).incl x) :=
  fun q => ⟨x q,rfl⟩

lemma nonneg (hx : Sound x) : 0 ≤ degree p x := by
  refine map_nonneg _ ?_
  rw [← Duration.valuation_zero, Duration.valuation_le]
  refine Filter.Eventually.of_forall fun q => ?_
  obtain ⟨w,e⟩ := hx q
  change Duration.exponentOf (0 : Tilt p) ≤ Duration.exponentOf (WLoc.red p 1 (x q))
  rw [← e, Duration.exponentOf_zero, WLoc.red_ι]
  exact Duration.exponentOf_nonneg _

end Sound

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.MeasureTheory.SimpleFunc (evalRingHom mapRingHom)

lemma degree_mul {x y : K p} (hx : IsUnit x) (hy : IsUnit y) :
    degree p (x*y) = degree p x + degree p y := by
  have nonzero {z} (hz : IsUnit z) :
      ∀ᵐ q : Phase p, mapRingHom (WLoc.red p 1) z q ≠ 0 :=
    Filter.Eventually.of_forall fun q =>
      ((hz.map (mapRingHom (WLoc.red p 1))).map (evalRingHom q)).ne_zero
  change P2.mass (Duration.valuation (mapRingHom (WLoc.red p 1) (x*y))) = _
  rw [map_mul, Duration.valuation_mul (nonzero hx) (nonzero hy), map_add]
  rfl

@[simp] lemma degree_one (p) : degree p 1 = 0 := by
  have h := degree_mul (p := p) isUnit_one isUnit_one
  simpa using h

def dg (p) : (K p)ˣ →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (degree p x.val)
  map_one' := congrArg Multiplicative.ofAdd (degree_one p)
  map_mul' x y := congrArg Multiplicative.ofAdd (degree_mul x.isUnit y.isUnit)

lemma degree_zpow (x : (K p)ˣ) (i : ℤ) :
    degree p (x^i).val = i * degree p x.val :=
  (congrArg Multiplicative.toAdd (map_zpow (dg p) x i)).trans
    (zsmul_eq_mul (degree p x.val) i)

lemma degree_inv (x : (K p)ˣ) : degree p (x⁻¹).val = -degree p x.val :=
  congrArg Multiplicative.toAdd (map_inv (dg p) x)

lemma degree_zero_of_unit (x : (K p)ˣ)
    (h : ∀ q, ∃ y : (WInt p 1)ˣ, x.val q = WLoc.ι y.val) :
    degree p x.val = 0 := by
  apply le_antisymm
  · rw [← neg_nonneg, ← degree_inv]
    apply Sound.nonneg
    intro q
    obtain ⟨y,e⟩ := h q
    refine ⟨(y⁻¹).val, left_inv_eq_right_inv (a := x.val q) ?_ ?_⟩
    · rw [e, ← map_mul, Units.inv_mul, map_one]
    · exact DFunLike.congr_fun x.mul_inv q
  · apply Sound.nonneg
    intro q
    obtain ⟨y,e⟩ := h q
    exact ⟨_,e.symm⟩

lemma degree_prod {ι : Type*} (f : ι → K p) (hf : ∀ i, IsUnit (f i))
    (s : Finset ι) :
    degree p (∏ i ∈ s, f i) = ∑ i ∈ s, degree p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hu : IsUnit (∏ j ∈ s, f j) :=
      Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun j _ => hf j)
    rw [Finset.prod_insert hi, degree_mul (hf i) hu,
      ih, Finset.sum_insert hi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
