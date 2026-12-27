module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Pull
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The actual left column: cyclotomic separable closure
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

open WeilGroup

namespace Left

variable {H : Level p}

/-- Finite-mesh balls imply completeness in our fixed fields:
Riesz's lemma over the complete embedded base. -/
private lemma complete_subfield {K E : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedField E] (R : Subfield E) (i : K →+* R) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hb : ∀ r, TotallyBounded {x ∈ R | ‖x‖ ≤ r}) :
    IsComplete (R : Set E) := by
  let := Module.compHom R i
  let : NormedSpace K R := ⟨fun a b => show ‖i a * b‖ ≤ _ by rw [norm_mul, hi]⟩
  suffices FiniteDimensional K R from
    completeSpace_coe_iff_isComplete.mp (FiniteDimensional.complete K R)
  by_contra hn
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨r, hr⟩ := exists_gt ‖c‖
  have ht := totallyBounded_preimage (isUniformInducing_val (R : Set E)) (hb r)
  obtain ⟨s, fs, sub⟩ := Metric.totallyBounded_iff.mp ht 1 zero_lt_one
  obtain ⟨x, hx, h⟩ := exists_norm_le_le_norm_sub_of_finset hc hr hn fs.toFinset
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (@sub x ⟨x.property, hx⟩)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hxy
  exact hxy.not_ge (h y (fs.mem_toFinset.mpr hy))

/-- The Galois action on the cyclotomic sep closure. -/
def shift (g : Gp p) : L p ≃+* L p where
  toFun x := ⟨g • x.val, smul_mem_sep g x.2⟩
  invFun x := ⟨g⁻¹ • x.val, smul_mem_sep g⁻¹ x.2⟩
  left_inv _ := Subtype.ext (inv_smul_smul ..)
  right_inv _ := Subtype.ext (smul_inv_smul ..)
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_mul' _ _ := Subtype.ext (smul_mul' ..)

instance : MulSemiringAction (J p) (L p) where
  smul σ := shift (gal σ.val)
  one_smul x := Subtype.ext (by change gal (1 : WeilGroup p) • x.val = x.val; simp)
  mul_smul σ τ x := Subtype.ext (by
    change gal (σ.val * τ.val) • x.val = gal σ.val • gal τ.val • x.val
    rw [map_mul, mul_smul])
  smul_zero σ := (shift (gal σ.val)).map_zero
  smul_one σ := (shift (gal σ.val)).map_one
  smul_add σ := (shift (gal σ.val)).map_add
  smul_mul σ := (shift (gal σ.val)).map_mul

instance : IsIsometricSMul (J p) (L p) :=
  ⟨fun σ x y => isometry_smul (Tilt p) (gal σ.val) x.val y.val⟩

def S (p : Nat.Primes) : L p ≃+* L p := shift (gal (anchor p))

lemma coe_pow (m : ℕ) (x : L p) :
    ((S p ^ m) x).val = gal (anchor p ^ m) • x.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', RingAut.mul_apply, map_mul, mul_smul, ← ih]
    rfl

private lemma mem_layer {x : L p} : x ∈ layerField (L p) H ↔ x.val ∈ stage H :=
  ⟨fun h => ⟨x.2, fun σ hs => congrArg Subtype.val (h σ hs)⟩,
   fun h σ hs => Subtype.ext (h.2 σ hs)⟩

private lemma fix_base {g : WeilGroup p} (hg : χ g = 1) (x : F p) :
    gal g • x.val = x.val := by
  refine (fix_epsilon_iff _).mp ?_ x.val x.2
  rw [epsilon, smul_epsPow, mul_one]
  change epsPow p (χ g) = _
  rw [hg]
  rfl

lemma complete (H : Level p) (m : ℕ)
    (hb : ∀ r, TotallyBounded {x ∈ fixedField (L p) (S p) H m | ‖x‖ ≤ r}) :
    IsComplete (fixedField (L p) (S p) H m : Set (L p)) := by
  let : NontriviallyNormedField (F p) := ⟨F_nontriv le_rfl⟩
  have : CompleteSpace (F p) := (isClosed_F p).completeSpace_coe
  let i : F p →+* L p := Subfield.inclusion le_sep
  refine complete_subfield _ (i.codRestrict _ ?_) (fun _ => rfl) hb
  intro x
  constructor
  · intro σ _
    exact Subtype.ext (fix_base (mem_J.mp σ.2).2 x)
  · change (S p ^ m) (i x) = i x
    apply Subtype.ext
    rw [coe_pow]
    exact fix_base (by rw [map_pow, χ_anchor, one_pow]) x

def κ (p : Nat.Primes) : k0 p →+* L p :=
  (algebraMap _ (Tilt p)).codRestrict _ k0_sep

lemma S_κ (a : k0 p) : S p (κ p a) ^ (p : ℕ) = κ p a := by
  let x := algebraMap _ (TiltInt p) a
  have h : gal (anchor p) • x ^ (p : ℕ) = x := by
    have := (anchor p).hatTilt_k0 a
    rw [hatTilt_apply, deg_anchor, neg_neg, zpow_one] at this
    exact this
  rw [smul_pow'] at h
  have hv := congrArg Subtype.val h
  exact Subtype.ext hv

lemma smul_κ (σ : J p) (a : k0 p) : σ • κ p a = κ p a :=
  Subtype.ext ((const_stage ⊤ a).2 σ trivial)

lemma residue {x : L p} (hx : ‖x‖ ≤ 1) : ∃ a, ‖x - κ p a‖ < 1 := by
  let y : TiltInt p := ⟨x.val, hx⟩
  refine ⟨TiltInt.res y, ?_⟩
  change ‖y - algebraMap _ (TiltInt p) (TiltInt.res y)‖ < 1
  rw [← TiltInt.res_eq, TiltInt.res_algebraMap]

lemma S_smul (σ : J p) (x : L p) :
    S p (σ • x) = adj (anchor p) σ • S p x := by
  apply Subtype.ext
  change gal (anchor p) • gal σ.val • x.val =
    gal (adj (anchor p) σ).val • gal (anchor p) • x.val
  rw [adj_val, map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul]

lemma periodic (x : L p) : ∃ m : ℕ, 0 < m ∧ (S p ^ m) x = x := by
  obtain ⟨m, hm, h⟩ := (eventually_pos.and (eventually_fixed x.2)).exists
  exact ⟨m, hm, Subtype.ext ((coe_pow m x).trans h)⟩

lemma parameter' (H : Level p) : ∃ t ∈ layerField (L p) H, ‖t‖ = ρ H := by
  obtain ⟨t, ht, h⟩ := parameter H
  rw [order_iff, zpow_one] at h
  exact ⟨⟨t, ht.1⟩, mem_layer.mpr ht, h⟩

lemma discrete' (H : Level p) (x : L p) (hx : x ∈ layerField (L p) H)
    (h : x ≠ 0) : ∃ z : ℤ, ‖x‖ = ρ H ^ z := by
  obtain ⟨z, hz⟩ := discrete (mem_layer.mp hx) (fun e => h (Subtype.ext e))
  exact ⟨z, (order_iff ..).mp hz⟩

lemma smooth (x : L p) : ∃ H : Level p, x ∈ layerField (L p) H :=
  (exists_stage x.2).imp (fun _ => mem_layer.mpr)

lemma norm_S (x : L p) : ‖S p x‖ = ‖x‖ := by
  change ‖gal (anchor p) • x.val‖ = ‖x.val‖
  simpa using dist_smul (gal (anchor p)) x.val 0

end Left

/-- Actual cyclotomic column. -/
abbrev left (p : Nat.Primes) : Column p where
  F := L p
  S := Left.S p
  norm_S := Left.norm_S
  S_smul := Left.S_smul
  κ := Left.κ p
  S_κ := Left.S_κ
  smul_κ := Left.smul_κ
  residue := Left.residue
  periodic := Left.periodic
  smooth := Left.smooth
  parameter := Left.parameter'
  discrete := Left.discrete'
  complete_of_tb H _ := fun _ => Left.complete H _

lemma left_smul_val (σ : J p) (x : (left p).F) :
    (σ • x).val = gal σ.val • x.val := rfl

lemma left_S_val (x : (left p).F) :
    ((left p).S x).val = gal (anchor p) • x.val := rfl

lemma left_κ_val (a : k0 p) :
    ((left p).κ a).val = algebraMap _ (Tilt p) a := rfl

lemma left_mem_layer {H : Level p} {x : (left p).F} :
    x ∈ (left p).layer H ↔ x.val ∈ stage H :=
  Left.mem_layer

lemma left_lower {H : Level p} {σ : J p} {b : ℕ} :
    (left p).Lower H σ b ↔ Lower H σ b := by
  change _ ↔ ∃ x ∈ stage H, Order H 1 x ∧ Order H (b+1) (gal σ.val • x - x)
  simp only [order_iff, zpow_one, ← Nat.cast_add_one, zpow_natCast]
  constructor
  · rintro ⟨x, hx, he, h⟩
    exact ⟨_, left_mem_layer.mp hx, he, h⟩
  · rintro ⟨x, hx, he, h⟩
    exact ⟨⟨x, hx.1⟩, left_mem_layer.mpr hx, he, h⟩

theorem left_closed (p : Nat.Primes) : (left p).Closed := by
  have : IsSepClosed (left p).F :=
    IsSepClosure.sep_closed (F p) (K := separableClosure (F p) (Tilt p))
  intro x
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    1 (-1) (-x) (CharP.cast_eq_zero _ p) p.2.two_le (by simp)
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero] at hy
  exact ⟨y, hy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
