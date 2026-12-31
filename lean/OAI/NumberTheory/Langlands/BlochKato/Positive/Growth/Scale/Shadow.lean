module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Scales
public import OAI.NumberTheory.Langlands.Cp.SenBasic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Filter.FilterProduct

/-!
# Transferring relations to archimedean shadows

For the growth lower bound. See `exists_shadow`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

namespace Scale

open Filter

variable (B : Scale) {p : ℕ} [Fact p.Prime]

public section

/-- Sequences obtained by field operations from fixed algebraic integers and
slowly growing integers. Only the germ matters. -/
inductive Light : (ℕ → QpBar p) → Prop
  | integral (z : QpBar p) : IsIntegral ℤ z → Light (fun _ => z)
  | intCast {m : ℕ → ℤ} : B.Slow m → Light (fun j => (m j : QpBar p))
  | add {x y} : Light x → Light y → Light (fun j => x j + y j)
  | mul {x y} : Light x → Light y → Light (fun j => x j * y j)
  | div {x y} : Light x → Light y → Light (fun j => x j / y j)
  | zpow {x} : Light x → ∀ z : ℤ, Light (fun j => x j ^ z)
  | congr {x y} : Light x → x =ᶠ[U] y → Light y

variable {B} in
theorem light_sum {I : Type*} (s : Finset I) (x : I → ℕ → QpBar p)
    (h : ∀ i, B.Light (x i)) : B.Light (fun j => ∑ i ∈ s, x i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .integral _ isIntegral_zero
  | @insert i s hi ih => simpa [hi] using (h i).add ih

end

/-! ### The field of light germs -/

local notation "g" => Germ.coeRingHom U

variable (p)

local notation "R" => Germ U (QpBar p)

def integers : Subring (ℕ → ℤ) where
  carrier := {n | B.Slow n}
  zero_mem' := B.slow_const 0
  one_mem' := B.slow_const 1
  add_mem' := Slow.add
  neg_mem' := Slow.neg
  mul_mem' := Slow.mul

def Z : Subring R :=
  B.integers.map ((g).comp (RingHom.pi fun j => (Int.castRingHom _).comp (Pi.evalRingHom _ j)))

def K₀ : Subfield R :=
  Subfield.closure (B.Z p : Set R)

def constants : Set R :=
  {x | ∃ z : QpBar p, IsIntegral ℤ z ∧ g (fun _ => z) = x}

def adj : IntermediateField (B.K₀ p) R :=
  .adjoin _ (constants p)

def K : Subfield R :=
  (B.adj p).toSubfield

variable {B p}

theorem Light.mem {x : ℕ → QpBar p} (h : B.Light x) : g x ∈ B.K p := by
  induction h with
  | integral z hz =>
    exact IntermediateField.subset_adjoin _ _ ⟨z, hz, rfl⟩
  | @intCast m hm =>
    have hz : g (fun j => (m j : QpBar p)) ∈ B.K₀ p :=
      Subfield.subset_closure (show _ ∈ B.Z p from ⟨m, hm, rfl⟩)
    exact (B.adj p).algebraMap_mem (⟨_, hz⟩ : B.K₀ p)
  | add _ _ i k => exact add_mem i k
  | mul _ _ i k => exact mul_mem i k
  | div _ _ i k => exact div_mem i k
  | zpow _ z i => exact zpow_mem i z
  | @congr x y _ h i => exact (show g x = g y from Germ.coe_eq.mpr h) ▸ i

/-- Adjoining integral constants as a field only needs ring operations.
Thus both absolute values are slow on the *field* of light germs. -/
theorem moderate {L : Type} [NormedField L] (φ : QpBar p →+* L)
    (hinv : ∀ n : ℤ, ‖(n : L)⁻¹‖ ≤ ‖n‖)
    {x : R} (hx : x ∈ B.K p) :
    ∃ u : ℕ → QpBar p, g u = x ∧ B.Slow (fun j => φ (u j)) := by
  have alg (z) (hz : z ∈ constants p) : IsAlgebraic (B.K₀ p) z := by
    obtain ⟨c, hc, rfl⟩ := hz
    have hi : IsIntegral ℤ (g (fun _ => c)) :=
      hc.map ((g).comp (Pi.constRingHom ℕ (QpBar p))).toIntAlgHom
    exact hi.tower_top.isAlgebraic
  change x ∈ (B.adj p).toSubalgebra at hx
  rw [adj, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg] at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨c, _, rfl⟩ := hz
    exact ⟨_, rfl, B.slow_const _⟩
  | algebraMap r =>
    obtain ⟨r, hr⟩ := r
    rw [K₀, Subfield.mem_closure_iff, Subring.closure_eq] at hr
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := hr
    refine ⟨fun j => u j / (v j : QpBar p), rfl, ?_⟩
    have su : B.Slow (fun j => (u j : L)) := Slow.mono (x := u) hu (Eventually.of_forall fun j => by
      simpa using norm_zsmul_le (u j) (1 : L))
    have sv : B.Slow (fun j => (v j : L)⁻¹) :=
      Slow.mono (x := v) hv (Eventually.of_forall fun _ => hinv _)
    simpa [div_eq_mul_inv] using su.mul sv
  | add x y _ _ i k =>
    obtain ⟨u, rfl, hu⟩ := i
    obtain ⟨v, rfl, hv⟩ := k
    exact ⟨u + v, rfl, by simpa using hu.add hv⟩
  | mul x y _ _ i k =>
    obtain ⟨u, rfl, hu⟩ := i
    obtain ⟨v, rfl, hv⟩ := k
    exact ⟨u * v, rfl, by simpa using hu.mul hv⟩

theorem arch_inv (n : ℤ) : ‖(n : ℂ)⁻¹‖ ≤ ‖n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [norm_inv, Complex.norm_intCast, Int.norm_eq_abs]
  have : 1 ≤ |(n : ℝ)| := by exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn; omega)
  exact (inv_le_one_of_one_le₀ this).trans this

theorem padic_inv (n : ℤ) : ‖(n : Cp p)⁻¹‖ ≤ ‖n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [norm_inv, ← map_intCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap',
      Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hn), zpow_neg, inv_inv,
      Padic.valuation_intCast, zpow_natCast, Int.norm_eq_abs, ← show (n.natAbs : ℝ) = |(n : ℝ)| by simp]
  have hp : 0 < n.natAbs := by omega
  exact_mod_cast Nat.le_of_dvd hp ((padicValNat_dvd_iff_le hp.ne').mpr
    (show padicValInt p n ≤ padicValNat p n.natAbs from le_rfl))

/-! ### Linear projection which kills tiny germs -/

local notation "C" => Germ U (Cp p)
local notation "e" => algebraMap (QpBar p) (Cp p)

variable (B p)

def tinySpace : Submodule (B.K p) C where
  carrier := {x | ∃ u : ℕ → Cp p, g u = x ∧ B.Tiny u}
  zero_mem' := ⟨fun _ => 0, rfl, B.tiny_zero _⟩
  add_mem' := by
    rintro x y ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    exact ⟨_, by exact map_add (g) u v, hu.add hv⟩
  smul_mem' := by
    rintro ⟨a, ha⟩ x ⟨v, rfl, hv⟩
    obtain ⟨u, rfl, hu⟩ := moderate (e) padic_inv ha
    refine ⟨fun j => u j • v j, rfl, ?_⟩
    simp_rw [Algebra.smul_def]
    exact hu.mul_tiny hv

variable {p}

theorem projection {z : Cp p} (hz : z ≠ 0) :
    ∃ L : C →ₗ[B.K p] (B.K p), L (g (fun _ => z)) = 1 ∧
      ∀ u, B.Tiny u → L (g u) = 0 := by
  let T := B.tinySpace p
  have h : T.mkQ (g (fun _ => z)) ≠ 0 := by
    intro eq
    have hz' : g (fun _ => z) ∈ T := Submodule.Quotient.mk_eq_zero T |>.mp eq
    obtain ⟨u, eu, tu⟩ := hz'
    have : B.Tiny (fun _ => z) := tu.congr (Germ.coe_eq.mp eu)
    exact hz (tendsto_nhds_unique tendsto_const_nhds this.limit)
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one (B.K p) h
  refine ⟨L.comp T.mkQ, hL, fun u hu => ?_⟩
  have h0 : T.mkQ (g u) = 0 := (Submodule.Quotient.mk_eq_zero T).mpr ⟨u, rfl, hu⟩
  rw [LinearMap.comp_apply, h0, map_zero]

/-- Given arbitrary periods/coefficients including a distinguished nonzero constant,
one can replace them by slowly growing complex numbers, that constant becoming 1, so
that exponentially accurate relations (with light coefficients) become exact relations.
The replacement is simultaneous: relation coefficients may be chosen *after* seeing
the replacement. -/
public theorem exists_shadow (ι : QpBar p ≃+* ℂ) {I : Type*} [Fintype I]
    (w : I → ℕ → Cp p) (i₀ : I) {z : Cp p} (hz : z ≠ 0) (hw : w i₀ = fun _ => z) :
    ∃ y : I → ℕ → ℂ, (∀ i, B.Slow (y i)) ∧ (∀ᶠ j in U, y i₀ j = 1) ∧
      ∀ f : I → ℕ → QpBar p, (∀ i, B.Light (f i)) →
      B.Tiny (fun j => ∑ i, e (f i j) * w i j) →
      ∀ᶠ j in U, ∑ i, ι (f i j) * y i j = 0 := by
  obtain ⟨L, hL, zero⟩ := B.projection hz
  choose u hu su using fun i => moderate ι.toRingHom arch_inv (L (g (w i))).property
  refine ⟨fun i j => ι (u i j), su, ?_, ?_⟩
  · have eu : g (u i₀) = g (fun _ => 1) := by rw [hu, hw, hL]; rfl
    filter_upwards [Germ.coe_eq.mp eu] with j hj
    rw [hj, map_one]
  intro f hf ht
  let b (i) : B.K p := ⟨g (f i), (hf i).mem⟩
  have eq : L (∑ i, b i • g (w i)) = 0 := by
    have t : B.Tiny (∑ i, fun j => f i j • w i j) :=
      ht.congr (Eventually.of_forall fun j => by simp [Algebra.smul_def])
    have h := zero _ t
    rw [map_sum] at h
    exact h
  rw [map_sum] at eq
  simp only [map_smul, smul_eq_mul] at eq
  have r : g (∑ i, f i * u i) = g (fun _ => 0) := by
    rw [map_sum]
    simp only [map_mul, hu]
    have h := congrArg (B.K p).subtype eq
    rw [map_sum] at h
    exact h
  filter_upwards [Germ.coe_eq.mp r] with j hj
  simpa using congrArg ι hj

end Scale
end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
