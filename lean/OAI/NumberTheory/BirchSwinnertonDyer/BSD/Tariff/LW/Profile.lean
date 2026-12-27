module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW.Branch

/-!
# Local Lang–Weil estimate for a horizontal stratum
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
variable {x : X} {f : X ⟶ base K}

def leads (L : Type) [Field L] [Algebra K L] (F : Frame K) (e : ℕ) (v : F.V) : ℝ :=
  Nat.card (fixedEmb L (F.frob v)⁻¹) * (F.q v : ℝ)^e

variable (L) in
structure Profile (F : Frame K) (h : Horizontal f x) (e : ℕ) (s : Set X) : Prop where
  height : Order.height x = (e+1 : ℕ)
  mem : x ∈ s
  closure : s ⊆ closure {x}
  equiv (σ) : Nonempty (fixed h σ ≃ fixedEmb L σ)
  error : (fun v => (Nat.card (hits f s (F.index v)) : ℝ) - leads L F e v)
    =O[cofinite] (fun v => (F.q v : ℝ)^((e:ℝ)-1/2))

variable {F : Frame K} {h : Horizontal f x} {e : ℕ} {s : Set X}
variable (p : Profile L F h e s)

namespace Profile
include p

omit [NumberField L] in
private theorem disjoint {d : ℕ} (hd : e+1 < d) :
    Disjoint s (crown d f) := by
  refine Set.disjoint_left.mpr fun y hy h' => hd.not_ge ?_
  have hy' : y ≤ x := specializes_iff_mem_closure.mpr (p.closure hy)
  have e := Order.height_mono hy'
  rw [h'.2, p.height] at e
  exact_mod_cast e

omit [NumberField L] in
private theorem slotsEquiv (σ) :
    Nonempty (slots (e+1) f s σ ≃ fixedEmb L σ) := by
  let x' : crown (e+1) f := ⟨x, h, p.height⟩
  let i (a : fixed h σ) : slots (e+1) f s σ := ⟨⟨x', a⟩, p.mem⟩
  have : Function.Bijective i := by
    constructor
    · intro a b hab
      cases hab; rfl
    · rintro ⟨⟨y, a⟩, hy⟩
      have hy' : y.val ≤ x := specializes_iff_mem_closure.mpr (p.closure hy)
      have : y = x' := by
        apply Subtype.ext
        by_contra ne
        have lt : y.val < x :=
          lt_of_le_not_ge hy' (fun e => ne ((show y.val ⤳ x from e).antisymm hy').eq)
        exact (Order.height_le_coe_iff.mp p.height.le _ lt).ne y.property.2
      subst y
      exact ⟨a, rfl⟩
  exact (p.equiv σ).map fun e => (Equiv.ofBijective i this).symm.trans e

open Asymptotics

omit p

private theorem qreal (v : F.V) : 1 < (F.q v : ℝ) := by
  rw [F.q_eq]
  exact_mod_cast one_lt_q _

private theorem decay {g : F.V → ℝ} {b : ℝ} {d : ℕ}
    (hg : g =O[cofinite] fun v => (F.q v : ℝ)^b) (h : b - d ≤ -3/2) :
    (fun v => g v / (F.q v : ℝ)^d) =O[cofinite] scale F := by
  simp_rw [div_eq_mul_inv]
  refine (hg.mul (isBigO_refl _ _)).trans (isBigO_of_le _ fun v => ?_)
  have hv : 0 < (F.q v : ℝ) := one_pos.trans (qreal v)
  rw [← Real.rpow_natCast, ← div_eq_mul_inv, ← Real.rpow_sub hv, scale,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (qreal v).le h

private theorem lower :
    leads L F e =O[cofinite] (fun v => (F.q v : ℝ)^(e:ℝ)) := by
  refine isBigO_of_le' (c := Nat.card (Emb K L)) _ fun v => ?_
  rw [leads, Real.rpow_natCast, norm_mul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective))
    (norm_nonneg _)

include p

theorem good {d : ℕ} (hx : Order.height x ≤ d) : Local F d f s := by
  rw [p.height] at hx
  have hd : e+1 ≤ d := by exact_mod_cast hx
  have main := decay (d := d) p.error (by
    have : (e:ℝ)+1 ≤ d := by exact_mod_cast hd
    linarith)
  rcases hd.eq_or_lt with rfl|lt
  · refine ⟨fun σ => Finite.of_equiv _ (p.slotsEquiv σ).some.symm, ?_, ?_⟩
    · obtain ⟨C, a, c⟩ := permutation K L
      exact ⟨C, a, fun σ => by rw [c, Nat.card_congr (p.slotsEquiv σ).some]⟩
    refine main.congr_left fun v => ?_
    have hv : 0 < (F.q v : ℝ) := one_pos.trans (qreal v)
    rw [leads, err, count, LW.main, Nat.card_congr (p.slotsEquiv _).some, ← F.q_eq,
      pow_succ]
    field_simp
  · have := slots_empty (p.disjoint lt)
    refine ⟨fun _ => inferInstance, exists_charge_empty (p.disjoint lt), ?_⟩
    have lo := decay (d := d) (lower (F := F) (L := L) (e := e)) (by
      have : (e:ℝ)+1+1 ≤ d := by exact_mod_cast lt
      linarith)
    refine (main.add lo).congr_left fun v => ?_
    simp [err, count, LW.main, sub_div, F.q_eq]

end Profile

variable {Y B : Scheme.{0}}

private theorem branches (j : B ⟶ base L) [IsOpenImmersion j] (hj : zero L ∈ Set.range j) :
    ∀ᶠ v in cofinite, Nat.card (samples (j ≫ forget K L) (F.index v)) =
      Nat.card (fixedEmb L (F.frob v)⁻¹) := by
  have hf := finite_of_closed j.isOpenEmbedding.isOpen_range.isClosed_compl (not_not.mpr hj)
  filter_upwards [forget_count L F,
    F.index.injective.tendsto_cofinite.eventually (avoids (hf.image (forget K L)))]
    with v count avoid
  rw [← count]
  let g (p : samples (j ≫ forget K L) (F.index v)) :
      samples (forget K L) (F.index v) :=
    ⟨p.1 ≫ j, by rw [Category.assoc, p.property]⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · exact fun _ _ e => Subtype.ext ((cancel_mono j).mp (congrArg Subtype.val e))
  · intro p
    obtain ⟨b, hb⟩ := lift j p.1 (by
      rintro _ ⟨z, rfl⟩
      by_contra h
      apply avoid
      rw [← special_apply _ z, ← p.property, Scheme.Hom.comp_apply]
      exact ⟨_, h, rfl⟩)
    exact ⟨⟨b, by rw [← Category.assoc, hb, p.property]⟩, Subtype.ext hb⟩

theorem profile_error [FiniteTypeZ Y] [FiniteTypeZ B]
    (i : Y ⟶ X) [IsImmersion i] (g : Y ⟶ B)
    (j : B ⟶ base L) [IsOpenImmersion j] (hj : zero L ∈ Set.range j)
    (hc : i ≫ f = g ≫ j ≫ forget K L)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ (k : Type) [Field k] [Finite k]
      (y : Spec (.of k) ⟶ B),
      |(Nat.card (fiber g y) : ℝ) - (Nat.card k : ℝ)^e| ≤
        C * (Nat.card k : ℝ)^((e:ℝ)-1/2)) :
    (fun v => (Nat.card (hits f (Set.range i) (F.index v)) : ℝ) - leads L F e v)
      =O[cofinite] (fun v => (F.q v : ℝ)^((e:ℝ)-1/2)) := by
  refine .of_bound (Nat.card (Emb K L) * C) ?_
  filter_upwards [branches (F := F) j hj] with v count
  have ce := count_range 0 i f (F.index v)
  rw [LW.count, density, pow_zero, div_one, div_one, hc] at ce
  have := finite_samples (j ≫ forget K L) (F.index v)
  let := Fintype.ofFinite (samples (j ≫ forget K L) (F.index v))
  rw [ce, leads, ← count, count_fiber, Nat.cast_sum, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    F.q_eq, ← card_residue]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun y _ => h (residue _) y.1)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, count, nsmul_eq_mul,
    Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective))
    (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW
