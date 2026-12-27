module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateBasic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Algebra.Module.Compact
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The layers of a Tate module

Elementary inverse-limit arguments: division, reduction surjectivity,
and finiteness (including the non-divisible case).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate

noncomputable section
open Filter Topology Function

variable {p : Nat.Primes} {A : Type*} [AddCommGroup A]

theorem pow_step (x : Tate p A) (n k : ℕ) :
    (p : ℕ) ^ n • x (k+n) = x k := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ← Nat.add_assoc, step, ih]

/-- Division by pⁿ on elements whose first n layers vanish. -/
def shift (x : Tate p A) {n : ℕ} (h : x n = 0) : Tate p A :=
  ⟨fun k => x (k+n), by simpa, fun k => by rw [Nat.add_right_comm, step]⟩

theorem apply_eq_zero_iff (x : Tate p A) (n : ℕ) :
    x n = 0 ↔ ∃ y : Tate p A, (p : ℕ) ^ n • y = x :=
  ⟨fun h => ⟨x.shift h, ext fun k => x.pow_step n k⟩, by rintro ⟨y, rfl⟩; exact y.pow_smul n⟩

theorem apply_one_eq_zero_iff (x : Tate p A) :
    x 1 = 0 ↔ ∃ y : Tate p A, (p : ℕ) • y = x := by
  simpa only [pow_one] using x.apply_eq_zero_iff 1

/-- A p-division sequence starting at `x`, indexed forwards. -/
theorem division_sequence (hp : Surjective (fun x : A => (p : ℕ) • x)) (x : A) :
    ∃ f : ℕ → A, f 0 = x ∧ ∀ k, (p : ℕ) • f (k+1) = f k := by
  choose g hg using hp
  exact ⟨fun k => g^[k] x, rfl, fun k => by dsimp only; rw [iterate_succ_apply']; exact hg _⟩

theorem proj_surjective (hp : Surjective (fun x : A => (p : ℕ) • x)) (n : ℕ) :
    Surjective (proj (p := p) (A := A) n) := by
  intro x
  obtain ⟨f,h₀,h⟩ := division_sequence hp (x : A)
  -- More symmetric than splitting indices before and after n:
  -- put y_k = p^n f_k.
  let y : Tate p A := ⟨fun k => (p : ℕ)^n • f k, by rw [h₀]; exact ntors.smul_val x,
    fun k => by rw [smul_comm, h]⟩
  have e (k : ℕ) : (p : ℕ)^k • f k = (x : A) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ, mul_smul, h, ih]
  exact ⟨y, Subtype.ext (e n)⟩

instance : Module.IsTorsionFree ℤ_[p] (Tate p A) := by
  constructor
  intro r hr x y h
  change r • x = r • y at h
  rw [PadicInt.unitCoeff_spec hr.ne_zero, mul_smul, mul_smul,
      (PadicInt.unitCoeff hr.ne_zero).isUnit.smul_left_cancel,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at h
  ext k
  have hh := DFunLike.congr_fun h (k + r.valuation)
  rwa [nsmul_apply, nsmul_apply, pow_step, pow_step] at hh

/-- Nakayama in the inverse limit, with no a priori finiteness assumption. -/
theorem top_of_apply_one (S : Submodule ℤ_[p] (Tate p A)) (hS : S.FG)
    (h : ∀ x : Tate p A, ∃ y ∈ S, (y : Tate p A) 1 = x 1) : S = ⊤ := by
  have approx (n : ℕ) (x : Tate p A) : ∃ y ∈ S, (y : Tate p A) n = x n := by
    induction n generalizing x with
    | zero => exact ⟨_, S.zero_mem, by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,hxy⟩ := h x
      obtain ⟨t,ht⟩ := (apply_one_eq_zero_iff (x-y)).mp (by rw [sub_apply, hxy, sub_self])
      obtain ⟨u,hu,hu'⟩ := ih t
      refine ⟨_, S.add_mem (S.toAddSubmonoid.nsmul_mem hu (p : ℕ)) hy, ?_⟩
      rw [← (sub_add_cancel x y : _ = x), ← ht, add_apply, add_apply, nsmul_apply,
          nsmul_apply, step, step, hu']
  refine top_unique fun x _ => ?_
  choose y hy he using fun n => approx n x
  refine (Submodule.isCompact_of_fg hS).isClosed.mem_of_tendsto (f := y) (b := atTop)
    ?_ (Eventually.of_forall hy)
  rw [nhds_iInf, tendsto_iInf]
  intro k
  let : TopologicalSpace A := ⊥
  rw [nhds_induced, tendsto_comap_iff]
  refine (tendsto_pure.mpr ?_).mono_right (pure_le_nhds _)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  change y _ k = x k
  rw [← pow_step _ d, he, pow_step]

instance [Finite (ntors A p)] : Module.Finite ℤ_[p] (Tate p A) := by
  have : Finite (ntors A ((p : ℕ)^1)) := by simpa
  choose s hs using fun i : Set.range (proj (p := p) (A := A) 1) => i.property
  let S := Submodule.span ℤ_[p] (Set.range s)
  have hS : S.FG := Submodule.fg_span (Set.finite_range _)
  have ht : S = ⊤ := top_of_apply_one S hS fun x =>
    let i : Set.range (proj (p := p) (A := A) 1) := ⟨_, x, rfl⟩
    ⟨s i, Submodule.subset_span ⟨_,rfl⟩, congrArg Subtype.val (hs i)⟩
  exact ⟨ht ▸ hS⟩

/-- Counting mod pⁿ via coordinates. -/
theorem card_of_kernel {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] M] (n : ℕ)
    (f : M →+ N) (hf : Surjective f)
    (hk : ∀ x, f x = 0 ↔ ∃ y, (p : ℕ)^n • y = x) :
    Nat.card N = ((p : ℕ)^n) ^ Module.finrank ℤ_[p] M := by
  let d := Module.finrank ℤ_[p] M
  let e : M ≃ₗ[ℤ_[p]] Fin d → ℤ_[p] := (Module.finBasis ℤ_[p] M).equivFun
  let g : M →+ Fin d → ZMod ((p : ℕ)^n) := {
    toFun x i := PadicInt.toZModPow n (e x i)
    map_zero' := by ext; simp
    map_add' _ _ := by ext; simp
  }
  have hg : Surjective g := fun z => ⟨e.symm (fun i => (z i).val), by ext; simp [g]⟩
  have key : f.ker = g.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, hk, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      rw [map_nsmul]
      ext; simp [nsmul_eq_mul]
    · intro hx
      have hi (i) : (↑(p : ℕ) : ℤ_[p]) ^ n ∣ e x i := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
        exact congr_fun hx i
      choose z hz using hi

      refine ⟨e.symm z, e.injective ?_⟩
      rw [map_nsmul, e.apply_symm_apply]
      ext i; simp [nsmul_eq_mul, hz]
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
      key, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
      Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_fin]

theorem card_ntors [Finite (ntors A p)]
    (hp : Surjective (fun x : A => (p : ℕ) • x)) (n : ℕ) :
    Nat.card (ntors A ((p : ℕ)^n)) = ((p : ℕ)^n) ^ Module.finrank ℤ_[p] (Tate p A) :=
  card_of_kernel n (proj n) (proj_surjective hp n) fun x =>
    (Subtype.ext_iff.trans <| x.apply_eq_zero_iff n)

theorem finrank_of_card [Finite (ntors A p)]
    (hp : Surjective (fun x : A => (p : ℕ) • x))
    (n : ℕ) (h : Nat.card (ntors A p) = (p : ℕ)^n) :
    Module.finrank ℤ_[p] (Tate p A) = n := by
  apply (pow_right_strictMono₀ p.prop.one_lt).injective
  refine Eq.trans ?_ h
  simpa only [pow_one] using (card_ntors hp 1).symm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate
