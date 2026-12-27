module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The two-level trick at bad primes

Take the Smith form of the inertia equations, as a set of rows on
the Tate lattice. For k large enough, reducing the mod ℓ^(2k)
solutions to mod ℓ^k gives exactly the reduction of the actual kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local

open BSD BSD.Common
open Module

private theorem reduce_rows {ℓ : Nat.Primes} {T : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T]
    [Module.Finite ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T] (W : Submodule ℤ_[ℓ] (Dual ℤ_[ℓ] T)) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ x : T,
      (∀ r ∈ W, (ℓ : ℤ_[ℓ]) ^ (k+k) ∣ r x) →
      ∃ z : T, ∀ r ∈ W, r (x - ℓ.val ^ k • z) = 0 := by
  obtain ⟨n,b,w,f,c,snf⟩ := W.smithNormalForm (finBasis ℤ_[ℓ] _)
  refine ⟨Finset.univ.sup (fun i => (c i).valuation), fun k hk x hx => ?_⟩
  have h (i) : (ℓ : ℤ_[ℓ]) ^ k ∣ b (f i) x := by
    have hci : c i ≠ 0 := by
      intro hi; apply w.ne_zero i
      apply Subtype.ext; rw [snf, hi, zero_smul]; rfl
    have hci' : (c i).valuation ≤ k :=
      le_trans (Finset.le_sup (f := fun i => (c i).valuation) (Finset.mem_univ i)) hk
    have hi := hx (w i) (w i).prop
    rw [snf, LinearMap.smul_apply, smul_eq_mul, PadicInt.unitCoeff_spec hci,
      mul_assoc, (PadicInt.unitCoeff hci).isUnit.dvd_mul_left] at hi
    refine (mul_dvd_mul_iff_left (pow_ne_zero (c i).valuation
      (by exact_mod_cast ℓ.prop.ne_zero : (ℓ : ℤ_[ℓ]) ≠ 0))).mp ?_
    rw [← pow_add]
    exact dvd_trans (pow_dvd_pow _ (by omega)) hi
  choose q hq using h
  obtain ⟨z,hz⟩ := (evalEquiv ℤ_[ℓ] T).surjective (b.constr ℤ_[ℓ] (Function.extend f q 0))
  have e : evalEquiv ℤ_[ℓ] T (x - ℓ.val ^ k • z) ∘ₗ W.subtype = 0 := by
    apply w.ext; intro i
    have hzi : b (f i) z = q i :=
      (LinearMap.congr_fun hz _).trans ((b.constr_basis _ _ _).trans (f.injective.extend_apply ..))
    change (w i).val (x - ℓ.val ^ k • z) = 0
    rw [snf, LinearMap.smul_apply, map_sub, map_nsmul, hzi, hq, nsmul_eq_mul, Nat.cast_pow,
      sub_self, smul_zero]
  exact ⟨z, fun r hr => LinearMap.congr_fun e ⟨r,hr⟩⟩

section
variable {ℓ : Nat.Primes} {T : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T]
  [Module.Finite ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T]
  {G : Type*} [Group G] (ρ : Representation ℤ_[ℓ] G T) (I : Subgroup G)

private theorem reduce_inertia : ∃ N : ℕ, ∀ k ≥ N, ∀ x : T,
    (∀ σ ∈ I, ∃ y, ℓ.val ^ (k+k) • y = ρ σ x - x) →
    ∃ z : T, (x - ℓ.val ^ k • z) ∈ inertiaSpace ρ I := by
  let S : Set (Dual ℤ_[ℓ] T) :=
    {r | ∃ σ ∈ I, ∃ u, r = u ∘ₗ (ρ σ - 1)}
  obtain ⟨N,hN⟩ := reduce_rows (Submodule.span ℤ_[ℓ] S)
  refine ⟨N, fun k hk x hx => ?_⟩
  have hx' (r : Dual ℤ_[ℓ] T) (hr : r ∈ Submodule.span ℤ_[ℓ] S) :
      (ℓ : ℤ_[ℓ]) ^ (k+k) ∣ r x := by
    induction hr using Submodule.span_induction with
    | mem r h =>
      obtain ⟨σ,hσ,u,rfl⟩ := h
      obtain ⟨y,hy⟩ := hx σ hσ
      refine ⟨u y, ?_⟩
      change u (ρ σ x - x) = _
      rw [← hy, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
    | zero => exact dvd_zero _
    | add _ _ _ _ h h' => exact dvd_add h h'
    | smul _ _ _ h => exact dvd_mul_of_dvd_right h _
  obtain ⟨z,hz⟩ := hN k hk x hx'
  refine ⟨z, (mem_inertiaSpace ..).mpr fun σ hσ => ?_⟩
  rw [← sub_eq_zero]
  apply (evalEquiv ℤ_[ℓ] T).injective
  rw [map_zero]
  exact LinearMap.ext fun u =>
    hz (u ∘ₗ (ρ σ - 1)) (Submodule.subset_span ⟨σ,hσ,u,rfl⟩)

end

variable (A : AV ℚ) (p : FPlace ℚ) (ℓ : Nat.Primes)

abbrev Pts {K : Type} [Field K] (B : AV K) := B.pts (AlgebraicClosure K)
abbrev TI := inertiaSpace (A.ρT ℓ) p.inertia

def reduce (k : ℕ) : TI A p ℓ →+ Pts A := (Tate.eval k).domRestrict (TI A p ℓ)

variable {A p ℓ}

theorem reduce_smul (k : ℕ) (z : ℤ_[ℓ]) (x : TI A p ℓ) :
    reduce A p ℓ k (z • x) = (PadicInt.toZModPow k z).val • reduce A p ℓ k x := rfl

theorem reduce_exact (k : ℕ) (x : TI A p ℓ) :
    reduce A p ℓ k x = 0 ↔ ∃ y : TI A p ℓ, x = ℓ.val ^ k • y := by
  change x.val k = 0 ↔ _
  rw [Tate.apply_eq_zero_iff]
  constructor
  · rintro ⟨y,hy⟩
    have hyI : y ∈ TI A p ℓ := by
      refine (mem_inertiaSpace ..).mpr fun σ hσ => ?_
      apply smul_right_injective _ (pow_ne_zero k
        (by exact_mod_cast ℓ.prop.ne_zero : (ℓ : ℤ_[ℓ]) ≠ 0))
      dsimp only
      rw [← map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hy]
      exact (mem_inertiaSpace ..).mp x.prop σ hσ
    exact ⟨⟨y,hyI⟩, Subtype.ext hy.symm⟩
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩

variable (p) in
def Fixed (x : Pts A) : Prop := ∀ σ ∈ p.inertia, σ • x = x

theorem fixed_reduce (k : ℕ) (x : TI A p ℓ) : Fixed p (reduce A p ℓ k x) :=
  fun σ hσ => DFunLike.congr_fun ((mem_inertiaSpace ..).mp x.prop σ hσ) k

variable (p) in
def Layer (m : ℕ) (y : Pts A) : Prop :=
  ∃ x : Pts A, (m*m) • x = 0 ∧ Fixed p x ∧ m • x = y

variable {m : ℕ}

theorem Layer.fixed {y : Pts A} (h : Layer p m y) : Fixed p y := by
  obtain ⟨x,-,hx,rfl⟩ := h
  intro σ hσ; rw [smul_comm, hx σ hσ]

variable (A p ℓ)

def Settled (k : ℕ) : Prop :=
  ∀ y, Layer p (ℓ.val ^ k) y ↔ ∃ x, reduce A p ℓ k x = y

theorem settled : ∃ N : ℕ, ∀ k ≥ N, Settled A p ℓ k := by
  obtain ⟨N,hN⟩ := reduce_inertia (A.ρT ℓ) p.inertia
  refine ⟨N,fun k hk => ?_⟩
  intro y
  constructor
  · rintro ⟨x,h₁,h₂,rfl⟩
    rw [← pow_add] at h₁
    obtain ⟨u,hu⟩ := A.surjective_proj ℓ (k+k) ⟨x,ntors.mem_iff.mpr h₁⟩
    have hue : u (k+k) = x := congrArg Subtype.val hu
    obtain ⟨z,hz⟩ := hN k hk u (fun σ hσ => (Tate.apply_eq_zero_iff ..).mp
      (by rw [Tate.sub_apply, GS.ρT_apply_apply, hue, h₂ σ hσ, sub_self]))
    refine ⟨⟨_,hz⟩, ?_⟩
    change u k - ℓ.val ^ k • z k = _
    rw [z.pow_smul, sub_zero, ← hue, u.pow_step]
  · rintro ⟨x,rfl⟩
    exact ⟨_, by rw [← pow_add]; exact x.val.pow_smul _, fixed_reduce (k+k) x, x.val.pow_step k k⟩

/-! ## Reading a matrix from the layer -/

abbrev action := inertiaRep (A.ρT ℓ) p.inertia (p.frob true)

variable {A ℓ} {k d : ℕ}

structure Readout (m : ℕ) (y : Fin d → Pts A) (F : Fin d → Fin d → ℕ) : Prop where
  layer i : Layer p m (y i)
  spans : ∀ z, Layer p m z → ∃ c : Fin d → ℕ, (∀ i, c i < m) ∧ z = ∑ i, c i • y i
  indep (c : Fin d → ℕ) : (∀ i, c i < m) → ∑ i, c i • y i = 0 → ∀ i, c i = 0
  frob j : p.arithFrob⁻¹ • y j = ∑ i, F i j • y i

variable {p} {y : Fin d → Pts A} {F : Fin d → Fin d → ℕ}

private theorem coord_test (b : Basis (Fin d) ℤ_[ℓ] (TI A p ℓ))
    (x : TI A p ℓ) (c : Fin d → ℕ)
    (h : reduce A p ℓ k x = ∑ i, c i • reduce A p ℓ k (b i)) (i) :
    PadicInt.toZModPow k (b.repr x i) = c i := by
  simp_rw [← map_nsmul, ← map_sum] at h
  rw [← sub_eq_zero, ← map_sub, reduce_exact] at h
  obtain ⟨z,hz⟩ := h
  rw [sub_eq_iff_eq_add] at hz
  rw [hz]
  simp [Finsupp.single_apply, -Nat.cast_pow]

private theorem reduce_coord (k : ℕ) (b : Basis (Fin d) ℤ_[ℓ] (TI A p ℓ)) (x : TI A p ℓ) :
    reduce A p ℓ k x = ∑ i,
      (PadicInt.toZModPow k (b.repr x i)).val • reduce A p ℓ k (b i) := by
  simp only [← reduce_smul, ← map_sum, b.sum_repr]

theorem exists_readout (h : Settled A p ℓ k) :
    ∃ (d : ℕ) (y : Fin d → Pts A), ∃ F, Readout p (ℓ.val ^ k) y F := by
  let b := finBasis ℤ_[ℓ] (TI A p ℓ)
  refine ⟨_, fun i => reduce A p ℓ k (b i),
    fun i j => (PadicInt.toZModPow k (b.repr (action A p ℓ (b j)) i)).val, ?_⟩
  constructor
  · exact fun i => (h _).mpr ⟨_,rfl⟩
  · intro z hz; obtain ⟨x,rfl⟩ := (h z).mp hz
    exact ⟨_,fun i => ZMod.val_lt _, reduce_coord k b x⟩
  · intro c hc hi i
    have t := congrArg ZMod.val
      (coord_test b (k := k) 0 c ((map_zero _).trans hi.symm) i)
    simpa [ZMod.val_natCast_of_lt (hc i)] using t.symm
  · exact fun j => reduce_coord k b (action A p ℓ (b j))

private theorem pow_mem_max (ℓ : Nat.Primes) (hk : 0 < k) :
    (ℓ : ℤ_[ℓ]) ^ k ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact dvd_pow_self _ hk.ne'

private theorem spans_lift (h : Settled A p ℓ k) (hk : 0 < k)
    (R : Readout p (ℓ.val ^ k) y F) (e : Fin d → TI A p ℓ)
    (he : ∀ i, reduce A p ℓ k (e i) = y i) :
    ⊤ ≤ Submodule.span ℤ_[ℓ] (Set.range e) := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) (fun x _ => ?_)
  obtain ⟨c,-,hx⟩ := R.spans _ ((h _).mpr ⟨x,rfl⟩)
  simp_rw [← he, ← map_nsmul, ← map_sum] at hx
  rw [← sub_eq_zero, ← map_sub, reduce_exact] at hx
  obtain ⟨z,hz⟩ := hx
  refine Submodule.mem_sup.mpr ⟨∑ i, c i • e i, ?_, _, ?_, (sub_eq_iff_eq_add'.mp hz).symm⟩
  · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span (Set.mem_range_self _)))
  · simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using
      Submodule.smul_mem_smul (pow_mem_max ℓ hk) (show z ∈ (⊤ : Submodule ℤ_[ℓ] _) from trivial)

private theorem indep_lift (hk : 0 < k)
    (R : Readout p (ℓ.val ^ k) y F) (e : Fin d → TI A p ℓ)
    (he : ∀ i, reduce A p ℓ k (e i) = y i) :
    LinearIndependent ℤ_[ℓ] e := by
  let f := Fintype.linearCombination ℤ_[ℓ] e
  suffices f.ker = ⊥ from
    Fintype.linearIndependent_iff.mpr fun c hc => congrFun ((LinearMap.ker_eq_bot'.mp this) c hc)
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (IsNoetherian.noetherian _) (fun c hc => ?_) (IsLocalRing.maximalIdeal_le_jacobson _)
  change f c = 0 at hc
  have ht := congrArg (reduce A p ℓ k) hc
  simp only [f, Fintype.linearCombination_apply, map_sum, reduce_smul, he, map_zero] at ht
  have hdvd (i) : (ℓ : ℤ_[ℓ]) ^ k ∣ c i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact (ZMod.val_eq_zero ..).mp (R.indep _ (fun _ => ZMod.val_lt _) ht i)
  choose w hw using hdvd
  have eq : c = (ℓ : ℤ_[ℓ]) ^ k • w := funext hw
  rw [eq]
  rw [eq, map_smul] at hc
  exact Submodule.smul_mem_smul (pow_mem_max ℓ hk) ((smul_eq_zero.mp hc).resolve_left
    (pow_ne_zero _ (by exact_mod_cast ℓ.prop.ne_zero)))

theorem Readout.lift (R : Readout p (ℓ.val ^ k) y F)
    (h : Settled A p ℓ k) (hk : 0 < k) :
    ∃ b : Basis (Fin d) ℤ_[ℓ] (TI A p ℓ),
      ∀ i j, PadicInt.toZModPow k (b.repr (action A p ℓ (b j)) i) = F i j := by
  choose e he using fun i => (h _).mp (R.layer i)
  let b := Basis.mk (indep_lift hk R e he) (spans_lift h hk R e he)
  have hb (i) : reduce A p ℓ k (b i) = y i := by simpa [b] using he i
  refine ⟨b, fun i j => coord_test b _ (F · j) ?_ i⟩
  change p.arithFrob⁻¹ • reduce A p ℓ k (b j) = _
  simp_rw [hb]
  exact R.frob j

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local
