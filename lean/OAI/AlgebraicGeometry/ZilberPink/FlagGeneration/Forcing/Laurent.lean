module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Detection
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

/-!
# Detection survives scalar extension of operators

For a family of Laurent flags over K closed under doubling the
parameter, the test-passing pairs of operators form an invariant
Laurent subspace. By `OAI.NumberTheory.Transcendence.span_fixed_coordinates` it is
therefore spanned by operators defined over K. Thus testing constant
operators suffices to detect all Laurent-linear operators.

This handles a role similar to Taylor separation in FormalFlags etc.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

variable {K : Type} [Field K] [CharZero K]

open LaurentSeries

lemma fixed_double {x : K⸨X⸩} (h : doubleX x = x) :
    algebraMap K K⸨X⸩ (x.coeff 0) = x := by
  ext i
  change (HahnSeries.single 0 _).coeff i = x.coeff i
  rcases eq_or_ne i 0 with rfl|hi
  · simp
  rw [HahnSeries.coeff_single, ite_eq_right hi]
  have e : (2 : K)^i * x.coeff i = x.coeff i := by
    simpa [doubleX] using congrArg (fun z => z.coeff i) h
  by_contra hx
  have ha := (mul_eq_right₀ (Ne.symm hx)).mp e
  have b : (2 : ℚ)^i = 2^(0 : ℤ) := by
    apply (algebraMap ℚ K).injective
    rw [map_zpow₀, map_zpow₀, map_ofNat, ha, zpow_zero]
  exact hi ((zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective b)

variable {I J : Type} [Fintype I] [Fintype J]
  (N : Matrix I I K) (π : Matrix J I K) (F : K → ModuleFlag K⸨X⸩ I) (m : ℤ)

def passing : Submodule K⸨X⸩ (Matrix I I K⸨X⸩ × Matrix J J K⸨X⸩) where
  carrier := {p | p.1 * castL N = 0 ∧ castL π * p.1 = p.2 * castL π ∧
    ∀ c, LossMod (castL N) (F c) m p.1}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero,
      Matrix.zero_mul, Matrix.mul_zero, true_and]
    exact fun _ _ _ _ => by rw [zero_mulVec]; exact Submodule.zero_mem _
  add_mem' := by
    rintro x y ⟨mx,cx,lx⟩ ⟨my,cy,ly⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Matrix.add_mul,
      Matrix.mul_add, mx, my, cx, cy, add_zero, true_and]
    intro c i v hv
    rw [add_mulVec]
    exact Submodule.add_mem _ (lx _ _ _ hv) (ly _ _ _ hv)
  smul_mem' := by
    rintro t x ⟨mx,cx,lx⟩
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul,
      Matrix.mul_smul, mx, cx, smul_zero, true_and]
    intro c i v hv
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ (lx _ _ _ hv)

variable {N π F m}

lemma passing_double (hf : Doubles F) {p} (h : p ∈ passing N π F m) :
    (p.1.map doubleX, p.2.map doubleX) ∈ passing N π F m := by
  rcases h with ⟨h,z,l⟩
  let σ : K⸨X⸩ →+* K⸨X⸩ := doubleX.toRingEquiv.toRingHom
  have sn : (castL N).map σ = castL N := Matrix.ext fun i j => doubleX.commutes _
  have sp : (castL π).map σ = castL π := Matrix.ext fun i j => doubleX.commutes _
  refine ⟨?_, ?_, ?_⟩
  · change p.1.map σ * _ = _
    rw [← sn, ← Matrix.map_mul, h]
    ext1; exact map_zero σ
  · change _ * p.1.map σ = p.2.map σ * _
    rw [← sp, ← Matrix.map_mul, ← Matrix.map_mul, z]
  · intro c i v hv
    obtain ⟨r,rfl⟩ : ∃ r, c = 2*r := ⟨c/2, by field_simp⟩
    obtain ⟨w,rfl⟩ : ∃ w, v = σ ∘ w :=
      ⟨doubleX.symm ∘ v, funext fun _ => (doubleX.apply_symm_apply _).symm⟩
    obtain ⟨x,hx,_,⟨u,rfl⟩,e⟩ := Submodule.mem_sup.mp (l r i w ((hf _ _ _).mp hv))
    refine Submodule.mem_sup.mpr
      ⟨σ ∘ x, (hf _ _ _).mpr hx, _, ⟨σ ∘ u,rfl⟩, ?_⟩
    funext j
    change σ (x j) + (castL N *ᵥ _) j = (p.1.map σ *ᵥ _) j
    rw [← sn, ← σ.map_mulVec, ← σ.map_mulVec, ← map_add]
    exact congrArg σ (congrFun e j)

public theorem Detects.laurent [DecidableEq J] (test : Detects N π F m) (hf : Doubles F)
    (H : Matrix I I K⸨X⸩) (D : Matrix J J K⸨X⸩)
    (kill : H * castL N = 0) (desc : castL π * H = D * castL π)
    (loss : ∀ c, LossMod (castL N) (F c) m H) :
    ∃ a : K⸨X⸩, D = a • (1 : Matrix J J K⸨X⸩) := by
  let S := passing N π F m
  let f (k : (I × I) ⊕ (J × J)) : Module.Dual K⸨X⸩ S :=
    match k with
    | .inl (i,j) => (Matrix.entryLinearMap _ _ i j).comp ((LinearMap.fst ..).comp S.subtype)
    | .inr (i,j) => (Matrix.entryLinearMap _ _ i j).comp ((LinearMap.snd ..).comp S.subtype)
  have sep (x : S) (h : ∀ k, f k x = 0) : x = 0 :=
    Subtype.ext (Prod.ext (Matrix.ext fun i j => h (.inl (i,j)))
      (Matrix.ext fun i j => h (.inr (i,j))))
  have span := span_fixed_coordinates (fun _ : Unit => doubleX.toRingEquiv.toRingHom) f sep
    (fun _ x => ⟨⟨_,passing_double hf x.property⟩, by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl⟩)
  let T := Submodule.span K⸨X⸩ {(1 : Matrix J J K⸨X⸩)}
  suffices ⊤ ≤ T.comap ((LinearMap.snd ..).comp S.subtype) by
    have h : D ∈ T :=
      this (show (⟨(H,D),kill,desc,loss⟩ : S) ∈ (⊤ : Submodule K⸨X⸩ S) from Submodule.mem_top)
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨a,e.symm⟩
  rw [← span, Submodule.span_le]
  rintro ⟨⟨A,B⟩,p⟩ fix
  change B ∈ T
  obtain ⟨A,rfl⟩ : ∃ a, castL a = A :=
    ⟨A.map (fun x => x.coeff 0), Matrix.ext fun i j => fixed_double (fix () (.inl (i,j)))⟩
  obtain ⟨B,rfl⟩ : ∃ b, castL b = B :=
    ⟨B.map (fun x => x.coeff 0), Matrix.ext fun i j => fixed_double (fix () (.inr (i,j)))⟩
  have inj := (algebraMap K K⸨X⸩).injective
  have k : A * N = 0 := by
    apply Matrix.map_injective inj
    simpa [Matrix.map_mul, castL] using p.1
  have d : π * A = B * π := by
    apply Matrix.map_injective inj
    simp only [Matrix.map_mul]
    exact p.2.1
  obtain ⟨a,rfl⟩ := test A B k d p.2.2
  refine Submodule.mem_span_singleton.mpr ⟨algebraMap K K⸨X⸩ a, ?_⟩
  ext1
  simp [castL, one_apply, apply_ite (algebraMap K K⸨X⸩)]

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
