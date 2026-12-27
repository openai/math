module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.LinSys.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.RRImpl
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
Classes with respect to valuation rings; the volume factors through class.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Intersection

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- A valuation ring over K. -/
abbrev Place :=
  {v : ValuationSubring F // ∀ z : K, algebraMap K F z ∈ v}

/-- Families of values. -/
abbrev Values :=
  ∀ v : Place K F, v.val.ValueGroupˣ

def principal : Fˣ →* Values K F where
  toFun a v := Units.map (v.val.valuation.toMonoidWithZeroHom.toMonoidHom) a
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_one' := funext fun _ => map_one _

/-- Families of values modulo principal ones. -/
abbrev Cl := Values K F ⧸ (principal K F).range

def toCl : Values K F →* Cl K F := QuotientGroup.mk' _

variable {K F}

lemma toCl_eq (x y : Values K F) :
    toCl K F x = toCl K F y ↔ ∃ a : Fˣ, x = principal K F a * y := by
  rw [toCl, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
  exact exists_congr fun _ => eq_comm.trans div_eq_iff_eq_mul

@[simp]
lemma toCl_principal (a : Fˣ) : toCl K F (principal K F a) = 1 := by
  rw [← map_one (toCl K F), toCl_eq]
  exact ⟨a, (mul_one _).symm⟩

namespace Place

variable (v : Place K F)

abbrev Γ := v.val.ValueGroup
abbrev ord : Valuation F v.Γ := v.val.valuation
abbrev base : K →+* v.val := (algebraMap K F).codRestrict _ v.property

@[simp]
lemma principal_apply (a : Fˣ) :
    (principal K F a v : v.Γ) = v.ord a := rfl

lemma span_le {s : Set F} {γ : v.Γ} (h : ∀ x ∈ s, v.ord x ≤ γ) :
    ∀ x ∈ Submodule.span K s, v.ord x ≤ γ := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ hx hy => exact (v.ord.map_add ..).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul]
    refine le_trans (mul_le_mul_left (c := 1) ?_ _) ?_
    · exact v.val.valuation_le_one (v.base a)
    · rwa [one_mul]

end Place

namespace LinSys

variable (V W : LinSys K F)

lemma exists_value (v : Place K F) :
    ∃ γ : v.Γˣ, (∃ x ∈ V.space, v.ord x = γ) ∧ ∀ x ∈ V.space, v.ord x ≤ γ := by
  obtain ⟨s,hs⟩ := V.fg
  have : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr <| by
    rintro rfl
    simp at hs
    exact V.ne hs.symm
  obtain ⟨x,hx,h⟩ := s.exists_max_image v.ord this
  have g : ∀ y ∈ V.space, v.ord y ≤ v.ord x := by
    rw [← hs]; exact v.span_le h
  obtain ⟨y,hy,ny⟩ := V.exists_ne
  refine ⟨Units.mk0 (v.ord x) (ne_of_gt (lt_of_lt_of_le ?_ (g y hy))), ⟨x,?_,rfl⟩,g⟩
  · exact pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ny)
  · rw [← hs]
    exact Submodule.subset_span hx

@[no_expose]
def values : Values K F :=
  fun v => (exists_value V v).choose

lemma values_mem (v : Place K F) : ∃ x ∈ V.space, v.ord x = V.values v :=
  (exists_value V v).choose_spec.1

lemma le_value (v : Place K F) {x : F} (hx : x ∈ V.space) :
    v.ord x ≤ V.values v :=
  (exists_value V v).choose_spec.2 x hx

lemma value_eq (v : Place K F) {γ : v.Γ} (low : ∃ x ∈ V.space, γ ≤ v.ord x)
    (hi : ∀ x ∈ V.space, v.ord x ≤ γ) : (V.values v : v.Γ) = γ := by
  obtain ⟨x,hx,l⟩ := low
  obtain ⟨y,hy,e⟩ := V.values_mem v
  exact le_antisymm (e ▸ hi y hy) (l.trans (V.le_value v hx))

lemma value_eq_of_span {ι : Type*} {f : ι → F}
    (h : V.space = Submodule.span K (Set.range f))
    (v : Place K F) {γ : v.Γ}
    (low : ∃ i, γ ≤ v.ord (f i))
    (hi : ∀ i, v.ord (f i) ≤ γ) : (V.values v : v.Γ) = γ := by
  apply value_eq <;> rw [h]
  · obtain ⟨i,hi⟩ := low
    exact ⟨f i, Submodule.subset_span (Set.mem_range_self _),hi⟩
  · exact v.span_le (Set.forall_mem_range.mpr hi)


@[simp] lemma values_line (a : Fˣ) : (line K a).values = principal K F a := by
  funext v
  apply Units.ext
  change _ = v.ord a
  exact value_eq _ v ⟨a, Submodule.subset_span rfl, le_rfl⟩
    (v.span_le (by simp))

@[simp] lemma values_one : (1 : LinSys K F).values = 1 := by
  simpa using values_line (K := K) (1 : Fˣ)

@[simp] lemma values_mul : (V * W).values = V.values * W.values := by
  funext v
  apply Units.ext
  change _ = (V.values v : v.Γ) * W.values v
  apply value_eq
  · obtain ⟨x,hx,ex⟩ := V.values_mem v
    obtain ⟨y,hy,ey⟩ := W.values_mem v
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,by rw [map_mul,ex,ey]⟩
  · intro x hx
    rw [space_mul] at hx
    refine Submodule.mul_induction_on (C := fun x => v.ord x ≤
      (V.values v : v.Γ) * W.values v) hx ?_ ?_
    · intro x hx y hy
      rw [map_mul]
      exact mul_le_mul' (V.le_value v hx) (W.le_value v hy)
    · intro _ _ h g; exact (v.ord.map_add ..).trans (max_le h g)

@[simp] lemma values_pow (n : ℕ) : (V ^ n).values = V.values ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, values_mul, ih, pow_succ]

/-- Class of a linear system. -/
def cl : LinSys K F →* Cl K F where
  toFun V := toCl K F V.values
  map_one' := by simp
  map_mul' := by simp

@[simp] lemma cl_line (a : Fˣ) : cl (line K a) = 1 := by
  simp [cl]


variable [Algebra.EssFiniteType K F]

open Polynomial

lemma poly_ext_succ {P Q : ℚ[X]}
    (h : ∀ n : ℕ, P.eval ((n:ℚ)+1) = Q.eval ((n:ℚ)+1)) : P = Q := by
  let f (n : ℕ) := (n:ℚ)+1
  have hf : Function.Injective f := fun _ _ e => Nat.cast_injective (add_right_cancel e)
  apply eq_of_infinite_eval_eq
  exact (Set.infinite_range_of_injective hf).mono (Set.range_subset_iff.mpr h)

lemma poly_vol (U V : LinSys K F) :
    ∃ P : ℚ[X], V.vol = P.eval 0 ∧ ∀ n : ℕ, (V * U ^ (n+1)).vol = P.eval ((n:ℚ)+1) := by
  obtain ⟨I,_,k,_,_,p⟩ := vol_formula ![V,U]
  let P := ∑ i : I, C (((k i 0).factorial:ℚ)⁻¹) *
    (X ^ k i 1 * C (((k i 1).factorial:ℚ)⁻¹))
  have h (n : ℕ) : (V * U ^ n).vol = P.eval (n:ℚ) := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simpa [Fin.prod_univ_two, div_eq_mul_inv] using p ![1,n]
  exact ⟨P,by simpa using h 0,fun n => by simpa using h (n+1)⟩

variable {V W}

private lemma Full.vol_ge (hw : W.Full) (h : V.values = W.values) :
    V.vol ≤ W.vol := by
  obtain ⟨a,m,hb⟩ := hw.exists_bound
  apply vol_le_of_bound _ _ (W ^ m)
  refine Filter.Eventually.of_forall fun n => ⟨a,?_⟩
  rw [line_mul_le, ← pow_add]
  intro x hx
  apply hb
  intro v hv
  let w : Place K F := ⟨v,hv⟩
  have hle := le_value _ w hx
  rw [values_pow, h, ← values_pow] at hle
  obtain ⟨y,hy,e⟩ := (W ^ n).values_mem w
  exact ⟨y,hy, e.symm ▸ hle⟩


lemma vol_eq_of_values (h : V.values = W.values) : V.vol = W.vol := by
  obtain ⟨U,hu⟩ := exists_full K F
  obtain ⟨P,p₀,p⟩ := poly_vol U V
  obtain ⟨Q,q₀,q⟩ := poly_vol U W
  have e : P = Q := by
    apply poly_ext_succ
    intro n
    rw [← p, ← q]
    have hn := hu.pow (n+1) (Nat.succ_ne_zero _)
    exact le_antisymm ((hn.mul_left _).vol_ge (by simp [h]))
      ((hn.mul_left _).vol_ge (by simp [h]))
  rw [p₀,q₀,e]

lemma vol_eq_of_cl (h : cl V = cl W) : V.vol = W.vol := by
  obtain ⟨a,ha⟩ := (toCl_eq ..).mp h
  rw [← vol_line_mul a W]
  exact vol_eq_of_values (by simp [ha])

lemma degree_eq_of_cl (U : LinSys K F) (h : cl V = cl W) : U.degree V = U.degree W := by
  apply (U.hasDeg V).unique
  have e (n : ℕ) : (U ^ n * V).vol = (U ^ n * W).vol :=
    vol_eq_of_cl (by simp [h])
  simpa only [HasDeg, e] using U.hasDeg W


/-- Volume polynomial in signed class coordinates. -/
theorem vol_formula_cl {ι : Type} [Fintype ι] (V : ι → LinSys K F) :
    ∃ (I : Type) (_ : Fintype I) (k : I → ι → ℕ),
      (∀ c, ∑ i, k c i = trdim K F) ∧
      ∀ (z : ι → ℤ) (W : LinSys K F), cl W = ∏ i, cl (V i) ^ z i →
        W.vol = ∑ c, ∏ i, (z i:ℚ)^(k c i) / (k c i).factorial := by
  obtain ⟨I,_,k,tot,_,p⟩ := vol_formula V
  refine ⟨I,inferInstance,k,tot,fun z W h => ?_⟩
  let a i := (-z i).toNat
  let U := ∏ i, V i ^ a i
  obtain ⟨P,p₀,hp⟩ := poly_vol U W
  let Q : ℚ[X] := ∑ c, ∏ i, (C (z i : ℚ) + X * C (a i : ℚ))^(k c i) *
    C (((k c i).factorial : ℚ)⁻¹)
  have e : P = Q := by
    apply poly_ext_succ
    intro n
    let b i := (z i).toNat + n * a i
    have eb (i) : (b i : ℤ) = z i + ((n+1)*a i : ℕ) := by
      simp only [b,Nat.succ_mul,Nat.cast_add]
      unfold a; omega
    have cl_eq : cl (W * U ^ (n+1)) = cl (∏ i, V i ^ b i) := by
      rw [map_mul, h]
      simp only [U, ← Finset.prod_pow, ← pow_mul', map_prod, map_pow,
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast _ (b i), eb, zpow_add, zpow_natCast]
    rw [← hp, vol_eq_of_cl cl_eq, p b]
    have eb' (i) : (b i : ℚ) = z i + ((n:ℚ)+1)*a i := by
      have := congrArg (Int.cast (R := ℚ)) (eb i)
      push_cast at this
      exact this
    simp only [Q, eval_finsetSum, eval_prod, eval_mul, eval_pow, eval_add, eval_C,
      eval_X, eb', div_eq_mul_inv]
  rw [p₀,e]
  simp only [Q, eval_finsetSum, eval_prod, eval_mul, eval_pow, eval_add, eval_C,
    eval_X, div_eq_mul_inv, zero_mul, add_zero]

end LinSys
end BSD.Common.Intersection

/-! ## Volume and finite extensions -/

namespace BSD.Common.Intersection.LinSys

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable (σ : F →ₐ[K] L)


def map : LinSys K F →* LinSys K L where
  toFun V := ⟨V.space.map σ.toLinearMap, V.fg.map _, fun h => by
    obtain ⟨x,hx,nx⟩ := V.exists_ne
    have : σ x ∈ V.space.map σ.toLinearMap := ⟨x,hx,rfl⟩
    simp [h,nx] at this⟩
  map_one' := space_injective (Submodule.map_one σ)
  map_mul' V W := space_injective (Submodule.map_mul _ _ σ)

@[simp]
lemma space_map (V : LinSys K F) : (map σ V).space = V.space.map σ.toLinearMap := rfl

lemma map_mono : Monotone (map σ) :=
  fun _ _ h => Submodule.map_mono ((le_def ..).mp h)

section

variable [Algebra F L] [IsScalarTower K F L]

open Module IsScalarTower

variable {ι : Type} [Fintype ι]

lemma dim_mul_map (B : LinSys K L) (b : Basis ι F L)
    (h : B.space = Submodule.span K (Set.range b)) (V : LinSys K F) :
    (map (toAlgHom K F L) V * B).dim = Fintype.card ι * V.dim := by
  classical
  let f : (ι → V.space) →ₗ[K] L :=
    (b.equivFun.symm.restrictScalars K).toLinearMap.comp
      (LinearMap.pi fun i => V.space.subtype.comp (LinearMap.proj i))
  have inj : Function.Injective f :=
    fun x y h => funext fun i => Subtype.ext <| congrFun (b.equivFun.symm.injective h) i
  have app (x) : f x = ∑ i, (x i : F) • b i :=
    b.equivFun_symm_apply (fun i => x i)
  have e : (map (toAlgHom K F L) V * B).space = LinearMap.range f := by
    rw [space_mul, space_map, h]
    apply le_antisymm
    · refine Submodule.mul_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      change Submodule.span K (Set.range b) ≤
        (LinearMap.range f).comap (LinearMap.mulLeft K (algebraMap F L x))
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change algebraMap F L x * b i ∈ LinearMap.range f
      refine ⟨fun j => if j = i then ⟨x,hx⟩ else 0, ?_⟩
      simp [app, apply_ite, Algebra.smul_def]
    · rintro _ ⟨x,rfl⟩
      rw [app]
      apply Submodule.sum_mem
      intro i _
      rw [Algebra.smul_def]
      exact Submodule.mul_mem_mul ⟨_, (x i).property,rfl⟩
        (Submodule.subset_span (Set.mem_range_self _))
  rw [dim,e,LinearMap.finrank_range_of_inj inj, finrank_pi_fintype]
  simp [dim]

open Filter Topology

lemma tendsto_mul_map (B : LinSys K L) (b : Basis ι F L)
    (h : B.space = Submodule.span K (Set.range b)) :
    Tendsto (fun T : LinSys K F => map (toAlgHom K F L) T * B) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  obtain ⟨s,hs⟩ := S.fg
  let g (p : s × ι) := b.equivFun p.1 p.2
  let T₀ : LinSys K F := ⟨(1 : LinSys K F).space ⊔ Submodule.span K (Set.range g),
    (1 : LinSys K F).fg.sup (Submodule.fg_span (Set.finite_range _)),
    ne_bot_of_le_ne_bot (1 : LinSys K F).ne le_sup_left⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hi : Submodule.span K (Set.range g) ≤ T.space :=
    le_trans le_sup_right ((le_def ..).mp hT)
  rw [le_def, ← hs, space_mul, space_map, h]
  apply Submodule.span_le.mpr
  intro x hx
  rw [← b.equivFun.symm_apply_apply x, b.equivFun_symm_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Submodule.mul_mem_mul
    ⟨_, hi (Submodule.subset_span ⟨(⟨x,hx⟩,i),rfl⟩),rfl⟩
    (Submodule.subset_span (Set.mem_range_self _))

variable [Module.Finite F L] [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]

variable (L) in
theorem vol_map (V : LinSys K F) :
    (map (toAlgHom K F L) V).vol = finrank F L * V.vol := by
  let b := Module.finBasis F L
  let B : LinSys K L := ⟨Submodule.span K (Set.range b), Submodule.fg_span (Set.finite_range _),
    fun h => by
      let i : Fin (finrank F L) := ⟨0, Module.finrank_pos⟩
      have : b i ∈ Submodule.span K (Set.range b) := Submodule.subset_span (Set.mem_range_self _)
      simp [h, b.ne_zero i] at this⟩
  have d : trdim K L = trdim K F := by
    rw [trdim, ← trdeg_add_eq K F, (trdeg_eq_zero (R := F) (A := L)), add_zero,trdim]
  obtain ⟨T,hV,hW⟩ := (V.hasVol.and ((tendsto_mul_map B b rfl).eventually
    (map (toAlgHom K F L) V).hasVol)).exists
  refine tendsto_nhds_unique hW ((hV.const_mul _).congr fun n => ?_)
  rw [mul_right_comm _ B, ← map_pow, ← map_mul,
    dim_mul_map B b rfl, Fintype.card_fin, Nat.cast_mul, d, mul_div_assoc]

end

end BSD.Common.Intersection.LinSys

end OAI.NumberTheory.BirchSwinnertonDyer
