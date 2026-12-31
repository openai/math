module

public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic
import OAI.ArithmeticGeometry.Langlands.Pack.DenGrowth

/-!
# Extracting integral roots from trace denominator growth

An elementary Vandermonde/filter argument in two passes to individual
geometric sequences. First pass to see they are algebraic; second
pass operates over algebraic numbers so preserves tiny denominator
growth.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Finset

variable {L : Type} [Field L] [CharZero L] {ι : Type} [Fintype ι]

/-- Killing all but one root. -/
theorem isolate (a : ι → L) (P : (ℕ → L) → Prop)
    (step : ∀ f, P f → ∀ i j, a i ≠ a j →
      P (fun n ↦ (a i-a j)⁻¹ * (f (n+1) + -a j * f n)))
    (div : ∀ f, P f → ∀ k : ℕ, P (fun n ↦ (k : L)⁻¹ * f n))
    (init : P (fun n ↦ ∑ j, a j ^ n))
    (i : ι) :
    P (fun n ↦ a i ^ n) := by
  classical
  let u := univ.filter (fun j ↦ a j ≠ a i)
  have aux (s : Finset ι) (hs : s ⊆ u) :
      ∃ w : ι → L, (∀ k, a k = a i → w k = 1) ∧ (∀ k ∈ s, w k = 0) ∧
        P (fun n ↦ ∑ k, w k * a k ^ n) := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ ↦ 1,by simp,by simp,by simpa⟩
    | @insert j s hj ih =>
      obtain ⟨ju,su⟩ := insert_subset_iff.mp hs
      have ne := (mem_filter.mp ju).2.symm
      obtain ⟨w,onW,offW,p⟩ := ih su
      refine ⟨fun k ↦ (a i-a j)⁻¹ * (a k-a j) * w k,?_,?_,?_⟩
      · intro k h; dsimp; rw [h, inv_mul_cancel₀ (sub_ne_zero.mpr ne), one_mul, onW k h]
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · simp
        · dsimp; rw [offW k hk,mul_zero]
      · refine Eq.mp (congrArg P (funext fun n ↦ ?_)) (step _ p i j ne)
        rw [mul_sum, ← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro k _
        rw [pow_succ]; ring
  obtain ⟨w,onW,offW,p⟩ := aux u (fun _ ↦ id)
  let t := univ.filter (fun j ↦ a j = a i)
  have pos : 0 < t.card := card_pos.mpr ⟨i,by simp [t]⟩
  refine Eq.mp (congrArg P (funext fun n ↦ ?_)) (div _ p t.card)
  have h : ∑ j, w j * a j ^ n = ∑ _ ∈ t, a i ^ n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    split
    · rename_i h; rw [onW j h,one_mul,h]
    · rename_i h; rw [offW j (by simp [u,h]), zero_mul]
  rw [h,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (by exact_mod_cast pos.ne')]

def low (f : ℕ → L) : Prop :=
  ∃ S : Submodule ℚ L, S.FG ∧ ∀ n, f n ∈ S

theorem low.shift {f : ℕ → L} (h : low f) : low (fun n ↦ f (n+1)) :=
  let ⟨s,g,m⟩ := h; ⟨s,g,fun _ ↦ m _⟩

theorem low.mul (c : L) {f : ℕ → L} (h : low f) : low (fun n ↦ c * f n) := by
  obtain ⟨_,g,m⟩ := h
  exact ⟨_,g.map (LinearMap.mulLeft ℚ c),fun n ↦ ⟨_,m n,rfl⟩⟩

theorem low.add {f g : ℕ → L} (h : low f) (j : low g) : low (fun n ↦ f n + g n) := by
  obtain ⟨_,a,m⟩ := h
  obtain ⟨_,b,l⟩ := j
  exact ⟨_,a.sup b,fun n ↦ Submodule.add_mem_sup (m n) (l n)⟩

open Polynomial in
theorem low.algebraic (x : L) (h : low (fun n ↦ x^n)) : IsAlgebraic ℚ x := by
  obtain ⟨S,g,m⟩ := h
  let v (n) : S := ⟨x^n,m n⟩
  let := Module.Finite.iff_fg.mpr g
  by_contra ne
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℚ) v
  apply LinearIndependent.of_comp S.subtype
  change LinearIndependent ℚ (fun n : ℕ ↦ x^n)
  rw [linearIndependent_iff']
  intro t f rel k hk
  let p := ∑ i ∈ t, C (f i) * X^i
  have hp : (aeval x) p = 0 := by simpa [p, Algebra.smul_def] using rel
  have z : p = 0 := by_contra fun h ↦ ne ⟨p,h,hp⟩
  have hc := congrArg (fun q : ℚ[X] ↦ q.coeff k) z
  simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, hk] using hc

theorem integral_of_power_sums (a : ι → L)
    (lo : low (fun n ↦ ∑ j, a j ^ n))
    (light : Light (fun n ↦ ∑ j, a j ^ n)) (i : ι) :
    IsIntegral ℤ (a i) := by
  have alg (i) : IsAlgebraic ℚ (a i) := by
    apply low.algebraic
    exact isolate a low (fun _ h _ _ _ ↦ (h.shift.add (h.mul _)).mul _)
      (fun _ h _ ↦ h.mul _) lo i
  apply Light.integral (alg i)
  apply isolate a Light _ _ light
  · intro f h i j _
    exact (Light.const (((alg i).sub (alg j)).inv)).mul
      ((h.shift 1).add ((Light.const (alg j).neg).mul h))
  · intro f h k
    have g : IsIntegral ℚ (k:L) := by
      simpa using (isIntegral_algebraMap (A := L) (x := (k : ℚ)))
    exact (Light.const g.isAlgebraic.inv).mul h

variable {K : Type} [NormedField K] [CharZero K]

omit [CharZero L] in
theorem cz (f : K →+* L) : CharZero L where
  cast_injective m n h := by
    rw [← map_natCast f m, ← map_natCast f n] at h
    exact_mod_cast f.injective h

open Filter

public theorem roots_integral (s : Seq K) (hs : House s) (hd : TinyDen s) :
    RootsIntegral s := by
  obtain ⟨E,t,_,hfin,-,-,ht⟩ := hs 0 isIntegral_zero.isAlgebraic
  intro p L _ f ι _ a e i
  let := cz f
  apply integral_of_power_sums a
  · let g : K →ₐ[ℚ] L := { f with commutes' := fun q ↦ map_ratCast f q }
    let l := (g.comp E.val).toLinearMap
    refine ⟨_,Module.Finite.fg_top.map l,fun n ↦ ?_⟩
    cases n with
    | zero =>
      simp only [pow_zero, sum_const, nsmul_one]
      exact ⟨_,Submodule.mem_top,map_natCast (g.comp E.val) _⟩
    | succ n =>
      refine ⟨t p (n+1),Submodule.mem_top,?_⟩
      exact (congrArg f (ht p (n+1) (by omega)).1).trans (e _ (by omega))
  · intro ε hε
    filter_upwards [hd p ε hε,eventually_gt_atTop 0] with n hn hp
    obtain ⟨d,dp,h,hi⟩ := hn
    refine ⟨d,dp,h,?_⟩
    rw [← e n hp]
    have g := hi.map f.toIntAlgHom
    rw [map_mul,map_natCast] at g
    exact g

end OAI.ArithmeticGeometry.Langlands.Pack
