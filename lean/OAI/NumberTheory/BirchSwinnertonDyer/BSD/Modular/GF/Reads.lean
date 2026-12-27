module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Evaluation of analytic Laurent series

For describing local expansions and q-expansions in the theory of modular
functions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

open Filter Topology
open HahnSeries
open scoped LaurentSeries PowerSeries

/-- A Laurent series converges to the given value at z (used when z ≠ 0). -/
def Reads (s : ℂ⸨X⸩) (z x : ℂ) : Prop :=
  HasSum (fun n ↦ s.coeff n * z ^ n) x

namespace Reads

variable {s t : ℂ⸨X⸩} {z x y : ℂ}

lemma unique (h : Reads s z x) (k : Reads s z y) : x = y := HasSum.unique h k

lemma single (n : ℤ) (x : ℂ) : Reads (single n x) z (x * z ^ n) := by
  unfold Reads
  convert hasSum_single n _ using 1 <;> simp [coeff_single]
  grind

lemma zero : Reads 0 z 0 := by simp [Reads]

lemma C (x : ℂ) : Reads (C x) z x := by simpa using single (z := z) 0 x

lemma neg (h : Reads s z x) : Reads (-s) z (-x) := by simpa [Reads] using HasSum.neg h

lemma add (h : Reads s z x) (k : Reads t z y) : Reads (s+t) z (x+y) := by
  simpa [Reads,add_mul] using HasSum.add h k

lemma sub (h : Reads s z x) (k : Reads t z y) : Reads (s-t) z (x-y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Reads s z x) (k : Reads t z y) (hz : z ≠ 0) :
    Reads (s*t) z (x*y) := by
  unfold Reads at *
  let S := Finset.antidiagonal s.isPWO_support t.isPWO_support
  let incl (p : Σ n, ↥(S n)) := p.2.val
  have hi : Function.Injective incl := by
    rintro ⟨n,i,hi⟩ ⟨m,j,hj⟩ e
    change i = j at e; subst j
    obtain ⟨_,_,rfl⟩ := Finset.mem_antidiagonal.mp hi
    obtain ⟨_,_,rfl⟩ := Finset.mem_antidiagonal.mp hj
    rfl
  have hh := h.mul k (h.summable.norm.mul_norm k.summable.norm).of_norm
  refine ((hi.hasSum_iff ?_).mpr hh).sigma ?_
  · intro p np
    by_contra h
    simp only [mul_eq_zero, not_or] at h
    exact np ⟨⟨_,p,Finset.mem_antidiagonal.mpr
      ⟨(mem_support ..).mpr h.1.1,(mem_support ..).mpr h.2.1,rfl⟩⟩,rfl⟩

  · intro n
    rw [coeff_mul,Finset.sum_mul,← Finset.sum_attach]
    convert hasSum_fintype _ using 1
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [← congrArg (z ^ ·) (Finset.mem_antidiagonal.mp i.property).2.2]
    rw [zpow_add₀ hz]
    exact mul_mul_mul_comm ..

lemma powerSeries (a : ℂ⟦X⟧) :
    Reads a z x ↔ HasSum (fun n ↦ PowerSeries.coeff n a * z ^ n) x := by
  unfold Reads
  refine ((show Function.Injective ((↑) : ℕ → ℤ) from Int.ofNat_injective).hasSum_iff ?_).symm.trans ?_
  · intro i hi
    have h : i < 0 := by
      by_contra! h
      exact hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    rw [PowerSeries.coeff_coe, _root_.ite_eq_left h, zero_mul]
  · simp [Function.comp_def,LaurentSeries.coeff_coe_powerSeries]

private def kern (s : ℂ⸨X⸩) (z : ℂ) (i : ℤ) :=
  s.coeff i * z ^ (i-s.order).toNat

private lemma sums (h : Reads s z x) (nz : z ≠ 0) :
    HasSum (kern s z) (x / z^s.order) := by
  refine (HasSum.div_const h (z^s.order)).congr_fun ?_
  intro i
  unfold kern
  rcases lt_or_ge i s.order with l|l
  · simp [coeff_eq_zero_of_lt_order l]
  · rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr l),zpow_sub₀ nz,mul_div_assoc]

section Germ

variable {A : Type*} {l : Filter A} [l.NeBot] {q f : A → ℂ}

lemma tending (tq : Tendsto q l (𝓝[≠] 0)) (h : ∀ᶠ i in l, Reads s (q i) (f i)) :
    Tendsto (fun i ↦ f i / q i ^ s.order) l (𝓝 s.leadingCoeff) := by
  obtain ⟨to0,nz⟩ := tendsto_nhdsWithin_iff.mp tq
  change ∀ᶠ i in l, q i ≠ 0 at nz
  obtain ⟨a,ha,hqa⟩ := (h.and nz).exists
  have t : ∑' i, kern s 0 i = s.leadingCoeff := by
    rw [tsum_eq_single s.order, kern, leadingCoeff_eq]
    · simp
    · intro i ne
      rcases ne.lt_or_gt with k|k
      · simp [kern, coeff_eq_zero_of_lt_order k]
      · rw [kern,zero_pow (by omega),mul_zero]
  have tend : Tendsto (fun i ↦ ∑' j, kern s (q i) j) l (𝓝 s.leadingCoeff) := by
    rw [←t]
    refine tendsto_tsum_of_dominated_convergence (sums ha hqa).summable.norm
      (fun j ↦ tendsto_const_nhds.mul (to0.pow _)) ?_
    filter_upwards [to0.norm.eventually (gt_mem_nhds
      (show ‖(0:ℂ)‖ < ‖q a‖ by simpa using norm_pos_iff.mpr hqa))]
      with i (hi : ‖q i‖ < ‖q a‖) j
    simp only [kern,norm_mul,norm_pow]
    gcongr
  exact tend.congr' ((h.and nz).mono fun _ hh ↦ (sums hh.1 hh.2).tsum_eq)

lemma unique_germ (tq : Tendsto q l (𝓝[≠] 0))
    (hs : ∀ᶠ i in l, Reads s (q i) (f i)) (ht : ∀ᶠ i in l, Reads t (q i) (f i)) : s = t := by
  have h := tending tq ((hs.and ht).mono fun _ p ↦ p.1.sub p.2)
  simp only [sub_self,zero_div] at h
  by_contra e
  exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr e)
    (tendsto_nhds_unique h tendsto_const_nhds)

end Germ
end Reads


/-- Local Laurent expansion (doesn't prescribe value at x). -/
def LocalSeries (f : ℂ → ℂ) (x : ℂ) (s : ℂ⸨X⸩) :=
  ∀ᶠ z in 𝓝[≠] x, Reads s (z-x) (f z)

namespace LocalSeries

variable {f g : ℂ → ℂ} {x : ℂ} {s t : ℂ⸨X⸩}

lemma unique (h : LocalSeries f x s) (k : LocalSeries f x t) : s = t := by
  refine Reads.unique_germ ?_ h k
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      ((show Continuous (· - x) from continuous_id.sub continuous_const).tendsto x)),
    eventually_mem_nhdsWithin.mono fun _ n ↦ sub_ne_zero.mpr n⟩

lemma analytic (hf : AnalyticAt ℂ f x) :
    ∃ p : ℂ⟦X⟧, (∀ᶠ z in 𝓝 x, Reads p (z-x) (f z)) ∧ PowerSeries.coeff 0 p = f x := by
  obtain ⟨p,h⟩ := hf
  refine ⟨PowerSeries.mk p.coeff, ?_, ?_⟩
  · have hz : Tendsto (· - x) (𝓝 x) (𝓝 (0:ℂ)) := by
      simpa using (show Continuous (· - x) from continuous_id.sub continuous_const).tendsto x
    filter_upwards [hz.eventually h.eventually_hasSum] with z hz
    rw [Reads.powerSeries]
    simpa [FormalMultilinearSeries.apply_eq_prod_smul_coeff,mul_comm] using hz
  · rw [PowerSeries.coeff_mk]
    exact h.coeff_zero _

lemma meromorphic (hf : MeromorphicAt f x) :
    ∃ s, LocalSeries f x s ∧ s.orderTop = meromorphicOrderAt f x := by
  cases e : meromorphicOrderAt f x using WithTop.recTopCoe with
  | top =>
    refine ⟨0, ?_, orderTop_zero⟩
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp e] with z ez
    rw [ez]
    exact Reads.zero
  | coe n =>
    obtain ⟨g,hg,nz,q⟩ := (meromorphicOrderAt_eq_int_iff hf).mp e
    obtain ⟨p,hp,p0⟩ := analytic hg
    have pord : (p : ℂ⸨X⸩).orderTop = 0 := by
      apply le_antisymm
      · exact orderTop_le_of_coeff_ne_zero (by simpa [PowerSeries.coeff_coe,p0])
      · rw [le_orderTop_iff_forall]
        intro i t
        rw [PowerSeries.coeff_coe,_root_.ite_eq_left (by exact_mod_cast t)]
    refine ⟨single n 1 * (p : ℂ⸨X⸩), ?_,
      by rw [orderTop_mul,pord,add_zero,orderTop_single one_ne_zero]⟩
    filter_upwards [q,hp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z hz k (ne : z ≠ x)
    rw [hz]
    simpa [smul_eq_mul] using (Reads.single n 1).mul k (sub_ne_zero.mpr ne)

lemma order (h : LocalSeries f x s) (hf : MeromorphicAt f x) :
    s.orderTop = meromorphicOrderAt f x := by
  obtain ⟨_,k,r⟩ := meromorphic hf
  exact h.unique k ▸ r

lemma coeff0 (h : LocalSeries f x s) (hf : AnalyticAt ℂ f x) :
    s.coeff 0 = f x := by
  obtain ⟨_,k,r⟩ := analytic hf
  rw [h.unique (k.filter_mono nhdsWithin_le_nhds)]
  simpa [PowerSeries.coeff_coe] using r

lemma ext (h : LocalSeries f x s) (k : LocalSeries g x s) : f =ᶠ[𝓝[≠] x] g := by
  filter_upwards [h,k] with z hz kz
  exact hz.unique kz

lemma congr (h : LocalSeries f x s) (e : f =ᶠ[𝓝[≠] x] g) : LocalSeries g x s := by
  filter_upwards [h,e] with z hz ez using ez ▸ hz

lemma zero : LocalSeries 0 x 0 := .of_forall fun _ ↦ Reads.zero
lemma const (a : ℂ) : LocalSeries (fun _ ↦ a) x (C a) := .of_forall fun _ ↦ Reads.C a

lemma add (h : LocalSeries f x s) (k : LocalSeries g x t) :
    LocalSeries (f+g) x (s+t) := by
  filter_upwards [h,k] with z hz kz using hz.add kz

lemma mul (h : LocalSeries f x s) (k : LocalSeries g x t) :
    LocalSeries (f*g) x (s*t) := by
  filter_upwards [h,k,self_mem_nhdsWithin] with z hz kz ne using hz.mul kz (sub_ne_zero.mpr ne)

lemma neg (h : LocalSeries f x s) : LocalSeries (-f) x (-s) := by
  filter_upwards [h] with z hz using hz.neg

end LocalSeries
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
