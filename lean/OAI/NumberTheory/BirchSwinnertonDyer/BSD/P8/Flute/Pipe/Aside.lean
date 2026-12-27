module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Gaps around a marked pole

On a genus-g curve over an algebraically closed field,
consider an embedding of its function field into Laurent series
such that a distinguished function J has order -1.
Suppose m is positive, outside at most g gap numbers.
One can find f with order -m, isolated there:

* At any Laurent embedding where J has nonnegative order,
  f has nonnegative order too.
* Among Laurent embeddings with prescribed image of J,
  there is at most one where f has negative order.

Use properness to find centers, and Riemann-Roch
(deficiency bounds the number of gaps).

-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe



open Common Common.Sch HahnSeries
open scoped PowerSeries LaurentSeries

attribute [local instance] integral_curve smooth_dim_curve proper_curve

variable {K : Type} [Field K] {Y : Sch K} [Y.IsCurve]


open Cartier

/-- Find the center. -/
private lemma seat (q : Y.ff →ₐ[K] K⸨X⸩) :
    ∃ x : Y.pts K, ∀ f : Y.ffˣ, 0 ≤ (principal f).coeff x → 0 ≤ (q f).order := by
  obtain ⟨z,hz⟩ := Y.map_surjective_valuation power_field_map (Y.mapPts q Y.eta)
  let x : Y.pts K := Y.map PowerSeries.constantCoeff (by ext; simp) z
  have : IsLocalHom (PowerSeries.constantCoeff (R:=K)) :=
    ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.mpr⟩
  let p := Y.support x
  have hs : Y.support z = p := (support_map ..).symm
  obtain ⟨i,_,hi,-⟩ := exists_map_localPt_of_eq hs
  rw [← Y.map_stalkFF p] at hz
  unfold mapPts at hz
  rw [←hi, map_map, map_map] at hz
  refine ⟨x, fun f hf => ?_⟩
  have h : 0 ≤ eqn p f := by
    rw [← map_le_map_iff (Equation.ord p),map_zero]
    exact hf
  obtain ⟨a,ha⟩ := eqn_nonneg.mp h
  have he : (i a : K⸨X⸩) = q f := by
    rw [←ha]
    exact DFunLike.congr_fun (Y.localPt_inj _ hz) a
  have hn : q f ≠ 0 := (map_ne_zero q).mpr f.ne_zero
  by_contra! hneg
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff_eq]
  nth_rw 1 [← he]
  rw [PowerSeries.coeff_coe, _root_.ite_eq_left hneg]


private def qord {M : Type} [Field M] [Algebra K M]
    (q : M →ₐ[K] K⸨X⸩) : Additive (Mˣ) →+ ℤ where
  toFun f := (q f.toMul).order
  map_zero' := by simp
  map_add' f g := by simp [order_mul]

private lemma ratio {G : Type} [AddCommGroup G] (P Q : G →+ ℤ)
    (h : ∀ f, 0 ≤ P f → 0 ≤ Q f)
    (hp : ∃ t, P t = 1) :
    ∃ d, 0 ≤ d ∧ ∀ f, Q f = d * P f := by
  have cmp (f g) (le : P f ≤ P g) : Q f ≤ Q g := by
    rw [←sub_nonneg,←map_sub]
    exact h _ (by rwa [map_sub, sub_nonneg])
  obtain ⟨t,r⟩ := hp
  refine ⟨Q t, h _ (by omega), fun f => ?_⟩
  have e : P f = P (P f • t) := by simp [r]
  have := le_antisymm (cmp _ _ e.le) (cmp _ _ e.ge)
  rw [map_zsmul, zsmul_eq_mul, mul_comm] at this
  exact this

private lemma place (q : Y.ff →ₐ[K] K⸨X⸩) :
    ∃ (x : Y.pts K) (d : ℤ), 0 ≤ d ∧
      ∀ f : Y.ffˣ, (q f).order = d * (principal f).coeff x := by
  obtain ⟨x,h⟩ := seat q
  use x
  let P : Additive (Y.ffˣ) →+ ℤ :=
    { toFun := fun f => (principal f.toMul).coeff x
      map_zero' := by simp
      map_add' := by intros; simp }
  refine ratio P (qord q) h ?_
  obtain ⟨b,hb⟩ := (Equation.ord (Y.support x)).surjective 1
  obtain ⟨f,rfl⟩ := eqn_surjective _ b
  exact ⟨Additive.ofMul f,hb⟩


section
variable {M : Type} [Field M] [Algebra K M] (q r : M →ₐ[K] K⸨X⸩)

private lemma improve {f g : M} (hg : g ≠ 0) (he : q g = r g)
    (ho : (q f).order = (q g).order) :
    ∃ c, q c = r c ∧ (f - c ≠ 0 → (q f).order < (q (f - c)).order) := by
  let a := (q f).leadingCoeff / (q g).leadingCoeff
  refine ⟨algebraMap K M a * g, by simp [he], fun hn => ?_⟩
  have hv : q (f - algebraMap K M a * g) ≠ 0 := (map_ne_zero q).mpr hn
  suffices ∀ n ≤ (q f).order, (q (f - algebraMap K M a * g)).coeff n = 0 by
    by_contra! h
    apply leadingCoeff_ne_zero.mpr hv
    exact leadingCoeff_eq.trans (this _ h)
  intro n hn
  rw [map_sub,map_mul,q.commutes,LaurentSeries.algebraMap_apply,HahnSeries.coeff_sub, C_apply,
    coeff_single_zero_mul]

  rcases hn.lt_or_eq with lt | rfl
  · rw [coeff_eq_zero_of_lt_order lt, coeff_eq_zero_of_lt_order (lt.trans_eq ho)]
    simp
  · rw [←leadingCoeff_eq, ho, ←leadingCoeff_eq]
    have : (q g).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ((map_ne_zero q).mpr hg)
    dsimp only [a]
    rw [div_mul_cancel₀ _ this, sub_self]

private lemma branches (j : Mˣ) (he : q j = r j)
    (h : ∀ f : Mˣ, (q f).order = (r f).order)
    (hd : ∀ f : Mˣ, (q j).order ∣ (q f).order) :
    q = r := by
  ext f n
  suffices ∀ l : ℕ, n < (q f).order + l → (q f).coeff n = (r f).coeff n from
    this ((n - (q f).order + 1).toNat) (by omega)
  intro l
  induction l generalizing f with
  | zero =>
    intro hn
    simp only [Nat.cast_zero, add_zero] at hn
    by_cases hf : f = 0
    · simp [hf]
    have hn' : n < (r f).order := hn.trans_eq (h (Units.mk0 f hf))
    rw [coeff_eq_zero_of_lt_order hn, coeff_eq_zero_of_lt_order hn']
  | succ l ih =>
    intro hn
    by_cases hf : f = 0
    · simp [hf]
    obtain ⟨t,ht⟩ := hd (Units.mk0 f hf)
    have eq : q (j ^ t : Mˣ) = r (j ^ t : Mˣ) := by simp [he]
    have ho : (q f).order = (q (j ^ t : Mˣ)).order := by
      rw [mul_comm] at ht
      exact ht.trans (map_zsmul (qord q) t (Additive.ofMul j)).symm
    obtain ⟨c,hc,hv⟩ := improve q r (j ^ t).ne_zero eq ho
    by_cases hy : f = c
    · rw [hy,hc]
    specialize hv (sub_ne_zero.mpr hy)
    have := ih (f - c) (by omega)
    simpa [hc] using this

end

variable [IsAlgClosed K]

private lemma bounded (D : Y.Cartier) : D.deficiency ≤ Y.genus := by
  obtain ⟨L,s,rfl⟩ := D.exists_div
  have h := LineBundle.finrank_lower_impl (L:=L)
  rw [LineBundle.degree_eq_rational, LineBundle.rationalDegree_eq s] at h
  rw [deficiency,ell_div]
  omega


private lemma slots (x : Y.pts K) :
    ∃ s : Fin Y.genus → ℕ, ∀ m : ℕ, 0 < m → m ∉ Set.range s → (m • point x).Jump x := by
  let d := fun m : ℕ => (m • point x).deficiency
  have hm : Monotone d := fun _ _ h => deficiency_mono
    (smul_le_smul_of_nonneg_right h (point_nonneg x))
  refine ⟨fun i => sInf {m | i.val < d m}, ?_⟩
  rintro (_|n) hn
  · omega
  intro hs
  by_contra h
  have step : d (n+1) = d n + 1 := by
    rw [succ_nsmul] at h
    dsimp only [d]
    rw [succ_nsmul, deficiency_step, _root_.ite_eq_right h]
  have b : d (n+1) ≤ Y.genus := bounded _
  have nn : 0 ≤ d n := by simpa [d,deficiency_zero] using hm (Nat.zero_le n)
  apply hs
  refine ⟨⟨(d n).toNat, by omega⟩, ?_⟩
  change sInf {m | ((d n).toNat : ℤ) < d m} = _
  rw [Int.toNat_of_nonneg nn]
  have least : IsLeast {m | d n < d m} (n+1) :=
    ⟨show d n < d (n+1) from by omega, fun _ h => hm.reflect_lt h⟩
  exact least.csInf_eq


/-- Isolation away from at most g gaps. -/
theorem aside (base : Y.ff →ₐ[K] K⸨X⸩) (J : Y.ff) (hJ : (base J).order = -1) :
    ∃ s : Fin Y.genus → ℕ, ∀ m : ℕ, 0 < m → m ∉ Set.range s →
      ∃ f, (base f).order = -(m : ℤ) ∧
        (∀ q : Y.ff →ₐ[K] K⸨X⸩, 0 ≤ (q J).order → 0 ≤ (q f).order) ∧
        ∀ q r : Y.ff →ₐ[K] K⸨X⸩,
          (q f).order < 0 → (r f).order < 0 → q J = r J → q = r := by
  let j := Units.mk0 J (by rintro rfl; simp at hJ)
  obtain ⟨x,d,nn,hx⟩ := place base
  have e := (hx j).symm.trans hJ
  obtain rfl : d = 1 := Int.eq_one_of_dvd_one nn (dvd_neg.mp ⟨_,e.symm⟩)
  rw [one_mul] at e
  obtain ⟨s,hs⟩ := slots x
  use s
  intro m hm h
  obtain ⟨f,hf,k⟩ := hs m hm h
  simp at k
  have mono (q : Y.ff →ₐ[K] K⸨X⸩) (neg : (q f).order < 0) :
      (q J).order < 0 ∧
      ∀ a : Y.ffˣ, (q a).order = -(q J).order * (principal a).coeff x := by
    obtain ⟨y,D,p,hy⟩ := place q
    rw [hy] at neg

    have neD : D ≠ 0 := by rintro rfl; simp at neg
    have eq : y = x := by
      by_contra ne
      have := nonneg_coeff.mp hf y
      simp [coeff_point_of_ne ne] at this
      exact neg.not_ge (mul_nonneg p this)
    subst y
    have hj : (q J).order = -D :=
      (hy j).trans (by rw [e]; ring)
    rw [hj,neg_neg]
    exact ⟨by omega,hy⟩
  refine ⟨f, by rw [hx,one_mul]; omega, ?_, ?_⟩
  · exact fun q hq => le_of_not_gt (fun hn => hq.not_gt (mono q hn).1)
  · intro q r hq hr he
    apply branches q r j he
    · intro a
      rw [(mono q hq).2 a, (mono r hr).2 a, he]
    · intro a
      rw [(mono q hq).2 a, neg_mul, dvd_neg]
      exact dvd_mul_right _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
