module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Ax

/-!
# Finite-digit constants and product formula

We organize algebraic coefficient fields by a finite-index subgroup
of automorphisms of ℂ acting trivially (the “scope”). By Ax–Sen,
there's a fixed compact ball hosting all possible p-integral coefficients,
even if one only knows invariance by the corresponding local subgroup.

We need only the rational product formula since we can explicitly take
a product over conjugates indexed by finite cosets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Geo Common

abbrev CA := ℂ ≃+* ℂ

/-- A subgroup controlling all relevant algebraic coefficients. -/
structure Scope where
  grp : Subgroup CA
  [normal : grp.Normal]
  [fin : grp.FiniteIndex]

namespace Scope
attribute [instance] normal fin

variable (S : Scope)

def Const (x : ℂ) : Prop := ∀ σ ∈ S.grp, σ x = x

abbrev Index := CA ⧸ S.grp

lemma mod (σ : CA) :
    ∃ i : S.Index, ∃ τ ∈ S.grp, i.out * τ = σ := by
  refine ⟨σ, _, ?_, mul_inv_cancel_left ..⟩
  exact QuotientGroup.eq.mp (Quotient.out_eq (σ : S.Index))

lemma Const.finite {S : Scope} {x : ℂ} (hx : S.Const x) :
    (Set.range (fun σ : CA => σ x)).Finite := by
  refine (Set.finite_range (fun i : S.Index => i.out x)).subset ?_
  rintro _ ⟨σ,rfl⟩
  obtain ⟨i,τ,h,rfl⟩ := S.mod σ
  exact ⟨i, congrArg i.out (hx τ h).symm⟩

lemma Const.conj {S : Scope} {x : ℂ} (hx : S.Const x) (σ : CA) : S.Const (σ x) := by
  intro τ hτ
  apply σ⁻¹.injective
  change (σ⁻¹ * τ * σ) x = (σ⁻¹ * σ) x
  rw [inv_mul_cancel]
  apply hx
  exact S.normal.conj_mem' τ hτ σ

variable (p : Nat.Primes)

def localGrp : Subgroup (Gq p) := S.grp.comap (atGal p)

instance : (S.localGrp p).FiniteIndex := by
  unfold localGrp
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap,
    Subgroup.relIndex, ← Subgroup.finiteIndex_iff]
  infer_instance

def Here (x : Cp p) : Prop := ∀ σ ∈ S.localGrp p, σ • x = x

lemma Const.here {S : Scope} {x : ℂ} (hx : S.Const x) :
    S.Here p (atPlace p x) := by
  intro σ h
  rw [← atPlace_atGal, hx _ h]

lemma tb (r : ℝ) : TotallyBounded {x | S.Here p x ∧ ‖x‖ ≤ r} := by
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.fixedField (S.localGrp p)
  have fi : K.fixingSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_of_le ((IntermediateField.le_iff_le (S.localGrp p) K).mp le_rfl)
  have fd : FiniteDimensional ℚ_[p] K := by
    contrapose! fi
    simpa only [Subgroup.finiteIndex_iff, not_not, ← K.finrank_eq_fixingSubgroup_index]
      using Module.finrank_of_infinite_dimensional fi
  have := FiniteDimensional.proper ℚ_[p] K
  let f (x : K) := algebraMap (PadicAlgCl p) (Cp p) x.val
  have ic : Isometry f :=
    Isometry.of_dist_eq fun x y => by
      unfold f; rw [dist_eq_norm, ← map_sub,norm_algebraMap',dist_eq_norm]; rfl
  refine ((isCompact_closedBall (0:K) r).image ic.continuous).totallyBounded.subset ?_
  rintro x ⟨hx,h⟩
  have hcl : x ∈ closure (Set.range f) := by
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨y,hy,hd⟩ := Hodge.Cp.ax _ hx he
    exact ⟨_, ⟨⟨y,(IntermediateField.mem_fixedField_iff _ _).mpr hy⟩,rfl⟩,hd⟩
  obtain ⟨y,rfl⟩ := ic.isClosedEmbedding.isClosed_range.closure_subset hcl
  exact ⟨y, by rw [Metric.mem_closedBall, ← ic.dist_eq, show f 0 = 0 by simp [f],dist_zero_right]; exact h, rfl⟩

end Scope

lemma norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]

namespace Scope

variable (S : Scope) (p : Nat.Primes)

open IsUltrametricDist in
lemma codes : ∃ D : Type, Finite D ∧
    ∀ r : ℕ, ∃ code : Cp p → Fin (2*r) → D,
      ∀ x y, S.Here p x → S.Here p y →
        ‖x‖ ≤ (p.val:ℝ)^r → ‖y‖ ≤ (p.val:ℝ)^r →
        code x = code y → ‖x-y‖ ≤ ((p.val:ℝ)^r)⁻¹ := by
  have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.2.pos
  let U := {x : Cp p | S.Here p x ∧ ‖x‖ ≤ 1}
  obtain ⟨t,tU,tf,tc⟩ := Metric.finite_approx_of_totallyBounded (S.tb p 1)
    (p.val:ℝ)⁻¹ (by positivity)
  have dig (x : Cp p) (hx : x ∈ U) : ∃ y : t, ‖x-y.val‖ ≤ (p.val:ℝ)⁻¹ := by
    obtain ⟨y,h⟩ := Set.mem_iUnion.mp (tc hx)
    obtain ⟨hy,h⟩ := Set.mem_iUnion.mp h
    rw [Metric.mem_ball, dist_eq_norm] at h
    exact ⟨⟨y,hy⟩,h.le⟩
  have : Nonempty t := (dig 0 ⟨fun σ _ => smul_zero _, by simp⟩).nonempty
  choose! digit hd using dig
  have sm (σ : Gq p) : σ • (p.val : Cp p) = p.val :=
    map_natCast (MulSemiringAction.toRingEquiv (Gq p) (Cp p) σ) _
  let shift (x : Cp p) := (x - (digit x).val) / p.val
  have sh {x} (hx : x ∈ U) : shift x ∈ U := by
    refine ⟨fun σ g => ?_, ?_⟩
    · have e := (tU (digit x).2).1 σ g
      unfold shift
      rw [smul_div₀', smul_sub, hx.1 σ g, e, sm σ]
    · unfold shift
      rw [norm_div,norm_p,div_le_one (by positivity)]
      exact hd _ hx
  have recu (n : ℕ) : ∃ c : Cp p → Fin n → t, ∀ x ∈ U, ∀ y ∈ U,
      c x = c y → ‖x-y‖ ≤ ((p.val:ℝ)^n)⁻¹ := by
    induction n with
    | zero =>
      refine ⟨fun _ => Fin.elim0, fun x hx y hy _ => ?_⟩
      simpa [sub_eq_add_neg] using (norm_add_le_max x (-y)).trans (max_le hx.2 (by rw [norm_neg]; exact hy.2))
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨fun x => Fin.cases (digit x) (c (shift x)), fun x hx y hy h => ?_⟩
      have d : digit x = digit y := congrFun h 0
      have e : c (shift x) = c (shift y) := funext fun i => by simpa using congrFun h i.succ
      have l := hc _ (sh hx) _ (sh hy) e
      unfold shift at l
      rw [d,← sub_div, sub_sub_sub_cancel_right, norm_div,norm_p,
        div_le_iff₀ (by positivity)] at l
      rwa [pow_succ,mul_inv]
  refine ⟨t,tf,fun r => ?_⟩
  obtain ⟨c,hc⟩ := recu (2*r)
  have sl (x : Cp p) (hx : S.Here p x) (nx : ‖x‖ ≤ (p.val:ℝ)^r) :
      x * (p.val : Cp p)^r ∈ U := by
    refine ⟨fun σ g => ?_, ?_⟩
    · rw [smul_mul', hx σ g, smul_pow', sm σ]
    · rwa [norm_mul,norm_pow,norm_p,inv_pow,← div_eq_mul_inv, div_le_one (by positivity)]
  refine ⟨fun x => c (x * (p.val : Cp p)^r), fun x y hx hy nx ny h => ?_⟩
  have l := hc _ (sl x hx nx) _ (sl y hy ny) h
  rwa [← sub_mul,norm_mul,norm_pow,norm_p,inv_pow, two_mul,pow_add,mul_inv,
    mul_le_mul_iff_left₀ (by positivity)] at l

end Scope

private lemma rat_arch {r : ℚ} (hne : r ≠ 0)
    (h : ∀ p : Nat.Primes, ‖(r : ℚ_[p])‖ ≤ 1) :
    1 ≤ ‖(r : ℂ)‖ := by
  have de : r.den = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp dp
    have : Fact p.Prime := ⟨hp⟩
    have a : ‖(r.den : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr dp
    have e : (r.num : ℚ_[p]) = r * r.den := by exact_mod_cast (Rat.mul_den_eq_num r).symm
    have b : ‖(r.num : ℚ_[p])‖ < 1 := by
      rw [e,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h ⟨p,hp⟩)).trans_lt a
    have dn : p ∣ r.num.natAbs := by
      exact_mod_cast Int.dvd_natAbs.mpr (Padic.norm_intCast_lt_one_iff.mp b)
    exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd dn dp)
  have z := (Rat.den_eq_one_iff r).mp de
  rw [← z,Rat.cast_intCast,Complex.norm_intCast]
  have hn : r.num ≠ 0 := fun e => hne (by rw [← z,e]; simp)
  exact_mod_cast Int.one_le_abs hn

private lemma absolute {z : ℂ} (hz : ∀ σ : CA, σ z = z)
    (zne : z ≠ 0) (p : Nat.Primes)
    (h : ∀ q, q ≠ p → ‖atPlace q z‖ ≤ 1) :
    1 ≤ ‖z‖ * ‖atPlace p z‖ := by
  obtain ⟨r,rfl⟩ : ∃ r : ℚ, (r:ℂ) = z := by
    obtain ⟨x,rfl⟩ := (mem_range_qbarComplex z).mpr (isAlgebraic_of_finite_orbit z
      ((Set.finite_singleton z).subset (by rintro _ ⟨σ,rfl⟩; exact hz σ)))
    have hx (g : GalAbs ℚ) : g x = x := by
      obtain ⟨σ,rfl⟩ := autRat_surjective g
      exact qbarComplex.injective ((qbarComplex_autRat σ x).trans (hz σ))
    obtain ⟨r,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hx
    exact ⟨r, (map_ratCast qbarComplex r).symm⟩
  have eq (q) : ‖atPlace q r‖ = ‖(r : ℚ_[q])‖ := by
    rw [map_ratCast, ← map_ratCast (algebraMap ℚ_[q] (Cp q)), norm_algebraMap']
  have rn : r ≠ 0 := by exact_mod_cast zne
  let v := -(r : ℚ_[p]).valuation
  have e : ‖(r : ℚ_[p])‖ = (p.val : ℝ)^v :=
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast rn)
  rw [eq,e]
  have pp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hi (q : Nat.Primes) : ‖((r*(p.val:ℚ)^v:ℚ) : ℚ_[q])‖ ≤ 1 := by
    rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast,norm_mul,norm_zpow]
    rcases eq_or_ne q p with rfl|hn
    · rw [e,Padic.norm_p, ← mul_zpow,
        mul_inv_cancel₀ (by exact_mod_cast q.2.ne_zero), one_zpow]
    have eqp : ‖(p.val : ℚ_[q])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr
        ((Nat.coprime_primes q.2 p.2).mpr (fun e => hn (Subtype.ext e)))
    rw [eqp,one_zpow,mul_one,← eq]
    exact h q hn
  simpa using rat_arch (mul_ne_zero rn (zpow_ne_zero v pp)) hi

/-- Elementary product bound, over all conjugates. -/
lemma Scope.product {S : Scope} {p : Nat.Primes} {x : ℂ} (hne : x ≠ 0) (hx : S.Const x)
    {A B : ℝ}
    (ha : ∀ σ : CA, ‖σ x‖ ≤ A)
    (hb : ∀ σ : CA, ‖atPlace p (σ x)‖ ≤ B)
    (hc : ∀ q, q ≠ p → ∀ σ : CA, ‖atPlace q (σ x)‖ ≤ 1) :
    1 ≤ A * B := by
  let := Fintype.ofFinite S.Index
  let z := ∏ i : S.Index, i.out x
  have hz (σ : CA) : σ z = z := by
    unfold z
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun i => ?_
    let τ := (σ • i).out
    have h : τ⁻¹ * (σ*i.out) ∈ S.grp := by
      rw [← QuotientGroup.eq]
      exact (Quotient.out_eq (σ • i)).trans (congrArg (fun j : S.Index => σ • j) (Quotient.out_eq i).symm)
    change (σ*i.out) x = τ x
    calc
      _ = (τ * (τ⁻¹ * (σ*i.out))) x := by rw [mul_inv_cancel_left]
      _ = _ := congrArg τ (hx _ h)
  have zne : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero _).mpr hne
  have hr := absolute hz zne p (by
    intro q hq
    rw [show z = _ from rfl, map_prod,norm_prod]
    exact Finset.prod_le_one₀ (by intros; positivity) (fun _ _ => hc _ hq _))
  by_contra! h
  refine (not_lt_of_ge hr) ?_
  unfold z
  rw [norm_prod,map_prod,norm_prod,← Finset.prod_mul_distrib]
  have pa : 0 ≤ A := (norm_nonneg _).trans (ha 1)
  refine lt_of_le_of_lt (Finset.prod_le_prod₀
    (by intros; positivity) (g := fun _ => A*B)
    (fun i _ => mul_le_mul (ha i.out) (hb i.out) (norm_nonneg _) pa)) ?_
  have pb : 0 ≤ B := (norm_nonneg _).trans (hb 1)
  simpa using pow_lt_one₀ (mul_nonneg pa pb) h (Fintype.card_pos (α:=S.Index)).ne'

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
