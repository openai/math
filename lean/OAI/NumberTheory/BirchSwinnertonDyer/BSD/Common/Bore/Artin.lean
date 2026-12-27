module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Local consequences of Kronecker-Weber

Prove directly from Artin reciprocity. Suppose χ abelian unramified
outside p. Probe using Q/Z valued characters, reducing to that case.
Product formula expresses Frobenius values away from p in terms of
a local Artin character evaluated on the p-cyclotomic character.
Dividing off this global factor, we get a character with trivial
Frobenius away from p; hence trivial Artin character at p by product
formula and density; hence trivial restriction to decomposition at p.
Thus the original character restricted to p factors through cyclotomy.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore

open Filter Topology

abbrev T := Multiplicative (AddCircle (1 : ℚ))
abbrev 𝒢 := GalAbs ℚ

abbrev Fr (q : Nat.Primes) := (ratPlace q).arithFrob
abbrev Iner (q : Nat.Primes) := (ratPlace q).inertia
abbrev OpenKer {H : Type*} [Group H] (χ : 𝒢 →* H) := IsOpen (χ.ker : Set 𝒢)

def primeUnit (F : Type*) [Field F] [CharZero F] (q : Nat.Primes) : Fˣ :=
  Units.mk0 (q.val : F) (Nat.cast_ne_zero.mpr q.property.ne_zero)

section
variable {χ : 𝒢 →* T} (h : OpenKer χ) (A : ArtinLift χ)

include h in
private lemma cpos : 0 < Nat.card χ.range :=
  have := Subgroup.quotient_finite_of_isOpen _ h
  have : Finite χ.range :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ).toEquiv
  Nat.card_pos

private lemma power (v : Place ℚ) (x) : A.loc v (x ^ Nat.card χ.range) = 1 := by
  rw [map_pow]
  have hy : A.loc v x ∈ (A.loc v).range := ⟨_,rfl⟩
  rw [A.range] at hy
  obtain ⟨σ, hσ⟩ := hy
  rw [← hσ]
  exact congrArg Subtype.val (pow_card_eq_one' (x := χ.rangeRestrict (v.loc σ)))

private lemma prod (q : Nat.Primes) :
    ∏ᶠ v : Place ℚ, A.loc v (primeUnit v.Completion q) = 1 := by
  refine (finprod_congr fun v => congrArg (A.loc v) ?_).trans (A.prod (primeUnit ℚ q))
  exact Units.ext (map_natCast (algebraMap ℚ v.Completion) _).symm

include h

private lemma arch (q : Nat.Primes) (v : IPlace ℚ) :
    A.loc (.infinite v) (primeUnit ℝ q) = 1 := by
  let x : ℝ := (q.val : ℝ) ^ ((Nat.card χ.range : ℝ)⁻¹)
  have hq : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  let u := Units.mk0 x (Real.rpow_pos_of_pos hq _).ne'
  have : primeUnit ℝ q = u ^ Nat.card χ.range :=
    Units.ext (Real.rpow_inv_natCast_pow hq.le (cpos h).ne').symm
  rw [this]
  exact power A _ _

variable (p : Nat.Primes) (U : ∀ r ≠ p, Iner r ≤ χ.ker)
include U

private lemma p_self : A.loc (.finite p) (primeUnit ℚ_[p] p) = 1 := by
  have := prod A p
  rw [finprod_eq_single _ (.finite p)] at this
  · exact this
  rintro (r | v) ne
  · have dr : r.p ≠ p := fun e => ne (congrArg Place.finite e)
    exact (A.unram r).mp (U _ dr) _ (norm_prime_one r dr)
  · exact arch h A p v

-- local degree and q over ℚ
omit h U in
private lemma q_rat (q : Nat.Primes) : (ratPlace q).q = q.val := rfl

omit h U in
private lemma d_rat (q : Nat.Primes) : (ratPlace q).localDegree = 1 := Module.finrank_self _

private lemma p_frob (q : Nat.Primes) (hq : q ≠ p) :
    χ (Fr q) * A.loc (.finite p) (primeUnit ℚ_[p] q) = 1 := by
  classical
  let P : Place ℚ := .finite p
  let Q : Place ℚ := .finite q
  have hnd : Q ∉ ({P} : Finset (Place ℚ)) := fun h' =>
    hq (Place.finite.inj (Finset.mem_singleton.mp h'))
  have ht := A.frob (ratPlace q) (U q hq) (primeUnit ℚ_[q] q) 1 (by
    rw [d_rat, q_rat, pow_one, zpow_neg_one]
    exact Padic.norm_p)
  rw [zpow_one] at ht
  have := prod A q
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := {Q,P}), Finset.prod_insert hnd,
      Finset.prod_singleton] at this
  · rw [← ht]
    exact this
  rintro (r | v) h'
  · by_cases dr : r.p = p
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
        (congrArg Place.finite dr))
    by_cases dq : r.p = q
    · exact Finset.mem_insert.mpr (.inl (congrArg Place.finite dq))
    exact (h' ((A.unram r).mp (U _ dr) _ (norm_prime_one r dq))).elim
  · exact (h' (arch h A q v)).elim

private abbrev localMap : ℚ_[p]ˣ →* T := A.loc (.finite p)

omit U in
private lemma local_open : IsOpen ((localMap A p).ker : Set ℚ_[p]ˣ) := by
  let n := Nat.card χ.range
  have hn : n ≠ 0 := (cpos h).ne'
  have he := (hasStrictDerivAt_pow n (1 : ℚ_[p])).map_nhds_eq (by simp [hn])
  simp only [one_pow] at he
  have hv : Set.range (fun x : ℚ_[p] => x ^ n) ∈ 𝓝 1 := by
    rw [← he]
    exact range_mem_map
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [((Units.continuous_val).tendsto (1 : ℚ_[p]ˣ)) hv]
  rintro x ⟨y,hy⟩
  change y ^ n = _ at hy
  have hy' : y ≠ 0 := fun e => x.ne_zero (by rw [← hy, e, zero_pow hn])
  rw [← show Units.mk0 y hy' ^ n = x from Units.ext hy]
  exact power A (.finite p) _

private lemma local_zero (F : ∀ q ≠ p, χ (Fr q) = 1)
    (x : ℚ_[p]ˣ) : localMap A p x = 1 := by
  let K := (localMap A p).ker
  have hp (q : Nat.Primes) : primeUnit ℚ_[p] q ∈ K := by
    by_cases e : q = p
    · subst q
      exact p_self h A p U
    have := p_frob h A p U q e
    rw [F q e, one_mul] at this
    exact this
  have nat (n : ℕ) (y : ℚ_[p]ˣ) (hy : y.val = ↑n) : y ∈ K := by
    induction n using Nat.recOnMul generalizing y with
    | zero => exact (y.ne_zero (hy.trans (Nat.cast_zero))).elim
    | one =>
      rw [show y = 1 by ext; simp [hy]]
      exact K.one_mem
    | prime q hq =>
      rw [show y = primeUnit ℚ_[p] ⟨q,hq⟩ from Units.ext hy]
      exact hp _
    | mul a b ha hb =>
      rw [Nat.cast_mul] at hy
      have u := y.isUnit
      rw [hy, IsUnit.mul_iff] at u
      rw [show y = u.1.unit * u.2.unit from Units.ext hy]
      exact K.mul_mem (ha _ rfl) (hb _ rfl)

  have int (y : ℚ_[p]ˣ) (hy : ‖y.val‖ ≤ 1) : y ∈ K := by
    by_contra hnot
    let S := Units.val '' (K : Set ℚ_[p]ˣ)ᶜ
    have ho : IsOpen S := Units.isOpenEmbedding_val.isOpenMap _ <|
      (K.isClosed_of_isOpen (local_open h A p)).isOpen_compl
    obtain ⟨n,z,hz,e⟩ := PadicInt.denseRange_natCast.exists_mem_open
      (ho.preimage (show Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) from
        continuous_subtype_val)) ⟨⟨y,hy⟩, y, hnot, rfl⟩
    exact hz (nat _ _ (e.trans (PadicInt.coe_natCast _)))
  change x ∈ K
  rcases le_total ‖x.val‖ 1 with hx|hx
  · exact int x hx
  rw [← inv_mem_iff]
  exact int _ (by simpa using inv_le_one_of_one_le₀ hx)

private lemma at_zero (F : ∀ q ≠ p, χ (Fr q) = 1) (σ) :
    χ ((ratPlace p).loc σ) = 1 := by
  obtain ⟨A⟩ := exists_artinLift χ h
  have : χ ((ratPlace p).loc σ) ∈ (A.loc (.finite p)).range := by
    rw [A.range]; exact ⟨σ, rfl⟩
  obtain ⟨x,e⟩ := this
  exact e.symm.trans (local_zero h A p U F x)

private lemma ker_cyc (σ : GalAbs ℚ_[p]) (hσ : cyc ℚ_[p] p σ = 1) :
    χ ((ratPlace p).loc σ) = 1 := by
  obtain ⟨A⟩ := exists_artinLift χ h
  let i := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  have hi : Continuous i := Units.continuous_map continuous_subtype_val
  let ψ := χ * (localMap A p).comp (i.comp (cyc ℚ p))
  have val (g) : ψ g = χ g * localMap A p (i (cyc ℚ p g)) := rfl
  have ho : OpenKer ψ := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have ht : Tendsto (fun g => i (cyc ℚ p g)) (𝓝 1) (𝓝 1) := by
      simpa [Function.comp_def] using (hi.comp (cyc_continuous ℚ p)).tendsto 1
    filter_upwards [h.mem_nhds χ.ker.one_mem,
      ht ((local_open h A p).mem_nhds (localMap A p).ker.one_mem)]
    intro g h₁ h₂
    exact (val g).trans ((congrArg₂ (· * · : T → T → T) h₁ h₂).trans (one_mul _))
  have hu (q) (hq : q ≠ p) : Iner q ≤ ψ.ker := by
    intro g hg
    change ψ g = 1
    rw [val, cyc_inertia (ratPlace q) hq hg, map_one, map_one, mul_one]
    exact U q hq hg
  have hf (q) (hq : q ≠ p) : ψ (Fr q) = 1 := by
    have e : i (cyc ℚ p (Fr q)) = primeUnit ℚ_[p] q := by
      ext
      change algebraMap ℤ_[p] ℚ_[p] (cyc ℚ p (ratPlace q).arithFrob).val = _
      rw [cyc_arithFrob (ratPlace q) hq, map_natCast]
      rfl

    rw [val, e]
    exact p_frob h A p U q hq
  have := at_zero ho p hu hf σ
  rw [val, (cyc_loc _ _ _).trans hσ, map_one, map_one, mul_one] at this
  exact this

private lemma fr_one (up : Iner p ≤ χ.ker) (q) (hq : q ≠ p) :
    χ (Fr q) = 1 := by
  obtain ⟨A⟩ := exists_artinLift χ h
  have := p_frob h A p U q hq
  have hu := (A.unram (ratPlace p)).mp up (primeUnit ℚ_[p] q)
    (norm_prime_one (ratPlace p) hq.symm)
  exact (mul_one _).symm.trans ((congrArg (χ (Fr q) * ·) hu.symm).trans this)

end

variable {H : Type*} [CommGroup H] (χ : 𝒢 →* H) (hc : IsClosed (χ.ker : Set 𝒢))
include hc

private lemma probe {g}
    (h : ∀ ψ : 𝒢 →* T, OpenKer ψ → χ.ker ≤ ψ.ker → ψ g = 1) :
    χ g = 1 := by
  by_contra ne
  have hm : {x | χ x ≠ χ g} ∈ 𝓝 (1 : 𝒢) := by
    have t : Tendsto (fun x => g * x⁻¹) (𝓝 (1 : 𝒢)) (𝓝 g) := by
      simpa using (tendsto_const_nhds (x := g)).mul (continuous_inv.tendsto 1)
    filter_upwards [t (hc.isOpen_compl.mem_nhds ne)]
    intro x hx e
    exact hx <| show χ (g * x⁻¹) = 1 by rw [map_mul, map_inv, e, mul_inv_cancel]
  obtain ⟨W,⟨hw,ho⟩,hW⟩ := (nhds_basis_clopen (1 : 𝒢)).mem_iff.mp hm
  obtain ⟨U,hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one ho hw
  let N := U.toSubgroup.map χ
  let q := (QuotientGroup.mk' N).comp χ
  suffices qg : q g = 1 by
    obtain ⟨x,hx,e⟩ := (QuotientGroup.eq_one_iff _).mp qg
    exact hW (hU hx) e
  apply Additive.ofMul.injective
  apply QModZ.eq_zero
  intro f
  let ψ : 𝒢 →* T := f.toMultiplicativeRight.comp q
  change ψ g = 1
  apply h
  · apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [U.mem_nhds_one] with x hx
    have e : q x = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x,hx,rfl⟩

    change f.toMultiplicativeRight (q x) = 1
    rw [e, map_one]
  · intro x hx
    change χ x = 1 at hx
    change f.toMultiplicativeRight ((QuotientGroup.mk' N) (χ x)) = 1
    rw [hx, map_one, map_one]

theorem loc_ker_cyc (p : Nat.Primes)
    (U : ∀ r ≠ p, Iner r ≤ χ.ker)
    (σ : GalAbs ℚ_[p]) (hσ : cyc ℚ_[p] p σ = 1) :
    χ ((ratPlace p).loc σ) = 1 := by
  apply probe χ hc
  intro ψ h u
  exact ker_cyc h p (fun r hr => (U r hr).trans u) σ hσ

theorem fr_unram (U : ∀ r, Iner r ≤ χ.ker) (q : Nat.Primes) : χ (Fr q) = 1 := by
  apply probe χ hc
  intro ψ h u
  obtain ⟨p,hp⟩ := exists_ne q
  exact fr_one h p (fun r _ => (U r).trans u) ((U p).trans u) q hp.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore
