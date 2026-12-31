module

public import OAI.NumberTheory.Langlands.BlochKato.TP.PortFamily
public import OAI.NumberTheory.Langlands.BlochKato.TP.PreludeActive
public import OAI.NumberTheory.Langlands.FRepMatrix

/-!
# Activation of a matrix companion family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter FRep _root_.NumberField Wind TimeGroup

variable [PeriodRings]
variable {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
variable {D S E : Type} [Fintype D] [DecidableEq D] [Field E] [NumberField E]

structure Squadron (σ : S ≃ (E →ₐ[ℚ] QpBar p)) (A : S → AbsGal ℚ →* Matrix D D (QpBar p)) :
    Prop where
  continuous (s) : Continuous (A s)
  integral (g i j) : (fun s => A s g i j) ∈
    closure (Set.range (fun (x : 𝓞 E) s => σ s x))
  geom (s) : (ofMatrix (A s)).Geometric
  simple (s) : (ofMatrix (A s)).Simple
  weight (s) : (ofMatrix (A s)).HasWeight ι (-1)
  common : ∀ᶠ v in cofinite, ∀ j : ℕ, ∃ t : E, ∀ s,
    (ofMatrix (A s)).char ((v : FinPlace ℚ).aFrob ^ j) = σ s t

variable {ι} {σ : S ≃ (E →ₐ[ℚ] QpBar p)} {A : S → AbsGal ℚ →* Matrix D D (QpBar p)}

namespace Squadron

variable [Finite S]

def archEquiv (σ : S ≃ (E →ₐ[ℚ] QpBar p)) (ι : QpBar p ≃+* ℂ) :
    S ≃ (E →ₐ[ℚ] ℂ) :=
  σ.trans (AlgEquiv.arrowCongr (.refl) { ι with commutes' := by simp })

private theorem unram (h : Squadron ι σ A) :
    ∀ᶠ q : Nat.Primes in cofinite,
      let v := place q
      ∀ g ∈ AbsGal.inertia v.Comp, ∀ s, A s (v.loc.galMap g) = 1 := by
  have ev : ∀ᶠ v : FinPlace ℚ in cofinite, ∀ s, (ofMatrix (A s)).UnramifiedAt v :=
    eventually_all.mpr fun s => (h.geom s).finitelyRamified
  filter_upwards [FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually ev] with q hv
  rintro _ g hg s
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_one]
  exact hv s g hg

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

def ActiveTrace (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ))
    (U : K → Matrix D D ℂ) (q : Nat.Primes) : Prop :=
  ∀ y : PlacePt K, y.rational = (place q).toPlace →
    ∀ z ∈ y.D, ∀ j : ℕ, scale z = (q.val : ℝ) ^ j →
      (Real.sqrt (scale z) : ℂ) * (U z.2).trace = ι (V.char ((place q).aFrob ^ j))

private theorem compat (h : Squadron ι σ A)
    (U : S → K → Matrix D D ℂ) (s₀ : S) (r : ℕ)
    (ht : ∀ s, ∀ᶠ q in cofinite, ActiveTrace ι (ofMatrix (A s)) (U s) q)
    (hi : ∀ᶠ (q : Nat.Primes) in cofinite, ∀ j : ℕ, IsIntegral ℤ ((q.val : QpBar p)^(r*j) *
      (ofMatrix (A s₀)).char ((place q).aFrob ^ j))) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ n ≥ r, ∃ t,
      Ports.Match σ (archEquiv σ ι) A U q n t := by
  filter_upwards [eventually_all.mpr ht, hi,
    FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually h.common] with q ht hi hc
  intro n hn
  choose x hx using hc
  have hxi (j : ℕ) : IsIntegral ℤ ((q.val : E)^(n*j) * x j) := by
    apply (isIntegral_algHom_iff ((σ s₀).restrictScalars ℤ) (σ s₀).injective).mp
    change IsIntegral ℤ (σ s₀ _)
    rw [map_mul, map_pow, map_natCast, ← hx,
      show n*j = (n-r)*j + r*j by rw [← add_mul, Nat.sub_add_cancel hn],
      pow_add, mul_assoc]
    exact ((isIntegral_natCast _).pow _).mul (hi j)
  let t (j : ℕ) : 𝓞 E := ⟨_, hxi j⟩
  have e j s : σ s (t j) = ((q.val : QpBar p)^j)^n *
      (ofMatrix (A s)).char ((place q).aFrob ^ j) := by
    change σ s ((q.val : E)^(n*j) * x j) = _
    rw [map_mul, map_pow, map_natCast, ← hx, Nat.mul_comm, pow_mul]
  refine ⟨t, ?_, ?_⟩
  · intro j y hy z hz hs s
    change _ = ι (σ s (t j))
    rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc, ht s y hy z hz j hs, e, hs]
    push_cast
    rw [map_mul, map_pow, map_pow, map_natCast]
  · intro j s
    rw [e, char_ofMatrix]

set_option backward.isDefEq.respectTransparency.types false in
theorem activate_arch [LocalWDData] [Nonempty S]
    (h : Squadron ι σ A) {H : HilbRep (TimeGroup K)} (ha : Active H) :
    ∃ U bad r,
      (∀ s, ∀ᶠ q in cofinite, ActiveTrace ι (ofMatrix (A s)) (U s) q) ∧
      Ports.Family σ (archEquiv σ ι) A U H
        (fun s => ((ofMatrix (A s)).ordL ι ∅).toNat) bad r := by
  choose U hU ht hi using fun s =>
    ha ι (ofMatrix (A s)) D (h.geom s) (h.simple s) (h.weight s)
      (Module.finrank_eq_card_basis (ofMatrixBasis _))
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨r,hr⟩ := hi s
  have hf := eventually_cofinite.mp (h.unram.and (h.compat U s r ht hr))
  refine ⟨U, insert ⟨p,Fact.out⟩ hf.toFinset, r, ht, hU, h.continuous, h.integral, by simp,
    fun q hq => ?_, fun q hq => ?_⟩
  · simp only [Finset.mem_insert, hf.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hq
    exact hq.2.1
  · simp only [Finset.mem_insert, hf.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hq
    exact hq.2.2

theorem activate [LocalWDData] [Nonempty S]
    (h : Squadron ι σ A) {H : HilbRep (TimeGroup K)} (ha : Active H) :
    ∃ τ U bad r,
      (∀ s, ∀ᶠ q in cofinite, ActiveTrace ι (ofMatrix (A s)) (U s) q) ∧
      Ports.Family σ τ A U H
        (fun s => ((ofMatrix (A s)).ordL ι ∅).toNat) bad r := by
  exact ⟨_, h.activate_arch ha⟩

end Squadron
end OAI.NumberTheory.Langlands.BlochKato.TP
