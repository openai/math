module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Verdict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.ColourLift

/-!
# Deduction of the pole theorem from the packet
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate

open AlgebraicGeometry CategoryTheory BSDSpec.Moon BSDSpec.Abelian BSDSpec.Trace

variable {k K : Type} [Field k] [Field K]
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {w d : ℕ}
variable {V : Rho (Galois k)}

open Land

/-- The key packet claim: after shrinking the base there is a packet. -/
def Claim : Prop :=
  ∀ {k K : Type} [Field k] [Field K] [Countable k] [Countable K] [Algebra K k]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {w d : ℕ}
    {V : Rho (Galois k)}
    {X B : Land} {η : spec k ⟶ X} {θ : spec K ⟶ B} {g : X ⟶ B},
    Stage ℓ d η θ g → Input η.scm ℓ w V →
    ∃ (X' B' : Land) (_ : FiniteTypeZ X'.scm) (_ : FiniteTypeZ B'.scm)
      (η' : spec k ⟶ X') (θ' : spec K ⟶ B') (g' : X' ⟶ B')
      (i : X' ⟶ X) (j : B' ⟶ B) (M : ℕ → Rho (Galois K)),
      Op j ∧ PB i g' g j ∧ η' ≫ i = η ∧ θ' ≫ j = θ ∧
      Stage ℓ d η' θ' g' ∧ Packet (res K k) η'.scm θ'.scm g'.scm ℓ w d V M

section

variable [Countable k] [Countable K] [Algebra K k]
variable {X B : Land} {η : spec k ⟶ X} {θ : spec K ⟶ B} {g : X ⟶ B}
variable (s : Stage ℓ d η θ g)

include s

omit [Algebra ℚ_[ℓ] ℂ] in
lemma Stage.lift {x : X.scm} {q : ℕ} {σ : Galois k}
    (h : Lift η.scm x q σ) :
    Lift θ.scm (g.scm x) q (res K k σ) := by
  refine h.functorial g.scm (algebraMap K k) ?_ (GalAbs.lift K k).toRingHom ?_
    (fun a ↦ (GalAbs.restrict_apply _ _ _).symm)
  · simpa only [specMap_scm] using scm_sq s.comm
  · exact fun a ↦ ((GalAbs.lift K k).commutes a).trans (IsScalarTower.algebraMap_apply _ _ _ _)

lemma Stage.cyclo :
    (cyclo K ℓ).comp (res K k) = cyclo k ℓ :=
  MonoidHom.ext fun σ ↦ cyclo_naturality
    (GalAbs.lift K k).toRingHom _ σ (GalAbs.restrict_apply _ _) (s.inv.cast θ.scm)

variable [FiniteTypeZ X.scm] [FiniteTypeZ B.scm]
variable {M : ℕ → Rho (Galois K)}

/-- The very top system is again pure integral. -/
lemma Packet.top (hv : Input η.scm ℓ w V)
    (h : Packet (res K k) η.scm θ.scm g.scm ℓ w d V M) :
    Good (fiber θ.scm (M (2*d))) (w+2*d) := by
  obtain ⟨p, hp⟩ := h.project
  -- For the purity step: go through an upstairs fiber.
  apply h.pushes.top_good hv.good h.bounds.lower_weights fiber_bound
  intro y z hz
  obtain ⟨x, hx⟩ := s.above y
  have e : x.map g.scm = y := Subtype.ext hx
  refine ⟨x, e, ?_⟩
  let n := g.scm.residueDegree x
  obtain ⟨σ, hσ⟩ := s.model.exists_lift x
  have hr : Lift θ.scm y (y.q ^ n) (res K k σ) := by
    rw [← e, CP.pow_q]
    exact s.lift hσ
  rw [(hv.unram x).fiber_eq s.model hσ]
  apply Multiset.mem_of_le (hp.roots_le σ)
  rw [Rho.roots_twist, ← (h.bounds.unram y).fiber_pow s.base.model hr]
  refine Multiset.mem_map.mpr ⟨z ^ n, Multiset.mem_map.mpr ⟨_, hz, rfl⟩, ?_⟩
  have hy := s.inv.ne (B.scm.fromSpecResidueField y)
  change _ = (z / (y.q : ℂ) ^ d) ^ n
  rw [MonoidHom.pow_apply, hr.cyclo_eq hy, Nat.cast_pow, div_eq_mul_inv,
    ← inv_pow, ← inv_pow, pow_right_comm, mul_comm, mul_pow]

lemma Packet.verdict (hv : Input η.scm ℓ w V)
    (h : Packet (res K k) η.scm θ.scm g.scm ℓ w d V M) :
    Verdict (fiber η.scm V) w V ℓ := by
  have := s.model.integral
  have := s.base.model.integral
  have := s.affB
  obtain ⟨p, hp⟩ := h.project
  have good := h.top s hv
  have top := Base.verdict liftGoal s.base good (s.inv.ne θ.scm)
    h.bounds.soft.char h.bounds.unram rfl
  exact h.pushes.verdict s.chart.dim_eq (fun _ ↦ CharZero.of_module k)
    hv.good h.bounds.lower_weights good top
    (fun j _ ↦ hp.tateDim_eq s.onto s.cyclo hv.semi j)

end

variable {X Y : Scheme.{0}}
variable {η : Spec (.of k) ⟶ X}

lemma Input.shrink [FiniteTypeZ X] [FiniteTypeZ Y]
    (hv : Input η ℓ w V)
    (j : Y ⟶ X) [IsOpenImmersion j] {θ : Spec (.of k) ⟶ Y}
    (hc : θ ≫ j = η) :
    Input θ ℓ w V where
  semi := hv.semi
  weak := hv.weak
  unram y := (unram_open j hc).mpr (hv.unram (y.map j))
  good := by
    have : fiber θ V = fiber η V ∘ CP.map j := funext (fiber_open j hc)
    rw [this]
    exact hv.good.shrink j

lemma Claim.packet [Countable k] (h : Claim)
    (hm : Model η) (hne : ringChar k ≠ ℓ) (hv : Input η ℓ w V) :
    ∃ (K : Type) (_ : Field K) (_ : Countable K) (_ : Algebra K k)
      (U B : Land) (_ : FiniteTypeZ U.scm) (_ : FiniteTypeZ B.scm)
      (z : spec k ⟶ U) (θ : spec K ⟶ B) (g : U ⟶ B) (i : U.scm ⟶ X)
      (d : ℕ) (M : ℕ → Rho (Galois K)),
      IsOpenImmersion i ∧ z.scm ≫ i = η ∧
      Stage ℓ d z θ g ∧ Packet (res K k) z.scm θ.scm g.scm ℓ w d V M := by
  obtain ⟨K, _, _, _, _, _, u, _, _, _, d, _, hu, s⟩ := stage hm hne
  have := hm.ft
  have := s.model.ft
  obtain ⟨U, B, _, _, z, θ, g, a, j, M, hj, hp, ha, -, s', p⟩ :=
    h s (hv.shrink u hu)
  have := hj.bc hp.flip
  refine ⟨K, _, _, _, U, B, _, _, z, θ, g, a.scm ≫ u, d, M, inferInstance, ?_, s', p⟩
  rw [← Category.assoc, ← comp_scm, ha, hu]

lemma Claim.input (h : Claim)
    (hm : Model η) (hne : ringChar k ≠ ℓ) (hv : Input η ℓ w V) :
    Verdict (fiber η V) w V ℓ := by
  have := hm.countable
  have := hm.ft
  have := hm.integral
  obtain ⟨_, _, _, _, _, _, _, _, z, _, _, i, _, _, _, hi, s, p⟩ := h.packet hm hne hv
  have := s.model.integral
  apply Verdict.of_shrink i hv.good
  have : fiber z.scm V = fiber η V ∘ CP.map i := funext (fiber_open i hi)
  rw [← this]
  exact p.verdict s (hv.shrink i hi)

/-- Reduction of the Tate theorem to the packet claim. -/
theorem Claim.goal (h : Claim) : TateGoal := by
  refine ⟨independence, ?_⟩
  intro k _ X η Λ w ℓ _ V hm hne real good
  suffices hv : Verdict Λ w V.ss ℓ by
    obtain ⟨m, h1, h2, h3⟩ := hv
    refine ⟨m, h1, h2, fun j hw ↦ (h3 j hw).trans ?_⟩
    unfold tateDim
    exact (Rho.iso_ss (by ext; simp)).invDim_eq
  obtain ⟨weak, U, dense, hu⟩ := real.ss
  have := hm.ft
  have := hm.integral
  obtain ⟨x, hx⟩ := dense.nonempty
  have : Nonempty (U : Scheme) := ⟨⟨x, hx⟩⟩
  obtain ⟨z, c, hz⟩ := hm.exists_open U.ι
  have := hz.ft
  have e : fiber z V.ss = Λ ∘ CP.map U.ι := funext fun y ↦
    (fiber_open U.ι c y).trans (hu _ y.1.property).2
  apply Verdict.of_shrink U.ι good
  rw [← e]
  apply h.input hz hne
  exact ⟨V.semisimple_ss, weak,
    fun y ↦ (unram_open U.ι c).mpr (hu (y.map U.ι) y.1.property).1,
    e ▸ good.shrink U.ι⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
