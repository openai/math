module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field

/-!
# Uniform bounds on a generated field

Fix finitely many poly-cost generators. All elements of their
(externally) generated field satisfy a common cost bound, so also
for log magnitudes. This uses joint internal degree.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard IntermediateField

private abbrev FieldDegree [M : World] (K : ★ (IntermediateField ℚ ℂ)) : ★ ℝ :=
  ☆(Module.finrank ℚ K : ℝ)

/-- A finite family has a common internal number field and
a common height budget. -/
theorem field_cover : ∀ᵂ M, ∀ {l : Tier}, Sound l →
    ∀ {s : Set (★ ℂ)}, s.Finite → (∀ x ∈ s, Paid l x) →
      ∃ (K : ★ (IntermediateField ℚ ℂ)) (H : ★ ℝ),
        ☆(FiniteDimensional ℚ K) ∧ l.wide ☆(Module.finrank ℚ K : ℝ) ∧ l.high H ∧
        1 ≤ H ∧ ∀ x ∈ s, ☆(x ∈ K) ∧ height x ≤ H := by
  eventually M =>
  have := ‡book
  intro l g s hs hp
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨☆⊥, 1, ?_, ?_, g.high.one, le_rfl, by simp⟩
    · transfer; infer_instance
    · convert g.wide.one using 1
      transfer; simp
  | @insert a s _ _ ih =>
    have ha := hp a (Set.mem_insert ..)
    obtain ⟨K,H,hf,hd,hH,h1,cover⟩ := ih (fun _ hx => hp _ (Set.mem_insert_of_mem _ hx))
    let K' : ★ (IntermediateField ℚ ℂ) := ☆(K ⊔ ℚ⟮a⟯)
    have halg := ha.alg
    have ha' : ☆(FiniteDimensional ℚ K') ∧ 0 ≤ FieldDegree K' ∧
        FieldDegree K' ≤ FieldDegree K * deg a := by
      transfer +zeta [hf, halg]
      have hi := (mem_algebraicClosure_iff.mp halg).isIntegral
      have := adjoin.finiteDimensional hi
      rw [← adjoin.finrank hi]
      exact ⟨by infer_instance, Nat.cast_nonneg _, by exact_mod_cast finrank_sup_le _ _⟩
    have hd' := g.mul hd ha.deg (by transfer; exact Nat.cast_nonneg _)
    refine ⟨K', max H (height a), ha'.1, g.wide.lower hd' ha'.2.1 ha'.2.2,
      g.high.max hH ha.height, h1.trans (le_max_left ..), ?_⟩
    rintro x (rfl|hx)
    · refine ⟨?_, le_max_right ..⟩
      transfer +zeta
      exact adjoin_simple_le_iff.mp le_sup_right
    · obtain ⟨kx,hx'⟩ := cover x hx
      refine ⟨?_, hx'.trans (le_max_left ..)⟩
      transfer +zeta [kx]
      exact (le_sup_left : K ≤ K ⊔ ℚ⟮a⟯) kx

private abbrev inside [M : World] (K : ★ (IntermediateField ℚ ℂ)) (x : ★ ℂ) := ☆(x ∈ K)

/-- Membership of adjoin stays inside an internal field. -/
theorem adjoin_in_field : ∀ᵂ M, ∀ (K : ★ (IntermediateField ℚ ℂ))
    (s : Set (★ ℂ)), (∀ x ∈ s, ☆(x ∈ K)) →
      ∀ x ∈ IntermediateField.adjoin ℚ s, ☆(x ∈ K) := by
  eventually M =>
  intro K s hs
  let F : Subfield (★ ℂ) := {
    carrier := inside K
    zero_mem' := by
      change inside K 0
      transfer
      exact K.zero_mem
    one_mem' := by
      change inside K 1
      transfer
      exact K.one_mem
    add_mem' := by
      change ∀ {x y : ★ ℂ}, inside K x → inside K y → inside K (x+y)
      transfer
      exact K.add_mem
    mul_mem' := by
      change ∀ {x y : ★ ℂ}, inside K x → inside K y → inside K (x*y)
      transfer
      exact K.mul_mem
    neg_mem' := by
      change ∀ {x : ★ ℂ}, inside K x → inside K (-x)
      transfer
      exact K.neg_mem
    inv_mem' := by
      change ∀ {x : ★ ℂ}, inside K x → inside K (x⁻¹)
      transfer
      exact K.inv_mem }
  have le : IntermediateField.adjoin ℚ s ≤
      F.toIntermediateField (SubfieldClass.ratCast_mem F) :=
    IntermediateField.adjoin_le_iff.mpr hs
  exact fun _ hx => le hx

private theorem degree_in_field : ∀ᵂ M, ∀ (K : ★ (IntermediateField ℚ ℂ)),
    ☆(FiniteDimensional ℚ K) → ∀ x, inside K x → deg x ≤ FieldDegree K := by
  eventually M =>
  transfer
  intro K h x hx
  have alg : K ≤ OAI.NumberTheory.Transcendence.qbar := le_algebraicClosure ..
  rw [← adjoin.finrank (mem_algebraicClosure_iff.mp (alg hx)).isIntegral]
  exact_mod_cast finrank_le_of_le_right (adjoin_simple_le_iff.mpr hx)

/-- Common polynomial degree and height budgets on a generated field. -/
theorem poly_generated : ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u →
    ∀ {s : Set (★ ℂ)}, s.Finite → (∀ x ∈ s, PolyCost u x) →
      ∃ d h, Poly u d ∧ Poly u h ∧ 0 ≤ d ∧ ∀ x ∈ adjoin ℚ s, FitsCost d h x := by
  eventually M =>
  have := ‡book
  intro u hu s hs hp
  obtain ⟨K,H,hf,hd,hH,h1,cover⟩ := ‡field_cover (soundPoly hu) hs hp
  have pu : Poly u u := ⟨1, by simp⟩
  refine ⟨FieldDegree K, u*H, hd, pu.mul hH hu.nonneg hu, ?_, fun x hx => ?_⟩
  · transfer; exact Nat.cast_nonneg _
  have xk := ‡adjoin_in_field K s (fun y hy => (cover y hy).1) x hx
  have xa : x ∈ acl s := by
    let K := IntermediateField.adjoin ℚ s
    exact (algebraicClosure K _).algebraMap_mem ⟨x,hx⟩
  obtain ⟨alg,n,hn⟩ := ‡heightClosure h1 s (fun y hy =>
    ⟨(hp y hy).alg, Band.self.of_le (cover y hy).2⟩) x xa
  exact fits_iff.mpr ⟨alg, ‡degree_in_field K hf x xk,
    hn.trans (mul_le_mul_of_nonneg_right (hu n).le (zero_le_one.trans h1))⟩

theorem poly_generated_bound : ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u →
    ∀ {s : Set (★ ℂ)}, s.Finite → (∀ x ∈ s, PolyCost u x) →
      ∃ κ : ℕ, ∀ x ∈ adjoin ℚ s, cnorm x ≤ sExp (u^κ) := by
  eventually M =>
  have := ‡book
  intro u hu s hs hp
  obtain ⟨d,h,hd,hh,h0,bound⟩ := ‡poly_generated hu hs hp
  obtain ⟨κ, hκ⟩ := hd.mul hh h0 hu
  exact ⟨κ, fun x hx => (fits_upper (bound x hx)).trans (RealAPI.exp_le_exp.mpr hκ)⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
