module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Integral

/-!
# Adelic approximation

Split determinant into positive rational (`G.detRat`) and profinite
unit (`G.detUnit`). Together with strong approximation this gives the
decompositions of G:

* `G.exists_rat_integral`
* `G.exists_rat_kZero`

Also split any central element into rational and profinite scalars.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Auto

/-! ## Splitting ideles -/

variable {q r : Nat.Primes}

lemma norm_prime_other (h : q ≠ r) :
    ‖((r : ℕ) : ℚ_[q])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes q.property r.property).mpr (fun he => h (Subtype.ext he)))

lemma idele_exists_rat (x : ∀ q : Nat.Primes, ℚ_[q]ˣ)
    (h : ∀ᶠ q : Nat.Primes in cofinite, ‖(x q : ℚ_[q])‖ = 1) :
    ∃ a : ℚ, 0 < a ∧ ∀ q : Nat.Primes, ‖(a : ℚ_[q])‖ = ‖(x q : ℚ_[q])‖ := by
  have hs : {q : Nat.Primes | ‖(x q : ℚ_[q])‖ ≠ 1}.Finite := h
  refine ⟨∏ q ∈ hs.toFinset, ((q : ℕ) : ℚ) ^ (x q : ℚ_[q]).valuation, ?_, fun q => ?_⟩
  · exact Finset.prod_pos (fun q _ => zpow_pos (by exact_mod_cast q.property.pos) _)
  simp only [Rat.cast_prod, norm_prod, Rat.cast_zpow, Rat.cast_natCast, norm_zpow]
  have hq : ‖((q : ℕ) : ℚ_[q])‖ ^ (x q : ℚ_[q]).valuation = ‖(x q : ℚ_[q])‖ := by
    rw [Padic.norm_p, Padic.norm_eq_zpow_neg_valuation (x q).ne_zero, zpow_neg, inv_zpow]
  rw [Finset.prod_eq_single q]
  · exact hq
  · exact fun r _ h => by rw [norm_prime_other h.symm, one_zpow]
  · intro h; rw [hq]
    exact not_not.mp (fun hh => h (hs.mem_toFinset.mpr hh))

lemma norm_local_unit (a : ℤ_[q]ˣ) :
    ‖((a : ℤ_[q]) : ℚ_[q])‖ = 1 :=
  PadicInt.isUnit_iff.mp a.isUnit

lemma idele_split (x : ∀ q : Nat.Primes, ℚ_[q]ˣ)
    (h : ∀ᶠ q : Nat.Primes in cofinite, ‖(x q : ℚ_[q])‖ = 1) :
    ∃ a : ℚ, 0 < a ∧ ∃ u : Uhat, ∀ q : Nat.Primes,
      (x q : ℚ_[q]) = (a : ℚ_[q]) * (u q : ℤ_[q]) := by
  obtain ⟨a, ha, hx⟩ := idele_exists_rat x h
  have hh (q : Nat.Primes) :
      ∃ v : ℤ_[q]ˣ, (x q : ℚ_[q]) = (a : ℚ_[q]) * (v : ℤ_[q]) := by
    have hq : ‖(x q : ℚ_[q]) / a‖ = 1 := by
      rw [norm_div, hx, div_self (norm_ne_zero_iff.mpr (x q).ne_zero)]
    let z : ℤ_[q] := ⟨_, hq.le⟩
    have hz : IsUnit z := PadicInt.isUnit_iff.mpr hq
    refine ⟨hz.unit, ?_⟩
    change _ = _ * ((x q : ℚ_[q]) / a)
    rw [mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]
  choose u hu using hh
  exact ⟨a, ha, u, hu⟩

lemma idele_unique {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {u v : Uhat}
    (h : ∀ q : Nat.Primes, (a : ℚ_[q]) * (u q : ℤ_[q]) = (b : ℚ_[q]) * (v q : ℤ_[q])) :
    a = b ∧ u = v := by
  have he : a = b := eq_of_norm_eq ha hb (fun q => by
    simpa only [norm_mul, norm_local_unit, mul_one] using congrArg norm (h q))
  subst b
  exact ⟨rfl, funext fun q => Units.ext (PadicInt.ext (mul_left_cancel₀
    (by exact_mod_cast ha.ne') (h q)))⟩

namespace G

lemma eventually_norm_det (g : G) :
    ∀ᶠ q : Nat.Primes in cofinite, ‖((g q).det : ℚ_[q])‖ = 1 :=
  g.integral.mono fun _ h => ((mem_range_includeK' _).mp h).2

private lemma exists_det :
    ∃ a : G →* ℚ, ∃ u : G →* Uhat, (∀ g, 0 < a g) ∧
      ∀ g : G, ∀ q : Nat.Primes, ((g q).det : ℚ_[q]) =
        (a g : ℚ_[q]) * (u g q : ℤ_[q]) := by
  choose a ha u h using fun g : G =>
    idele_split (fun q => (g q).det) g.eventually_norm_det
  have ho : a 1 = 1 ∧ u 1 = 1 :=
    idele_unique (ha 1) one_pos fun q => by rw [← h]; simp
  have hm (g l) : a (g*l) = a g * a l ∧ u (g*l) = u g * u l := by
    refine idele_unique (ha _) (mul_pos (ha _) (ha _)) fun q => ?_
    rw [← h, mul_apply, map_mul, Units.val_mul, h, h, mul_mul_mul_comm]
    simp
  exact ⟨⟨⟨a,ho.1⟩, fun g l => (hm g l).1⟩,
    ⟨⟨u,ho.2⟩, fun g l => (hm g l).2⟩, ha, h⟩

/-- Positive rational part of determinant. -/
def detRat : G →* ℚ := exists_det.choose

/-- Profinite unit part of determinant. -/
def detUnit : G →* Uhat := exists_det.choose_spec.choose

lemma detRat_pos (g : G) : 0 < g.detRat :=
  exists_det.choose_spec.choose_spec.1 g

lemma det_local (g : G) (q : Nat.Primes) :
    ((g q).det : ℚ_[q]) = (g.detRat : ℚ_[q]) * (g.detUnit q : ℤ_[q]) :=
  exists_det.choose_spec.choose_spec.2 g q

lemma norm_det_local (g : G) (q : Nat.Primes) :
    ‖((g q).det : ℚ_[q])‖ = ‖(g.detRat : ℚ_[q])‖ := by
  rw [det_local, norm_mul, norm_local_unit, mul_one]

lemma detRat_eq {g : G} {a : ℚ} (ha : 0 < a)
    (h : ∀ q : Nat.Primes, ‖((g q).det : ℚ_[q])‖ = ‖(a : ℚ_[q])‖) : g.detRat = a :=
  eq_of_norm_eq g.detRat_pos ha fun q => by rw [← norm_det_local, h]

lemma detUnit_eq {g : G} {v : ℤ_[q]ˣ}
    (h : ((g q).det : ℚ_[q]) = (g.detRat : ℚ_[q]) * (v : ℤ_[q])) :
    g.detUnit q = v := by
  rw [det_local] at h
  exact Units.ext (PadicInt.ext (mul_left_cancel₀ (by exact_mod_cast g.detRat_pos.ne') h))

@[simp] lemma detRat_rat (s : GQ) : (ratG s).detRat = s.det :=
  detRat_eq s.det_pos fun _ => by rw [ratG_apply, det_ratAt]

@[simp] lemma detUnit_rat (s : GQ) : (ratG s).detUnit = 1 :=
  funext fun _ => detUnit_eq (by simp)

@[simp] lemma detRat_include (k : Khat) : (includeG k).detRat = 1 :=
  detRat_eq one_pos fun _ => by simp

@[simp] lemma detUnit_include (k : Khat) : (includeG k).detUnit = k.det :=
  funext fun _ => detUnit_eq (by simp)

lemma detRat_mem {L : Level} {g : G} (h : g ∈ L.sub) : g.detRat = 1 := by
  obtain ⟨_, rfl⟩ := L.le_range h
  exact detRat_include _

lemma detRat_here (g : GL2 ℚ_[q]) :
    (here q g).detRat = ((q : ℕ) : ℚ) ^ (g.det : ℚ_[q]).valuation := by
  refine detRat_eq (zpow_pos (by exact_mod_cast q.property.pos) _) fun r => ?_
  rw [Rat.cast_zpow, Rat.cast_natCast, norm_zpow]
  by_cases h : r = q
  · subst r
    rw [here_self, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation g.det.ne_zero,
        zpow_neg, inv_zpow]
  · simp [h, norm_prime_other h]

lemma det_one (g : G) :
    (∀ q, (g q).det = 1) ↔ g.detRat = 1 ∧ g.detUnit = 1 := by
  constructor
  · intro h
    exact idele_unique g.detRat_pos one_pos fun q => by rw [← det_local, h]; simp
  · rintro ⟨hr, hu⟩ q
    ext
    rw [det_local, hr, hu]
    simp

/-! ## Approximation -/

/-- Modulo any level, any two elements of the same unit determinant are
rational translates. -/
theorem approx_of_detUnit (L : Level) {g h : G} (hd : g.detUnit = h.detUnit) :
    ∃ s : GQ, (ratG s * h)⁻¹ * g ∈ L.sub := by
  obtain ⟨K, hK⟩ := L.shrink_sub h
  let f := g*h⁻¹
  let t := GQ.diag f.detRat 1 (mul_pos f.detRat_pos one_pos)
  have ht : t.det = f.detRat := by simp [t]
  have hu : f.detUnit = 1 := by simp [f, hd]
  have hf : ∀ q, (((ratG t)⁻¹ * f) q).det = 1 := by
    rw [det_one]
    simp [hu, ht, f.detRat_pos.ne']
  obtain ⟨s, _, hs⟩ := strong_approx K _ hf
  exact ⟨t*s, by simpa [f, mul_assoc] using hK _ hs⟩

end G

namespace Level

/-- Image of determinant. -/
@[expose] def det (L : Level) : Subgroup Uhat := L.sub.map G.detUnit

lemma det_eq (L : Level) : L.det = L.compact.map Khat.det := by
  rw [det, ← map_compact, Subgroup.map_map,
    show G.detUnit.comp includeG = Khat.det from MonoidHom.ext G.detUnit_include]

lemma det_mono : Monotone det :=
  fun _ _ h => Subgroup.map_mono (sub_mono h)

@[simp] lemma det_kZero (N : ℕ) : (kZero N).det = ⊤ := by
  rw [det_eq]
  exact top_unique (fun u _ => ⟨Khat.diag u 1, diag_mem_kZero _ _ _, by simp⟩)

@[simp] lemma det_top : (⊤ : Level).det = ⊤ :=
  top_unique (by simpa using det_mono (le_top (a := kZero 1)))

lemma det_principal (N : ℕ) [NeZero N] :
    (principal N).det = (Uhat.reduce N).ker := by
  rw [det_eq]
  ext u
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← Khat.det_reduce, (mem_principal _).mp hk, map_one]
  · intro h
    exact ⟨Khat.diag u 1, by simp [mem_principal, h], by simp⟩

instance (L : Level) : L.det.FiniteIndex := by
  obtain ⟨N, hN, h⟩ := L.exists_principal_le
  have : NeZero N := ⟨hN⟩
  have h' := det_mono h
  rw [det_principal] at h'
  exact Subgroup.finiteIndex_of_le h'

end Level

namespace G

lemma double_coset (L : Level) (g h : G) :
    (∃ s : GQ, (ratG s * h)⁻¹ * g ∈ L.sub) ↔ h.detUnit⁻¹ * g.detUnit ∈ L.det := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, hs, by simp⟩
  · rintro ⟨k, hk, he⟩
    obtain ⟨s, hs⟩ := approx_of_detUnit L
      (show g.detUnit = (h * k).detUnit by simp [he])
    rw [← mul_assoc, mul_inv_rev, mul_assoc] at hs
    exact ⟨s, (L.sub.mul_mem_cancel_left (L.sub.inv_mem hk)).mp hs⟩

lemma exists_rat_level_iff (L : Level) (g : G) :
    (∃ s : GQ, ∃ k ∈ L.compact, ratG s * includeG k = g) ↔ g.detUnit ∈ L.det := by
  simpa [← L.map_compact, Subgroup.mem_map, eq_inv_mul_iff_mul_eq] using double_coset L g 1

lemma exists_rat_level {L : Level} (hd : L.det = ⊤) (g : G) :
    ∃ s : GQ, ∃ k ∈ L.compact, ratG s * includeG k = g :=
  (exists_rat_level_iff L g).mpr (by simp [hd])

theorem exists_rat_integral (g : G) :
    ∃ s : GQ, ∃ k, ratG s * includeG k = g := by
  simpa using g.exists_rat_level Level.det_top

theorem exists_rat_kZero (N : ℕ) (g : G) :
    ∃ s : GQ, ∃ k ∈ (Level.kZero N).compact, ratG s * includeG k = g :=
  g.exists_rat_level (Level.det_kZero N)

lemma center_split {g : G} (hg : g ∈ Subgroup.center G) :
    ∃ a : ℚˣ, ∃ u : Uhat,
      ratG (GQ.scalar a) * includeG (Khat.scalar u) = g := by
  simp only [mem_center, GL2.center_eq_range_scalar, MonoidHom.mem_range] at hg
  choose x hx using hg
  have hx' : ∀ᶠ q : Nat.Primes in cofinite, ‖(x q : ℚ_[q])‖ = 1 := by
    filter_upwards [g.eventually_norm_det] with q h
    rw [← hx, GL2.det_scalar, Units.val_pow_eq_pow_val, norm_pow] at h
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (x q : ℚ_[q])])
  obtain ⟨a, ha, u, he⟩ := idele_split x hx'
  refine ⟨Units.mk0 a ha.ne', u, G.ext fun q => ?_⟩
  rw [mul_apply, ratG_apply, ratAt_scalar, includeG_apply, Khat.scalar_apply,
      includeK_scalar, ← map_mul, ← hx]
  exact congrArg GL2.scalar (Units.ext (he q).symm)

/-! ## Constructing functions on G -/

variable {A : Sort*} {L : Level}

/-- Define f(r*k) given r and k. No compatibility required until rewrite.
Works for L having surjective determinant, e.g. maximal compact and K₀(N).
Only values of f on the level matter.
-/
def extend (hd : L.det = ⊤) (f : GQ → Khat → A) (g : G) : A :=
  f (g.exists_rat_level hd).choose (g.exists_rat_level hd).choose_spec.choose

lemma extend_apply (hd : L.det = ⊤) {f : GQ → Khat → A}
    (hf : ∀ r, ∀ k ∈ L.compact, ∀ γ ∈ L.gamma,
      f (r * GQ.int γ) k = f r (Khat.int γ * k))
    (r : GQ) {k : Khat} (hk : k ∈ L.compact) :
    extend hd f (ratG r * includeG k) = f r k := by
  suffices ∀ s, ∀ l ∈ L.compact, ratG s * includeG l = ratG r * includeG k →
      f s l = f r k from
    this _ _ ((exists_rat_level hd _).choose_spec.choose_spec.1)
      ((exists_rat_level hd _).choose_spec.choose_spec.2)
  intro s l hl h
  obtain ⟨γ, rfl, rfl⟩ := (rat_mul_eq ..).mp h
  exact (hf _ _ hk _ ((L.compact.mul_mem_cancel_right hk).mp hl)).symm

lemma extend_top_apply {f : GQ → Khat → A}
    (hf : ∀ r k γ, f (r * GQ.int γ) k = f r (Khat.int γ * k))
    (r : GQ) (k : Khat) :
    extend Level.det_top f (ratG r * includeG k) = f r k :=
  extend_apply _ (fun _ _ _ _ _ => hf _ _ _) _ (by simp)

variable {X : Type*} [MulAction GQ X]

/-- Extend covariant functions. -/
lemma exists_extend_covariant (hd : L.det = ⊤) (f : Khat → X)
    (hf : ∀ γ ∈ L.gamma, ∀ k ∈ L.compact,
      f (Khat.int γ * k) = GQ.int γ • f k) :
    ∃ F : G → X,
      (∀ k ∈ L.compact, F (includeG k) = f k) ∧
      (∀ r g, F (ratG r * g) = r • F g) := by
  let F := extend hd fun r k => r • f k
  have hF (r) {k} (hk : k ∈ L.compact) :
      F (ratG r * includeG k) = r • f k :=
    extend_apply hd (fun r k hk γ hγ => by rw [hf γ hγ k hk, mul_smul]) r hk
  refine ⟨F, (fun _ hk => by simpa using hF 1 hk), fun r g => ?_⟩
  obtain ⟨s, k, hk, rfl⟩ := g.exists_rat_level hd
  rw [← mul_assoc, ← map_mul, hF _ hk, hF _ hk, mul_smul]

lemma exists_extend_fixed (hd : L.det = ⊤) (x : X)
    (hx : ∀ γ ∈ L.gamma, GQ.int γ • x = x) :
    ∃ F : G → X,
      F 1 = x ∧
      (∀ r g, F (ratG r * g) = r • F g) ∧
      (∀ g, ∀ h ∈ L.sub, F (g * h) = F g) := by
  obtain ⟨F, hF, hr⟩ := exists_extend_covariant hd (fun _ => x)
    (fun γ hγ _ _ => (hx γ hγ).symm)
  refine ⟨F, by simpa using hF 1 (L.compact.one_mem), hr, fun g h hh => ?_⟩
  obtain ⟨s, k, hk, rfl⟩ := g.exists_rat_level hd
  obtain ⟨l, rfl⟩ := L.le_range hh
  rw [mul_assoc, ← map_mul, hr, hr, hF k hk, hF _ (L.compact.mul_mem hk hh)]

end G

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
