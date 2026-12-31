module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Asymptotic estimates on fields

Chain and product calculus for gear paces, from dyadic estimates.
So for fields we can manipulate asymptotic sizes (big- and little-oh)
while tracking Sobolev orders. E.g. `Pace.bilin` is the Sobolev product
estimate in this form, with the second factor controlled in a
uniform-local sense. Use `T = true` for full-period bound, `T = false`
for uniform-local; `B = true` for big-oh, `B = false` for little-oh.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false
public section
noncomputable section
open scoped Accelerate FastAdditive

variable {d : ℕ} {T B : Bool} {s t : ℝ}

/-- Transfer criterion, like `Pace.map` but allowing a uniform positive loss. -/
theorem Pace.transfer {F G : Type} [Gear F] [Gear G] {T' : Bool}
    {k l : ℋ ℕ} {r u : ℋ ℝ} {f : ℋ F} {g : ℋ G}
    (h : Pace T B k s f r) {C : ℝ} (hc : 0 < C)
    (m : ∀ M : ℝ, 0 < M → Ev (Level T k s f (M*r)) → Ev (Level T' l t g (C*M*u))) :
    Pace T' B l t g u := /-impl-/ by
  cases B
  · intro N hn
    have hp := div_pos hn hc
    simpa only [mul_div_cancel₀ _ hc.ne'] using m _ hp (h _ hp)
  · obtain ⟨M, hm, hf⟩ := h
    exact ⟨_, mul_pos hc hm, m M hm hf⟩

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

section level

variable {k : ℕ} {f : X d → E} {r : ℝ}

theorem Level.atZero (h : Level T k s f r) : f 0 = 0 := /-impl-/ h.has.1

theorem Level.per (h : Level T k s f r) : DSS.Per k f := /-impl-/ h.has.2.per

theorem Level.dyadic (h : Level true k s f r) : DSS.Bd k s f r := /-impl-/
  ⟨h.1.2, h.2⟩

theorem Level.uniform (h : Level false k s f r) : DSS.Ub s f r := /-impl-/ h.2.2

theorem Level.of_dyadic (z : f 0 = 0) (h : DSS.Bd k s f r) : Level true k s f r := /-impl-/
  ⟨⟨z, h.1⟩, h.2⟩

theorem Level.of_uniform (z : f 0 = 0) (p : DSS.Per k f) (h : DSS.Ub s f r) :
    Level false k s f r := /-impl-/ ⟨⟨z, h.has p⟩, ⟨z, h⟩⟩

theorem Level.clm (h : Level T k s f r) (A : E →L[ℝ] F) :
    Level T k s (fun x => A (f x)) (‖A‖*r) := /-impl-/ by
  have z : A (f 0) = 0 := by rw [h.atZero, map_zero]
  cases T
  · exact of_uniform z (fun x => congrArg A (h.per x)) (h.uniform.clm A)
  · exact of_dyadic z (h.dyadic.clm A)

end level

variable {k : ℋ ℕ} {f : ℋ (X d → E)} {g : ℋ (X d → F)} {r u : ℋ ℝ}

theorem Pace.clm (h : Pace T B k s f r) (A : E →L[ℝ] F) :
    Pace T B k s (fun x => A (f x)) r := /-impl-/ by
  refine h.transfer (C := ‖A‖ + 1) (by positivity) ?_
  intro M _ hM
  evt [hM]
  rw [mul_assoc]
  exact (hM.clm A).mono (mul_le_mul_of_nonneg_right (by simp) hM.nonneg)

theorem Pace.rpd (h : Pace T B k s f r) (hc : Ev (COn 1 f {0}ᶜ)) (j : Fin d) :
    Pace T B k (s-1) (DSS.rpd j f) r := /-impl-/ by
  obtain ⟨C, pos, l⟩ : ∃ C > (0 : ℝ), ∀ ⦃k f r⦄, Level T k s (f : X d → E) r →
      COn 1 f {0}ᶜ → Level T k (s-1) (DSS.rpd j f) (C*r) := by
    cases T
    · obtain ⟨C, p, l⟩ := DSS.ub_rpd d E s
      exact ⟨C, p, fun _ _ _ h c =>
        .of_uniform (DSS.rpd_zero ..) (h.per.rpd c j) (l h.uniform c j)⟩
    · obtain ⟨C, p, l⟩ := DSS.bd_rpd d E s
      exact ⟨C, p, fun _ _ _ h c => .of_dyadic (DSS.rpd_zero ..) (l h.dyadic c j)⟩
  refine h.transfer pos ?_
  intro M _ hM
  evt [hc, hM]
  rw [mul_assoc]
  exact l hM hc

variable {a b : ℝ}

theorem Pace.bilin (h : Pace T B k a f r) (h' : UO k b g u)
    (P : E →L[ℝ] F →L[ℝ] G) (ha : s ≤ a) (hb : s ≤ b) (hab : 0 ≤ a+b)
    (hs : (d : ℝ)/2 < a+b-s) :
    Pace T B k s (fun x => P (f x) (g x)) (r*u) := /-impl-/ by
  obtain ⟨C, pos, l⟩ : ∃ C > (0 : ℝ), ∀ ⦃k f g r u⦄, Level T k a (f : X d → E) r →
      Level false k b (g : X d → F) u → Level T k s (fun x => P (f x) (g x)) (C*r*u) := by
    cases T
    · obtain ⟨C, p, l⟩ := DSS.ub_bilin d a b s ha hb hab hs P
      refine ⟨C, p, fun _ _ _ _ _ hf hg =>
        .of_uniform (by simp [hg.atZero]) ?_ (l hf.uniform hg.uniform)⟩
      exact fun x => by rw [hf.per x, hg.per x]
    · obtain ⟨C, p, l⟩ := DSS.bd_bilin d a b s ha hb hab hs P
      exact ⟨C, p, fun _ _ _ _ _ hf hg =>
        .of_dyadic (by simp [hg.atZero]) (l hf.dyadic hg.per hg.uniform)⟩
  obtain ⟨N, hn, hN⟩ := h'
  refine h.transfer (mul_pos pos hn) ?_
  intro M _ hM
  evt [hN, hM]
  rw [show C*N*M*(r*u) = C*(M*r)*(N*u) by ac_rfl]
  exact l hM hN

theorem Pace.multiplier (h : Pace T B k a f r) (h' : Bounded k b g)
    (P : E →L[ℝ] F →L[ℝ] G)
    (ha : s ≤ a) (hb : s ≤ b) (hab : 0 ≤ a+b) (hs : (d : ℝ)/2 < a+b-s) :
    Pace T B k s (fun x => P (f x) (g x)) r := /-impl-/
  (h.bilin h' P ha hb hab hs).rcongr (Ev.all (mul_one _))

variable {ι : Type}

theorem pace_field_sum {S : Finset ι} {z : ℋ (ι → X d → E)} (hr : Ev (0 ≤ r))
    (h : ∀ i ∈ S, Pace T B k s (z i) r) :
    Pace T B k s (fun x => ∑ i ∈ S, z i x) r := /-impl-/
  (pace_sum hr h).congr (Ev.all (by intro; ext; simp))

variable [Fintype ι]

theorem Pace.apply {z : ℋ (X d → ι → E)} (h : Pace T B k s z r) (i : ι) :
    Pace T B k s (fun x => z x i) r := /-impl-/ h.clm (.proj i)

theorem pace_pi {z : ℋ (ι → X d → E)} (hr : Ev (0 ≤ r))
    (h : ∀ i, Pace T B k s (z i) r) :
    Pace T B k s (fun x i => z i x) r := /-impl-/ by
  classical
  let A (i : ι) : E →L[ℝ] ι → E := ContinuousLinearMap.single ℝ (fun _ => E) i
  refine (pace_field_sum (S := Finset.univ) hr (fun i _ => (h i).clm (A i))).congr ?_
  evt []
  funext x i
  simp [A, Pi.single_apply]

theorem Pace.pair (h : Pace T B k s f r) (h' : Pace T B k s g r) :
    Pace T B k s (fun x => (f x, g x)) r := /-impl-/ by
  refine ((h.clm (.inl ℝ E F)).add (h'.clm (.inr ℝ E F))).congr ?_
  evt []
  funext x
  simp

variable {K : Set E} {P : E → F} {m : ℕ}

theorem Pace.compose_growth (h : UO k s f r) (hr : Ev (1 ≤ r)) (hs : 0 < s) (hm : s + 1 < m)
    (hK : IsCompact K) (hP : COn m P K) (hf : Ev (∀ x, x ≠ 0 → f x ∈ K))
    (gz : Ev (g 0 = 0)) (hg : Ev (∀ x, x ≠ 0 → g x = P (f x))) :
    UO k s g r := /-impl-/ by
  obtain ⟨N, hn, hN⟩ := h
  obtain ⟨C, hc, l⟩ := DSS.ub_post d s hs m hm hK hP
  refine ⟨C*(1+N), by positivity, ?_⟩
  evt [hN, gz, hg, hf, hr]
  refine .of_uniform gz ?_ ?_
  · intro x
    by_cases hx : x = 0
    · rw [hx, smul_zero]
    rw [hg _ (smul_ne_zero (by positivity) hx), hN.per x, hg x hx]
  · refine ((l hN.uniform hf).mono ?_).congr fun x hx => (hg x hx).symm
    rw [mul_assoc, add_mul, one_mul]
    gcongr

theorem Pace.compose (h : Bounded k s f) (hs : 0 < s) (hm : s + 1 < m)
    (hK : IsCompact K) (hP : COn m P K) (hf : Ev (∀ x, x ≠ 0 → f x ∈ K))
    (gz : Ev (g 0 = 0)) (hg : Ev (∀ x, x ≠ 0 → g x = P (f x))) :
    Bounded k s g := /-impl-/
  h.compose_growth (Ev.all le_rfl) hs hm hK hP hf gz hg

theorem Pace.post (h : Bounded k s f) (hs : 0 < s) (hm : s + 1 < m)
    (hK : IsCompact K) (hP : COn m P K) (hf : Ev (∀ x, x ≠ 0 → f x ∈ K)) (z : P 0 = 0) :
    Bounded k s (fun x => P (f x)) := /-impl-/
  h.compose hs hm hK hP hf (h.has.mono (by intro _ a; exact (congrArg P a.1).trans z))
    (Ev.all (fun _ _ => rfl))

theorem bounded_of_all_periods {z : X d → E} (per : ∀ n, DSS.Per n z)
    (hc : COn ⊤ z {0}ᶜ) (zero : z 0 = 0) :
    Bounded k s z := /-impl-/ by
  have hu := (DSS.has_of_smooth (per 1) hc s).bd.ub (by decide)
  refine ⟨max (DSS.hnorm 1 s z) 1, by positivity, ?_⟩
  evt []
  rw [mul_one]
  exact Level.of_uniform zero (per _) (hu.mono (le_max_left ..))

theorem Pace.mul_bound {p q : ℋ (X d → ℝ)} (h : Pace T B k a p r) (h' : Bounded k b q)
    (ha : s ≤ a) (hb : s ≤ b) (hab : 0 ≤ a+b) (hs : (d : ℝ)/2 < a+b-s) :
    Pace T B k s (fun x => p x * q x) r := /-impl-/
  h.multiplier h' (.lsmul ℝ ℝ) ha hb hab hs

theorem Pace.mul_bound' {p q : ℋ (X d → ℝ)} (h : Pace T B k a p r) (h' : Bounded k b q)
    (ha : s ≤ a) (hb : s ≤ b) (hab : 0 ≤ a+b) (hs : (d : ℝ)/2 < a+b-s) :
    Pace T B k s (fun x => q x * p x) r := /-impl-/
  h.multiplier h' (ContinuousLinearMap.lsmul ℝ ℝ).flip ha hb hab hs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
