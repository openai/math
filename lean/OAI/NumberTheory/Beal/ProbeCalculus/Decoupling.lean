module
public import OAI.NumberTheory.Beal.ProbeCalculus.Occurrence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

/-- Adversarial choice along a sequence of tails. -/
private theorem ray_uniform (s : ι → ℝ) (p : ι → ℝ → Prop)
    (h : ∀ t : ι → ℝ, s ≤ t → ∀ᶠ i in u, p i (t i)) :
    ∀ᶠ i in u, ∀ t, s i ≤ t → p i t := by
  have : ∀ i, ∃ t, s i ≤ t ∧ (p i t → ∀ t, s i ≤ t → p i t) := by
    intro i
    by_cases k : ∀ t, s i ≤ t → p i t
    · exact ⟨s i, le_rfl, fun _ => k⟩
    · push Not at k
      obtain ⟨t,hst,ht⟩ := k
      exact ⟨t,hst,fun h => (ht h).elim⟩
  choose t hst ht using this
  exact (h t hst).mono ht

private theorem ray_growth (g : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → 2 * g t ≤ g (t+t)) (hz : g 0 ≤ 0)
    {c : ℝ} (k : ∀ᶠ t in atTop, g t ≤ c)
    {t : ℝ} (ht : 0 ≤ t) : g t ≤ 0 := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hz
  by_contra! hg
  have hp : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn,hn'⟩ := (((hp.atTop_mul_const ht).eventually k).and
    ((hp.atTop_mul_const hg).eventually (eventually_gt_atTop c))).exists
  refine hn'.not_ge (le_trans ?_ hn)
  change 2^n * g t ≤ g (2^n * t)
  clear hn hn'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc, two_mul (2^n * t)]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (h _ (by positivity))

/-- Doubling argument on rays. Uniformize the inequality and bound
for the pointwise representative (allowing ε slack), so as to use
Archimedeanity. -/
theorem ray_bound {F : (ι → ℝ) → Asymptotic u}
    (rep : ∃ f : ι → ℝ → ℝ, ∀ t, F t = Asymptotic.mk u fun i => f i (t i))
    (mid : ∀ t, 0 ≤ t → F t + F t ≤ F 0 + F (t+t))
    (bd : ∃ c, ∀ᶠ t in atTop, F t ≤ c)
    {t} (ht : 0 ≤ t) : F t ≤ F 0 := by
  obtain ⟨f,hf⟩ := rep
  obtain ⟨c,hc⟩ := bd
  obtain ⟨c,rfl⟩ := Asymptotic.mk_surjective _ c
  obtain ⟨s,hs⟩ := eventually_atTop.1 hc
  simp only [hf, ← Asymptotic.mk_add, Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [
    ray_uniform 0 (fun i t => f i t + f i t ≤ f i 0 + f i (t+t) + ε)
      (fun t ht => mid t ht ε hε),
    ray_uniform s (fun i t => f i t ≤ c i + ε)
      (fun t ht => hs t ht ε hε)] with i h k
  change f i (t i) ≤ f i 0 + ε
  rw [← sub_nonpos]
  refine ray_growth (fun t => f i t - (f i 0 + ε))
    ?_ (by linarith) (c := c i - f i 0) ?_ (ht i)
  · intro t ht; linarith [h t ht]
  · filter_upwards [eventually_ge_atTop (s i)] with t ht; linarith [k t ht]

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [Costs]

theorem Ctx.price_mid (Γ₀ Γ₁ Γm : Ctx L C)
    (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide (1/2) (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price := by
  simp only [price,e₀,e₁,← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
  have k := Costs.cost_slide (Γm.A i) hi ⟨by norm_num, by norm_num⟩ h₀ h₁ hm
  linarith

omit [Costs] in
theorem slide_mid_shift {K : PriceModel} {X : Type} (b : Body K X) (s : Plane) :
    Body.Slide (1/2) b (b.shift (s+s)) (b.shift s) := by
  simpa [← two_smul ℝ, smul_smul] using (Body.Slide.refl (t := 1/2) b).shift 0 (s+s)

theorem Ctx.price_shift_double (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price + (Γ.shift s).price =
      Γ.price + (Γ.shift (s+s)).price := by
  rw [← shift_shift, price_shift (Γ.shift s), price_shift]
  simp only [shift_A]
  abel

/-! ### Saturation high up -/

omit [Costs] in
theorem exists_bound_temp (I : Sector) (S : Finset Plane) :
    ∃ t, ∀ r ∈ I, ∀ a ∈ S, temp r a ≤ t := by
  obtain ⟨t,ht⟩ := (isCompact_Icc (a := I.lo) (b := I.hi)).bddAbove_image
    (continuous_topTemp S).continuousOn
  exact ⟨t, fun r hr _ ha => (le_topTemp ha r).trans (ht ⟨r,hr,rfl⟩)⟩

theorem Raw.exists_high_var (P : Raw L X) (I : ι → Sector) :
    ∃ t : ι → ℝ, ∀ ⦃C : ι → Type⦄ [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, (∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) →
      Γ.At (fun i => up (t i)) x → Γ.Supplies P x := by
  obtain ⟨S,hS⟩ := Eventually.choice (weak P.valid).taps
  choose t ht using fun i => exists_bound_temp (I i) (S i)
  refine ⟨t, fun _ _ _ Γ x hx ha => Ctx.Occurs.supplies ⟨_, Γ.local_const P.B (fun _ => 0), ?_⟩⟩
  refine (Ctx.free_taps_of_at ha hx (T := S)
    (Eventually.of_forall fun i => by simpa using ht i)).mono ?_
  filter_upwards [hS] with i hi
  refine (Body.comap_mono hi _).trans ?_
  rw [Body.comap_taps]
  exact Body.taps_mono _ (by rfl) (fun _ _ e => Prod.ext e rfl)

theorem Raw.exists_high (P : Raw L X) (I : Sector) :
    ∃ t : ι → ℝ, ∀ ⦃C : ι → Type⦄ [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, Γ.Typed I x →
      Γ.At (fun i => up (t i)) x → Γ.Supplies P x :=
  P.exists_high_var (fun _ => I)

namespace Ctx

theorem at_shift_up (Γ : Ctx L C) (s : ι → ℝ) :
    ∀ᶠ t : ι → ℝ in atTop,
      (Γ.shift (fun i => up (t i))).At (fun i => up (s i)) (fun _ => id) := by
  obtain ⟨r,hr⟩ := Γ.exists_at
  filter_upwards [eventually_ge_atTop (s-r)] with t ht
  exact at_shift.mpr (hr.cool (Eventually.of_forall fun i _ => by
    simpa using sub_le_comm.mp (ht i)))

theorem supplies_shift_up (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    ∀ᶠ t : ι → ℝ in atTop, (Γ.shift (fun i => up (t i))).Supplies P x := by
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  filter_upwards [Γ.at_shift_up s] with t ht
  exact hs (Eventually.of_forall fun i => (hI i).post (x i)) (ht.map x)

/-! ### Decoupling

Translate upward the second of two independent contexts. We claim that
the increment on any value, involving both assignments, cannot increase.
-/

/-- Add a tap to bound the asymptote. -/
private theorem inc_prod_bdd (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i) :
    ∃ c, ∀ᶠ t : ι → ℝ in atTop,
      (Γ.prod (Δ.shift (fun i => up (t i)))).inc P z ≤ c := by
  obtain ⟨I,hI⟩ := env_i_exists (Γ.prod Δ).A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  let Γ' := Γ.more (fun i => Body.tap (L.lab i) (up (s i)) id)
  have h' : Γ'.At (fun i => up (s i)) (fun _ => id) :=
    at_body (Eventually.of_forall fun _ => by simp [Γ', add_assoc])
  refine ⟨Γ'.price - Γ.price, ?_⟩
  filter_upwards [Δ.at_shift_up s] with t ht
  let Δ' := Δ.shift (fun i => up (t i))
  have he : (Γ'.prod Δ').Supplies P z :=
    hs (Eventually.of_forall fun i => (hI i).post (z i))
      (((h'.ext (Γ'.prod_ext_left Δ')).pair
        (ht.ext (Γ'.prod_ext_right Δ'))).map z)
  have hm : ((Γ.prod Δ').att P z).price ≤ ((Γ'.prod Δ').att P z).price :=
    price_mono rfl (Eventually.of_forall fun _ =>
      add_le_add (Body.comap_mono (add_le_add (Body.comap_mono (Body.le_add ..) _) le_rfl) _) le_rfl)
  change (Γ.prod Δ').inc P z ≤ _
  rw [inc]
  refine (sub_le_sub (sub_le_sub hm le_rfl) le_rfl).trans ?_
  rw [← zero_add (Γ'.price - _), ← he.inc, inc, price_prod, price_prod]
  exact le_of_eq (by abel)

private theorem inc_prod_mid (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i) (s : ι → Plane) :
    (Γ.prod (Δ.shift s)).inc P z + (Γ.prod (Δ.shift s)).inc P z ≤
      (Γ.prod Δ).inc P z + (Γ.prod (Δ.shift (s+s))).inc P z := by
  simp only [inc, price_prod, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub
  · refine price_mid _ _ _ (by funext; simp) (by funext; simp) ?_
    exact Eventually.of_forall fun i =>
      (((Body.Slide.refl _).add ((slide_mid_shift _ (s i)).comap _)).comap _).add
        (Body.Slide.refl _)
  · exact le_of_eq (by
      rw [add_add_add_comm, ← price_shift_double]
      exact add_add_add_comm ..)

theorem inc_prod_shift_le (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i)
    {t : ι → ℝ} (ht : 0 ≤ t) :
    (Γ.prod (Δ.shift (fun i => up (t i)))).inc P z ≤ (Γ.prod Δ).inc P z := by
  let G (s : ι → ℝ) := Γ.prod (Δ.shift (fun i => up (s i)))
  have hz : G 0 = Γ.prod Δ := by simp [G, ← Pi.zero_def]
  rw [← hz]
  refine ray_bound (F := fun s => (G s).inc P z) ?_ ?_ (inc_prod_bdd Γ Δ P z) ht
  · let cost {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
        (Θ : Ctx L E) (i) := (Θ.b i).cost (Θ.A i)
    refine ⟨fun i r => cost ((G (fun _ => r)).att P z) i -
      cost (G (fun _ => r)) i - cost P.seed i, ?_⟩
    intro s
    rw [inc]
    unfold price
    rw [← Asymptotic.mk_sub, ← Asymptotic.mk_sub]
    rfl
  · intro s _
    rw [hz]
    simp only [G, Pi.add_apply, up_add]
    exact inc_prod_mid Γ Δ P z (fun i => up (s i))

theorem inc_nonneg (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    0 ≤ Γ.inc P x := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and (Γ.supplies_shift_up P x)).exists
  have h := Γ.inc_prod_shift_le Γ P (fun i p => x i p.2) ht
  rwa [inc_prod_right _ _ _ x, inc_prod_right _ _ _ x, k.inc] at h

theorem inc_le_inc_add (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (x : ∀ i, C i → X i) (y : ∀ i, D i → X i) :
    Γ.inc P x ≤ (Γ.prod Δ).inc P (fun i p => x i p.1 + y i p.2) := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and (Δ.supplies_shift_up P y)).exists
  refine le_trans ?_ (Γ.inc_prod_shift_le Δ P _ ht)
  rw [← inc_prod_left Γ (Δ.shift (fun i => up (t i))) P x]
  have e := (k.ext (Γ.prod_ext_right _)).inc_add (fun i p => x i p.1)
  rw [add_comm] at e
  exact le_of_eq e.symm

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
