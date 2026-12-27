module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Station

/-!
# Unit prefixes as finite quotients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent

open Hub Cyc Filter Topology
open PowerSeries hiding C

variable {p : Nat.Primes} {H : Level p} {m d n : ℕ} {C D : Column p}
  {σ τ : J p}

lemma eventually_act (C : Column p) (σ : J p) (x : C.F) :
    ∀ᶠ τ in 𝓝 σ, τ • x = σ • x := by
  obtain ⟨U,h⟩ := C.smooth x
  have c : Tendsto (fun τ => σ⁻¹*τ) (𝓝 σ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := σ⁻¹)).mul (tendsto_id (α := J p) (x := 𝓝 σ))
  filter_upwards [c.eventually (show ∀ᶠ τ in 𝓝 (1 : J p), τ ∈ U from U.mem_nhds_one)]
    with τ hτ
  rw [← mul_inv_cancel_left σ τ, mul_smul, h _ hτ]

lemma continuous_act (C : Column p) (x : C.F) : Continuous (fun σ : J p => σ • x) :=
  continuous_iff_continuousAt.mpr fun σ =>
    tendsto_const_nhds.congr' ((eventually_act C σ x).mono fun _ h => h.symm)

namespace Station
variable (A : Station C H m)

def marker (n : ℕ) := coeff n A.spool.f

/-- Cut after n. -/
def K (n : ℕ) : Level p :=
  H ⊓ ⟨MulAction.stabilizer (J p) (A.marker n), by
    obtain ⟨U,h⟩ := C.smooth (A.marker n)
    exact Subgroup.isOpen_of_mem_nhds _ (mem_of_superset U.mem_nhds_one h)⟩

lemma le (n) : A.K n ≤ H := inf_le_left

lemma fixed (n) : A.marker n ∈ C.layer (A.K n) := fun _ h => h.2

lemma mem_K (hσ : σ ∈ H) : σ ∈ A.K n ↔ ‖A.χ σ - 1‖ < ρ H ^ n := by
  rw [← A.radius, ← A.spool.marker_test A.pos A.small A.nz (A.fix hσ) (A.read hσ)]
  exact and_iff_right hσ

lemma anti : Antitone A.K := by
  intro n k h σ hk
  have hσ := A.le _ hk
  exact (A.mem_K hσ).mpr (((A.mem_K hσ).mp hk).trans_le
    (pow_le_pow_of_le_one (ρ_pos H).le (ρ_lt_one H).le h))

lemma osculates (hσ : σ ∈ H) (hτ : τ ∈ H) :
    σ⁻¹*τ ∈ A.K n ↔ ‖A.χ τ - A.χ σ‖ < ρ H ^ n := by
  rw [A.dist_cyclic hσ hτ, A.mem_K (mul_mem (inv_mem hσ) hτ)]

lemma continuous : ContinuousOn A.χ H := by
  intro σ hσ
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_nhdsWithin_iff.mpr ?_
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (ρ_lt_one H)
  have c : Tendsto (fun τ => σ⁻¹*τ) (𝓝 σ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := σ⁻¹)).mul (tendsto_id (x := 𝓝 σ))
  have : ∀ᶠ τ in 𝓝 σ, σ⁻¹*τ ∈ A.K n := c (A.K n).mem_nhds_one
  filter_upwards [this] with τ ht hτ
  rw [dist_eq_norm]
  exact ((A.osculates hσ hτ).mp ht).trans hn

lemma mass (n) : ‖A.marker n‖ ^ slots p m n = ρ H := by
  rw [← A.radius]
  exact A.spool.mass A.pos A.small A.nz n

private lemma index_ge (n) : slots p m n ≤ rel H (A.K n) := by
  by_contra! hn
  have h := C.le_radius (A.fixed n) (A.spool.small A.pos A.small A.nz n)
  apply (pow_le_pow_left₀ (norm_nonneg _) h (slots p m n)).not_gt
  rw [A.mass, ρ_eq_pow (A.le n)]
  exact pow_lt_pow_right_of_lt_one₀ (ρ_pos _) (ρ_lt_one _) hn

abbrev Digit (C : Column p) (m : ℕ) := {x : C.F // x ^ digit p m = x}

include A in
lemma finite : Finite (Digit C m) :=
  (Nat.card_pos_iff.mp (show 0 < Nat.card (Digit C m) by
    rw [show Nat.card (Digit C m) = digit p m from C.card_roots A.pos]
    exact zero_lt_one.trans (digit_large p A.pos))).2

private lemma card_punctured {α : Type} [Finite α] (x : α) :
    Nat.card {y // y ≠ x} = Nat.card α - 1 := by
  classical
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun y => y = x), Fintype.card_subtype_eq]

private lemma prefixes (n) : rel H (A.K n) = slots p m n ∧
    ∀ a : PowerSeries C.F, wind p m a = a → constantCoeff a ≠ 0 →
    ∃ σ ∈ H, ∀ j ≤ n, coeff j (A.ticket σ) = coeff j a := by
  let d := rel H (A.K n)
  obtain ⟨r,_,_,hr,-,pair,-⟩ := tiles H (A.K n) d (rel_pos ..) rfl (one_mem H)
  have := A.finite
  let z : Digit C m := ⟨0, zero_pow (zero_lt_one.trans (digit_large p A.pos)).ne'⟩
  let B := {x : Digit C m // x ≠ z} × (Fin n → Digit C m)
  have hcard : Nat.card B = slots p m n := by
    rw [Nat.card_prod, card_punctured, Nat.card_fun, Nat.card_fin,
      show Nat.card (Digit C m) = digit p m from C.card_roots A.pos]
    rfl
  let code (a : PowerSeries C.F) (h : wind p m a = a) (h0 : constantCoeff a ≠ 0) : B :=
    (⟨⟨coeff 0 a, fixed_digits h _⟩, fun e =>
        h0 (by rw [← coeff_zero_eq_constantCoeff]; exact congrArg Subtype.val e)⟩,
     fun j => ⟨coeff (j.val + 1) a, fixed_digits h _⟩)
  have decode {a b ha hb h0 k0} (e : code a ha h0 = code b hb k0) :
      ∀ j ≤ n, coeff j a = coeff j b := by
    rintro (_|j) hj
    · exact congrArg (fun x => x.1.val.val) e
    · exact congrArg (fun x => (x.2 ⟨j,hj⟩).val) e
  let map (i : Fin d) := code _ (A.ticket_finite (hr i)) (A.spool.ticket_cc _)
  have inj : Function.Injective map := by
    intro i j e
    refine pair _ _ ((A.osculates (hr i) (hr j)).mpr ?_)
    rw [← A.radius]
    exact read_close (A.read (hr j)) (A.read (hr i)) A.nz
      (@decode _ _ (A.ticket_finite (hr j)) (A.ticket_finite (hr i))
        (A.spool.ticket_cc _) (A.spool.ticket_cc _) e.symm)
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin, hcard] at le
  have eq : d = slots p m n := le.antisymm (A.index_ge _)
  let eqv : B ≃ Fin d := (Finite.equivFin B).trans (finCongr (hcard.trans eq.symm))
  have onto := (Finite.injective_iff_surjective_of_equiv eqv.symm).mp inj
  refine ⟨eq, fun a ha h0 => ?_⟩
  obtain ⟨i,e⟩ := onto (code a ha h0)
  exact ⟨_,hr i,@decode _ _ (A.ticket_finite (hr i)) ha (A.spool.ticket_cc _) h0 e⟩

lemma marker_radius (n) : ‖A.marker n‖ = ρ (A.K n) := by
  apply (pow_left_inj₀ (norm_nonneg _) (ρ_pos _).le (slots_pos p A.pos n).ne').mp
  rw [A.mass, ρ_eq_pow (A.le n), (A.prefixes n).1]

theorem surjective {x} (hx : x ∈ C.fixed H m) (hn : ‖x‖ = 1) :
    ∃ σ ∈ H, A.χ σ = x := by
  obtain ⟨a,ha,hr⟩ := A.expand hx hn.le
  have h0 := (read_unit A.pos ha hr).mp hn
  have e := (H.isClosed.isCompact.image_of_continuousOn A.continuous).isClosed.closure_eq
  change x ∈ A.χ '' (H : Set (J p))
  rw [← e]
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he A.small
  obtain ⟨σ,hσ,hs⟩ := (A.prefixes n).2 a ha h0
  refine ⟨_, ⟨σ,hσ,rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (read_close (A.read hσ) hr A.nz hs).trans hn

/-- The displacement ratio of the initial marker sees the residue unit. -/
lemma tame_ratio (σ : J p) :
    σ • A.marker 0 = constantCoeff (A.ticket σ) * A.marker 0 := by
  rw [marker, coeff_zero_eq_constantCoeff]
  change act C σ _ = _
  rw [← map_cc, A.spool.ticket_spec, map_mul]
  rfl

lemma tame_surj (x : Digit C m) (hx : x.val ≠ 0) :
    ∃ σ ∈ H, σ • A.marker 0 = x.val * A.marker 0 := by
  have h : wind p m (PowerSeries.C x.val) = PowerSeries.C x.val := by
    rw [wind, map_C, tau_apply, x.property]
  obtain ⟨σ,hσ,hs⟩ := (A.prefixes 0).2 _ h (by simpa)
  refine ⟨σ,hσ,?_⟩
  rw [A.tame_ratio, ← coeff_zero_eq_constantCoeff, hs 0 le_rfl]
  simp

lemma kernel (hσ : σ ∈ H) :
    A.χ σ = 1 ↔ ∀ n, σ ∈ A.K n := by
  simp_rw [A.mem_K hσ]
  constructor
  · intro e n
    rw [e, sub_self, norm_zero]
    exact pow_pos (ρ_pos _) _
  intro h
  by_contra hn
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (ρ_lt_one H)
  exact hn.not_ge (h n).le

lemma split (hσ : σ ∈ H) :
    (A.χ σ = 1 ∧ A.ticket σ = 1) ∨
    ∃ d, ‖A.χ σ - 1‖ = ρ H ^ d ∧ Start (A.ticket σ - 1) d := by
  rw [← A.radius]
  exact A.spool.ticket_split A.pos (A.fix hσ) (A.read hσ)

lemma silence (hσ : σ ∈ H) (e : A.χ σ = 1) : A.ticket σ = 1 := by
  rcases A.split hσ with h|⟨d,hd,-⟩
  · exact h.2
  rw [e, sub_self, norm_zero] at hd
  exact False.elim ((pow_pos (ρ_pos H) d).ne hd)

theorem lower (hσ : σ ∈ H) (hd : ‖A.χ σ - 1‖ = ρ H ^ d) (hn : d ≤ n) :
    C.Lower (A.K n) σ (digit p m ^ d - 1) := by
  rcases A.split hσ with h|⟨k,hk,hs⟩
  · rw [h.1, sub_self, norm_zero] at hd
    exact False.elim ((pow_pos (ρ_pos H) d).ne hd)
  have anti : StrictAnti (fun n : ℕ => ρ H ^ n) :=
    fun _ _ => pow_lt_pow_right_of_lt_one₀ (ρ_pos H) (ρ_lt_one H)
  obtain rfl : d = k := anti.injective (hd.symm.trans hk)
  refine ⟨_, A.fixed n, A.marker_radius n, ?_⟩
  rw [Nat.sub_add_cancel (pow_pos (zero_lt_one.trans (digit_large p A.pos)) d),
    ← A.marker_radius n]
  exact A.spool.marker_turn A.pos A.small A.nz (A.fix hσ) hs hn

lemma lift_depth (hσ : σ ∈ H) (hd : ‖A.χ σ - 1‖ = ρ H ^ d)
    (hτ : τ ∈ A.K d) :
    ‖A.χ (σ * τ) - 1‖ = ρ H ^ d := by
  rw [← hd]
  refine norm_absorb ?_
  rw [sub_sub_sub_cancel_right, hd, ← A.osculates hσ (mul_mem hσ (A.le _ hτ)),
    inv_mul_cancel_left]
  exact hτ

lemma shutter (n) : Shutter H (adj (anchor p ^ m)) (A.K n) where
  le := A.le _
  abel a ha b hb := by
    apply (A.kernel (div_mem (mul_mem ha hb) (mul_mem hb ha))).mp _ n
    rw [A.div (mul_mem ha hb) (mul_mem hb ha), div_eq_one_iff_eq (A.ne (mul_mem hb ha)),
      A.mul ha hb, A.mul hb ha, mul_comm]
  stable a ha := by
    have hh := A.central.stable.mem.mpr ha
    apply (A.kernel (div_mem hh ha)).mp _ n
    rw [A.div hh ha, A.invariant ha, div_self (A.ne ha)]

lemma vanishes (hσ : σ ∈ H) (he : A.χ σ = 1)
    {ψ : J p → ZMod p} (hp : Psi H ψ)
    (hi : ∀ τ ∈ H, ψ (adj (anchor p ^ m) τ) = ψ τ) : ψ σ = 0 := by
  refine Column.vanish A.central.stable A.here A.radius hσ ?_ hp hi
  rintro (_|n) hn
  · exact (hn (dvd_zero _)).elim
  exact A.spool.lang_solution A.nz (A.silence hσ he) n

end Station

lemma Shutter.under {K : Level p} {α : J p → J p} (h : Shutter H α K) : Under H K :=
  ⟨h.le,norm_rel h.abel⟩

/-! ## Tame capture, cofinality and depth matching -/

variable {U : Level p}
variable {x y : C.F}

def ratio (σ : J p) (x : C.F) := (σ • x) / x

lemma ratio_norm (σ : J p) (hx : x ≠ 0) : ‖ratio σ x‖ = 1 := by
  rw [ratio, norm_div, C.norm_act, div_self (norm_ne_zero_iff.mpr hx)]

lemma ratio_close (σ : J p) (he : ‖x‖ = ‖y‖) (hy : y ≠ 0) :
    ‖ratio σ x - ratio σ y‖ < 1 := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hy)
  have hn : ‖x/y‖ ≤ 1 := by rw [norm_div, he]; exact div_self_le_one _
  calc
    _ = ‖σ • (x/y) - x/y‖ := by
      rw [← mul_div_cancel_right₀ (‖ratio σ x - ratio σ y‖) (norm_ne_zero_iff.mpr hx)]
      rw [← norm_mul, ratio, ratio, sub_mul, div_mul_cancel₀ _ hx, mul_comm _ x]
      have hy' : σ • y ≠ 0 := by rwa [← norm_ne_zero_iff, C.norm_act, norm_ne_zero_iff]
      have e : σ • x - x * (σ • y / y) = (σ • (x/y) - x/y) * (σ • y) := by
        rw [← act_apply C σ (x/y), map_div₀, act_apply, act_apply, sub_mul, div_mul_cancel₀ _ hy']
        ring
      rw [e, norm_mul, C.norm_act, ← he, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]
    _ < 1 := (act_quiet C σ).small hn

lemma congr_pow (hx : ‖x‖ = 1) (h : ‖x-y‖ < 1) (n : ℕ) : ‖x^n - y^n‖ < 1 := by
  have hy : ‖y‖ = 1 := (norm_absorb (by rwa [norm_sub_rev, hx])).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine sub_triangle (z := x^n*y) ?_ ?_
    · rwa [← mul_sub, norm_mul, norm_pow, hx, one_pow, one_mul]
    · rwa [norm_sub_rev, ← sub_mul, norm_mul, hy, mul_one]

lemma same_move (h : Under H U) (hy : y ∈ C.layer U) (hτ : τ ∈ H) (he : σ / τ ∈ U) :
    σ • y = τ • y := by
  rw [← div_mul_cancel σ τ, mul_smul]
  exact C.smul_mem_layer (h.stable hτ) hy _ he

namespace Station

private lemma residue_ratio (w : Shutter H (adj (anchor p ^ m)) U)
    (hx : x ∈ C.layer U) (hne : x ≠ 0) (hσ : σ ∈ H) :
    ∃ v : Digit C m, ‖ratio σ x - v.val‖ < 1 := by
  let r := ratio σ x
  obtain ⟨a,ha⟩ := C.residue (ratio_norm σ hne).le
  have e : ‖(C.S ^ m) r - r‖ < 1 := by
    let σ' := adj (anchor p ^ m) σ
    have rs : (C.S ^ m) r = ratio σ' ((C.S ^ m) x) := by
      unfold r ratio σ'
      rw [map_div₀, C.S_pow_smul]
    have r' : ratio σ' x = r :=
      congrArg (· / x) (same_move w.under hx hσ (w.stable σ hσ))
    rw [rs, ← r']
    exact ratio_close _ (C.norm_S_pow _ _) hne
  have ad : a ^ digit p m = a := by
    apply C.residue_unique (x := r) _ ha
    rw [digit, ← C.norm_S_pow m, map_sub, map_pow, map_pow, C.S_pow_κ]
    exact sub_triangle e (by rwa [norm_sub_rev])
  exact ⟨⟨C.κ a, by rw [← map_pow, ad]⟩, ha⟩

variable (A : Station C H m)

private lemma wild_jump (w : Shutter H (adj (anchor p ^ m)) U) (le : U ≤ A.K 0)
    (hσ : σ ∈ A.K 0) : C.jump U σ < 1 := by
  obtain ⟨x,hx,xr⟩ := C.parameter U
  have xn : x ≠ 0 := norm_pos_iff.mp (xr.symm ▸ ρ_pos U)
  let y := A.marker 0
  have yr : ‖y‖ = ρ (A.K 0) := A.marker_radius 0
  have yn : y ≠ 0 := norm_pos_iff.mp (yr.symm ▸ ρ_pos _)
  let e := rel (A.K 0) U
  have mass : ‖x^e‖ = ‖y‖ := by rw [norm_pow, xr, yr, ρ_eq_pow le]
  let f (a : Digit C m) : Digit C m :=
    ⟨a.val^e, by rw [pow_right_comm, a.property]⟩
  -- Any inertia ratio b on y lifts to ratio v on x, with v^e = b.
  have lift (τ : J p) (hτ : τ ∈ H) (b : Digit C m) (hb : τ • y = b.val * y) :
      ∃ v : Digit C m, f v = b ∧ ‖ratio τ x - v.val‖ < 1 := by
    obtain ⟨v,hv⟩ := residue_ratio w hx xn hτ
    refine ⟨v, Subtype.ext ?_, hv⟩
    have h : ‖ratio τ (x^e) - (f v).val‖ < 1 := by
      rw [ratio, ← act_apply, map_pow, ← div_pow]
      exact congr_pow (ratio_norm τ xn) hv e
    have k := ratio_close τ mass yn
    have : ratio τ y = b.val := by rw [ratio, hb, mul_div_cancel_right₀ _ yn]
    rw [this, norm_sub_rev] at k
    rw [norm_sub_rev] at h
    by_contra hn
    refine (sub_triangle h k).ne (norm_one_of_digit (p := p) A.pos ?_ (sub_ne_zero.mpr hn))
    rw [← tau_apply, map_sub, tau_apply, tau_apply, b.property, (f v).property]
  have onto : Function.Surjective f := by
    intro b
    by_cases hb : b.val = 0
    · refine ⟨b,Subtype.ext (show b.val ^ e = b.val from ?_)⟩
      rw [hb, zero_pow (rel_pos _ _).ne']
    obtain ⟨τ,hτ,e⟩ := A.tame_surj b hb
    obtain ⟨v,hv,-⟩ := lift τ hτ b e
    exact ⟨v,hv⟩
  let one : Digit C m := ⟨1,one_pow _⟩
  obtain ⟨v,hv,h⟩ := lift σ (A.le 0 hσ) one (show σ • y = 1 * y by rw [one_mul]; exact hσ.2)
  have := A.finite
  obtain rfl : one = v := (Finite.injective_iff_surjective_of_equiv (Equiv.refl _)).mpr onto
    (by rw [hv]; exact Subtype.ext (one_pow _))
  change ‖σ • x / x - 1‖ < 1 at h
  rwa [div_sub_one xn, norm_div, Column.norm_act_sub hx xr, xr,
    mul_div_cancel_left₀ _ (ρ_pos _).ne'] at h

private lemma contract (st : Stable U σ.val) (hj : C.jump U σ < 1)
    (hx : x ∈ C.layer U) {r : ℝ} (hr : 0 < r) (hd : ‖σ • x - x‖ ≤ r) :
    ‖σ ^ (p : ℕ) • x - x‖ < r := by
  let d := σ • x - x
  have dm : d ∈ C.layer U := (C.layer U).sub_mem (C.smul_mem_layer st hx) hx
  have step (i : ℕ) : σ^i • d = σ^(i+1) • x - σ^i • x := by
    unfold d; rw [smul_sub, pow_succ, mul_smul]
  have e : ∑ i ∈ Finset.range p, (σ^i • d - d) = σ ^ (p : ℕ) • x - x := by
    simp_rw [Finset.sum_sub_distrib, step]
    rw [Finset.sum_range_sub (fun i => σ^i • x), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, sub_zero, pow_zero, one_smul]
  rw [← e]
  refine ultraSum hr (fun i _ => (Column.norm_act_sub_le dm _).trans_lt ?_)
  exact (mul_le_mul_of_nonneg_right hd (C.jump_nonneg ..)).trans_lt
    (mul_lt_of_lt_one_right hr ((C.jump_pow _ _ _).trans_lt hj))

theorem iris : Iris p H (adj (anchor p ^ m)) A.K where
  anti := A.anti
  shutter := A.shutter
  tight σ hσ h := (A.kernel hσ).mp (by
    have := (A.kernel (pow_mem hσ _)).mpr h
    apply (frobenius C.F p).injective
    rwa [map_one, frobenius_def, ← A.pow hσ])
  universal ψ add smooth inv σ h :=
    let hs := A.le _ (h 0)
    A.vanishes hs ((A.kernel hs).mpr h) ⟨fun h => add _ h _, smooth⟩ inv
  wild {U} w le {s} compact sub lift σ hσ := by
    have st {τ} (ht : τ ∈ s) := w.under.stable (A.le _ (sub ht))
    by_contra hn
    obtain ⟨x,hx,xr⟩ := C.parameter U
    let f (τ : J p) := ‖τ • x - x‖
    have hp : 0 < f σ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (Column.moves_parameter (st hσ) hn hx xr))
    have hc : Continuous f := ((continuous_act C x).sub continuous_const).norm
    obtain ⟨a,ha,max⟩ := compact.exists_isMaxOn ⟨σ,hσ⟩ hc.continuousOn
    obtain ⟨b,hb,h⟩ := lift a ha
    have := contract (st hb) (A.wild_jump w le (sub hb)) hx
      (hp.trans_le (max hσ)) (max hb)
    rw [same_move w.under hx (A.le _ (sub ha)) h] at this
    exact lt_irrefl (f a) this

/-! ### Matching across columns -/

variable (B : Station D H m)

private lemma kernel_other (hσ : σ ∈ H) (h : A.χ σ = 1) : B.χ σ = 1 := by
  refine (B.kernel hσ).mpr fun n => ?_
  obtain ⟨k,le⟩ := A.iris.cofinal B.iris n
  exact le ((A.kernel hσ).mp h k)

private lemma same_depth (h : C.Match D) (hσ : σ ∈ H)
    (hd : ‖A.χ σ - 1‖ = ρ H ^ d) (hn : ‖B.χ σ - 1‖ = ρ H ^ n) :
    d = n := by
  obtain ⟨i,hi⟩ := B.iris.cofinal A.iris d
  obtain ⟨j,hj⟩ := A.iris.cofinal B.iris (max n i)
  have l : C.Lower (B.K (max n i)) σ (digit p m ^ d - 1) := by
    refine Column.lower_of_lifts ((A.anti (le_max_right d j)).trans hj) (fun τ hτ => ?_)
    have ht := hi (B.anti (le_max_right ..) hτ)
    exact A.lower (mul_mem hσ (B.le _ hτ)) (A.lift_depth hσ hd ht) (le_max_left ..)
  have r := B.lower hσ hn (le_max_left n i)
  have l' := (h.all ((B.shutter _).under.stable hσ)).mp l
  have e := l'.unique r
  have hq := digit_large p A.pos
  apply (pow_right_strictMono₀ hq).injective
  have qd := pow_pos (zero_lt_one.trans hq) d
  have qn := pow_pos (zero_lt_one.trans hq) n
  change digit p m ^ d = digit p m ^ n
  omega

theorem same_size (h : C.Match D) (hσ : σ ∈ H) :
    ‖A.χ σ - 1‖ = ‖B.χ σ - 1‖ := by
  rcases A.split hσ with s|⟨d,hd,-⟩
  · simp [s.1, A.kernel_other B hσ s.1]
  rcases B.split hσ with s|⟨n,hn,-⟩
  · simp [s.1, B.kernel_other A hσ s.1]
  rw [hd, hn, A.same_depth B h hσ hd hn]

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
