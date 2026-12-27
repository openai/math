module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Main
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Identity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyLower

/-!
# Recovery of subfields

Both assertions; for the colored sequence, quantitative gap via
the packet lower bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel

open P1 Common Profile MeasureTheory Filter Finset

variable (k : Kernel)

def square := ∫ t, (k.f t)^2

lemma square_pos : 0 < k.square := by
  obtain ⟨x,hx⟩ : ∃ x, k.f x ≠ 0 := by
    by_contra! h
    have := k.theta_pos 0
    simp [theta,laplace,h] at this
  have hc : Continuous (fun x => (k.f x)^2) := k.smooth.continuous.pow 2
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (.intro isCompact_Icc fun t ht => by
      have h : k.f t = 0 := not_not.mp fun h => ht (abs_le.mp (k.support t h))
      simp [h])) (fun _ => sq_nonneg _) (pow_ne_zero _ hx)

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable (j : F →ₐ[ℚ] Qbar) (H : Subgroup Gal(F/ℚ))

lemma deficit (g : Gal(F/ℚ)) :
    k.echo j H 0 1 - k.echo j H 0 g =
      (k.probe j H 0 1 - k.probe j H 0 g).energy := by
  rw [echo, echo, pair, pair, Seam.toProfile_sub, Seam.toProfile_add, Seam.toProfile_add,
    BV.energy_sub (Seam.bv _) (Seam.bv _), energy_add, energy_add, cross_self,
    k.probe_energy j H 0 g]
  ring

lemma deficit_zero {g : Gal(F/ℚ)} (hg : g ∈ H) :
    k.echo j H 0 1 = k.echo j H 0 g := by
  have he : k.probe j H 0 1 = k.probe j H 0 g := by
    ext z
    classical
    simp only [probe_apply,raw]
    exact if_congr (by rw [inv_one, one_mul, H.mul_mem_cancel_left (H.inv_mem hg)]) rfl rfl
  rw [← sub_eq_zero, deficit, he, sub_self, Seam.toProfile_zero, energy_zero]

omit [IsGalois ℚ F] in
private lemma l2_single (g : Gal(F/ℚ)) :
    l2Sq (k.probe_signal H 0 g) = H.index * k.square := by
  classical
  rw [l2Sq_def_real, sum_coset H g _ (fun x hx => by simp [probe_signal, hx])]
  simp only [probe_signal, inv_mul_cancel_left, InvMemClass.coe_inv, Subgroup.inv_mem_iff,
    SetLike.coe_mem, ↓reduceIte, sub_zero, mul_pow, integral_const_mul,
    sum_const, card_univ, nsmul_eq_mul, square, ← Nat.card_eq_fintype_card]
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.card_pos.ne'),
    ← H.index_mul_card, Nat.cast_mul]
  ring

omit [IsGalois ℚ F] in
private lemma l2 {g : Gal(F/ℚ)} (hg : g ∉ H) :
    l2Sq (k.probe_signal H 0 1 - k.probe_signal H 0 g) = 2 * H.index * k.square := by
  rw [mul_assoc, two_mul]
  conv_rhs => lhs; rw [← l2_single k H 1]
  rw [← l2_single k H g, l2Sq_def_real, l2Sq_def_real, l2Sq_def_real,
    ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  by_cases hx : x ∈ H
  · have he : g⁻¹*x ∉ H := by simpa [H.mul_mem_cancel_right hx]
    simp [probe_signal,he]
  · simp [probe_signal,hx]

/-- Quantitative finite-data recovery gap, uniform packet constant
as in `spectralEnergy_lower`. -/
theorem deficit_lower {L : ℝ} (hL : 0 < L) :
    ∃ c > 0, ∀ (k : Kernel) (b : ℝ), Function.support k.f ⊆ Set.Icc b (b+L) →
      ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (j : F →ₐ[ℚ] Qbar) (H : Subgroup Gal(F/ℚ)) (g : Gal(F/ℚ)), g ∉ H →
      c * (2 * H.index * k.square) ≤ k.echo j H 0 1 - k.echo j H 0 g := by
  obtain ⟨c,hc,h⟩ := spectralEnergy_lower hL
  refine ⟨c,hc,fun k b hs F _ _ _ j H g hg => ?_⟩
  let f := k.probe_signal H 0 1 - k.probe_signal H 0 g
  have hm : (k.probe j H 0 1 - k.probe j H 0 g).Modulates j f := by
    intro z
    rw [Seam.toProfile_sub, bal_sub, k.modulates, k.modulates]
    rfl
  have hf (x) : Function.support (f x) ⊆ Set.Icc b (b+L) := by
    intro t ht
    apply hs
    intro h0
    exact ht (by simp [f,probe_signal,h0])
  rw [deficit, hm.energy, ← l2 k H hg]
  exact h F f
    ⟨fun x => .intro isCompact_Icc (fun t ht => not_not.mp (fun he => ht (hf x he))),
      (hm.bvSignal (Seam.bv _)).bv⟩ b hf

/-- The maximizers at a=0 are exactly H. -/
theorem mem_iff (g : Gal(F/ℚ)) :
    g ∈ H ↔ ∀ g', k.echo j H 0 g' ≤ k.echo j H 0 g := by
  constructor
  · intro hg g'
    rw [← k.deficit_zero j H hg, ← sub_nonneg, deficit]
    exact energy_nonneg _
  intro hm
  by_contra hg
  obtain ⟨c,hc,h⟩ := deficit_lower (show 0 < 1 + 2*|k.radius| by positivity)
  have hs : Function.support k.f ⊆ Set.Icc (-k.radius) (-k.radius+(1+2*|k.radius|)) := by
    intro t ht
    obtain ⟨ha,hb⟩ := abs_le.mp (k.support t ht)
    exact ⟨ha, by linarith [le_abs_self k.radius]⟩
  have hp : 0 < H.index := Nat.card_pos (α := Gal(F/ℚ) ⧸ H)
  have hq := k.square_pos
  exact (not_lt_of_ge (hm 1)) (sub_pos.mp (lt_of_lt_of_le (by positivity)
    (h k _ hs F j H g hg)))

theorem zero_list {J : Subgroup Gal(F/ℚ)}
    (h : ∀ g, k.echo j H 0 g = k.echo j J 0 g) : H = J := by
  ext g
  simp only [k.mem_iff j, h]

variable (e : Cycle Gal(F/ℚ))

/-- Each color progression determines the value at every time
(in particular zero), by the same averages. -/
lemma colored_echo {J : Subgroup Gal(F/ℚ)}
    (h : ∀ n : ℕ, 0 < n → k.echo j H (schedule n) (e.atN n) =
      k.echo j J (schedule n) (e.atN n))
    (g : Gal(F/ℚ)) (a : ℝ) : k.echo j H a g = k.echo j J a g := by
  obtain ⟨r,rfl⟩ := e.surjective g
  let d := Nat.card Gal(F/ℚ)
  have hd : 0 < d := Nat.card_pos
  have he : ∀ v, k.full j H (e r) v = k.full j J (e r) v := by
    refine k.full_eq j H hd (d+r) (fun n => ?_)
    rw [show d*n+(d+r) = d*(n+1)+r by ring, ← e.at_AP r (n+1)]
    exact h _ (by positivity)
  apply Complex.ofReal_injective
  apply (k.full_sum j H a (e r)).unique
  simp_rw [he]
  exact k.full_sum j J a (e r)

theorem colored {J : Subgroup Gal(F/ℚ)}
    (h : ∀ n : ℕ, 0 < n → k.echo j H (schedule n) (e.atN n) =
      k.echo j J (schedule n) (e.atN n)) : H = J :=
  k.zero_list j H (fun g => k.colored_echo j H e h g 0)

open _root_.CategoryTheory CategoryTheory Limits SharedCat Synthetic

variable {C : Type*} [Category* C] [Abelian C]
variable (L : LocalLen C) (R : ChDiagram (Divisor Bool) C) (c : ℝ)

def len (D : Divisor Bool) : ℝ := L.len ((R.obj D).homology 1) / c

lemma echo_length (h : (L.slotStat R).Agrees univ [] c) (hc : 0 < c)
    {a : ℝ} {g : Gal(F/ℚ)} {D : Divisor Bool} (hu : Uses D (k.pair j H a g)) :
    len L R c D = k.echo j H a g := by
  rw [len, hu.length h, mul_div_cancel_left₀ _ hc.ne']
  rfl

variable (M N : IntermediateField ℚ F)

/-- Normalized length in one choice of width-zero convention. -/
def reading (a : ℝ) (g : Gal(F/ℚ)) : ℝ :=
  len L R c (critical (-k.pair j M.fixingSubgroup a g))

/-- **Recovery of subfields**. Arithmetic equivalence on the identity color;
embedded equality on cycling colors; even the maximizers of the finite list
at time 0 yield the exact fixing subgroup. -/
theorem subfields (h : (L.slotStat R).Agrees univ [] c) (hc : 0 < c) :
    let V := k.reading j L R c
    let obs (f : ℕ → Gal(F/ℚ)) := ∀ n : ℕ, 0 < n →
      V M (schedule n) (f n) = V N (schedule n) (f n)
    (obs (fun _ => 1) ↔ Arithmetic.SameZeta M N) ∧
    (obs e.atN → M = N) ∧
    ∀ g, g ∈ M.fixingSubgroup ↔ ∀ g', V M 0 g' ≤ V M 0 g := by
  have he (M : IntermediateField ℚ F) (a : ℝ) (g : Gal(F/ℚ)) :
      k.reading j L R c M a g = k.echo j M.fixingSubgroup a g :=
    k.echo_length j _ L R c h hc ⟨critical_seam _, Or.inl (critical_width _)⟩
  simp only [he]
  refine ⟨identity_iff M N k j, fun hh => ?_, k.mem_iff j _⟩
  simpa only [IsGalois.fixedField_fixingSubgroup] using
    congrArg IntermediateField.fixedField (k.colored j _ e hh)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel
