module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Star
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

private lemma clear_eq (χ : Row K) (y : Fin 2 → 𝓞 K) :
    ((∑ i, (clearRow χ).num i * y i : 𝓞 K) : K) = (clearRow χ).d * ∑ i, χ i * y i := by
  simp [Cleared.eqn, mul_add, mul_assoc]

lemma tapped_conj (σ : Gal(K/ℚ)) {y : W.Val (fun _ => 𝓞 K)} {t : ℝ}
    (hy : W.HasTapMod c t 0 y) : W.HasTapMod c t 0 (σ • y) :=
  hy.map (fun _ => ⟨⟨fun a => σ • a, smul_zero _⟩, smul_add _⟩)

/-- The row `χ` applied to `y` realizes the specified profile after clearing denominators. -/
@[expose] def RealizesRow (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (χ : Row K)
    (y : Fin 2 → W.Val (fun _ => 𝓞 K)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv (clearRow χ).d)))
    (fun j ω => ∑ i, (clearRow χ).num i * y i j ω)

variable {y : Fin 2 → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ} {χ : Row K}
variable [L.WindowLaws]

lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val (fun _ => 𝓞 K))
    (a : ι → K) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i))
    (hx : ∀ i, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i * x i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * log (v.abv (a i)) ≤ f i r * r) :
    RealizesRow W c D t χ y := by
  let d := (clearRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => d * a i) (fun i _ => hx i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clear_eq, hy, Finset.mul_sum]
    simp only [d, mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith [hle i ha r hD]
  rw [D.lid_of_notMem _ _ _ hD] at h
  exact False.elim (lt_irrefl _ h)

lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) :
    RealizesRow W c D t χ (σ • y) := by
  refine RealizesRow.of_linearCombination (σ • y) χ (fun _ => D.up 0 t)
    (fun _ => D.window_up ..) (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _)
    (fun _ _ => rfl) ?_
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  have h' : κ * log (v.abv (χ i)) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (h i))
  exact (add_le_of_nonpos_right h').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))

lemma RealizesRow.of_flag {F : Flag} (hk : 0 < κ) (σ : Gal(K/ℚ))
    (hy : ∀ i : Fin 2,
      W.HasTapMod c (t + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun j ω => ∑ k, (F.mat i k : 𝓞 K) * y k j ω))
    (h : (flagBox F D).Contains v χ) :
    RealizesRow W c (D.scale κ hk) t χ (σ • y) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine RealizesRow.of_linearCombination _ a _ (fun i => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _) ?_ ?_
  · intro j ω
    have e (z : ℤ) : σ • (z : 𝓞 K) = z := by
      apply RingOfIntegers.ext
      change σ ((z : 𝓞 K) : K) = _
      simp
    simp [flagBox, Fin.sum_univ_two, e]
    ring!
  intro i hai r hr
  rw [(D.scale κ hk).up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..)
    ((D.scale κ hk).pos.le.trans hr.1))
  have hlog := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos hai)).mpr (ha i)) hk.le
  simp only [flagBox, flagRate] at hlog
  have hw := div_nonneg F.w_nonneg zero_le_two
  split
  · next hi =>
      rw [ite_eq_left hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show κ * D.lo ≤ r from hr.1) hw]
  · next hi =>
      rw [ite_eq_right hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show r ≤ κ * D.hi from hr.2.le) hw]

/-- At zero temperature, realization on a basis of rows gives realization on each coordinate. -/
lemma realizesProfile_of_basis (hk : κ = 0) (b : Module.Basis (Fin 2) K (Row K))
    (hy : ∀ i, RealizesRow W c D t (b i) y) (k : Fin 2) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [RealizesRow, zero_mul, Band.lid_zero] at hy
  let a i := b.repr (Pi.single k 1) i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => a i / (clearRow (b i)).d)
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  intro j ω
  calc
    _ = ∑ l : Fin 2, (Pi.single k 1 : Row K) l * y l j ω := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (b i l * y l j ω) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have ha : ∑ i, a i * b i l = (Pi.single k 1 : Row K) l := by
        simpa using congrFun (b.sum_repr (Pi.single k 1)) l
      rw [← ha, Finset.sum_mul]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : ((clearRow (b i)).d : K) ≠ 0 := by exact_mod_cast (clearRow (b i)).ne
      rw [clear_eq, ← Finset.mul_sum]
      field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution
