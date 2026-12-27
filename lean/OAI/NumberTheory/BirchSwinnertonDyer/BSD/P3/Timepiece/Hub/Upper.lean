module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Characters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Left
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Tally

/-!
# Break services on the cyclotomic group, including base change
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

variable {H K : Level p} {ψ : J p → ZMod p} {σ : J p} {b : ℕ}

theorem exists_lower (hs : Stable K σ.val) (hne : σ ∉ K) :
    ∃ b, Lower K σ b :=
  ((left p).exists_lower hs hne).imp fun _ => left_lower.mp

theorem tame (h : Step H K) (hrel : rel H K ≠ p) (hσ : σ ∈ H) (hn : σ ∉ K) :
    Lower K σ 0 :=
  left_lower.mp ((left p).tame h hrel hσ hn)

theorem lower_displacement (h : Lower K σ b)
    {t : Tilt p} (ht : t ∈ stage K) (ho : Order K 1 t) :
    Order K (b + 1) (WeilGroup.gal σ.val • t - t) := by
  rw [order_iff, zpow_one] at ho
  rw [order_iff, ← Nat.cast_add_one, zpow_natCast]
  exact (left_lower.mpr h).displacement (t := (⟨t, ht.1⟩ : (left p).F))
    (left_mem_layer.mpr ht) ho

theorem lower_unique {b' : ℕ} (h : Lower K σ b) (h' : Lower K σ b') : b = b' :=
  (left_lower.mpr h).unique (left_lower.mpr h')

open Column

theorem Psi.wild (h : Psi H ψ) (k : KernelOf H K ψ) (ho : Surj H ψ) :
    ∃ b, Wild H K ψ b ∧ ¬ (p : ℕ) ∣ b := by
  obtain ⟨t, ht, hn⟩ := (left p).parameter H
  obtain ⟨f, e⟩ := entry_exists ht hn h
  exact ⟨_, ⟨h, k, ho, fun hs hne => left_lower.mp (e.lower hn k hs hne)⟩,
    e.clean.degree ((e.surj_iff hn).mp ho)⟩

theorem wild_step (h : Step H K) (hrel : rel H K = p) :
    ∃ b ψ, Wild H K ψ b ∧ ¬ (p : ℕ) ∣ b := by
  obtain ⟨ψ, hψ, k, ho⟩ := exists_psi h hrel
  obtain ⟨b, w, hb⟩ := hψ.wild k ho
  exact ⟨b, ψ, w, hb⟩

theorem Wild.unique (w : Wild H K ψ b) {φ : J p → ZMod p} {c : ℕ}
    (w' : Wild H K φ c) : b = c := by
  obtain ⟨_, hs, hn⟩ := w.surj.exists_ne
  have h := w.ker.notMem hn
  exact lower_unique (w.lower hs h) (w'.lower hs h)

theorem Wild.not_dvd (w : Wild H K ψ b) : ¬ (p : ℕ) ∣ b := by
  obtain ⟨_, w', h⟩ := w.psi.wild w.ker w.surj
  rwa [w.unique w']

theorem Wild.pos (w : Wild H K ψ b) : 0 < b :=
  Nat.pos_of_ne_zero fun e => w.not_dvd (e.symm ▸ dvd_zero _)

private lemma wild_of_pole {y : (left p).F}
    (hy : (left p).Reads H ψ y) (hb : ¬ (p : ℕ) ∣ b)
    (hn : ‖(left p).wp y‖ = (ρ H)⁻¹ ^ b) :
    ∃ K, Wild H K ψ b := by
  obtain ⟨K, k⟩ := hy.psi.exists_kernel
  exact ⟨K, hy.psi, k, hy.surj_pole hb hn,
    fun hs hne => left_lower.mp (hy.lower_pole hb hn k hs hne)⟩

theorem wild_exists (H : Level p) (b : ℕ) (hb : ¬ (p : ℕ) ∣ b) :
    ∃ K ψ, Wild H K ψ b := by
  obtain ⟨t, ht, hn⟩ := (left p).parameter H
  obtain ⟨y, he : (left p).wp y = _⟩ := left_closed p (t⁻¹ ^ b)
  have hy : (left p).wp y ∈ (left p).layer H :=
    he.symm ▸ ((left p).layer H).pow_mem (((left p).layer H).inv_mem ht) b
  obtain ⟨ψ, h⟩ := exists_psi_read hy
  obtain ⟨K, w⟩ := wild_of_pole h hb (by rw [he, norm_pow, norm_inv, hn])
  exact ⟨K, ψ, w⟩

private lemma pole_of_wild (w : Wild H K ψ b) :
    ∃ y, (left p).Reads H ψ y ∧ ‖(left p).wp y‖ = (ρ H)⁻¹ ^ b := by
  obtain ⟨t, ht, hn⟩ := (left p).parameter H
  obtain ⟨f, e⟩ := entry_exists ht hn w.psi
  have hf := (e.surj_iff hn).mp w.surj
  obtain ⟨_, hs, h⟩ := w.surj.exists_ne
  have hne := w.ker.notMem h
  have he := (left_lower.mpr (w.lower hs hne)).unique (e.lower hn w.ker hs hne)
  obtain ⟨y, hy, hwp⟩ := e.2
  exact ⟨y, hy, by rw [hwp, norm_evalAt hn hf, he]⟩

variable {K' : Level p} {φ : J p → ZMod p} {c : ℕ}

/-- Adding a shallower character preserves the deeper break. -/
theorem wild_add (w : Wild H K ψ b) (w' : Wild H K' φ c)
    (h : b < c) (a : ZMod p) :
    ∃ M, Wild H M (fun σ => φ σ + a * ψ σ) c := by
  obtain ⟨x, hx, hx'⟩ := pole_of_wild w
  obtain ⟨y, hy, hy'⟩ := pole_of_wild w'
  refine wild_of_pole (y := y + (left p).prime a * x) ?_ w'.not_dvd ?_
  · intro σ hs
    rw [smul_add, smul_mul', smul_prime, add_sub_add_comm, ← mul_sub, hy σ hs, hx σ hs,
      map_add, map_mul]
  · by_cases ha : a = 0
    · rw [ha, map_zero, zero_mul, add_zero, hy']
    have hlt : ‖(left p).prime a * (left p).wp x‖ < ‖(left p).wp y‖ := by
      rw [norm_mul, norm_prime ha, one_mul, hx', hy']
      exact pow_lt_pow_right₀ ((one_lt_inv₀ (ρ_pos H)).mpr (ρ_lt_one H)) h
    rw [map_add, wp_mul_prime,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hy']

/-- If U ≤ M and the U-displacement is deep (break > b) on M, and the
M-displacement is deep on a coset, the U-displacement is deep there too. -/
private lemma deep_coset {C : Column p} {U M : Level p} (le : U ≤ M)
    (hm : ∀ τ ∈ M, C.jump U τ < ρ U ^ b)
    (h : C.jump M σ < ρ M ^ b) :
    C.jump U σ < ρ U ^ b := by
  by_contra hn
  refine h.not_ge (jump_ge_of_lifts le fun τ hτ => le_of_not_gt fun hlt => hn ?_)
  rw [← mul_inv_cancel_right σ τ]
  exact (C.jump_mul ..).trans_lt (max_lt hlt ((C.jump_inv ..).trans_lt (hm τ hτ)))

/-- On elements where the shallower character is nonzero, the displacement
at U = intersection of kernels cannot be too deep. Indeed, add a multiple of
that character to the deeper one to place the element in the new deep kernel M.
It now generates M/U. Too deep would then imply too deep on M, hence (Herbrand
with the deep quotient) on all of H, impossible by the shallow quotient. -/
private lemma shallow_bound (w : Wild H K ψ b) (w' : Wild H K' φ c) (h : b < c)
    (hσ : σ ∈ H) (hne : ψ σ ≠ 0) :
    ρ (K ⊓ K') ^ b ≤ (left p).jump (K ⊓ K') σ := by
  by_contra! hd
  let U := K ⊓ K'
  let a := -(φ σ) / ψ σ
  obtain ⟨M, wM⟩ := wild_add w w' h a
  have hs : σ ∈ M := (wM.ker _).mpr ⟨hσ, by rw [div_mul_cancel₀ _ hne, add_neg_cancel]⟩
  have k : KernelOf M U ψ := by
    intro τ
    change (τ ∈ K ∧ τ ∈ K') ↔ τ ∈ M ∧ ψ τ = 0
    rw [w.ker τ, w'.ker τ, wM.ker τ]
    dsimp only
    constructor
    · rintro ⟨⟨hm, hx⟩, _, hy⟩
      exact ⟨⟨hm, by rw [hx, mul_zero, add_zero, hy]⟩, hx⟩
    · rintro ⟨⟨hm, hy⟩, hx⟩
      rw [hx, mul_zero, add_zero] at hy
      exact ⟨⟨hm, hx⟩, hm, hy⟩
  have hp := w.psi.restrict wM.ker.le
  have hg := step_generates (hp.step k (hp.surj hs hne)) hs (k.notMem hne)
  have hm : ∀ τ ∈ M, (left p).jump U τ < ρ U ^ b :=
    fun _ hτ => ((left p).jump_gen hg hτ).trans_lt hd
  apply (lower_iff_jump.mp (left_lower.mpr (w.lower hσ (w.ker.notMem hne)))).not_lt
  refine jump_lt_of_lifts (show U ≤ K from inf_le_left) fun τ hτ => ?_
  have hst : σ * τ ∈ H := mul_mem hσ (w.ker.le hτ)
  by_cases he : σ * τ ∈ M
  · exact hm _ he
  · refine deep_coset k.le hm ?_
    rw [lower_iff_jump.mp (left_lower.mpr (wM.lower hst he))]
    exact pow_lt_pow_right_of_lt_one₀ (ρ_pos M) (ρ_lt_one M) h

/-- The shallower break is unchanged by restriction along a deeper step. -/
theorem Wild.restrict (w : Wild H K ψ b) (w' : Wild H K' φ c) (h : b < c) :
    Wild K' (K ⊓ K') ψ b := by
  have hp := w.psi.restrict w'.ker.le
  have k : KernelOf K' (K ⊓ K') ψ := fun _ =>
    ⟨fun h => ⟨h.2, w.ker.zero h.1⟩,
     fun h => ⟨(w.ker _).mpr ⟨w'.ker.le h.1, h.2⟩, h.1⟩⟩
  refine ⟨hp, k, ?_, ?_⟩
  · by_contra hn
    have le : K' ≤ K :=
      fun _ hσ => (w.ker _).mpr ⟨w'.ker.le hσ, by_contra fun he => hn (hp.surj hσ he)⟩
    have he := level_eq le (by
      rw [← rel_mul_idx w'.ker.le, ← rel_mul_idx w.ker.le, w.rel_eq, w'.rel_eq])
    exact h.ne (w.unique (he ▸ w'))
  · intro σ hs hn
    have hm := w'.ker.le hs
    have he := k.ne hs hn
    apply left_lower.mp
    refine (left_lower.mpr (w.lower hm (w.ker.notMem he))).up inf_le_left ?_
    intro τ ht
    have hm' := w.ker.le ht
    exact shallow_bound w w' h (mul_mem hm hm') (by
      rw [w.psi.mul hm hm', w.ker.zero ht, add_zero]; exact he)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
