module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Order.Filter.FilterProduct
public import OAI.MathematicalPhysics.NewtonianGravity.Growth.Attributes
public import OAI.MathematicalPhysics.NewtonianGravity.Wide
public import OAI.MathematicalPhysics.NewtonianGravity.Gauge

/-!
# Detecting asymptotics over ultrafilters

This file is used to transport goals and hypotheses of `growth` to the language of
`trop`. User extensions can add a lemma tagged `@[growth_iff]`:
its type should be `P ... ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → F`, where
`F` is a propositional combination of (possibly gauge) comparisons in `K u`, with
explicit `val u`/`mag u` terms for the tactic to recursively process.

A `@[growth_comp]` lemma `P ... → Tendsto p k l → P ...` allows pulling hypotheses
back along filter projections, in particular `wide_fst`. Parameters before this
implication should be inferable by unification (or typeclass synthesis).
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Growth
open Asymptotics Filter Topology
open scoped Gauge

variable {ι κ E F : Type*}

abbrev K (u : Ultrafilter ι) := Germ (u : Filter ι) ℝ

def val (u : Ultrafilter ι) (f : ι → ℝ) : K u := (f : Germ _ _)
def mag (u : Ultrafilter ι) [Norm E] (f : ι → E) : K u := val u (fun i => ‖f i‖)

variable {u : Ultrafilter ι} {l : Filter ι}

theorem eventually_ultra {p : ι → Prop} :
    (∀ᶠ i in l, p i) ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∀ᶠ i in (u : Filter ι), p i :=
  mem_iff_ultrafilter

/-- Compactness in the ultrafilter space in a form useful for big-O type predicates. -/
theorem exists_eventually_ultra {A : Type*} [Nonempty A] {p : A → ι → Prop}
    (hp : Directed (· ≤ ·) p) :
    (∃ a, ∀ᶠ i in l, p a i) ↔
      ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∃ a, ∀ᶠ i in (u : Filter ι), p a i := by
  refine ⟨fun ⟨a,ha⟩ _ h => ⟨a, ha.filter_mono h⟩, fun h => ?_⟩
  by_contra hn
  let s (a : A) := l ⊓ 𝓟 {i | ¬ p a i}
  have hs (a) : (s a).NeBot :=
    frequently_iff_neBot.mp <| not_eventually.mp fun ha => hn ⟨a,ha⟩
  have hdir : Directed (· ≥ ·) s := by
    intro a b
    obtain ⟨c,ac,bc⟩ := hp a b
    exact ⟨c, inf_le_inf_left _ (principal_mono.mpr fun i => mt (ac i)),
      inf_le_inf_left _ (principal_mono.mpr fun i => mt (bc i))⟩
  inhabit A
  have : Nonempty ι := (hs default).nonempty
  obtain ⟨u,hu⟩ := exists_ultrafilter_iff.mpr (iInf_neBot_of_directed hdir hs)
  replace hu := le_iInf_iff.mp hu
  obtain ⟨a,ha⟩ := h u ((hu default).trans inf_le_left)
  have hna : ∀ᶠ i in (u : Filter ι), ¬ p a i :=
    le_principal_iff.mp ((hu a).trans inf_le_right)
  obtain ⟨_,h1,h2⟩ := (ha.and hna).exists
  exact h2 h1

theorem val_le {f g : ι → ℝ} :
    val u f ≤ val u g ↔ ∀ᶠ i in (u : Filter ι), f i ≤ g i := .rfl

theorem val_lt {f g : ι → ℝ} :
    val u f < val u g ↔ ∀ᶠ i in (u : Filter ι), f i < g i := Germ.coe_lt

theorem val_eq {f g : ι → ℝ} :
    val u f = val u g ↔ ∀ᶠ i in (u : Filter ι), f i = g i := Germ.coe_eq

theorem val_zero (u : Ultrafilter ι) : val u (fun _ => 0) = 0 := rfl
theorem val_one (u : Ultrafilter ι) : val u (fun _ => 1) = 1 := rfl
theorem val_natCast (u : Ultrafilter ι) (n : ℕ) : val u (fun _ => n) = n := rfl
theorem val_mul (u : Ultrafilter ι) (f g : ι → ℝ) :
    val u (fun i => f i * g i) = val u f * val u g := rfl

section

variable [SeminormedAddGroup E] [SeminormedAddGroup F] {f : ι → E} {g : ι → F}

theorem mag_nonneg (u : Ultrafilter ι) (f : ι → E) : 0 ≤ mag u f :=
  Filter.Eventually.of_forall fun i => norm_nonneg (f i)

theorem mag_gauge_le :
    mag u f ≼⟦⊥⟧ mag u g ↔ ∃ n : ℕ, ∀ᶠ i in (u : Filter ι), ‖f i‖ ≤ n * ‖g i‖ := by
  rw [Gauge.bot_le_iff, abs_of_nonneg (mag_nonneg u f), abs_of_nonneg (mag_nonneg u g)]
  rfl

@[growth_iff] theorem bigO_ultra :
    f =O[l] g ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → mag u f ≼⟦⊥⟧ mag u g := by
  simp only [mag_gauge_le]
  have hm (i : ι) {a b : ℝ} (h : a ≤ b) (ha : ‖f i‖ ≤ a * ‖g i‖) :
      ‖f i‖ ≤ b * ‖g i‖ :=
    ha.trans <| mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [isBigO_iff, ← exists_eventually_ultra]
  · refine ⟨?_, fun ⟨n,h⟩ => ⟨n,h⟩⟩
    rintro ⟨c,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt c
    exact ⟨n, h.mono fun i => hm i hn.le⟩
  · exact Monotone.directed_le (fun _ _ h i => hm i (Nat.cast_le.mpr h))

theorem mag_zero :
    mag u f = 0 ↔ ∀ᶠ i in (u : Filter ι), ‖f i‖ = 0 :=
  Germ.coe_eq

@[growth_iff] theorem littleO_ultra :
    f =o[l] g ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      mag u f ≺⟦⊥⟧ mag u g ∨ mag u f = 0 := by
  rw [isLittleO_iff]
  constructor
  · intro h u hu
    rcases Gauge.le_or_gt ⊥ (mag u g) (mag u f) with hub|hh
    · right
      obtain ⟨n,hn⟩ := mag_gauge_le.mp hub
      have hp : (0 : ℝ) < n + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
      apply mag_zero.mpr
      refine (hn.and ((h (inv_pos.mpr hp)).filter_mono hu)).mono fun i ⟨hn',h'⟩ => ?_
      have hi := ((le_inv_mul_iff₀ hp).mp h').trans hn'
      by_contra hne
      exact (lt_add_one (n:ℝ)).not_ge ((mul_le_mul_iff_left₀
        ((norm_nonneg (f i)).lt_of_ne (Ne.symm hne))).mp hi)
    · left; exact hh
  · intro h c hc
    refine eventually_ultra.mpr fun u hu => ?_
    rcases h u hu with hlt|hz
    · by_contra he
      apply hlt
      obtain ⟨n,hn⟩ := exists_nat_gt c⁻¹
      refine mag_gauge_le.mpr ⟨n,(Ultrafilter.eventually_not.mpr he).mono fun i hi => ?_⟩
      exact ((le_inv_mul_iff₀ hc).mpr (le_of_not_ge hi)).trans
        (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
    · exact (mag_zero.mp hz).mono fun _ h0 =>
        h0.trans_le (mul_nonneg hc.le (norm_nonneg _))

@[growth_iff] theorem theta_ultra :
    f =Θ[l] g ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → mag u f ≍⟦⊥⟧ mag u g := by
  simp only [IsTheta, bigO_ultra, Gauge.Eqv, forall_and]

theorem tendsto_zero_ultra :
    Tendsto f l (𝓝 0) ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      mag u f ≺⟦⊥⟧ 1 := by
  have h1 (u : Ultrafilter ι) : mag u (fun _ => (1 : ℝ)) = 1 :=
    Germ.coe_eq.mpr (Eventually.of_forall fun _ => norm_one)
  rw [← isLittleO_one_iff ℝ, littleO_ultra]
  simp only [h1]
  constructor
  · intro h u hu
    exact (h u hu).elim id fun h0 => fun hc => Gauge.LE.ne_zero hc one_ne_zero h0
  · exact fun h u hu => .inl (h u hu)


end

@[growth_iff] theorem tendsto_ultra [SeminormedAddCommGroup E] {f : ι → E} {x : E} :
    Tendsto f l (𝓝 x) ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      mag u (fun i => f i - x) ≺⟦⊥⟧ 1 :=
  tendsto_sub_nhds_zero_iff.symm.trans tendsto_zero_ultra

@[growth_iff] theorem top_ultra {f : ι → ℝ} :
    Tendsto f l atTop ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      0 < val u f ∧ 1 ≺⟦⊥⟧ val u f := by
  simp only [Gauge.LT, Gauge.le_one, Gauge.mem_bot]
  constructor
  · intro h u hu
    have hpos : 0 < val u f :=
      val_lt.mpr ((h.eventually (eventually_gt_atTop 0)).filter_mono hu)
    refine ⟨hpos, ?_⟩
    rintro ⟨n, hn⟩
    rw [abs_of_pos hpos, ← val_natCast] at hn
    exact (val_lt.mpr ((h.eventually (eventually_gt_atTop (n:ℝ))).filter_mono hu)).not_ge hn
  · intro h
    refine tendsto_atTop.mpr fun b => eventually_ultra.mpr fun u hu => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt b
    have hpos := (h u hu).1
    have hbig : val u (fun _ => n) ≤ val u f :=
      le_of_not_ge fun hle => (h u hu).2 ⟨n,(abs_of_pos hpos).trans_le hle⟩
    exact (val_le.mp hbig).mono fun _ hi => hn.le.trans hi

@[growth_iff] theorem bot_ultra {f : ι → ℝ} :
    Tendsto f l atBot ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      0 < val u (fun i => -f i) ∧ 1 ≺⟦⊥⟧ val u (fun i => -f i) :=
  tendsto_neg_atTop_iff.symm.trans top_ultra

section
variable [Norm E] [Norm F] {f : ι → E} {g : ι → F} {p : κ → ι} {k : Filter κ}

@[growth_comp] theorem bigO_comp :
    f =O[l] g → Tendsto p k l → (f ∘ p) =O[k] (g ∘ p) :=
  fun h hp => h.comp_tendsto hp

@[growth_comp] theorem littleO_comp :
    f =o[l] g → Tendsto p k l → (f ∘ p) =o[k] (g ∘ p) :=
  fun h hp => h.comp_tendsto hp

@[growth_comp] theorem theta_comp :
    f =Θ[l] g → Tendsto p k l → (f ∘ p) =Θ[k] (g ∘ p) :=
  fun h hp => ⟨h.1.comp_tendsto hp, h.2.comp_tendsto hp⟩

attribute [growth_comp] Filter.Tendsto.comp
attribute [growth_filter] wide_fst

end

end OAI.MathematicalPhysics.NewtonianGravity.Growth
