module

public import OAI.CategoryTheory.Langlands.Skew.Batch
public import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Moderation on packets in skew local limits
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew.Batch

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

section Width

variable {N : Model} (e : N.w.Ω) (X : N.C)

/-- Evaluated width bound: zero terminal profile, equivalently the
tail quotient already has full evaluated length. -/
theorem width_iff {d : ℝ} (hd : 0 ≤ d) :
    (N.w.ev e).profile X d = 0 ↔ (N.w.ev e).h X d = N.w.ev e X := by
  constructor
  · intro h
    obtain ⟨t, k⟩ := N.w.torsion X
    have g := (N.w.ev e).diff_le_profile_mul X (le_max_left d t)
    rw [h, zero_mul, sub_nonpos,
      (N.w.ev e).h_killed (k.mono (le_max_right _ _))] at g
    exact le_antisymm ((N.w.ev e).h_le X d) g
  · intro h
    refine le_antisymm ((N.w.ev e).profile_le hd fun t ht => ?_) ((N.w.ev e).profile_nonneg X d)
    unfold Length.sec
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((N.w.ev e).h_le X t))
      (sub_nonneg.mpr ht.le)

/-- Uniform width = categorical width. -/
theorem width_all_iff {d : ℝ} (hd : 0 ≤ d) :
    (∀ e, (N.w.ev e).profile X d = 0) ↔ Killed d X := by
  refine ⟨fun h => ?_, fun h e => (N.w.ev e).profile_killed h⟩
  rw [Killed, ← (len_faithful N.C).sb_eq_zero, Length.sb_D, sub_eq_zero, Length.h,
    ← N.w.mean, ← N.w.mean]
  exact integral_congr_ae (Eventually.of_forall fun e => ((width_iff _ _ hd).mp (h e)).symm)

theorem unit_profile (d t : ℝ) :
    (N.w.ev e).profile (N.w.I d) t = if max t 0 < d then 1 else 0 := by
  have hh (s) (h : s ≤ d) : (N.w.ev e).h (N.w.I d) s = max s 0 := by
    rw [← N.w.i_len e s, ← (N.w.ev e).rk_epic (N.w.drop_epic h), Length.rk_eq_quot_ker,
      N.w.drop_ker]
    rfl
  apply (N.w.ev e).profile_of_linear
  intro s
  rw [mul_one]
  rcases le_total s d with h|h
  · rw [min_eq_left h, hh s h]
  · rw [min_eq_right h]
    refine le_antisymm (((N.w.ev e).h_le _ s).trans_eq (N.w.i_len ..)) ?_
    rw [← hh d le_rfl]
    exact (N.w.ev e).h_mono _ h

end Width

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}

abbrev size {i : I} (x : Stage M i) (e : Colors M i) : ℝ :=
  (M i e.1).w.ev e.2 (x e.1)

abbrev pf {i : I} (x : Stage M i) (e : Colors M i) : ℝ → ℝ :=
  ((M i e.1).w.ev e.2).profile (x e.1)

omit [∀ i, Fintype (J i)] in
theorem continuous_size {i : I} (x : Stage M i) : Continuous (size x) :=
  continuous_sigma_iff.mpr fun j => (M i j).w.continuous (x j)

theorem integrable_size (B : Batch M) {i : I} (x : Stage M i) :
    Integrable (size x) (B.μ i) :=
  (continuous_size x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average (B : Batch M) (i) : Length (Stage M i) ℝ where
  toFun x := ∫ e, size x e ∂B.μ i
  nonneg x := integral_nonneg fun e => ((M i e.1).w.ev e.2).nonneg _
  zero := by
    have : size (0 : Stage M i) = fun _ => 0 := funext fun e => ((M i e.1).w.ev e.2).zero
    simp [this]
  add h := by
    rw [← integral_add (B.integrable_size _) (B.integrable_size _)]
    exact integral_congr_ae (Eventually.of_forall fun e =>
      ((M i e.1).w.ev e.2).add (Ac.eval_exact _ e.1 h))

theorem Also.of_forall {i} {p : Colors M i → Prop} (h : ∀ e, p e) : B.Also i p :=
  ⟨Eventually.of_forall h, fun _ _ _ => h _⟩

theorem Also.mono {i} {p q : Colors M i → Prop} (h : B.Also i p)
    (k : ∀ e, p e → q e) : B.Also i q :=
  ⟨h.1.mono k, fun _ _ he => k _ (h.2 _ _ he)⟩

theorem Also.and {i} {p q : Colors M i → Prop} (h : B.Also i p) (k : B.Also i q) :
    B.Also i (fun e => p e ∧ q e) :=
  ⟨h.1.and k.1, fun _ _ he => ⟨h.2 _ _ he, k.2 _ _ he⟩⟩

namespace Moderate

variable {x y : ∀ i, Stage M i}

theorem iff :
    B.Moderate U x ↔
      (∃ d ≥ (0 : ℝ), ∀ᶠ i in U.f, B.Also i (fun e => pf (x i) e d ≤ 0)) ∧
      (∃ b, ∀ᶠ i in U.f, ∀ᵐ e ∂B.μ i, pf (x i) e 0 ≤ b) := by
  have g (i) (e) (d) : pf (x i) e d ≤ 0 ↔ pf (x i) e d = 0 :=
    ⟨fun h => le_antisymm h (((M i e.1).w.ev e.2).profile_nonneg _ d), Eq.le⟩
  simp only [g]
  rfl

theorem mono (m : B.Moderate U y) (h : ∀ i e t, pf (x i) e t ≤ pf (y i) e t) :
    B.Moderate U x := by
  obtain ⟨⟨d, hd, w⟩, b, hb⟩ := iff.mp m
  exact iff.mpr ⟨⟨d, hd, w.mono fun i p => p.mono fun e => le_trans (h i e d)⟩,
    b, hb.mono fun i p => p.mono fun e => le_trans (h i e 0)⟩

theorem size_le (m : B.Moderate U x) :
    ∃ r, ∀ᶠ i in U.f, ∀ᵐ e ∂B.μ i, size (x i) e ≤ r := by
  obtain ⟨⟨d, hd, w⟩, b, hb⟩ := m
  refine ⟨max d 0 * b, ?_⟩
  filter_upwards [w, hb] with i wi bi
  filter_upwards [wi.1, bi] with e we be
  unfold size
  rw [← (width_iff _ _ hd).mp we]
  exact (Length.profile_zero_le_iff ..).mp be d

theorem unit (d : ℝ) :
    B.Moderate U (fun i => Ac.piObj fun j => (M i j).w.I d) := by
  refine ⟨⟨max d 0, le_max_right _ _, Eventually.of_forall fun i =>
    Also.of_forall fun e => ?_⟩, 1, Eventually.of_forall fun i =>
    Eventually.of_forall fun e => ?_⟩
  · change ((M i e.1).w.ev e.2).profile ((M i e.1).w.I d) _ = _
    rw [unit_profile, ite_eq_right]
    exact not_lt.mpr ((le_max_left _ _).trans (le_max_left _ _))
  · change ((M i e.1).w.ev e.2).profile ((M i e.1).w.I d) _ ≤ _
    rw [unit_profile]
    split
    · exact le_rfl
    · exact zero_le_one

theorem zero : B.Moderate U (fun _ => 0) := by
  apply mono (unit 0)
  intro i e t
  change ((M i e.1).w.ev e.2).profile 0 t ≤ _
  unfold pf
  rw [Length.profile_zero_left]
  exact Length.profile_nonneg ..

theorem bip_pair (m : B.Moderate U x) (n : B.Moderate U y) :
    B.Moderate U (fun i => bip (x i) (y i)) := by
  have g (i) (e) (t) : pf (bip (x i) (y i)) e t = pf (x i) e t + pf (y i) e t :=
    ((M i e.1).w.ev e.2).profile_bip _ _ t
  obtain ⟨⟨c, hc, w⟩, a, ha⟩ := iff.mp m
  obtain ⟨⟨d, _, z⟩, b, hb⟩ := iff.mp n
  refine iff.mpr ⟨⟨max c d, hc.trans (le_max_left ..), ?_⟩, a+b, ?_⟩
  · filter_upwards [w, z] with i w z
    refine (w.and z).mono fun e h => ?_
    rw [g]
    let ℓ := (M i e.1).w.ev e.2
    exact add_nonpos ((ℓ.profile_anti _ (le_max_left _ _)).trans h.1)
      ((ℓ.profile_anti _ (le_max_right _ _)).trans h.2)
  · filter_upwards [ha, hb] with i u v
    filter_upwards [u, v] with e p q
    rw [g]
    exact add_le_add p q


theorem tensor (m : B.Moderate U x) (n : B.Moderate U y) :
    B.Moderate U (fun i => x i ⊗ₒ y i) := by
  have g (i) (e) (t) : pf (x i ⊗ₒ y i) e t = pf (x i) e t * pf (y i) e t :=
    (M i e.1).w.product _ _ _ t
  obtain ⟨⟨c, hc, w⟩, a, ha⟩ := iff.mp m
  obtain ⟨b, hb⟩ := (iff.mp n).2
  refine iff.mpr ⟨⟨c, hc, ?_⟩, a*b, ?_⟩
  · refine w.mono fun i h => h.mono fun e k => ?_
    rw [g]
    exact mul_nonpos_of_nonpos_of_nonneg k (((M i e.1).w.ev e.2).profile_nonneg _ _)
  · filter_upwards [ha, hb] with i u v
    filter_upwards [u, v] with e p q
    rw [g]
    let ℓ := (M i e.1).w.ev e.2
    exact mul_le_mul p q (ℓ.profile_nonneg _ _) ((ℓ.profile_nonneg _ _).trans p)

end Moderate

variable (B U)

@[instance_reducible]
def plan : ULPlan U (Stage M) where
  weight i := (B.average i).en
  ok := B.Moderate U
  ok_zero := Moderate.zero
  ok_bip := Moderate.bip_pair
  ok_monic _ h m := m.mono fun i e =>
    ((M i e.1).w.ev e.2).profile_monic ((Mor.monic_pi_iff _).mp (h i) e.1)
  ok_epic _ h m := m.mono fun i e =>
    ((M i e.1).w.ev e.2).profile_epic ((Mor.epic_pi_iff _).mp (h i) e.1)

instance : (B.plan U).FiniteMass where
  ne_top x h := by
    obtain ⟨b, hb⟩ := Moderate.size_le h
    refine ((B.plan U).mass_ne_top_iff _).mpr ⟨ENNReal.ofReal b, ENNReal.ofReal_ne_top, ?_⟩
    filter_upwards [hb] with i k
    apply ENNReal.ofReal_le_ofReal
    change (∫ e, size (x i) e ∂B.μ i) ≤ b
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (B.integrable_size (x i)) (integrable_const b) k

instance : (B.plan U).full.MulClosed where
  mul := by
    intro _ _ hx hy
    exact Moderate.tensor hx hy

variable [Serre.Available.{0}]

abbrev cat : Ac := (B.plan U).cat

theorem moderate (X : B.cat U) : B.Moderate U X.rep := (B.plan U).ok_rep X

theorem tendsto_mean (X : B.cat U) :
    Tendsto (fun i => B.mean i (X.rep i)) U.f (𝓝 (len _ X)) :=
  (B.plan U).transfers_real B.average (fun _ => rfl) X

end OAI.CategoryTheory.Langlands.Skew.Batch
