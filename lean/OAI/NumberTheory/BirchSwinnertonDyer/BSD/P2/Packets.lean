module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Kernel of a packet

One rectangular packet, given by a stripe `I` and a thickness `a ≥ 0`.
We work with `T.K w I a` as an interface to the period laws,
suitably restated in this file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real Filter Topology

namespace BSD.P2
open H SharedCat Film

variable {F : Level}

namespace Level

/-- The displacement at a place over p, at an unramified level.
Colours go by **right** translation. -/
def jump (F : Level) (v : FPlace F) (i : ℤ) : F.Time :=
  ⟨i * logPeriod v.p, (v.frobOver ℚ : F.G) ^ i⟩

@[simp] lemma jump_t (F : Level) (v : FPlace F) (i) : (F.jump v i).t = i * logPeriod v.p := rfl

@[simp] lemma jump_g (F : Level) (v : FPlace F) (i) :
    (F.jump v i).g = (v.frobOver ℚ : F.G) ^ i := rfl

@[simp] lemma jump_zero (F : Level) (v : FPlace F) : F.jump v 0 = 1 := by
  apply TimeType.ext <;> simp

lemma jump_add (F : Level) (v : FPlace F) (i j) : F.jump v (i+j) = F.jump v i * F.jump v j := by
  apply TimeType.ext <;> simp [add_mul, zpow_add]

@[simp] lemma jump_neg (F : Level) (v : FPlace F) (i) : F.jump v (-i) = (F.jump v i)⁻¹ := by
  apply TimeType.ext <;> simp

end Level

namespace Film.Stripe
variable (I : Stripe F)

def pole (a : ℝ) : Pole := a • I.cell.pole

lemma pole_nonneg {a} (ha : 0 ≤ a) : 0 ≤ I.pole a :=
  smul_nonneg ha (TimeCell.pole_nonneg _)

lemma anchor (a) : (I.pole a).IsAnchor :=
  fun x => by rw [pole, Pole.smul_apply, I.cell.isAnchor x, mul_zero]

lemma pole_width (a) : (I.pole a).width = a * I.κ := by
  rw [pole, Pole.width_smul, TimeCell.width_pole]; rfl

open scoped Classical in
lemma pole_inr (a z) : I.pole a (.inr z) = I.packet a z := by
  rw [pole, Pole.smul_apply, TimeCell.pole_inr, packet, Profile.smul_apply, TimeCell.profile_apply]
  rfl

lemma width_le_period {a} (ha : 0 ≤ a) (p : Nat.Primes) :
    (I.pole a).width ≤ a * logPeriod p := by
  rw [pole_width]
  have : (1 : ℝ) ≤ F.degree := by exact_mod_cast F.degree_pos
  exact mul_le_mul_of_nonneg_left
    ((div_le_self I.len_pos.le this).trans (I.len_le.trans (lt_logPeriod p).le)) ha

end Film.Stripe

namespace Tape

variable {A : Arith} (T : Tape A) {w a b : ℝ}

/-- Packet kernel. -/
def K (w : ℝ) (I : Stripe F) (a : ℝ) : Cut (T.obj w) := T.cut w (I.pole a)

variable (I : Stripe F)

section
variable [T.Base]

lemma K_rat (w) (ha : 0 ≤ a) : Rational (T.K w I a) :=
  T.rational_cut w (I.pole_nonneg ha)

lemma kernel_packet (w) (ha : 0 ≤ a) :
    T.kernel w (I.packet a) = T.K w I a :=
  T.kernel_eq_cut w (I.packet_nonneg ha) (I.pole_nonneg ha) (I.anchor _)
    (.of_forall fun _ => (I.pole_inr ..).symm)

lemma kernel_packet_right (w) (ha : 0 ≤ a) (z) :
    T.kernel w ((I.packet a).right z) = T.K w (I.shift (F.resTime z)) a := by
  rw [Stripe.right_packet, T.kernel_packet _ _ ha]

lemma K_size (w) (ha : 0 ≤ a) :
    size (T.K w I a) = (w - a * I.κ)⁺ := by
  rw [K, T.size_cut _ (I.pole_nonneg ha), I.pole_width]

@[simp] lemma K_zero (w) : T.K w I 0 = ⊤ := by
  rw [← T.kernel_packet _ _ le_rfl, Stripe.packet_zero, kernel_zero]

lemma K_anti (w) {I J : Stripe F} (h : I ≤ J) (ha : 0 ≤ a) (hab : a ≤ b) :
    T.K w J b ≤ T.K w I a := by
  rw [← T.kernel_packet _ _ ha, ← T.kernel_packet _ _ (ha.trans hab)]
  exact T.kernel_antitone w (I.packet_nonneg ha) (Stripe.packet_mono h hab (ha.trans hab))

lemma K_half (w) (ha : 0 ≤ a) :
    T.K w I a = T.K w I.halfL a ⊓ T.K w I.halfR a := by
  rw [← T.kernel_packet _ _ ha, ← I.packet_half ha, T.kernel_sup _ (Stripe.packet_nonneg _ ha)
    (Stripe.packet_nonneg _ ha), T.kernel_packet _ _ ha, T.kernel_packet _ _ ha]

lemma kernel_sup' (w) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p : ι → Profile} (hp : ∀ i ∈ s, 0 ≤ p i) :
    T.kernel w (s.sup' hs p) = s.inf (fun i => T.kernel w (p i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | @cons i t hi ht ih =>
    rw [Finset.sup'_cons ht, Finset.inf_cons]
    obtain ⟨j,hj⟩ := ht
    simp only [Finset.forall_mem_cons] at hp
    rw [T.kernel_sup w hp.1 ((hp.2 j hj).trans (Finset.le_sup' p hj)), ih hp.2]

lemma packet_kernel_le (w) {p : Profile} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (h : ∀ z ∈ I.set, a ≤ p z) :
    T.kernel w p ≤ T.K w I a := by
  rw [← T.kernel_packet _ _ ha]
  exact T.kernel_antitone w (I.packet_nonneg ha) (I.packet_le hp h)

variable {m : Mesh} (s : Step F m)

lemma kernel_step_map (w)
    {t : Finset (Index F)} (hs : s.supp ⊆ t)
    (g : Profile → Profile) (I : Index F → Stripe F)
    (g0 : g 0 = 0) (gs : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (gp : ∀ i a, g ((m.stripe i).packet a) = (I i).packet a) :
    T.kernel w (g s.prof) = t.inf (fun i => T.K w (I i) (s.h i)) := by
  rcases t.eq_empty_or_nonempty with rfl|ht
  · rw [s.prof_eq_zero (by simpa using hs), g0, kernel_zero, Finset.inf_empty]
  have e : g s.prof = t.sup' ht (fun i => (I i).packet (s.h i)) := by
    rw [s.prof_eq_sup ht hs]
    clear hs
    induction ht using Finset.Nonempty.cons_induction with
    | singleton => simp [gp]
    | @cons i t hi ht ih =>
      rw [Finset.sup'_cons ht, Finset.sup'_cons ht, gs, gp, ih]
  rw [e, T.kernel_sup' w ht (fun i _ => (I i).packet_nonneg (s.nn i))]
  exact Finset.inf_congr rfl fun i _ => T.kernel_packet _ _ (s.nn i)

lemma kernel_step (w) {t} (hs : s.supp ⊆ t) :
    T.kernel w s.prof = t.inf (fun i => T.K w (m.stripe i) (s.h i)) :=
  T.kernel_step_map s w hs id _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma kernel_step_right (w z) {t} (hs : s.supp ⊆ t) :
    T.kernel w (s.prof.right z) =
      t.inf (fun i => T.K w ((m.stripe i).shift (F.resTime z)) (s.h i)) :=
  T.kernel_step_map s w hs (fun p => p.right z) _ (Profile.right_zero z) (fun _ _ => Profile.right_sup ..)
    (fun _ _ => Stripe.right_packet ..)

end

section
variable [T.Base]

lemma K_spec_colen (d : Depth A) (ha : 0 ≤ a) (hw : a * I.κ ≤ w) :
    colen (d.spec (T.K w I a)) = a * I.κ * d.cost := by
  rw [K, T.colen_spec_cut d (I.pole_nonneg ha) (by rwa [I.pole_width]), I.pole_width]

lemma K_spec_colen_of_active (d : Depth A) {p} (ha : 0 ≤ a)
    (hw : a * logPeriod p ≤ w) :
    colen (d.spec (T.K w I a)) = a * I.κ * d.cost :=
  T.K_spec_colen _ _ ha (((I.pole_width a).symm.trans_le (I.width_le_period ha p)).trans hw)

end

section
variable [Shifts A] [T.Good]

lemma K_cost (ha : 0 ≤ a) (hw : a * I.len ≤ w) :
    -cutDeg (T.K w I a) ≤ a * I.ικ * (w + T.rates (some F) * a * I.len⁻¹) := by
  rcases ha.eq_or_lt with ha|ha
  · subst a; simp [deg_eq_zero]
  · refine (T.cost_bound (I.box ha) (.single F I.g) hw).trans_eq ?_
    simp [FreqBox.bound, FreqBox.ν, Stripe.ικ, Tint.deg, Tint.level, mul_div_assoc]

/-- Packet cost goes to zero with frequency, height and bandwidth fixed. -/
lemma K_low_cost {z : ℕ → F.Time} (hz : Tendsto (fun n => (z n).R) atTop (𝓝 0))
    (w) (ha : 0 ≤ a) :
    Tendsto (fun n => cutDeg (T.K w (I.shift (z n)) a)) atTop (𝓝 0) := by
  let v := max w (a * I.len)
  have t := ((hz.mul_const I.ικ).const_mul a).mul_const
    (v + T.rates (some F) * a * I.len⁻¹)
  rw [zero_mul, mul_zero, zero_mul] at t
  refine neg_zero (G := ℝ) ▸ tendsto_of_tendsto_of_tendsto_of_le_of_le t.neg
    tendsto_const_nhds ?_ ?_
  · intro n
    apply le_trans _ (T.cutDeg_cut_antitone_anchor ((I.shift _).pole_nonneg ha)
      ((I.shift _).anchor _) (show w ≤ v from le_max_left ..))
    rw [neg_le]
    simpa [K] using T.K_cost (I.shift (z n)) ha
      (show _ ≤ v by rw [Stripe.shift_len]; exact le_max_right ..)
  · intro n
    simpa using cutDeg_nonpos (T.K w (I.shift (z n)) a)

lemma K_spec_half {p} (ha : 0 ≤ a) (hw : a * logPeriod p ≤ w)
    {d : Depth A} {D} (hd : d ≤ A.shiftP p D) :
    d.spec (T.K w I a) =
      d.spec (T.K w I.halfL a) ⊓ d.spec (T.K w I.halfR a) := by
  rcases ha.eq_or_lt with ha|ha
  · subst a; simp
  · exact T.spec_half (B := I.box ha) hw hd (.single F I.g)

lemma K_spec_half_span {p} (ha : 0 ≤ a) (hw : a * logPeriod p ≤ w)
    {d : Depth A} {D} (hd : d ≤ A.shiftP p D) :
    d.spec (T.K w I.halfL a) ⊔ d.spec (T.K w I.halfR a) = ⊤ := by
  rcases ha.eq_or_lt with ha|ha
  · subst a; simp
  · exact T.spec_half_span (B := I.box ha) hw hd (.single F I.g)

lemma K_digit (p : Nat.Primes) (ha : 0 ≤ a) {s} (hs : s ≤ w) {d : Depth A}
    (hd : d ≤ A.shiftP p (exp I.x * (s - a * logPeriod p))) :
    d.spec (T.cut w (s • Pole.atBase (.finite p))) ≤ d.spec (T.K w I a) := by
  rcases ha.eq_or_lt with ha|ha
  · subst a; simp
  · exact T.spec_digit_whole p (I.box ha) (.single F I.g) hs hd

lemma K_cross {v : FPlace F} (hu : F.Unram v.p) (i : ℤ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hw : b * logPeriod v.p ≤ w) {d : Depth A}
    (hd : d ≤ A.shiftAt F (.finite v)
      (min (exp I.x) (exp (I.shift (F.jump v i)).x) * logPeriod v.p * (b - a))) :
    d.spec (T.K w (I.shift (F.jump v i)) b) ≤ d.spec (T.K w I a) := by
  rcases ha.eq_or_lt with ha|ha
  · subst a; simp
  · exact T.spec_cross (B := I.box ha)
      (C := (I.shift (F.jump v i)).box (ha.trans_le hab))
      (.single F v I.g) i hu rfl hw hd

end

end Tape

/-! ### Trimming a stripe -/

namespace Film.Stripe
variable (I : Stripe F)

/-- Trim a distance `e` off each end of a band. -/
def trim (e : ℝ) : Stripe F :=
  if h : 0 ≤ e ∧ 2 * e < I.len then
    { x := I.x + e
      y := I.y - e
      g := I.g
      xy := by linarith only [show 2 * e < I.y - I.x from h.2]
      len_le := by linarith only [I.len_le, h.1] }
  else I

variable {e : ℝ}

lemma trim_x (he : 0 ≤ e) (h : 2 * e < I.len) : (I.trim e).x = I.x + e := by
  rw [trim, _root_.dite_eq_left (And.intro he h)]

lemma trim_y (he : 0 ≤ e) (h : 2 * e < I.len) : (I.trim e).y = I.y - e := by
  rw [trim, _root_.dite_eq_left (And.intro he h)]

@[simp] lemma trim_g : (I.trim e).g = I.g := by
  unfold trim; split <;> rfl

lemma trim_len (he : 0 ≤ e) (h : 2 * e < I.len) : (I.trim e).len = I.len - 2 * e := by
  rw [len, I.trim_x he h, I.trim_y he h, len]
  ring

lemma trim_le (e) : I.trim e ≤ I := by
  unfold trim
  split
  · rename_i h
    exact le_iff.mpr ⟨le_add_of_nonneg_right h.1, sub_le_self _ h.1, rfl⟩
  · exact le_rfl

lemma trim_κ (he : 0 ≤ e) : I.κ - (I.trim e).κ ≤ 2 * e := by
  by_cases h : 2 * e < I.len
  · rw [κ, κ, trim_len I he h, ← sub_div, sub_sub_cancel]
    exact div_le_self (by positivity) (by exact_mod_cast F.degree_pos)
  · simp [trim, h, he]

lemma trim_shift_le {z v : F.Time} (ht : |z.t - v.t| ≤ e) (hg : z.g = v.g)
    (h : 2 * e < I.len) :
    (I.trim e).shift z ≤ I.shift v := by
  have he : 0 ≤ e := (abs_nonneg _).trans ht
  rw [le_iff, shift_x, shift_x, shift_y, shift_y, shift_g, shift_g,
    trim_x I he h, trim_y I he h, trim_g, hg]
  exact ⟨by linarith only [(abs_le.mp ht).1],
    by linarith only [(abs_le.mp ht).2], rfl⟩

end Film.Stripe

namespace Tape
variable {A : Arith} (T : Tape A) [T.Base]

lemma dist_K_of_le (w) {I J : Stripe F} (h : I ≤ J) {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (T.K w I a) (T.K w J b) ≤ b * J.κ - a * I.κ := by
  have hb := ha.trans hab
  rw [← J.mu_packet, ← I.mu_packet, ← Profile.mu_sub, dist_comm,
    ← T.kernel_packet _ _ ha, ← T.kernel_packet _ _ hb]
  have v := T.dist_kernel_le w (J.packet_nonneg hb) (I.packet_nonneg ha)
  rwa [abs_of_nonneg (sub_nonneg.mpr (Stripe.packet_mono h hab hb))] at v

lemma continuous_K (w) (I : Stripe F) {a} (ha : 0 ≤ a) :
    Continuous (fun z => T.K w (I.shift z) a) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let e := min (ε / (4*(a+1))) (I.len/3)
  have he : 0 < e := lt_min (by positivity) (by have := I.len_pos; positivity)
  have h : 2 * e < I.len := by
    linarith only [show e ≤ I.len/3 from min_le_right .., I.len_pos]
  have near : ∀ᶠ v in 𝓝 z, |z.t - v.t| ≤ e :=
    ((continuous_const.sub TimeType.continuous_t).abs.tendsto z).eventually
      (ge_mem_nhds (by simpa using he))
  have color : ∀ᶠ v in 𝓝 z, v.g = z.g :=
    TimeType.continuous_g.continuousAt.eventually (show ∀ᶠ x in 𝓝 z.g, x = z.g by simp [nhds_discrete])
  filter_upwards [near,color] with v hv hg
  let J := (I.trim e).shift z
  have small (u) (hle : J ≤ I.shift u) :
      dist (T.K w J a) (T.K w (I.shift u) a) ≤ a * (2 * e) := by
    apply (T.dist_K_of_le w hle ha le_rfl).trans
    unfold J
    rw [Stripe.shift_κ, Stripe.shift_κ, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (I.trim_κ he.le) ha
  apply (dist_triangle _ (T.K w J a) _).trans_lt
  rw [dist_comm _ (T.K w J a)]
  refine (add_le_add (small _ (I.trim_shift_le hv hg.symm h))
    (small _ ((Stripe.shift_le_shift_iff ..).mpr (I.trim_le e)))).trans_lt ?_
  have ee := (le_div_iff₀ (by positivity : 0 < 4*(a+1))).mp
    (show e ≤ ε / _ from min_le_left ..)
  linarith only [ee, he]

section
variable {m : Mesh} (s : Step F m)

private lemma K_rat_inf (w) (u : Finset (Index F)) (J : Index F → Stripe F) :
    Rational (u.inf (fun i => T.K w (J i) (s.h i))) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact rational_top _
  | @insert i u _ ih =>
    rw [Finset.inf_insert]
    exact (T.K_rat _ _ (s.nn _)).inf ih

lemma kernel_step_rat (w) : Rational (T.kernel w s.prof) := by
  rw [T.kernel_step s w (Finset.Subset.refl _)]
  exact T.K_rat_inf s w _ _

lemma kernel_step_right_rat (w z) : Rational (T.kernel w (s.prof.right z)) := by
  rw [T.kernel_step_right s w z (Finset.Subset.refl _)]
  exact T.K_rat_inf s w _ _

end

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
