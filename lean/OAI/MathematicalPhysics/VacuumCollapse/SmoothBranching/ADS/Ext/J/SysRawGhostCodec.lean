module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ghost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Reading and multiplying short positive spectra

For the junction construction. At bounded grade, to keep the data of an
entire input multiset in a coefficient, one can use the characters
`Ghost.ph` in a single extra spectral variable.

* `Ghost.rd_synth`: extract exact coefficients. This uses the Sidon
  separation from `Code` and Fubini on a bounded-length multiset
  space (an externally huge index set). We scale the frequencies to
  keep them tame for extra-variable regularity.
* `Ghost.synth_conv`: multiplication via finite splits.
  Here "positive" is important. The fibers of multiset addition in
  `Ink` are genuinely finite: no cancellation of signs.
  Counting, exchanging sums and liftability are included.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom]

namespace Ghost

/-! ## Pitching -/

variable {A R : Type} [Reps A R] [Tabular A]

lemma span_pos (cap : ℕ) : 0 < span A cap :=
  add_pos_of_nonneg_of_pos (pow_nonneg (add_nonneg tabCard_nonneg zero_le_one) _) zero_lt_one

@[simp]
theorem tick_zero (cap : ℕ) : tick cap (0 : Ink A) = 0 := by
  simp only [tick, Multiset.map_zero, Multiset.sum_zero]

@[simp]
theorem tick_add (cap : ℕ) (m n : Ink A) :
    tick cap (m+n) = tick cap m + tick cap n := by
  simp only [tick, Multiset.map_add, Multiset.sum_add]

theorem tick_sep {cap : ℕ} {m n : Ink A}
    (hm : m.card ≤ cap) (hn : n.card ≤ cap) (h : tick cap m = tick cap n) :
    m = n :=
  (exists_sidon (ℤˣ × A) cap).choose_spec.2.2 m n hm hn h

theorem tick_price (cap : ℕ) (m : Ink A) :
    Price 0 ((tick cap m : K) / span A cap) := by
  unfold tick
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.sum_zero, Zed.val_zero, zero_div]
    exact .zero
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Zed.val_add, add_div]
    obtain ⟨l,u⟩ := (exists_sidon (ℤˣ × A) cap).choose_spec.2.1 a
    exact (Price.one.of_le (div_nonneg (zero_le_one.trans l) (span_pos _).le)
      ((div_le_one (span_pos _)).mpr u)).add ih

theorem lifts_tick (cap : ℕ) : Lifts (tick (A := A) cap) :=
  LiftsOn.id.ms_sum (.post LiftsOn.id.snd (exists_sidon (ℤˣ × A) cap).choose_spec.1)

@[simp]
theorem ph_zero (cap : ℕ) (θ : K) : ph cap (0 : Ink A) θ = 1 := by
  rw [ph, tick_zero, Zed.val_zero, zero_div, zero_mul, KC.wave_zero]

@[simp]
theorem ph_origin (cap : ℕ) (m : Ink A) : ph cap m 0 = 1 := by
  rw [ph, mul_zero, KC.wave_zero]

theorem ph_add (cap : ℕ) (m n : Ink A) (θ : K) :
    ph cap (m+n) θ = ph cap m θ * ph cap n θ := by
  unfold ph
  rw [tick_add, Zed.val_add, add_div, add_mul, KC.wave_add]

theorem ph_mul (cap : ℕ) (m : Ink A) (θ θ' : K) :
    ph cap m (θ+θ') = ph cap m θ * ph cap m θ' := by
  unfold ph
  rw [mul_add, KC.wave_add]

theorem price_ph (cap : ℕ) (m : Ink A) (θ : K) : Price 0 (ph cap m θ) :=
  Price.wave _

variable {X T : Type} [Reps X T] {s : Set X}

theorem lifts_ph (cap : ℕ) {m : X → Ink A} {θ : X → K}
    (hm : LiftsOn m s) (hθ : LiftsOn θ s) :
    LiftsOn (fun x => ph cap (m x) (θ x)) s := by
  simp only [ph, div_eq_mul_inv]
  exact (((Zed.lifts_val_iff.mpr (hm.post (lifts_tick cap))).mul (.const _)).mul hθ).wave

/-! ## Orthogonality -/

private theorem wave_avg [IntegrationTheory] {a : K} (ha : IntK a) (hne : a ≠ 0) :
    ∫ᶻ t : K, KC.wave (a*t) ∂unitZ = 0 := by
  have per : PeriodicZ (fun t => KC.wave (a*t)) := by
    intro x z hz
    dsimp only
    rw [mul_add, KC.wave_add_int _ (ha.mul (cartInt_k.mp hz))]
  have h := unitZ_translate (1/2/a) per (.wave (.mul (.const _) .id))
  simp only [mul_add, mul_div_cancel₀ _ hne, KC.wave_add, integralZ_mul_const_c] at h
  by_contra ne
  have e := (mul_eq_left₀ ne).mp h
  have bad := KC.wave_lower (a := 1/2) (by rw [abs_of_pos (by norm_num)])
  rw [e, sub_self, KC.abs_zero] at bad
  norm_num at bad

open Classical in
theorem rd_atom [IntegrationTheory] {cap : ℕ} {n : Ink A}
    (hn : n.card ≤ cap) (b : KC) (m : Ink A) :
    rd cap (fun θ => ph cap n θ * b) m = if m = n then b else 0 := by
  unfold rd
  split
  next hm =>
    simp only [ph, mul_neg, ← mul_assoc, div_mul_cancel₀ _ (span_pos cap).ne',
      ← KC.wave_add, ← neg_mul, ← add_mul, integralZ_mul_const_c]
    split
    next h =>
      subst m
      simp [integralZ_const]
    next h =>
      rw [wave_avg ((tick cap m).int.neg.add (tick cap n).int), zero_mul]
      intro e
      exact h (tick_sep hm hn (Zed.val_injective (neg_add_eq_zero.mp e)))
  next hm =>
    rw [ite_eq_right]
    rintro rfl
    exact hm hn

/-! ## Linearity -/

def readL (cap : ℕ) (m : Ink A) : (K → KC) →ₗ[KC] KC where
  toFun f := rd cap f m
  map_add' f g := by
    unfold rd
    split
    · simp only [Pi.add_apply, mul_add, integralZ_add]
    · exact (zero_add _).symm
  map_smul' c f := by
    unfold rd
    split
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← integralZ_const_mul_c]
      exact integralZ_congr fun _ _ => mul_left_comm _ _ _
    · exact (smul_zero _).symm

def synthL (cap : ℕ) (θ : K) : (Ink A → KC) →ₗ[KC] KC where
  toFun F := synth cap F θ
  map_add' F G := by
    simp only [synth, Pi.add_apply, mul_add, integralZ_add]
  map_smul' c F := by
    simp only [synth, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integralZ_const_mul_c]
    exact integralZ_congr fun _ _ => mul_left_comm _ _ _

@[simp]
theorem rd_zero (cap : ℕ) (m : Ink A) : rd cap (fun _ => 0) m = 0 :=
  (readL cap m).map_zero

theorem rd_add (cap : ℕ) (f g : K → KC) (m : Ink A) :
    rd cap (fun x => f x + g x) m = rd cap f m + rd cap g m :=
  (readL cap m).map_add f g

theorem rd_sub (cap : ℕ) (f g : K → KC) (m : Ink A) :
    rd cap (fun x => f x - g x) m = rd cap f m - rd cap g m :=
  (readL cap m).map_sub f g

theorem rd_mul (cap : ℕ) (c : KC) (f : K → KC) (m : Ink A) :
    rd cap (fun x => c * f x) m = c * rd cap f m :=
  (readL cap m).map_smul c f

@[simp]
theorem synth_zero (cap : ℕ) (θ : K) : synth (A := A) cap (fun _ => 0) θ = 0 :=
  (synthL (A := A) cap θ).map_zero

theorem synth_add (cap : ℕ) (f g : Ink A → KC) (θ : K) :
    synth cap (fun x => f x + g x) θ = synth cap f θ + synth cap g θ :=
  (synthL (A := A) cap θ).map_add f g

theorem synth_sub (cap : ℕ) (f g : Ink A → KC) (θ : K) :
    synth cap (fun x => f x - g x) θ = synth cap f θ - synth cap g θ :=
  (synthL (A := A) cap θ).map_sub f g

theorem synth_mul (cap : ℕ) (c : KC) (f : Ink A → KC) (θ : K) :
    synth cap (fun x => c * f x) θ = c * synth cap f θ :=
  (synthL (A := A) cap θ).map_smul c f

/-! ## Reading a family -/

variable [GenericTheory]
variable [IntegrationTheory]

theorem lifts_rd (cap : ℕ) {m : X → Ink A} {f : X → K → KC}
    (hm : LiftsOn m s) (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) :
    LiftsOn (fun x => rd cap (f x) (m x)) s := by
  refine (hm.ms_card.standard (· ≤ cap)).if_then_else
    (LiftsOn.integralZ_finite ?_) (.const _)
  exact (lifts_ph _ (hm.comp (.fst .id) (fun _ h => h.1))
    (.neg (.mul (.const _) (.snd .id)))).mul (hf.comp
      (.pair (.fst .id) (.mul (.const _) (.snd .id)))
      (fun _ h => ⟨h.1, Set.mem_univ _⟩))

theorem price_rd (cap : ℕ) {p : ℝ} {f : K → KC}
    (hf : Lifts f) (hp : ∀ θ, Price p (f θ)) (m : Ink A) :
    Price p (rd cap f m) := by
  unfold rd
  split
  · rw [← zero_add p, ← zero_add (0+p)]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
      ((lifts_ph _ (.const _) (.neg (.mul (.const _) .id))).mul
        (.post (.mul (.const _) .id) hf))
      (fun _ _ => (price_ph ..).mul (hp _))
  · exact .zero

theorem rd_integral (cap : ℕ) {μ : MeasureZ X} [μ.Finite] {f : X → K → KC}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (m : Ink A) :
    rd cap (fun θ => ∫ᶻ x, f x θ ∂μ) m =
      ∫ᶻ x, rd cap (f x) m ∂μ := by
  unfold rd
  split
  · simp only [← integralZ_const_mul_c]
    exact integralZ_swap_finite
      ((lifts_ph _ (.const _) (.neg (.mul (.const _) (.fst .id)))).mul
        (hf.comp (.pair (.snd .id) (.mul (.const _) (.fst .id)))
          (fun _ h => ⟨h.2, Set.mem_univ _⟩)))
  · rw [integralZ_zero]

end Ghost

variable [GenericTheory] {A R : Type} [Reps A R] [Tabular A]

/-! ## Preliminary counting lemmas -/

-- Just local here; for more on counting see RollCall.

@[local instance] private theorem finite_ink {cap : ℕ} :
    (Ink.countZ A cap).Finite := by
  refine MeasureZ.finite_map _ (.val .id) ?_
  simpa using compactZ_tabular.image (f := fun n : {n : Ink A // n.card ≤ cap} => n.1)
    (.val .id)

namespace Ink

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {cap : ℕ}

theorem countZ_single {f : Ink A → B} {m : Ink A} (hm : m.card ≤ cap)
    (h : ∀ n : Ink A, n.card ≤ cap → n ≠ m → f n = 0) :
    integralZ (countZ A cap) f = f m :=
  tabInt_single (f := fun n : {n : Ink A // n.card ≤ cap} => f n) ⟨m,hm⟩
    (fun n hne => h n n.2 (fun e => hne (Subtype.ext e)))

theorem countZ_eq_sum {s : Finset (Ink A)} {f : Ink A → B}
    (hcard : ∀ m ∈ s, Multiset.card m ≤ cap)
    (h : ∀ m : Ink A, m.card ≤ cap → m ∉ s → f m = 0) :
    integralZ (countZ A cap) f = ∑ m ∈ s, f m := by
  classical
  calc
    _ = ∫ᶻ m, ∑ n ∈ s, (if m = n then f n else 0) ∂countZ A cap := by
      apply integralZ_congr
      intro m hm
      dsimp only
      rw [Finset.sum_ite_eq]
      split
      · rfl
      · exact h m hm ‹_›
    _ = _ := by
      rw [integralZ_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [countZ_single (hcard m hm) (fun _ _ ne => ite_eq_right ne), ite_eq_left rfl]

end Ink

namespace Ghost

variable {X T : Type} [Reps X T] {s : Set X}
variable {cap : ℕ} {F G : Ink A → KC}

/-! ## Synthesis and decoding -/

theorem lifts_synth (cap : ℕ) {f : X → Ink A → KC} {θ : X → K}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) (ht : LiftsOn θ s) :
    LiftsOn (fun x => synth cap (f x) (θ x)) s :=
  LiftsOn.integralZ_finite ((lifts_ph _ (.snd .id)
    (ht.comp (.fst .id) fun _ h => h.1)).mul
    (hf.mono fun _ h => ⟨h.1, Set.mem_univ _⟩))

theorem synth_single {m : Ink A} (hm : m.card ≤ cap)
    (h : ∀ n : Ink A, n.card ≤ cap → n ≠ m → F n = 0) (θ : K) :
    synth cap F θ = ph cap m θ * F m :=
  Ink.countZ_single hm (fun n hn ne => mul_eq_zero_of_right _ (h n hn ne))

theorem synth_eq_sum {s : Finset (Ink A)}
    (hc : ∀ m ∈ s, Multiset.card m ≤ cap)
    (h : ∀ m : Ink A, m.card ≤ cap → m ∉ s → F m = 0) (θ : K) :
    synth cap F θ = ∑ m ∈ s, ph cap m θ * F m :=
  Ink.countZ_eq_sum hc (fun m hm ne => mul_eq_zero_of_right _ (h m hm ne))

section

variable [IntegrationTheory]

theorem rd_synth_of_le (hF : Lifts F) {m : Ink A} (hm : m.card ≤ cap) :
    rd cap (synth cap F) m = F m := by
  classical
  unfold synth
  rw [rd_integral cap (μ := Ink.countZ A cap) (f := fun n θ => ph cap n θ * F n)
    ((lifts_ph _ (.fst .id) (.snd .id)).mul (.post (.fst .id) hF))]
  rw [Ink.countZ_single hm (fun n hn ne => (rd_atom hn _ m).trans (ite_eq_right (Ne.symm ne))),
    rd_atom hm, ite_eq_left rfl]

theorem rd_synth (hF : Lifts F) (hc : ∀ m, F m ≠ 0 → m.card ≤ cap) (m : Ink A) :
    rd cap (synth cap F) m = F m := by
  by_cases hm : m.card ≤ cap
  · exact rd_synth_of_le hF hm
  · rw [rd, ite_eq_right hm]
    exact (not_ne_iff.mp fun ne => hm (hc m ne)).symm

end

theorem synth_integral (cap : ℕ) {μ : MeasureZ X} [μ.Finite] {f : X → Ink A → KC}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (θ : K) :
    synth cap (fun m => ∫ᶻ x, f x m ∂μ) θ =
      ∫ᶻ x, synth cap (f x) θ ∂μ := by
  simp only [synth, ← integralZ_const_mul_c]
  exact integralZ_swap_finite ((lifts_ph _ (.fst .id) (.const _)).mul
    (hf.comp (.pair (.snd .id) (.fst .id)) fun _ h => ⟨h.2, Set.mem_univ _⟩))

end Ghost

namespace Ink

/-! ## Small fibers of addition -/

open Classical

section

variable {B : Type}

omit [Zoom] [GenericTheory] [Reps A R] [Tabular A]
/-- Sum over pairs of total ink `k`. Multiplicity one on pairs. -/
def splits [AddCommMonoid B] (H : Ink A → Ink A → B) (k : Ink A) : B :=
  ∑ p ∈ k.antidiagonal.toFinset, H p.1 p.2

variable [AddCommMonoid B]

theorem splits_congr {H J : Ink A → Ink A → B} {k : Ink A}
    (h : ∀ m n, m+n = k → H m n = J m n) : splits H k = splits J k :=
  Finset.sum_congr rfl (fun _ hp => h _ _ (Multiset.mem_antidiagonal.mp
    (Multiset.mem_toFinset.mp hp)))

theorem splits_zero {H : Ink A → Ink A → B} {k : Ink A}
    (h : ∀ m n, m+n = k → H m n = 0) : splits H k = 0 :=
  Finset.sum_eq_zero (fun _ hp => h _ _ (Multiset.mem_antidiagonal.mp
    (Multiset.mem_toFinset.mp hp)))

end

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {cap : ℕ}

private theorem countZ_pair (i j : Ink A) (hi : i.card ≤ cap) (hj : j.card ≤ cap)
    (x : B) :
    ∫ᶻ m, ∫ᶻ n, (if (m,n) = (i,j) then x else 0) ∂countZ A cap ∂countZ A cap = x := by
  rw [countZ_single hi]
  · rw [countZ_single hj]
    · rw [ite_eq_left rfl]
    · exact fun _ _ ne => ite_eq_right (fun eq => ne (congrArg Prod.snd eq))
  · intro m _ ne
    refine Eq.trans ?_ (integralZ_zero (countZ A cap))
    exact integralZ_congr fun _ _ => ite_eq_right (fun eq => ne (congrArg Prod.fst eq))

theorem splits_eq (H : Ink A → Ink A → B) {k : Ink A}
    (hk : k.card ≤ cap) :
    splits H k =
      ∫ᶻ m, ∫ᶻ n, (if m+n = k then H m n else 0) ∂countZ A cap ∂countZ A cap := by
  have e (m n : Ink A) : (if m+n = k then H m n else 0) =
      ∑ p ∈ k.antidiagonal.toFinset, (if (m,n) = p then H p.1 p.2 else 0) := by
    rw [Finset.sum_ite_eq]
    simp only [Multiset.mem_toFinset, Multiset.mem_antidiagonal]
  simp only [e, integralZ_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hp), Multiset.card_add] at hk
  exact (countZ_pair _ _ (by omega) (by omega) _).symm

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {X T : Type} [Reps X T] {s : Set X}

theorem lifts_splits {k : X → Ink A} {H : X → Ink A → Ink A → B}
    (hk : LiftsOn k s)
    (h : LiftsOn (fun p : X × Ink A × Ink A => H p.1 p.2.1 p.2.2) (s ×ˢ Set.univ)) :
    LiftsOn (fun x => splits (H x) (k x)) s := by
  refine LiftsOn.glue (fun cap x => (k x).card ≤ cap)
    (fun cap => (hk.ms_card.standard (· ≤ cap)).detect)
    (fun _ _ => ⟨_, le_rfl⟩) (fun cap => ?_)
  suffices h' : LiftsOn (fun x =>
      ∫ᶻ m, ∫ᶻ n, (if m+n = k x then H x m n else 0) ∂countZ A cap ∂countZ A cap) s from
    (h'.mono (fun _ hm => hm.1)).congr fun _ hm => (splits_eq _ hm.2).symm
  exact LiftsOn.integralZ_finite <| LiftsOn.integralZ_finite <|
    LiftsOn.if_then_else
      (.eq (.ms_add (.snd (.fst .id)) (.snd .id))
        (hk.comp (.fst (.fst .id)) (fun _ hp => hp.1.1)))
      (h.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
        (fun _ hp => ⟨hp.1.1, Set.mem_univ _⟩))
      (.const _)

theorem countZ_splits {H : Ink A → Ink A → B} (h : Lifts (Function.uncurry H))
    (hc : ∀ m n, H m n ≠ 0 → m.card + n.card ≤ cap) :
    ∫ᶻ k, splits H k ∂countZ A cap =
      ∫ᶻ m, ∫ᶻ n, H m n ∂countZ A cap ∂countZ A cap := by
  let F (k m n : Ink A) := if k = m+n then H m n else 0
  let μ := countZ A cap
  have hf : Lifts (fun p : (Ink A × Ink A) × Ink A => F p.1.1 p.1.2 p.2) :=
    .if_then_else (.eq (.fst (.fst .id)) (.ms_add (.snd (.fst .id)) (.snd .id)))
      (.post (.pair (.snd (.fst .id)) (.snd .id)) h) (.const _)
  calc
    _ = ∫ᶻ k, ∫ᶻ m, ∫ᶻ n, F k m n ∂μ ∂μ ∂μ := by
      apply integralZ_congr
      intro k hk
      dsimp only
      rw [splits_eq H hk]
      simp only [μ, F, eq_comm (a := k)]
    _ = ∫ᶻ m, ∫ᶻ k, ∫ᶻ n, F k m n ∂μ ∂μ ∂μ :=
      integralZ_swap_finite (.integralZ_finite (hf.restrict _))
    _ = _ := by
      refine integralZ_congr fun m _ => ?_
      rw [integralZ_swap_finite]
      · refine integralZ_congr fun n _ => ?_
        by_cases h0 : H m n = 0
        · simp only [F, h0, ite_self, integralZ_zero]
        · have hmn : (m+n).card ≤ cap := by rw [Multiset.card_add]; exact hc _ _ h0
          exact (countZ_single (f := fun k => F k m n) hmn (fun _ _ ne => ite_eq_right ne)).trans
            (ite_eq_left rfl)
      · exact hf.comp (.pair (.pair (.fst .id) (.const m)) (.snd .id)) (Set.mapsTo_univ ..)

end Ink

namespace Ghost

/-! ## Convolution -/

variable {X T : Type} [Reps X T] {s : Set X}
variable {cap : ℕ} {F G : Ink A → KC}

omit [Reps A R] [GenericTheory] [Tabular A] in
theorem conv_eq (F G : Ink A → KC) :
    conv F G = Ink.splits (fun m n => F m * G n) :=
  rfl

omit [Reps A R] [GenericTheory] [Tabular A] in
theorem conv_ne {k : Ink A} (hk : conv F G k ≠ 0) :
    ∃ m n, m + n = k ∧ F m ≠ 0 ∧ G n ≠ 0 := by
  by_contra h
  exact hk (Ink.splits_zero fun m n he => not_ne_iff.mp fun ne =>
    h ⟨m,n,he,mul_ne_zero_iff.mp ne⟩)

theorem lifts_conv {k : X → Ink A} {f g : X → Ink A → KC}
    (hk : LiftsOn k s) (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (hg : LiftsOn (Function.uncurry g) (s ×ˢ Set.univ)) :
    LiftsOn (fun x => conv (f x) (g x) (k x)) s :=
  Ink.lifts_splits (H := fun x m n => f x m * g x n) hk (.mul
    (hf.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ h => ⟨h.1, Set.mem_univ _⟩))
    (hg.comp (.pair (.fst .id) (.snd (.snd .id))) (fun _ h => ⟨h.1, Set.mem_univ _⟩)))

omit [Reps A R] [GenericTheory] [Tabular A] in
theorem conv_twist (F G : Ink A → KC) {w : Ink A → KC}
    (hw : ∀ m n, w (m+n) = w m * w n) (k : Ink A) :
    w k * conv F G k = conv (fun m => w m * F m) (fun m => w m * G m) k := by
  classical
  unfold conv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  dsimp only
  rw [← Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hp), hw, mul_mul_mul_comm]

theorem countZ_conv (hF : Lifts F) (hG : Lifts G)
    (hc : ∀ m n, F m ≠ 0 → G n ≠ 0 → m.card + n.card ≤ cap) :
    integralZ (Ink.countZ A cap) (conv F G) =
      integralZ (Ink.countZ A cap) F * integralZ (Ink.countZ A cap) G := by
  rw [conv_eq, Ink.countZ_splits]
  · simp only [integralZ_const_mul_c, integralZ_mul_const_c]
  · exact .mul (.post (.fst .id) hF) (.post (.snd .id) hG)
  · exact fun m n ne => hc m n (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)

theorem synth_conv (hF : Lifts F) (hG : Lifts G)
    (hc : ∀ m n, F m ≠ 0 → G n ≠ 0 → m.card + n.card ≤ cap) (θ : K) :
    synth cap (conv F G) θ = synth cap F θ * synth cap G θ := by
  let w : Ink A → KC := fun m => ph cap m θ
  have hw : Lifts w := lifts_ph _ .id (.const _)
  exact (integralZ_congr fun k _ =>
      conv_twist F G (w := w) (fun _ _ => ph_add ..) k).trans <|
    countZ_conv (hw.mul hF) (hw.mul hG)
      (fun m n hm hn => hc m n (right_ne_zero_of_mul hm) (right_ne_zero_of_mul hn))

end Ghost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
