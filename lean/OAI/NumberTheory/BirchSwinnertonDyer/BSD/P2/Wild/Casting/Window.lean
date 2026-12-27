module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic

/-!
# Partition of positive times by rational place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}
variable {u : Place ℚ}

/-- Time of the nth tick of p (positive for n positive). -/
def tick (p : FPlace ℚ) (n : ℕ) : ℝ := n * Real.log p.p

def bells (p : FPlace ℚ) : Set ℝ :=
  tick p '' Ioi 0

def clean : Set ℝ := Ioi 0 \ ⋃ p, bells p

def window : Place ℚ → Set ℝ
  | .finite p => bells p
  | .infinite _ => clean

def box (F : Level) (s : Set ℝ) : Set F.Time := {x | x.t ∈ s}

variable {p q : FPlace ℚ}

lemma p_log_pos (p : FPlace ℚ) : 0 < Real.log p.p :=
  Real.log_pos (by exact_mod_cast p.p.2.one_lt)

lemma tick_pos (p : FPlace ℚ) {n} (hn : 0 < n) : 0 < tick p n :=
  mul_pos (Nat.cast_pos.mpr hn) (p_log_pos p)

lemma mem_bells (p : FPlace ℚ) {n} (hn : 0 < n) : tick p n ∈ bells p :=
  mem_image_of_mem _ hn

lemma bells_countable (p : FPlace ℚ) : (bells p).Countable := (to_countable _).image _

lemma clean_meas : MeasurableSet clean := measurableSet_Ioi.diff (countable_iUnion bells_countable).measurableSet

lemma clean_full : ∀ᵐ t ∂volume, 0 < t → t ∈ clean := by
  rw [ae_iff]
  refine measure_mono_null ?_ ((countable_iUnion bells_countable).measure_zero _)
  exact fun _ h => by_contra fun n => h (fun p => ⟨p,n⟩)

lemma clean_near : ∃ δ > (0:ℝ), Ioo 0 δ ⊆ clean := by
  use Real.log 2, Real.log_pos (by norm_num)
  intro t ht
  refine ⟨ht.1, fun m => ?_⟩
  obtain ⟨p,n,hn,rfl⟩ := mem_iUnion.mp m
  apply ht.2.not_ge
  exact (Real.log_le_log (by norm_num) (by exact_mod_cast p.p.2.two_le)).trans
    (le_mul_of_one_le_left (p_log_pos p).le (by exact_mod_cast Nat.succ_le_of_lt hn))

lemma bells_unique {t} (h : t ∈ bells p) (g : t ∈ bells q) : p = q := by
  obtain ⟨n, hn : 0 < n, rfl⟩ := h
  obtain ⟨m,-,e⟩ := g
  have hp : Nat.Prime p.p := p.p.2
  have hq : Nat.Prime q.p := q.p.2
  have hs : (q.p : ℕ)^m = (p.p : ℕ)^n :=
    Nat.cast_injective (R := ℝ) (Real.log_injOn_pos
      (mem_Ioi.mpr (Nat.cast_pos.mpr (pow_pos hq.pos _)))
      (mem_Ioi.mpr (Nat.cast_pos.mpr (pow_pos hp.pos _))) (by simpa [Real.log_pow,tick] using e))
  have pe : p.p = q.p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp hq).mp
    (hp.dvd_of_dvd_pow (n := m) (hs ▸ dvd_pow_self _ hn.ne')))
  rw [← p.below_self, ← q.below_self, FPlace.below_rat, FPlace.below_rat, pe]

lemma window_meas (u) : MeasurableSet (window u) := by
  cases u
  · exact (bells_countable _).measurableSet
  · exact clean_meas

lemma window_pos (u) : window u ⊆ Ioi 0 := by
  cases u
  · rintro _ ⟨n,hn,rfl⟩; exact tick_pos _ hn
  · exact sdiff_subset

lemma find_window {t : ℝ} (ht : 0 < t) : ∃ u, t ∈ window u := by
  by_cases h : t ∈ ⋃ p, bells p
  · obtain ⟨p,h⟩ := mem_iUnion.mp h
    exact ⟨.finite p,h⟩
  · exact ⟨.infinite ratInf, ht,h⟩

lemma window_unique {v t} (hu : t ∈ window u) (hv : t ∈ window v) : u = v := by
  cases u <;> cases v
  · exact congrArg _ (bells_unique hu hv)
  · exact (hv.2 (mem_iUnion.mpr ⟨_,hu⟩)).elim
  · exact (hu.2 (mem_iUnion.mpr ⟨_,hv⟩)).elim
  · exact congrArg _ (Subsingleton.elim ..)

lemma gamma_window (w : Place F) :
    ∀ᵐ x ∂gamma F w, 0 < x.t → x.t ∈ window (w.below ℚ) := by
  cases w with
  | finite w =>
    filter_upwards [ae_gamma_mem_deck w] with x hx pos
    obtain ⟨j,hj,-⟩ := hx
    change x.t = j * Real.log w.p at hj
    have hj' : (0:ℝ) < j := pos_of_mul_pos_left (by rwa [← hj]) (log_pos w).le
    lift j to ℕ using by exact_mod_cast hj'.le
    refine ⟨j, mem_Ioi.mpr (by exact_mod_cast hj'), ?_⟩
    rw [tick,w.p_below ℚ,hj]
    norm_cast
  | infinite w =>
    rw [ae_iff,gamma_infinite_apply]
    change (∫⁻ _ in {t | ¬(0 < t → t ∈ clean)}, _) +
      (∫⁻ _ in {t | ¬(0 < t → t ∈ clean)}, _) = 0
    rw [Measure.restrict_eq_zero.mpr (ae_iff.mp clean_full)]
    simp

lemma gamma_wrong (w : Place F) (ne : w.below ℚ ≠ u) : gamma F w (box F (window u)) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (gamma_window w))
  exact fun _ hx h => ne (window_unique (h (window_pos _ hx)) hx)

variable {s t : Set ℝ}

lemma box_mono (h : s ⊆ t) : box F s ⊆ box F t := fun _ hx => h hx

lemma box_meas (hs : MeasurableSet s) : MeasurableSet (box F s) :=
  hs.preimage TimeType.measurable_t

lemma box_notMem (hs : s ⊆ Ioi 0) : 1 ∉ box F s := fun m => lt_irrefl (0 : ℝ) (hs m)

lemma box_good (hs : IsCompact s) (hne : 0 ∉ s) : Good (box F s) :=
  ⟨TimeType.isCompact_preimage_t hs,hne⟩

lemma pull_box (e : F ≤ L) : Level.restrTime e ⁻¹' box F s = box L s := rfl

lemma Scene.axis (S : C.Scene ω) (F L : Level) (hs : MeasurableSet s) (h : s ⊆ Ioi 0) :
    C.xi F ω (box F s) = C.xi L ω (box L s) := by
  rw [← S.project (L := F ⊔ L) le_sup_left _ (box_meas hs) (box_notMem h),
    ← S.project (L := F ⊔ L) le_sup_right _ (box_meas hs) (box_notMem h), pull_box,pull_box]

lemma axis_total (F L : Level) (hs : MeasurableSet s) (h : s ⊆ Ioi 0) :
    gammaTotal F (box F s) = gammaTotal L (box L s) := by
  rw [← gammaTotal_preimage_restr (F := F ⊔ L) le_sup_left (box_meas hs) (box_notMem h),
    ← gammaTotal_preimage_restr (F := F ⊔ L) le_sup_right (box_meas hs) (box_notMem h), pull_box,pull_box]

/-- Put agreement on windows together, extending through negative times. -/
lemma Inverts.assemble {μ ν : Measure F.Time} (h : Inverts μ) (k : Inverts ν)
    (w : ∀ u, Agree μ ν (box F (window u))) :
    Agree μ ν (box F {0}ᶜ) := by
  have ag : Agree μ ν (box F (Ioi 0)) := (Agree.iUnion w).mono (by
    intro x hx
    exact mem_iUnion.mpr (find_window hx))
  apply (ag.union (h.flip k (box_meas measurableSet_Ioi) ag)).mono
  intro x hx
  rcases lt_or_gt_of_ne (show x.t ≠ 0 from hx) with n|p
  · exact Or.inr (neg_pos.mpr n)
  · exact Or.inl p

lemma onLine_of_nonzero (C : Casting) (w : Place F) (a : ℝ)
    (eq : Agree (C.xi F ω) (ENNReal.ofReal a • gamma F w) (box F {0}ᶜ)) : C.OnLine F w ω a := by
  rw [OnLine,← Measure.restrict_smul]
  have one : Agree (C.xi F ω) (ENNReal.ofReal a • gamma F w) {1} :=
    Agree.of_null (C.xi_one F ω) (by simp)
  apply (eq.union one).mono
  intro x hx
  exact if h : x.t = 0 then Or.inr (TimeType.ext h hx) else Or.inl h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
