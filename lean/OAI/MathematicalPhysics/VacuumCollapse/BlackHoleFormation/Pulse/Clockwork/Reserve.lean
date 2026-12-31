module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PulseChartSpec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews.NewsCalculus

/-!
# Controls on pulses

Some moment and support utilities; lifting the finite-dimensional readings.
The lifts will only use compact pulses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SNews
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching.News

/-- Memory. -/
def D : SNews →L[ℝ] (V 3 → Mat 3 3) where
  toFun n := memory n.val
  map_add' f g := memory_add f.schwartz g.schwartz
  map_smul' c _ := memory_smul c _
  cont := continuous_memory

/-- Bracket with a fixed pulse. -/
def B (φ : SNews) : SNews →L[ℝ] (V 3 → ℝ) where
  toFun n := bracket n.val φ.val
  map_add' f g := bracket_add_left f.schwartz g.schwartz φ.schwartz
  map_smul' c _ := bracket_smul_left c _ _
  cont := by
    refine continuous_iff_continuousAt.mpr fun f => tendsto_pi_nhds.mpr fun N => ?_
    by_cases h : N = 0
    · subst N
      simp [fun g : SNews => g.schwartz.toSmooth.bracket_zero]
    exact (tendsto_bracket tendsto_id tendsto_const_nhds h).tendsto_apply tendsto_const_nhds

lemma B_comm (φ w : SNews) : B φ w = B w φ := bracket_comm ..

/-- Angular energy. -/
def I (w : SNews) := B w w

lemma I_add (w v : SNews) :
    I (w + v) = I w + I v + (2:ℝ) • B v w :=
  energy_add w.schwartz v.schwartz

lemma B_eq {w v y z : SNews} (h : ∀ N ∈ sky, B w y N = B v z N) : B w y = B v z := by
  funext N
  change bracket y.val w.val N = bracket z.val v.val N
  by_cases hn : N = 0
  · rw [hn,y.schwartz.toSmooth.bracket_zero,z.schwartz.toSmooth.bracket_zero]
  rw [← y.schwartz.toSmooth.bracket_dir w.schwartz.toSmooth,
      ← z.schwartz.toSmooth.bracket_dir v.schwartz.toSmooth]
  exact h _ (rad_dir hn)

lemma I_eq {w v : SNews} (h : ∀ N ∈ sky, I w N = I v N) : I w = I v := B_eq h

/-- Waves supported in a time window. -/
def window (s : Set ℝ) : Submodule ℝ SNews where
  carrier := {w | ∀ p, p 0 ∉ s → w.val p = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hv hw p hp := by simp [hv p hp, hw p hp]
  smul_mem' _ _ hw p hp := by simp [hw p hp]

variable {s t : Set ℝ} {v w : SNews} {a b : ℝ}

lemma window_mono (h : s ⊆ t) : window s ≤ window t :=
  fun _ hw p hp => hw p (mt (@h _) hp)

lemma ortho (hv : v ∈ window s) (hw : w ∈ window t) (h : Disjoint s t) : B v w = 0 := by
  refine bracket_disjoint fun p => ?_
  by_cases hp : p 0 ∈ t
  · exact Or.inr (hv p (disjoint_right.mp h hp))
  · exact Or.inl (hw p hp)

lemma window_width (a b : ℝ) :
    ∃ R, ∀ w ∈ window (Icc a b), ∀ p, R ≤ |p 0| → w.val p = 0 := by
  refine ⟨max (-a) b + 1, fun w hw p hp => hw p fun h => ?_⟩
  have : |p 0| ≤ max (-a) b :=
    abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans h.1, h.2.trans (le_max_right ..)⟩
  exact (lt_add_one _).not_ge (hp.trans this)

lemma window_of_radius {R : ℝ} (h : ∀ p, R ≤ |p 0| → w.val p = 0) :
    w ∈ window (Icc (-R) R) :=
  fun p hp => h p (lt_of_not_ge fun h => hp (abs_le.mp h)).le

lemma compact (hw : w ∈ window (Icc a b)) : w.val.CompactTime :=
  let ⟨R, hR⟩ := window_width a b
  ⟨R, hR w hw⟩

variable {q : ℕ}

/-- Split an image. -/
private lemma split (T : SNews →L[ℝ] V q) (E : Submodule ℝ SNews) :
    ∃ L : V q →L[ℝ] SNews, (∀ δ, L δ ∈ E) ∧ ∀ w ∈ E, T (L (T w)) = T w := by
  let f := (T.toLinearMap.comp E.subtype).rangeRestrict
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨L, hL⟩ := g.exists_extend
  refine ⟨⟨E.subtype.comp L, LinearMap.continuous_of_finiteDimensional _⟩,
    fun δ => (L δ).property, fun w hw => ?_⟩
  let y := f ⟨w, hw⟩
  change (f (L y)).val = y.val
  rw [show L y = g y from LinearMap.congr_fun hL y]
  exact congrArg Subtype.val (LinearMap.congr_fun hg y)

private lemma top_window {α : Type*} [PartialOrder α] [WellFoundedGT α]
    {f : ℝ → α} (hf : Monotone f) : ∃ r, ∀ x, f x ≤ f r := by
  obtain ⟨_, -, ⟨r, rfl⟩, h⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ range f) (f 0) ⟨0, rfl⟩
  exact ⟨r, fun x => (hf (le_max_left x r)).trans (h (mem_range_self _) (hf (le_max_right ..)))⟩

/-- For readings coming from compact pulses in E, we can choose lifts in E
linear and supported in a *uniform* bounded window. -/
private lemma reserve (T : SNews →L[ℝ] V q) (E : Submodule ℝ SNews) :
    ∃ (L : V q →L[ℝ] SNews) (R : ℝ), (∀ δ, L δ ∈ E ∧ L δ ∈ window (Icc (-R) R)) ∧
      ∀ w ∈ E, w.val.CompactTime → T (L (T w)) = T w := by
  let K r := E ⊓ window (Icc (-r) r)
  have mono : Monotone (fun r => (K r).map T.toLinearMap) :=
    fun _ _ h => Submodule.map_mono (inf_le_inf_left _ (window_mono
      (Icc_subset_Icc (neg_le_neg h) h)))
  obtain ⟨R, hR⟩ := top_window mono
  obtain ⟨L, mem, eq⟩ := split T (K R)
  refine ⟨L, R, mem, ?_⟩
  rintro w hw ⟨r, hr⟩
  obtain ⟨v, hv, e : T v = T w⟩ := hR r (Submodule.mem_map.mpr
    ⟨w, ⟨hw, window_of_radius hr⟩, rfl⟩)
  rw [← e]
  exact eq v hv

/-- Reading lift for the space of admissible increments. -/
lemma reading_lift (m : Mode) (T : SNews →L[ℝ] V q) :
    ∃ (L : V q →L[ℝ] SNews) (R : ℝ),
      (∀ δ, L δ ∈ NewsBook.admissible m ∧ L δ ∈ window (Icc (-R) R)) ∧
      ∀ δ ∈ T '' (NewsBook.admissible m), T (L δ) = δ := by
  let E := ⨅ (_ : m = .curve), D.ker
  have iff (w : SNews) : w ∈ E ↔ w ∈ NewsBook.admissible m :=
    Submodule.mem_iInf _
  obtain ⟨L, R, hL, e⟩ := reserve T E
  refine ⟨L, R, fun δ => ⟨(iff _).mp (hL δ).1, (hL δ).2⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨u, tend, hu⟩ := approx w
  have tc := T.continuous.comp (L.continuous.comp T.continuous)
  refine (isClosed_eq tc T.continuous).mem_of_tendsto tend (.of_forall fun i =>
    e _ ((iff _).mpr (fun h => ((hu i).2.trans (hw h)))) (hu i).1)

/-- Compensation slots: readings of late compact zero-memory pulses can
be reproduced with such pulses in a fixed interval. This uses only that the
readings are finite-dimensional. Thus, even later, we can choose a modulation
pulse and know any change of readings it causes can be compensated.
-/
structure Reserved (T : SNews →L[ℝ] V q) (R : V q →L[ℝ] SNews) (b a : ℝ) : Prop where
  memory (η) : D (R η) = 0
  support (η) : R η ∈ window (Icc b a)
  lift {w : SNews} : D w = 0 → w ∈ window (Iic a) → w.val.CompactTime → T (R (T w)) = T w

lemma reserved (T : SNews →L[ℝ] V q) (a : ℝ) :
    ∃ b < a, ∃ R, Reserved T R b a := by
  obtain ⟨R, r, h, lift⟩ := reserve T (D.ker ⊓ window (Iic a))
  obtain ⟨b, hb⟩ := exists_lt (min (-r) a)
  refine ⟨b, (lt_min_iff.mp hb).2, R, fun η => (h η).1.1, ?_,
    fun hm hw => lift _ ⟨hm, hw⟩⟩
  intro η p hp
  by_cases eq : p 0 ≤ a
  · exact (h η).2 p fun h => hp ⟨(lt_min_iff.mp hb).1.le.trans h.1, eq⟩
  · exact (h η).1.2 p eq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork
