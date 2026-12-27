module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

section Tight
variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {I J : Type*} {X Y Z : I → C} {f g : ∀ i, X i ⟶ Y i}

/-- Uniform decay of costs at increasing output radius. -/
def Tight (f : ∀ i, X i ⟶ Y i) : Prop :=
  Tendsto (fun t => ⨆ i, ocost (f i) t) atTop (𝓝 0)

theorem tight_iff : Tight f ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ t : ℝ, ∀ i, ocost (f i) t ≤ ε := by
  refine ⟨fun h ε hε => ?_, fun h => ?_⟩
  · obtain ⟨t, ht⟩ := (h.eventually (ge_mem_nhds hε)).exists
    exact ⟨t, iSup_le_iff.mp ht⟩
  · refine tendsto_order.2 ⟨fun b hb => False.elim (not_lt_bot hb), fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    obtain ⟨t, ht⟩ := h δ hδ
    filter_upwards [eventually_ge_atTop t] with s hs
    exact lt_of_le_of_lt (iSup_le fun i => (ocost_mono _ hs).trans (ht i)) hδε

theorem Tight.exists (hf : Tight f) {ε : ℝ≥0∞} (h : 0 < ε) :
    ∃ t : ℝ, ∀ i, ocost (f i) t ≤ ε := tight_iff.mp hf _ h

theorem Tight.exists_one (hf : Tight f) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, ocost (f i) t ≤ 1 := by
  obtain ⟨t, ht⟩ := hf.exists zero_lt_one
  exact ⟨max 0 t, le_max_left .., fun i => (ocost_mono _ (le_max_right ..)).trans (ht i)⟩

theorem Tight.const {X Y : C} (f : X ⟶ Y) : Tight (fun _ : I => f) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ocost_tendsto f)
  · exact fun _ => bot_le
  · exact fun _ => iSup_le fun _ => le_rfl

theorem Tight.reindex (hf : Tight f) (u : J → I) : Tight (fun i => f (u i)) := by
  rw [tight_iff]
  exact fun _ h => (hf.exists h).imp fun _ ht i => ht (u i)

theorem Tight.contractive (hf : ∀ i, ocost (f i) 0 = 0) : Tight f := by
  rw [tight_iff]
  intro ε hε
  exact ⟨0, fun i => (hf i).le.trans hε.le⟩

theorem Tight.id (X : I → C) : Tight (fun i => 𝟙 (X i)) :=
  Tight.contractive fun _ => ocost_id _ le_rfl

theorem Tight.zero : Tight (fun i => (0 : X i ⟶ Y i)) :=
  Tight.contractive fun _ => ocost_zero _

theorem Tight.neg (hf : Tight f) : Tight (fun i => -f i) := by
  simpa [Tight]

theorem Tight.add (hf : Tight f) (hg : Tight g) : Tight (fun i => f i + g i) := by
  rw [tight_iff]
  intro ε hε
  have h : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨s, hs⟩ := hf.exists h
  obtain ⟨t, ht⟩ := hg.exists h
  refine ⟨Real.log (Real.exp s + Real.exp t), fun i => (ocost_add _ _ ?_).trans
    ((add_le_add (hs i) (ht i)).trans (ENNReal.add_halves _).le)⟩
  rw [Real.exp_log (by positivity)]

theorem Tight.sub (hf : Tight f) (hg : Tight g) : Tight (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Tight.comp {g : ∀ i, Y i ⟶ Z i} (hf : Tight f) (hg : Tight g) :
    Tight (fun i => f i ≫ g i) := by
  rw [tight_iff]
  intro ε hε
  have h : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨s, hs⟩ := hf.exists h
  obtain ⟨t, ht⟩ := hg.exists h
  exact ⟨s+t, fun i => (ocost_comp _ _ _ _).trans
    ((add_le_add (hs i) (ht i)).trans (ENNReal.add_halves _).le)⟩

end Tight


section Rapid

variable {I J : Type*} {X Y Z : I → Ban 𝕜 P}
  {f g : ∀ i, X i ⟶ Y i}

@[simp]
theorem tight_real_iff : Tight (fun i => (f i).real) ↔ Tight f := by simp [Tight]

alias ⟨_, Tight.real⟩ := tight_real_iff

/-- Tight, and at output precision `exp(-t)` approximable at bounded cost
by a map via a space of polynomial dimension. We use real restrictions
to measure all determinants, so real-linear approximants suffice. -/
structure Rapid (f : ∀ i, X i ⟶ Y i) : Prop where
  tight : Tight f
  approximation : ∃ p : Growth, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ i t, 1 ≤ t →
    ∃ (Z : Ban ℝ P) (a : (X i).real ⟶ Z) (b : Z ⟶ (Y i).real),
      Z.rank ≤ ENNReal.ofReal (p t) ∧ ocost ((f i).real - a ≫ b) (-t) ≤ c

theorem Rapid.reindex (hf : Rapid f) (u : J → I) : Rapid (fun i => f (u i)) := by
  obtain ⟨p,c,hc,h⟩ := hf.approximation
  exact ⟨hf.tight.reindex _, p,c,hc, fun j => h (u j)⟩

@[simp]
theorem rapid_real_iff : Rapid (fun i => (f i).real) ↔ Rapid f :=
  ⟨fun h => ⟨tight_real_iff.1 h.tight, h.approximation⟩,
   fun h => ⟨h.tight.real, h.approximation⟩⟩

alias ⟨_, Rapid.real⟩ := rapid_real_iff


theorem Rapid.comp_right {g : ∀ i, Y i ⟶ Z i} (hf : Rapid f) (hg : Tight g) :
    Rapid (fun i => f i ≫ g i) := by
  obtain ⟨s,hs,hs'⟩ := hg.real.exists_one
  obtain ⟨p,c,hc,h⟩ := hf.approximation
  refine ⟨hf.tight.comp hg, p.comp (Growth.id + .const s), c+1, by simp [hc], ?_⟩
  intro i t ht
  obtain ⟨W,a,b,hw,hab⟩ := h i (t+s) (by linarith)
  refine ⟨W,a,b ≫ (g i).real, ?_, ?_⟩
  · simpa [abs_of_nonneg hs, max_eq_right (zero_le_one.trans ht)]
  · rw [Ban.comp_real, ← Category.assoc, ← Preadditive.sub_comp, show -t = -(t+s)+s by ring]
    exact (ocost_comp _ _ _ _).trans (add_le_add hab (hs' i))

theorem Rapid.comp_left {g : ∀ i, Y i ⟶ Z i} (hg : Rapid g) (hf : Tight f) :
    Rapid (fun i => f i ≫ g i) := by
  obtain ⟨s,hs,hs'⟩ := hf.real.exists_one
  obtain ⟨p,c,hc,h⟩ := hg.approximation
  refine ⟨hf.comp hg.tight, p.comp (Growth.id + .const s), 1+c, by simp [hc], ?_⟩
  intro i t ht
  obtain ⟨W,a,b,hw,hab⟩ := h i (t+s) (by linarith)
  refine ⟨W,(f i).real ≫ a,b, ?_, ?_⟩
  · simpa [abs_of_nonneg hs, max_eq_right (zero_le_one.trans ht)]
  · rw [Ban.comp_real, Category.assoc, ← Preadditive.comp_sub, show -t = s + -(t+s) by ring]
    exact (ocost_comp _ _ _ _).trans (add_le_add (hs' i) hab)

theorem Rapid.neg (hf : Rapid f) : Rapid (fun i => -f i) := by
  simpa using hf.comp_right (Tight.id Y).neg

theorem Rapid.of_factor (hf : Tight f) {Z : I → Ban ℝ P}
    (a : ∀ i, (X i).real ⟶ Z i) (b : ∀ i, Z i ⟶ (Y i).real)
    (hab : ∀ i, a i ≫ b i = (f i).real)
    {r : ℝ} (hr : ∀ i, (Z i).rank ≤ ENNReal.ofReal r) : Rapid f := by
  refine ⟨hf, .const r, 0, by simp, fun i t _ => ⟨_, a i, b i, ?_, ?_⟩⟩
  · exact (hr i).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  · simp [hab]

end Rapid

/-- Rapid approximability without parameter. -/
def Fast {X Y : Ban 𝕜 P} (f : X ⟶ Y) : Prop := Rapid (fun _ : Unit => f)

theorem Rapid.fast {I : Type*} {X Y : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i}
    (hf : Rapid f) (i : I) : Fast (f i) :=
  hf.reindex (fun _ => i)

variable {X Y Z : Ban 𝕜 P} {f : X ⟶ Y}

theorem Fast.rapid {I : Type*} (hf : Fast f) : Rapid (fun _ : I => f) :=
  Rapid.reindex hf (fun _ => ())

@[simp] theorem fast_real_iff : Fast f.real ↔ Fast f := rapid_real_iff

alias ⟨_, Fast.real⟩ := fast_real_iff


theorem Fast.comp_right (hf : Fast f) (g : Y ⟶ Z) : Fast (f ≫ g) :=
  Rapid.comp_right hf (Tight.const g)

theorem Fast.comp_left (hf : Fast f) (g : Z ⟶ X) : Fast (g ≫ f) :=
  Rapid.comp_left hf (Tight.const g)

theorem Fast.neg (hf : Fast f) : Fast (-f) := Rapid.neg hf

@[simp] theorem fast_neg_iff : Fast (-f) ↔ Fast f :=
  ⟨fun h => neg_neg f ▸ h.neg, Fast.neg⟩

theorem fast_iso_comp_iff (g : Z ⟶ X) [IsIso g] : Fast (g ≫ f) ↔ Fast f :=
  ⟨fun h => by simpa using h.comp_left (inv g), fun h => h.comp_left g⟩

theorem fast_comp_iso_iff (g : Y ⟶ Z) [IsIso g] : Fast (f ≫ g) ↔ Fast f :=
  ⟨fun h => by simpa using h.comp_right (inv g), fun h => h.comp_right g⟩

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
