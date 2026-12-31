module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hinge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamCompact
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window

/-!
# Single-color compact seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Seam

variable {p q : Seam G} {K : OpenNormalSubgroup G} {g : G} {T B C : ℝ}

theorem Solid.zero : Solid K g 0 := by
  refine ⟨le_rfl, ?_, Level.zero, fun _ h => (h rfl).elim⟩
  exact HasCompactSupport.zero

theorem Solid.add (hp : p.Solid K g) (hq : q.Solid K g) : (p + q).Solid K g := by
  refine ⟨add_nonneg hp.nonneg hq.nonneg, hp.compact.add hq.compact, hp.level.add hq.level,
    fun z hz => ?_⟩
  by_cases h : p z = 0
  · rw [Seam.add_apply, h, zero_add] at hz
    exact hq.mono z hz
  · exact hp.mono z h

theorem Solid.smul (hp : p.Solid K g) (ht : 0 ≤ T) : (T • p).Solid K g :=
  ⟨smul_nonneg ht hp.nonneg, hp.compact.mul_left, hp.level.smul T,
    fun z hz => hp.mono z (right_ne_zero_of_mul hz)⟩

theorem support_translate (t : ℝ) (z : TimeGroup G) (h : p.translate t z ≠ 0) :
    p (advance (-t) z) ≠ 0 :=
  right_ne_zero_of_mul (mt (Eq.trans (p.translate_apply t z)) h)

theorem InBox.translate_at (h : p.InBox T) (t : ℝ) (z : TimeGroup G)
    (hz : p.translate t z ≠ 0) : |z.1.toAdd - t| ≤ T :=
  h _ (support_translate t z hz)

theorem InBox.translate (h : p.InBox T) (t : ℝ) :
    (p.translate t).InBox (T + |t|) := by
  intro z hz
  rw [← sub_add_cancel z.1.toAdd t]
  exact (abs_add_le ..).trans (add_le_add (h.translate_at t z hz) le_rfl)

theorem InBox.smul (h : p.InBox T) (r : ℝ) : (r • p).InBox T :=
  fun z hz => h z (right_ne_zero_of_mul hz)

theorem compact_translate [CompactSpace G] (hc : HasCompactSupport p) (t : ℝ) :
    HasCompactSupport (p.translate t) :=
  ((exists_box hc).choose_spec.translate t).compact

theorem Solid.translate [CompactSpace G] (hp : p.Solid K g) (t : ℝ) :
    (p.translate t).Solid K g :=
  ⟨by simpa using translate_mono t hp.nonneg, compact_translate hp.compact t,
    hp.level.translate t, fun z hz => hp.mono (advance (-t) z) (support_translate t z hz)⟩

theorem exists_short (hc : HasCompactSupport p) : ∃ B, p.Short B := by
  obtain ⟨T, h⟩ := exists_box hc
  exact ⟨2*T+1, -T, T, by linarith, fun z hz => abs_le.mp (h z hz)⟩

theorem Short.mono (h : p.Short B) (le : B ≤ C) : p.Short C := by
  obtain ⟨l, u, hu, e⟩ := h
  exact ⟨l, u, hu.trans_le le, e⟩

theorem Short.sub (h : p.Short B) (hs : ∀ z, q z ≠ 0 → p z ≠ 0) : q.Short B := by
  obtain ⟨l, u, hu, e⟩ := h
  exact ⟨l, u, hu, fun z hz => e z (hs z hz)⟩

theorem Short.smul (h : p.Short B) (r : ℝ) : (r • p).Short B :=
  h.sub fun _ hz => right_ne_zero_of_mul hz

theorem Short.translate (h : p.Short B) (t : ℝ) : (p.translate t).Short B := by
  obtain ⟨l, u, hu, e⟩ := h
  refine ⟨l+t, u+t, by linarith, fun z hz => ?_⟩
  have he := e _ (support_translate t z hz)
  rw [advance_time, ← sub_eq_add_neg] at he
  exact ⟨le_sub_iff_add_le.mp he.1, sub_le_iff_le_add.mp he.2⟩

open Multiplicative

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Place an arbitrary effective, compact smooth bump on one color. -/
theorem place (K : OpenNormalSubgroup G) (g : G) {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ p : Seam G, p.Solid K g ∧ ∀ z, g⁻¹ * z.2 ∈ K → p z = f z.1.toAdd := by
  classical
  let u (z : TimeGroup G) := if g⁻¹ * z.2 ∈ K then f z.1.toAdd else 0
  have hf : Factors u K := by
    intro t x k hk
    dsimp [u]
    rw [← mul_assoc]
    have e : g⁻¹ * x * k ∈ K ↔ g⁻¹ * x ∈ K :=
      ⟨fun h => by
        rw [← mul_inv_cancel_right (g⁻¹ * x) k]; exact K.mul_mem h (K.inv_mem hk), fun h => K.mul_mem h hk⟩
    simp only [e]
  have us (x : G) : ContDiff ℝ ∞ (fun t => u (ofAdd t,x)) := by
    by_cases h : g⁻¹ * x ∈ K <;> simp [u, h, hs, contDiff_const]
  have uc (x : G) : HasCompactSupport (fun t => u (ofAdd t,x)) := by
    by_cases h : g⁻¹ * x ∈ K
    · simpa [u, h]
    · simp only [u, ite_eq_right h]; exact HasCompactSupport.zero
  let p := ofCompact u hf us uc
  have hu (z) (hz : p z ≠ 0) : g⁻¹ * z.2 ∈ K :=
    of_not_not (fun h => hz (ite_eq_right h))
  have ev (z : TimeGroup G) (hz : g⁻¹ * z.2 ∈ K) : p z = f z.1.toAdd := ite_eq_left hz
  obtain ⟨T, hT⟩ := (show IsCompact (tsupport f) from hc).bddAbove_image
    continuous_id.abs.continuousOn
  have hb : p.InBox T := by
    intro z hz
    rw [ev z (hu z hz)] at hz
    exact hT ⟨_, subset_closure hz, rfl⟩
  refine ⟨p, ⟨fun z => ?_, hb.compact, hf, hu⟩, ev⟩
  change 0 ≤ u z
  exact ite_nonneg (hn _) le_rfl

theorem canopy (K : OpenNormalSubgroup G) (g : G) (hT : 0 ≤ T) :
    ∃ p : Seam G, p.Solid K g ∧ ∀ z, |z.1.toAdd| ≤ T → g⁻¹ * z.2 ∈ K → p z = 1 := by
  have hc : HasCompactSupport (Window.lamp T) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal
      (fun _ h => abs_le.mp (Window.lamp_support hT h).le) isClosed_Icc)
  obtain ⟨p, hp, e⟩ := place K g (Window.lamp_nonneg hT) (Window.lamp_bound T 0).smooth hc
  exact ⟨p, hp, fun z hz hk => (e z hk).trans (Window.lamp_one hz)⟩

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
