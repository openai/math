module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window

/-!
# Using reading tests

Basic consequences of `[TestAPI]`, including the simple cost inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X Y L : Type} [Finite X] [Finite Y]

namespace Spectrum
variable {holds : Book N → Set L → Prop} (S : Spectrum p holds)
variable {a : Apt N} {t : ℝ} {x : L → X}
variable {r : Reading p X} {f g : Plane → ℝ}

theorem Accepts.ae {S : Spectrum p holds} (h : S.Accepts a t x r f) :
    ∀ᵐ q ∂Λ Plane, ENNReal.ofReal (f q) ≤ S.profile a t x r q :=
  Λ_ae_ne_zero.mono h.2

variable [ProfileAPI]

theorem accepts_iff (hr : r.Valid) (hf : IsDepth f) :
    S.Accepts a t x r f ↔ Bits holds (0,t) x ∧
      ∀ᵐ q ∂Λ Plane, ENNReal.ofReal (f q) ≤ S.profile a t x r q :=
  ⟨fun h => ⟨h.1, h.ae⟩, fun h => ⟨h.1, S.profile_glue hr hf h.2⟩⟩

theorem profile_site (hx : Bits holds (0,t) x) {v}
    (hx' : Bits holds (a.atTime t v) x) (hr : r.Valid) (q) :
    ENNReal.ofReal ⟪v,q⟫ ≤ S.profile a t x r q :=
  (S.baseline hx hx' q).le_depth hr

end Spectrum

variable [VerticalSystem] [Nontrivial N] [Finite L] [TestAPI]
variable {a : Apt N} {t : ℝ} {x : L → X}
variable {r : Reading p X} {f g : Plane → ℝ}

namespace LocalScene
variable (c : LocalScene p N)

theorem test_le_iff_id [Nonempty X] {s : State c.D.data X}
    (hr : r.Valid) (hf : IsDepth f) :
    c.test a t r f ≤ s ↔ (c.spectrum s).Accepts a t id r f := by
  rw [← c.test_le_iff hr hf, State.pull_id]

theorem accepts_test [Nonempty X] (a t) (hr : r.Valid) (hf : IsDepth f) :
    (c.spectrum (c.test a t r f)).Accepts a t id r f :=
  (c.test_le_iff_id hr hf).mp le_rfl

theorem test_le_of_ae [Nonempty L] {s : State c.D.data L}
    (hr : r.Valid) (hf : IsDepth f) (hx : c.Held s (0,t) x)
    (h : ∀ᵐ q ∂Λ Plane,
      ENNReal.ofReal (f q) ≤ (c.spectrum s).profile a t x r q) :
    (c.test a t r f).pull x ≤ s :=
  (c.test_le_iff hr hf).mpr (((c.spectrum s).accepts_iff hr hf).mpr ⟨hx,h⟩)

omit [TestAPI] in
theorem record_le_test (a t) (r : Reading p X) (f) :
    c.D.record (0,t) id ≤ c.test a t r f := by
  rcases isEmpty_or_nonempty X with h|h
  · exact (Subsingleton.elim ..).le
  rw [test_def]
  exact le_iInf₂ fun _ h => c.held_iff.mp (h ‹_›).1

omit [TestAPI] in
theorem record_le_test_pull (a t) (x : L → X) (r : Reading p X) (f) :
    c.D.record (0,t) x ≤ (c.test a t r f).pull x := by
  simpa only [Scene.pull_record, id_eq] using State.pull_mono x (c.record_le_test a t r f)

omit [TestAPI] in
theorem test_zero (a t) (r : Reading p X) :
    c.test a t r 0 = c.D.record (0,t) id := by
  refine le_antisymm ?_ (c.record_le_test ..)
  rw [test_def]
  exact iInf₂_le _ (fun _ => ⟨c.held_iff.mpr le_rfl, by simp⟩)

theorem test_mono (a t) (hr : r.Valid) (hf : IsDepth f)
    (h : ∀ᵐ q ∂Λ Plane, f q ≤ (g q)⁺) :
    c.test a t r f ≤ c.test a t r g := by
  rcases isEmpty_or_nonempty X with hem|hne
  · exact (Subsingleton.elim ..).le
  rw [c.test_def _ _ _ g]
  refine le_iInf₂ fun s hs => (c.test_le_iff_id hr hf).mpr
    (((c.spectrum s).accepts_iff hr hf).mpr ⟨(hs hne).1, ?_⟩)
  filter_upwards [h, (hs hne).ae] with q h1 h2
  exact (depth_ofReal_le.mpr h1).trans h2

theorem test_max (a t) (hr : r.Valid) (hf : IsDepth f) (hg : IsDepth g) :
    c.test a t r (fun q => max (f q) (g q)) = c.test a t r f ⊔ c.test a t r g := by
  rcases isEmpty_or_nonempty X with hem|hne
  · exact Subsingleton.elim ..
  refine eq_of_forall_ge_iff fun s => ?_
  rw [sup_le_iff, test_le_iff_id _ hr (hf.max hg),
    test_le_iff_id _ hr hf, test_le_iff_id _ hr hg]
  simp only [Spectrum.Accepts, ENNReal.ofReal_max, max_le_iff, forall_and]
  exact ⟨fun ⟨h,h1,h2⟩ => ⟨⟨h,h1⟩,⟨h,h2⟩⟩, fun ⟨⟨h,h1⟩,_,h2⟩ => ⟨h,h1,h2⟩⟩

theorem test_comp_le_iff (u : Y → X) {s : State c.D.data L}
    {y : L → Y} (hy : c.Held s (0,t) y) (hr : r.Valid) (hf : IsDepth f) :
    (c.test a t r f).pull (u ∘ y) ≤ s ↔
    (c.test a t (r.pull u) f).pull y ≤ s := by
  rcases isEmpty_or_nonempty L with hem|hne
  · exact iff_of_true (Subsingleton.elim ..).le (Subsingleton.elim ..).le
  have hy' : Bits (c.holds s) (0,t) y := hy
  rw [test_le_iff _ hr hf, test_le_iff _ (hr.pull u) hf]
  simp only [Spectrum.Accepts, hy'.comp u, hy', true_and,
    (c.spectrum s).profile_comp hy' a u hr]

theorem test_pull (a t) (u : Y → X) (hr : r.Valid) (hf : IsDepth f) :
    c.test a t (r.pull u) f =
    c.D.record (0,t) id ⊔ (c.test a t r f).pull u := by
  refine eq_of_forall_ge_iff fun s => ?_
  rw [sup_le_iff]
  have h (hs : c.D.record (0,t) id ≤ s) :
      (c.test a t r f).pull u ≤ s ↔ c.test a t (r.pull u) f ≤ s := by
    simpa using c.test_comp_le_iff (a := a) u (c.held_iff.mpr hs) hr hf
  constructor
  · intro hh
    have hs := (c.record_le_test ..).trans hh
    exact ⟨hs, (h hs).mpr hh⟩
  · exact fun hh => (h hh.1).mp hh.2

/-- Records already cover a linear depth. -/
theorem test_site {s : State c.D.data L} (hx : c.Held s (0,t) x)
    {v} (hx' : c.Held s (a.atTime t v) x) (hr : r.Valid) :
    (c.test a t r (fun q => ⟪v,q⟫)).pull x ≤ s := by
  rcases isEmpty_or_nonempty L with hem|hne
  · exact (Subsingleton.elim ..).le
  exact (c.test_le_iff hr (.of_continuous (by fun_prop))).mpr
    ⟨hx, fun q _ => (c.spectrum s).profile_site hx hx' hr q⟩

/-- Transport back from a vertical site. -/
theorem test_return {s : State c.D.data L} (hx : c.Held s (0,t) x)
    (hr : r.Valid) (hf : IsDepth f) (hg : IsDepth g) {u : ℝ}
    (h : (c.test a u r g).pull x ≤ s)
    (hle : ∀ᵐ q ∂Λ Plane, f q - (u-t) * q.im ≤ (g q)⁺ ∨ f q ≤ 0) :
    (c.test a t r f).pull x ≤ s := by
  rcases isEmpty_or_nonempty L with hem|hne
  · exact (Subsingleton.elim ..).le
  have hh := (c.test_le_iff hr hg).mp h
  refine c.test_le_of_ae hr hf hx ?_
  filter_upwards [hle, hh.ae] with q hor hq
  rcases hor with hle|hle
  · exact ((c.spectrum s).profile_transport hx hh.1 a hr _ _).mpr
      ((depth_ofReal_le.mpr hle).trans hq)
  · simp [ENNReal.ofReal_of_nonpos hle]

theorem test_cost [Nonempty L] {s : State c.D.data L}
    (hx : c.Held s (0,t) x) (hr : r.Valid) (hf : IsDepth f) :
    s.gap ((c.test a t r f).pull x) ≤
    ∫⁻ q, ENNReal.ofReal r.weight *
      (ENNReal.ofReal (f q) - (c.spectrum s).profile a t x r q) ∂Λ Plane := by
  have h := c.colength (a := a) hx (fun _ : Unit => hr) (fun _ => hf)
  simp only [iSup_const, Reading.balls, iInf_const] at h
  exact h.trans (lintegral_mono (fun _ => Capacity.ball_cost _ hr _))

theorem test_gap (a t) (hr : r.Valid) (hf : IsDepth f) (hg : IsDepth g) :
    (c.test a t r g).gap (c.test a t r f) ≤
    ∫⁻ q, r.modulus (g q) (f q) ∂Λ Plane := by
  rcases isEmpty_or_nonempty X with hem|hne
  · exact (State.gap_eq_zero.mpr (Subsingleton.elim ..).le).le.trans zero_le
  have ha := c.accepts_test a t hr hg
  rw [← State.pull_id (c.test _ _ _ f)]
  refine (c.test_cost ha.1 hr hf).trans (lintegral_mono_ae ?_)
  filter_upwards [ha.ae] with q hq
  exact mul_le_mul_right (tsub_le_tsub_left hq _) _

end LocalScene

namespace Window
variable (w : Window p N)

omit [TestAPI] in
theorem test_zero (a t) (r : Reading p X) :
    w.test a t r 0 = w.record (0,t) id :=
  funext fun _ => LocalScene.test_zero ..

omit [TestAPI] in
theorem affordable_of_integrable {s : w.State L} (hx : w.Held s (0,t) x)
    (hf : Integrable (fun q => (f q)⁺) (Λ Plane)) :
    w.Affordable s a t x r f := by
  refine ⟨0, .zero, ?_, by simpa using hf⟩
  simpa [w.test_zero] using w.held_iff.mp hx

omit [TestAPI] in
theorem Affordable.mono {w : Window p N} {s s' : w.State L}
    (h : w.Affordable s a t x r f) (hs : w.Free s' s) :
    w.Affordable s' a t x r f := by
  obtain ⟨g,hg,hf,hi⟩ := h
  exact ⟨g,hg,hs.trans hf,hi⟩

theorem test_sites {s : w.State L} (hx : w.Held s (0,t) x)
    {ι : Type*} [Finite ι] (v : ι → Plane)
    (hv : ∀ i, w.Held s (a.atTime t (v i)) x) (hr : r.Valid) (hf : IsDepth f)
    (h : ∀ᵐ q ∂Λ Plane, 0 < f q → ∃ i, f q ≤ ⟪v i,q⟫) :
    w.Free s (w.pull x (w.test a t r f)) := by
  let u := w.record (0,t) x ⊔ ⨆ i, w.record (a.atTime t (v i)) x
  have hu : w.Free s u :=
    w.free_sup.mpr ⟨w.held_iff.mp hx, w.free_iSup.mpr fun i => w.held_iff.mp (hv i)⟩
  refine hu.mono le_rfl fun n => ?_
  rcases isEmpty_or_nonempty L with hem|hne
  · exact (Subsingleton.elim ..).le
  have hxn : (w.c n).Held (u n) (0,t) x :=
    (w.c n).held_iff.mpr ((show w.record (0,t) x ≤ u from le_sup_left) n)
  refine (w.c n).test_le_of_ae hr hf hxn ?_
  filter_upwards [h] with q hq
  rcases le_or_gt (f q) 0 with h0|h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  obtain ⟨i,hi⟩ := hq h0
  have hi' : w.record (a.atTime t (v i)) x ≤ u :=
    le_trans (le_iSup (fun i => w.record (a.atTime t (v i)) x) i) le_sup_right
  have hvn : (w.c n).Held (u n) (a.atTime t (v i)) x :=
    (w.c n).held_iff.mpr (hi' n)
  exact (ENNReal.ofReal_le_ofReal hi).trans
    (((w.c n).spectrum (u n)).profile_site hxn hvn hr q)

variable [Nonempty L]

theorem test_cost {s : w.State L}
    (hx : w.Held s (0,t) x) (hr : r.Valid) (hf : IsDepth f)
    (ha : w.Affordable s a t x r f) :
    w.gap s (w.pull x (w.test a t r f)) ≤
    ∫⁻ q, ENNReal.ofReal r.weight *
      (ENNReal.ofReal (f q) - (w.spectrum s).profile a t x r q) ∂Λ Plane := by
  have h := w.colength hx (fun _ : Unit => hr) (fun _ => hf) (fun _ => ha)
  simp only [iSup_const, Reading.balls, iInf_const] at h
  exact h.trans (lintegral_mono (fun _ => Capacity.ball_cost _ hr _))

theorem free_test_iff {s : w.State L} (hr : r.Valid) (hf : IsDepth f)
    (ha : w.Held s (0,t) x → w.Affordable s a t x r f) :
    w.Free s (w.pull x (w.test a t r f)) ↔ (w.spectrum s).Accepts a t x r f := by
  refine ⟨w.accepts_test hr hf, fun h => nonpos_iff_eq_zero.mp
    ((w.test_cost h.1 hr hf (ha h.1)).trans ?_)⟩
  rw [← lintegral_zero (μ := Λ Plane)]
  refine lintegral_mono_ae ?_
  filter_upwards [h.ae] with q hq
  simp [tsub_eq_zero_of_le hq]

theorem profile_mono {s t' : w.State L} (hx : w.Held s (0,t) x)
    (hs : w.Free t' s) (a) {r : Reading p X} (hr : r.Valid) {q} (hq : q ≠ 0) :
    (w.spectrum s).profile a t x r q ≤ (w.spectrum t').profile a t x r q :=
  w.profile_le hx id (by rwa [w.pull_id]) a hr hq

end Window
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
