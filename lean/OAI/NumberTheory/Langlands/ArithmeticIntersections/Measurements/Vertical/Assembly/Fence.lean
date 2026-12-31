module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
# Rays fencing in the spectrum
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}

@[simp] lemma eval_zero (f) : eval f 0 = f.2 := by simp [eval]

/-- Negative side of a price. -/
def side (f : Price) : Set Plane := {q | eval f q < 0}

@[simp] lemma mem_side {f q} : q ∈ side f ↔ eval f q < 0 := Iff.rfl

lemma open_side (f) : IsOpen (side f) := isOpen_lt (continuous_eval f) continuous_const

lemma away_side {f : Price} (h : 0 < f.2) : (0 : Plane) ∉ closure (side f) := by
  intro h0
  have : eval f 0 ≤ 0 := closure_minimal (s := side f) (fun _ h => le_of_lt h)
    (isClosed_le (continuous_eval f) continuous_const) h0
  exact h.not_ge (by simpa using this)

lemma disjoint_side_neg (f) : Disjoint (side f) (side (-f)) := by
  rw [Set.disjoint_left]
  simp only [mem_side, eval_neg, neg_lt_zero]
  exact fun _ => lt_asymm

/-- A finite list of rays enclosing a region. If noncentral, includes
a ray with positive intercept. -/
def Fence (R : Price → Prop) (S : Set Plane) : Prop :=
  ∃ s : Finset Price, region s = S ∧ (∀ h ∈ s, h.1 ≠ 0) ∧
    (∀ h ∈ s, R h) ∧ (0 ∈ S ∨ ∃ h ∈ s, 0 < h.2)

variable {S T : Set Plane} {f g : Price}

namespace Fence
variable {R R' : Price → Prop}

lemma isOpen (hS : Fence R S) : IsOpen S := by
  obtain ⟨_, rfl, _⟩ := hS
  exact open_region _

lemma guard (hS : Fence R S) (h : 0 ∉ S) :
    ∃ f : Price, f.1 ≠ 0 ∧ 0 < f.2 ∧ R f ∧ S ⊆ side f := by
  obtain ⟨_, rfl, hd, hr, hz⟩ := hS
  obtain ⟨_, hf, hb⟩ := hz.resolve_left h
  exact ⟨_, hd _ hf, hb, hr _ hf, fun _ h => h _ hf⟩

lemma away (hS : Fence R S) (h : 0 ∉ S) : 0 ∉ closure S := by
  obtain ⟨_, _, hb, _, hs⟩ := hS.guard h
  exact fun h => away_side hb (closure_mono hs h)

lemma mono (hS : Fence R S) (h : ∀ f, R f → R' f) : Fence R' S := by
  obtain ⟨_, e, d, r, z⟩ := hS
  exact ⟨_, e, d, fun _ hf => h _ (r _ hf), z⟩

lemma single (hf : R f) (hd : f.1 ≠ 0) (hb : f.2 ≠ 0) : Fence R (side f) := by
  refine ⟨{f}, by ext; simp [region], ?_⟩
  simpa [hf, hd] using lt_or_gt_of_ne hb

lemma inter (hS : Fence R S) (hT : Fence R T) : Fence R (S ∩ T) := by
  classical
  obtain ⟨s, rfl, sd, sr, sz⟩ := hS
  obtain ⟨t, rfl, td, tr, tz⟩ := hT
  refine ⟨s ∪ t, ?_, ?_, ?_, ?_⟩
  · ext; simp [region, or_imp, forall_and]
  · simpa [or_imp, forall_and] using And.intro sd td
  · simpa [or_imp, forall_and] using And.intro sr tr
  · rcases sz with h|⟨_, hf, hb⟩
    · rcases tz with k|⟨_, hf, hb⟩
      · exact .inl ⟨h, k⟩
      · exact .inr ⟨_, Finset.mem_union_right _ hf, hb⟩
    · exact .inr ⟨_, Finset.mem_union_left _ hf, hb⟩

lemma cut (hS : Fence R S) (hz : 0 ∉ S) (hf : R f) (hd : f.1 ≠ 0) :
    Fence R (side f ∩ S) := by
  classical
  obtain ⟨s, rfl, sd, sr, sz⟩ := hS
  obtain ⟨_, hg, hb⟩ := sz.resolve_left hz
  exact ⟨insert f s, by ext; simp [region], by simpa [hd] using sd, by simpa [hf] using sr,
    .inr ⟨_, Finset.mem_insert_of_mem hg, hb⟩⟩

end Fence

namespace Data

variable {d : Data p N L} [CoreLaw d] {w : d.W} {t r : ℝ} {x : d.Z} {a : Apt N}

open BaseLaw

omit [CoreLaw d] in
lemma Ray.unbounded (hf : d.Ray w a x f) (hb : 0 < f.2) (b : ℝ) :
    ∃ g, d.Secured w a x g ∧ b ≤ g.2 := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨r, hr, h⟩ := exists_ge_ge 0 ((b-g.2)/f.2)
  refine ⟨_, hg r hr, ?_⟩
  simpa using sub_le_iff_le_add'.mp ((div_le_iff₀ hb).mp h)

lemma Secured.increment (hg : d.Secured w a x g) (hx : d.Live w t x)
    (hS : Fence (d.Ray w a x) S)
    (hz : 0 ∈ S → f.2 ≤ g.2)
    (hr : ∫⁻ q in S, ENNReal.ofReal (eval f q - eval g q) ∂(Λ Plane) < ENNReal.ofReal r) :
    ∃ v, d.Cost w v r ∧ d.Secured v a x f := by
  obtain ⟨_, rfl, hd, hray, h⟩ := hS
  refine CoreLaw.increment hx hd hray f hg ?_ hr
  rcases h with h|⟨_, hf, hb⟩
  · exact ⟨_, hg, hz h⟩
  · exact (hray _ hf).unbounded hb _

lemma Secured.increment_const (hg : d.Secured w a x g) (hx : d.Live w t x)
    (hS : Fence (d.Ray w a x) S)
    (hz : 0 ∈ S → f.2 ≤ g.2) {b}
    (hb : ∀ q ∈ S, eval f q - eval g q ≤ b)
    (hr : ENNReal.ofReal b * Λ Plane S < ENNReal.ofReal r) :
    ∃ v, d.Cost w v r ∧ d.Secured v a x f := by
  apply hg.increment hx hS hz
  rw [← setLIntegral_const] at hr
  exact lt_of_le_of_lt
    (setLIntegral_mono measurable_const fun q h => ENNReal.ofReal_le_ofReal (hb q h)) hr

lemma Secured.of_fence (hg : d.Secured w a x g) (hx : d.Live w t x)
    (hS : Fence (d.Ray w a x) S)
    (hfg : ∀ q ∈ S, eval f q ≤ eval g q) :
    d.Secured w a x f := by
  apply read_reflect hx
  intro ε he
  exact hg.increment_const hx hS (fun h => by simpa using hfg 0 h)
    (fun q h => sub_nonpos.mpr (hfg q h)) (by simpa)

lemma Live.ray_of_fence (hx : d.Live w t x) (hS : Fence (d.Ray w a x) S)
    (hf : ∀ q ∈ S, eval f q ≤ 0) :
    d.Ray w a x f := by
  obtain ⟨g, hg⟩ := hx.secured a
  refine ⟨g, fun r hr => hg.of_fence hx hS (fun q h => ?_)⟩
  rw [eval_add, eval_smul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr (hf q h))

lemma Live.null_of_fence (hx : d.Live w t x) (hS : Fence (d.Ray w a x) ∅) : d.Null w t x := by
  obtain ⟨_, hg⟩ := hx.secured a
  exact fun _ => ⟨hx, (secured_vert ..).mp (hg.of_fence hx hS (by simp))⟩

lemma Live.null_of_opposite (hx : d.Live w t x)
    (hf : d.Ray w a x f) (hn : d.Ray w a x (-f)) (hd : f.1 ≠ 0) (hb : f.2 ≠ 0) :
    d.Null w t x := by
  apply hx.null_of_fence (a := a)
  rw [← (disjoint_side_neg f).inter_eq]
  exact (Fence.single hf hd hb).inter
    (.single hn (neg_ne_zero.mpr hd) (neg_ne_zero.mpr hb))

lemma Val.upgrade {b} (hx : d.Val w t x b)
    (hS : Fence (d.Ray w a x) S) (hz : 0 ∉ S)
    {b'} (hr : ENNReal.ofReal (b' - b) * Λ Plane S < ENNReal.ofReal r) :
    ∃ v, d.Cost w v r ∧ d.Val v t x b' := by
  obtain ⟨_, c, h⟩ := (hx.secured a).increment_const (f := vert t b') hx.1 hS
    (fun h => (hz h).elim) (by simp) hr
  exact ⟨_, c, hx.1.extend c.le, (secured_vert ..).mp h⟩

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
