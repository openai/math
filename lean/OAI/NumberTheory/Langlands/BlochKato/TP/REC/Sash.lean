module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Subdivision and inflation of edge tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio Set

variable {K : Type} [Group K] [TopologicalSpace K]
  {l h b c r s : ℝ} {e : Seam K}

private theorem bump_range (f : ContDiffBump c) {x : ℝ} (hx : f x ≠ 0) :
    |x - c| < f.rOut := by
  rw [← Real.dist_eq, ← Metric.mem_ball, ← f.support_eq]
  exact hx

private theorem bump_one (f : ContDiffBump c) {x : ℝ} (hx : |x - c| ≤ f.rIn) :
    f x = 1 :=
  f.one_of_mem_closedBall (Metric.mem_closedBall.mpr ((Real.dist_eq ..).trans_le hx))

lemma trim_edge (he : 0 ≤ e) (c : ℝ) (hr : 0 < r) (hs : r < s) :
    ∃ a : Seam K, 0 ≤ a ∧ a ≤ e ∧
      (∀ z, a z ≠ 0 → |z.1.toAdd - c| ≤ s) ∧
      (∀ z, (e-a) z ≠ 0 → r < |z.1.toAdd - c|) := by
  let f : ContDiffBump c := ⟨r, s, hr, hs⟩
  have hf : Rapid 0 (f : ℝ → ℝ) :=
    Rapid.compact f.contDiff continuous_const f.hasCompactSupport
  refine ⟨e.chop hf, fun z => ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Seam.chop_apply, Seam.zero_apply]
    exact mul_nonneg f.nonneg (he z)
  · rw [Seam.chop_apply]
    exact mul_le_of_le_one_left (he z) f.le_one
  · rw [Seam.chop_apply, mul_ne_zero_iff] at hz
    exact (bump_range f hz.1).le
  · by_contra! h
    apply hz
    rw [Seam.sub_apply, Seam.chop_apply, bump_one f h, one_mul, sub_self]

def Gap (a d : Seam K) : Prop :=
  ∃ l h : ℝ, l < h ∧ (∀ z, a z ≠ 0 → z.1.toAdd ≤ l) ∧
    ∀ z, d z ≠ 0 → h ≤ z.1.toAdd

lemma subdivide_edge (he : e.Sash l h b) (hr : 0 < r) (hw : 4 * r ≤ h - l) :
    ∃ a d : Seam K, 0 ≤ a ∧ 0 ≤ d ∧ Gap a d ∧
      (e-a).Sash (l+r) h b ∧ (e-d).Sash l (h-r) b := by
  have hs : r < 1.5 * r := by linarith
  obtain ⟨a, az, ae, ap, an⟩ := trim_edge he.nonneg l hr hs
  obtain ⟨d, dz, de, dp, dn⟩ := trim_edge he.nonneg h hr hs
  have EA := he.subedge (sub_nonneg.mpr ae) (sub_le_self _ az)
  have ED := he.subedge (sub_nonneg.mpr de) (sub_le_self _ dz)
  refine ⟨a,d,az,dz,?_,?_,?_⟩
  · exact ⟨l+1.5*r, h-1.5*r, by linarith,
      fun z hz => by linarith [(abs_le.mp (ap z hz)).2],
      fun z hz => by linarith [(abs_le.mp (dp z hz)).1]⟩
  · refine ⟨EA.nonneg, by linarith, he.thick, by linarith [he.short], EA.le, ?_⟩
    intro z hz
    obtain ⟨lo,hi⟩ := EA.span z hz
    have g := an z hz
    rw [abs_of_nonneg (sub_nonneg.mpr lo)] at g
    exact ⟨by linarith, hi⟩
  · refine ⟨ED.nonneg, by linarith, he.thick, by linarith [he.short], ED.le, ?_⟩
    intro z hz
    obtain ⟨lo,hi⟩ := ED.span z hz
    have g := dn z hz
    rw [abs_of_nonpos (sub_nonpos.mpr hi)] at g
    exact ⟨lo, by linarith⟩

lemma plateau_edge_exact (K : Type) [Group K] [TopologicalSpace K]
    (c : ℝ) (hr : 0 < r) (hs : r < s) (hw : 2 * s < Real.log 2) :
    ∃ e : Seam K, e.Sash (c-s) (c+s) 1 ∧
      (∀ z, e z ≠ 0 ↔ |z.1.toAdd - c| < s) ∧
      (∀ t g, e (t,g) = e (t,1)) ∧
      ∀ z, |z.1.toAdd - c| ≤ r → e z = 1 := by
  let f : ContDiffBump c := ⟨r, s, hr, hs⟩
  have hf : Rapid (cone 4) (fun x => Real.exp (x / 2) * f x) :=
    Rapid.compact ((by fun_prop : ContDiff ℝ _ (fun x : ℝ => Real.exp (x / 2))).mul f.contDiff)
      (by unfold cone; fun_prop) (HasCompactSupport.mul_left f.hasCompactSupport)
  let e : Seam K := ⟨fun z => f z.1.toAdd,
    ⟨coarse K, fun _ _ _ _ => rfl⟩,
    fun j => ⟨_, fun _ => hf.bound j⟩⟩
  have exact_range (z) : e z ≠ 0 ↔ |z.1.toAdd - c| < s := by
    change z.1.toAdd ∈ Function.support f ↔ _
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq]
  refine ⟨e, ?_, exact_range, fun _ _ => rfl, fun _ h => bump_one f h⟩
  refine ⟨fun _ => f.nonneg, by linarith, zero_le_one, by linarith, fun _ => f.le_one, ?_⟩
  intro z h
  obtain ⟨l,u⟩ : -s < _ ∧ _ < s := abs_lt.mp (bump_range f h)
  exact ⟨by linarith, by linarith⟩

lemma plateau_edge (K : Type) [Group K] [TopologicalSpace K]
    (c : ℝ) (hr : 0 < r) (hs : r < s) (hw : 2 * s < Real.log 2) :
    ∃ e : Seam K, e.Sash (c-s) (c+s) 1 ∧
      ∀ z, |z.1.toAdd - c| ≤ r → e z = 1 := by
  obtain ⟨e,a,_,_,p⟩ := plateau_edge_exact K c hr hs hw
  exact ⟨e,a,p⟩

lemma high_edge_exact (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (c : ℝ) (hr : 0 < r) (hs : r < s) (hw : 2*s < Real.log 2) (m b : ℝ) :
    ∃ (e : Seam K) (h : ℝ), e.Sash (c-s) (c+s) h ∧
      (∀ z, |z.1.toAdd - c| ≤ r → b ≤ e z) ∧
      (∀ z, e z ≠ 0 ↔ |z.1.toAdd - c| < s) ∧
      (∀ t g, e (t,g) = e (t,1)) ∧
      m ≤ e.mass ∧ m ≤ (Seam.flip e).mass := by
  obtain ⟨e,H,e_exact,bare,E⟩ := plateau_edge_exact K c hr hs hw
  have hp : 0 < e := by
    refine lt_of_le_of_ne H.nonneg ?_
    rintro rfl
    have := E (Multiplicative.ofAdd c, 1) (by simpa using hr.le)
    exact zero_ne_one this
  have hq : 0 < Seam.flip e :=
    lt_of_le_of_ne (Seam.flip_nonneg.mpr hp.le) (fun h => hp.ne (Seam.flip.injective (by rwa [map_zero])))
  let t := max (max 1 b) (max (m/e.mass) (m/(Seam.flip e).mass))
  obtain ⟨⟨ht,bt⟩,pt,qt⟩ := (show
      (1 ≤ t ∧ b ≤ t) ∧ m/e.mass ≤ t ∧ m/(Seam.flip e).mass ≤ t by rw [← max_le_iff,
        ← max_le_iff, ← max_le_iff])
  have ht' : 0 < t := one_pos.trans_le ht
  refine ⟨_,_,H.smul ht'.le, fun z h => ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Seam.smul_apply, E z h] using bt
  · intro z
    simp [Seam.smul_apply, ht'.ne', e_exact]
  · intro a g
    rw [Seam.smul_apply, Seam.smul_apply, bare]
  · simpa using (div_le_iff₀ (Seam.mass_pos hp)).mp pt
  · simpa using (div_le_iff₀ (Seam.mass_pos hq)).mp qt

lemma high_edge (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (c : ℝ) (hr : 0 < r) (hs : r < s) (hw : 2*s < Real.log 2) (m b : ℝ) :
    ∃ (e : Seam K) (h : ℝ), e.Sash (c-s) (c+s) h ∧
      (∀ z, |z.1.toAdd - c| ≤ r → b ≤ e z) ∧
      m ≤ e.mass ∧ m ≤ (Seam.flip e).mass := by
  obtain ⟨e,h,a,p,_,_,q⟩ := high_edge_exact K c hr hs hw m b
  exact ⟨e,h,a,p,q⟩

lemma below_plateau (he : e.Sash (c-r) (c+r) b) {f : Seam K} (hf : 0 ≤ f)
    (plateau : ∀ z, |z.1.toAdd - c| ≤ r → b ≤ f z) : e ≤ f := by
  intro z
  by_cases h : e z = 0
  · rw [h]
    exact hf z
  obtain ⟨l,u⟩ := he.span z h
  exact (he.le z).trans (plateau z (abs_le.mpr ⟨by linarith, by linarith⟩))

lemma widen (he : e.Sash l h b) {l' h'} (L : l' ≤ l) (H : h ≤ h')
    (hw : h'-l' < Real.log 2) : e.Sash l' h' b :=
  ⟨he.nonneg, L.trans (he.lo_hi.trans H), he.thick, hw, he.le,
    fun z h => Icc_subset_Icc L H (he.span z h)⟩

/-- Induction to prove an assertion for all sashes of width ≤ W. -/
lemma edge_induction (P : Seam K → Prop) (η W : ℝ) (hη : 0 < η)
    (small : ∀ e l h b, Seam.Sash e l h b → h-l ≤ η → P e)
    (split : ∀ e l h b, Seam.Sash e l h b → h-l ≤ W →
      ∀ a d, 0 ≤ a → a ≤ e → 0 ≤ d → d ≤ e → Gap a d →
      P (e-a) → P (e-d) → P e)
    (he : e.Sash l h b) (hw : h-l ≤ W) : P e := by
  let r := η/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((h-l)/r)
  have ht := ((div_lt_iff₀ hr).mp hn).le
  clear hn
  induction n generalizing e l h with
  | zero =>
    exact small _ _ _ _ he (by push_cast at ht; linarith)
  | succ n ih =>
    by_cases short : h-l ≤ η
    · exact small _ _ _ _ he short
    obtain ⟨a,d,az,dz,gap,A,D⟩ :=
      subdivide_edge he hr (by unfold r; linarith)
    refine split e _ _ _ he hw a d az (sub_nonneg.mp A.nonneg)
      dz (sub_nonneg.mp D.nonneg) gap ?_ ?_ <;> push_cast at ht
    · exact ih A (by linarith) (by linarith)
    · exact ih D (by linarith) (by linarith)

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
