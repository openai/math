module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Decomposition
public import OAI.AlgebraicGeometry.Langlands.Betti.Analytic

/-!
# Opposition via analytic separation and filtered Poincaré duality

Input: compact complex manifold of pure dimension n satisfying the
analytic claim (plus cusp), nonempty, with a perfect cup pairing (into
one-dimensional top cohomology) respecting Hodge filtration in the
sense of annihilators.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Form
open EtaleTheory

variable (X : Type) [TopologicalSpace X] [PlotSpace X]
  {i j p q : ℕ}

def topPair {n : ℕ} (L : H X (2*n) ≃ₗ[ℂ] ℂ) (e : i+j = 2*n) :
    H X i →ₗ[ℂ] Module.Dual ℂ (H X j) :=
  ((H X).cup e).compr₂ L.toLinearMap

structure Paired (n : ℕ) : Prop where
  perfect : ∃ L : H X (2*n) ≃ₗ[ℂ] ℂ,
    ∀ ⦃i j : ℕ⦄ (e : i+j = 2*n), Function.Bijective (topPair X L e)
  annihilator {i j p q : ℕ} (e : i+j = 2*n) (g : p+q = n+1) (x : H X i) :
    (∀ y ∈ filH X j q, (H X).cup e x y = 0) → x ∈ filH X i p


variable {X} {n : ℕ} {tr : Form X →ₗ[ℂ] ℂ} {a b : Form X}

namespace Paired

variable (pd : Paired X n)
include pd

lemma detect (e : i+j=2*n) (x : H X i)
    (h : ∀ y, (H X).cup e x y = 0) : x = 0 := by
  obtain ⟨L,hL⟩ := pd.perfect
  apply (hL e).1
  rw [map_zero]
  apply LinearMap.ext
  intro y
  exact (congrArg L (h y)).trans (map_zero L)

lemma spans {x : H X (2*n)} (hx : x ≠ 0) (y : H X (2*n)) : ∃ z : ℂ, y = z • x := by
  obtain ⟨L,_⟩ := pd.perfect
  refine ⟨L y / L x, L.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (show L x ≠ 0 by simpa using hx)]

lemma ann (e : i+j=2*n) (t : ℤ) (x : H X i)
    (h : ∀ y ∈ F X j t, (H X).cup e x y = 0) :
    x ∈ F X i (n+1-t) := by
  by_cases hn : (n:ℤ)+1-t ≤ 0
  · exact F_anti hn (by rw [F_zero]; trivial)
  by_cases ht : t < 0
  · rw [pd.detect e x (fun y => h y (F_anti ht.le (by rw [F_zero]; trivial)))]
    exact Submodule.zero_mem _
  exact pd.annihilator (q := t.toNat) e (by omega) x h


lemma ann_bar (e : i+j=2*n) (t : ℤ) (x : H X i)
    (h : ∀ y ∈ barF X j t, (H X).cup e x y = 0) :
    x ∈ barF X i (n+1-t) := by
  apply pd.ann e t (ccH X i x)
  intro y hy
  have k := h _ (ccH_barF hy)
  rw [← ccH_ccH y, ← ccH_cup, k, map_zero]

end Paired

lemma top_cocycle [PureDim X n] (ha : a ∈ grade X (2*n)) : Cocycle (2*n) a :=
  ⟨ha,grade_eq_zero n (d_mem_grade ha) (by omega)⟩

namespace AnalyticOutput

variable (t : AnalyticOutput n tr)
include t

lemma tr_eq_zero {ha : Cocycle i a} (h : cls a ha = 0) : tr a = 0 := by
  obtain ⟨b,rfl⟩ := (cls_eq_zero ha).mp h
  exact t.stokes _

lemma tr_eq {ha : Cocycle i a} {hb : Cocycle i b}
    (h : cls a ha = cls b hb) : tr a = tr b := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact t.tr_eq_zero (ha := ha.sub hb) (by rw [cls_sub ha hb, h, sub_self])

lemma tr_eq_smul {ha : Cocycle i a} {hb : Cocycle i b} {z : ℂ}
    (h : cls a ha = z • cls b hb) : tr a = z * tr b := by
  rw [← cls_smul] at h
  rw [t.tr_eq h, map_smul, smul_eq_mul]


variable [PureDim X n] [Nonempty X] (pd : Paired X n)
include pd

lemma cls_zero_top (ha : Cocycle (2*n) a) (h : tr a = 0) : cls a ha = 0 := by
  by_contra ne
  apply t.nonzero ‹_›
  apply LinearMap.ext
  intro b
  obtain ⟨z,e⟩ := pd.spans ne (cls _ (top_cocycle (proj_mem_grade _ b)))
  rw [← t.top b, t.tr_eq_smul e, h, mul_zero]
  rfl

lemma cls_zero_radical (ha : Cocycle i a) (h : Radical tr a) : cls a ha = 0 := by
  by_cases hi : 2*n < i
  · exact (high n hi).allEq ..
  apply pd.detect (j := 2*n-i) (by omega)
  intro y
  obtain ⟨b,hb,rfl⟩ := exists_cls y
  rw [cup_cls]
  exact t.cls_zero_top pd _ (h b hb.closed)

end AnalyticOutput

lemma both {x : H X i} (hl : x ∈ filH X i p) (hr : ccH X i x ∈ filH X i q) :
    ∃ a ha, cls a ha = x ∧ Both i p q a := by
  obtain ⟨a,hp,ha,rfl⟩ := (mem_filH _).mp hl
  rw [ccH_cls] at hr
  obtain ⟨b,hq,hb,e⟩ := (mem_filH _).mp hr
  exact ⟨a,ha,rfl,ha.grade,hp,ha.closed,b,hq,(cls_eq ..).mp e.symm⟩


theorem decomposition_of_analytic [PureDim X n] [Nonempty X]
    (pd : Paired X n) (t : AnalyticOutput n tr)
    (hc : Cusp X n ∨ ∃ ω : Form X, Kaehler ω) :
    Decomposition X := by
  have sep {i : ℕ} (a b : ℤ) (h : (i:ℤ) < a+b) (x : H X i)
      (hl : x ∈ F X i a) (hr : x ∈ barF X i b) : x = 0 := by
    obtain ⟨u,hu,rfl,he⟩ := both hl hr
    exact t.cls_zero_radical pd hu (t.opposite hc (by omega) he)
  apply decomposition
  intro i a
  let b : ℤ := i+1-a
  by_cases hi : 2*n < i
  · have := high n hi (X := X)
    exact ⟨disjoint_iff.mpr (Subsingleton.elim ..),
      codisjoint_iff.mpr (Subsingleton.elim ..)⟩
  let j := 2*n-i
  have e : j+i=2*n := by omega
  obtain ⟨L,hL⟩ := pd.perfect
  apply Opposed.isCompl_of_dual (topPair X L e) (hL e).2 (sep a b (by omega))
  intro y hl hr
  have vanish (x) (h : topPair X L e y x = 0) : (H X).cup e y x = 0 :=
    L.injective (h.trans (map_zero L).symm)
  apply sep (n+1-a) (n+1-b) (by omega) y
  · exact pd.ann e a y (fun x hx => vanish x (hl x hx))
  · exact pd.ann_bar e b y (fun x hx => vanish x (hr x hx))

end OAI.AlgebraicGeometry.Langlands.Betti.Form
