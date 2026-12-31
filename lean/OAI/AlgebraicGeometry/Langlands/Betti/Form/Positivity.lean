module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Opposition
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.HR

/-!
# Positivity on odd primitive cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Form

open EtaleTheory HTheory
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {k n : ℕ}

lemma total_fin (h : Decomposition X) (x : H X k) :
    ∑ p : Fin (k+1), (h.colors k).p p.val x = x := by
  refine Eq.trans ?_ ((h.colors k).total x)
  refine Finset.sum_bij (fun p _ => (p.val : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    rw [Finset.mem_Icc]
    omega
  · intro p _ q _ e; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    exact ⟨⟨a.toNat, by omega⟩, Finset.mem_univ _, by simp [ha.1]⟩


lemma lift_pair (h : Decomposition X) (x : H X k) :
    ∃ (f : Fin (k+1) → Form X), (∀ p, Both k p.val (k-p.val) (f p)) ∧
      (∃ ha, cls (∑ p, f p) ha = x) ∧
      (∃ hw, cls (∑ p, (Complex.I ^ (k-p.val) / Complex.I ^ p.val) • cc (f p)) hw = h.J k x) := by
  let y (p : Fin (k+1)) := (h.colors k).p p.val x
  have hy (p) : y p ∈ hodge X k p.val := by
    rw [← h.sector]
    exact (h.colors k).p_mem ..
  have hb (p) : ∃ a ha, cls a ha = y p ∧ Both k p.val (k-p.val) a := by
    have hm := hy p
    unfold hodge barF F at hm
    rw [Int.toNat_natCast, show ((k:ℤ)-p.val).toNat = k-p.val by omega] at hm
    exact both hm.1 hm.2
  choose f hf ef hbf using hb
  refine ⟨f, hbf, ⟨.sum _ hf, ?_⟩, ⟨.sum _ (fun p => ((hf p).cc).smul _), ?_⟩⟩
  · simp only [cls_sum _ hf, ef]
    exact total_fin h x
  · rw [cls_sum, ← total_fin h x, map_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [cls_smul (hf p).cc, ← ccH_cls (hf p), ef, h.J_hodge (hy p)]
    rw [show (k:ℤ)-2*p.val = ((k-p.val : ℕ) : ℤ)-p.val by omega, zpow_sub₀ Complex.I_ne_zero,
      zpow_natCast, zpow_natCast]
    exact fun p => (hf p).cc.smul _


variable [PureDim X n] [Nonempty X] {tr : Form X →ₗ[ℂ] ℂ} {ω : Form X}

lemma AnalyticOutput.top_positive (t : AnalyticOutput n tr) (hω : Kaehler ω) :
    0 < tr (ω^n) := by
  obtain ⟨x⟩ : Nonempty X := ‹_›
  obtain ⟨e,hx⟩ := PureDim.patch (n := n) x
  exact t.positive _ (fun _ _ hz => (hω.top_pow hz).le)
    ⟨e,_, e.map_target hx, hω.top_pow (e.map_target hx)⟩

private lemma sign {z b : ℂ} {s : ℝ} (hb : 0 < b) (h : 0 < (s:ℂ) * (z*b)) :
    0 < s*z.re := by
  apply pos_of_mul_pos_left (b := b.re) _ (Complex.pos_iff.mp hb).1.le
  have h' := (Complex.pos_iff.mp h).1
  rw [← mul_assoc] at h'
  simpa [Complex.mul_re, (Complex.pos_iff.mp hb).2.symm] using h'


theorem positive (h : Decomposition X) (pd : Paired X n) (t : AnalyticOutput n tr)
    (hω : Kaehler ω) (u : H X 2)
    (eu : cls ω ⟨hω.mem_grade,hω.closed⟩ = u)
    (ho : Odd k) (hk : k ≤ n) (x : H X k)
    (hp : Primitive (H X) n u x) (hne : x ≠ 0) :
    Positive (H X) n u hk x (h.J k x) := by
  obtain ⟨f,hf,⟨ha,ea⟩,hw,ew⟩ := lift_pair h x
  generalize ea' : (∑ p, f p) = a at ha ea
  generalize ew' : (∑ p, (Complex.I ^ (k-p.val) / Complex.I ^ p.val) • cc (f p)) = w at hw ew
  have cω : Cocycle 2 ω := ⟨hω.mem_grade,hω.closed⟩
  have hap : a * ω^(n-k+1) ∈ LinearMap.range d := by
    rw [← ea, ← eu, Primitive, pow_cls, cup_cls] at hp
    exact (cls_eq_zero _).mp hp
  have hnr : ¬ Radical tr a :=
    fun hr => hne (ea.symm.trans (t.cls_zero_radical pd ha hr))
  have pos := t.hr hω hk ho f hf a w ea'.symm ew'.symm hap hnr
  have top := t.top_positive hω
  have ne : cls _ (cω.pow n) ≠ 0 := fun he => top.ne' (t.tr_eq_zero he)
  have hb : Cocycle (2*n) (a*w*ω^(n-k)) :=
    (ha.mul hw).mul' (cω.pow (n-k)) (by omega)
  obtain ⟨z,hz⟩ := pd.spans ne (cls _ hb)
  refine ⟨z, sign top ?_, ?_⟩
  · rw [← t.tr_eq_smul hz]
    push_cast
    exact pos
  · rw [← ew, ← ea, ← eu, pow_cls, pow_cls, cup_cls, cup_cls]
    exact hz

end OAI.AlgebraicGeometry.Langlands.Betti.Form
