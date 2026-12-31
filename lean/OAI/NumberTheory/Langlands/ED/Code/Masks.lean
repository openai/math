module

public import OAI.NumberTheory.Langlands.ED.Code.Axes

/-!
# Masks and ratios

Division of arrows by trivializing masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

variable [Division] [TorsionData] {n : Type} [Fintype n] {C : Ac}
  {T : Target C} {A : Diagram n C} {W V : Width n}

/-- A front factor at the input pulls out through any product. -/
lemma pull_front [TorsionLaws] (h : IsPencil T Set.univ A)
    {f f' g} {d : Width n} (hf : f ∈ gamma d) (hf' : f' ∈ gamma d)
    (hg : g ∈ gamma (V-W-d)) {X : C} {u v : Mor X (A W)}
    (e : u ≫ₐ A.act W (W+d) f = v ≫ₐ A.act W (W+d) f') :
    u ≫ₐ A.act W V (f*g) = v ≫ₐ A.act W V (f'*g) := by
  rw [← add_sub_cancel_left W d] at hf hf'
  rw [sub_sub] at hg
  rw [h.act_mul hf hg, h.act_mul hf' hg, ← Mor.seq_assoc, e, Mor.seq_assoc]

variable [Phases]

lemma Denominators.iso {p} (hd : Denominators A p) (hw : V-W = Width.sq p) :
    (A.act W V (thetaAlong p 0)).IsIso := by
  have e : V = W+Width.sq p := by rw [← hw, add_sub_cancel]
  subst V
  exact hd W

variable {ι : Type} [Fintype ι]

def mask (p : ι → n → P) (d : ι → ℕ) :=
  ∏ i, thetaAlong (p i) 0 ^ d i

@[simp] lemma mask_zero (p : ι → n → P) : mask p 0 = 1 := by simp [mask]

lemma mask_add (p : ι → n → P) (d e) :
    mask p (d+e) = mask p d * mask p e := by
  simp [mask, pow_add, Finset.prod_mul_distrib]

@[simp] lemma mask_single [DecidableEq ι] (p : ι → n → P) (i : ι) :
    mask p (Pi.single i 1) = thetaAlong (p i) 0 := by
  simp [mask, Pi.single_apply, apply_ite]

variable [TorsionLaws] [InfiniteLaws]

lemma mask_mem (p : ι → n → P) (d) :
    mask p d ∈ gamma (boxWidth p d) := by
  classical
  induction d using slots_induction with
  | zero => simpa using (gamma_one (d := n))
  | step d i ih =>
    rw [mask_add, mask_single, boxWidth_add, boxWidth_single]
    exact gamma_mul ih (thetaAlong_mem ..)

lemma mask_iso (h : IsPencil T Set.univ A) {p : ι → n → P}
    (hd : ∀ i, Denominators A (p i))
    {d} (hw : V-W = boxWidth p d) :
    (A.act W V (mask p d)).IsIso := by
  classical
  induction d using slots_induction generalizing V with
  | zero =>
    simp only [boxWidth_zero, sub_eq_zero] at hw
    rw [hw, mask_zero, h.act_one]
    exact Mor.IsIso.aid _
  | step d i ih =>
    rw [boxWidth_add, boxWidth_single] at hw
    let U := W + boxWidth p d
    have e : U-W = boxWidth p d := add_sub_cancel_left ..
    have e' : V-U = Width.sq (p i) := by rw [show V-U = V-W-(U-W) by abel, hw, e]; abel
    rw [mask_add, mask_single, h.act_mul (V := U) (by rw [e]; exact mask_mem ..)
      (by rw [e']; exact thetaAlong_mem ..)]
    exact (ih e).seq ((hd _).iso e')

lemma ratio_pull (h : IsPencil T Set.univ A) {p}
    (hd : Denominators A p) (s : P) {g} (hg : g ∈ gamma (V-W-Width.sq p)) :
    A.act W V (g * thetaAlong p s) =
      ratio A p s W ≫ₐ A.act W V (g * thetaAlong p 0) := by
  rw [mul_comm, mul_comm g, ← Mor.aid_seq (A.act ..)]
  exact pull_front h (thetaAlong_mem ..) (thetaAlong_mem ..) hg
    (by rw [Mor.aid_seq, ratio_comp hd s (add_sub_cancel_left ..)])

lemma ratio_natural (h : IsPencil T Set.univ A) {p}
    (hd : Denominators A p) (s : P) :
    A.Natural A Set.univ (ratio A p s) := by
  intro W V _ _ a
  have hm (t) : thetaAlong p t ∈ gamma (V+Width.sq p - V) := by
    rw [add_sub_cancel_left]
    exact thetaAlong_mem ..
  have ha := arEval_mem a
  apply (hd V).cancel_right.mp
  rw [← A.act_arEval, Mor.seq_assoc, ratio_comp hd s (add_sub_cancel_left ..), Mor.seq_assoc,
    ← h.act_mul ha (hm s), ← h.act_mul ha (hm 0)]
  exact ratio_pull h hd s (by rw [sub_right_comm, add_sub_cancel_right]; exact ha)

variable [Division.Laws]

lemma polynomial (h : IsPencil T Set.univ A) {p : ι → n → P}
    (hp : LinearIndependent P p)
    (hd : ∀ i, Denominators A (p i))
    (S : Subring (Mor (A W) (A W)))
    (hs : ∀ c, T.scalar c (A W) ∈ S)
    (hr : ∀ i t, ratio A (p i) t W ∈ S)
    {d} (hw : V-W = boxWidth p d)
    {f} (hf : f ∈ gamma (boxWidth p d)) :
    ∃ r ∈ S, A.act W V f = r ≫ₐ A.act W V (mask p d) := by
  classical
  induction d using slots_induction generalizing V f with
  | zero =>
    rw [boxWidth_zero] at hf
    obtain ⟨c,rfl⟩ := gamma_constants hf
    rw [mask_zero, show (fun _ : n → P => c) = c • 1 by ext; simp]
    exact ⟨_,hs c,h.act_smul_left ..⟩
  | step d i ih =>
    let P₀ (f) := ∃ r ∈ S, A.act W V f = r ≫ₐ A.act W V (mask p (d + Pi.single i 1))
    change P₀ f
    refine gamma_peel hp d i ?_ ?_ hf (motive := P₀)
    all_goals unfold P₀
    · intro s g hg
      obtain ⟨r,hS,eq⟩ := ih (add_sub_cancel_left W _) hg
      refine ⟨_, S.mul_mem hS (hr i s), ?_⟩
      rw [boxWidth_add, boxWidth_single] at hw
      have hg' := hg
      have hm := mask_mem p d
      rw [← add_sub_cancel_left W (boxWidth p d)] at hg hm
      have ht : thetaAlong (p i) 0 ∈ gamma (V - (W+boxWidth p d)) := by
        rw [← sub_sub, hw, add_sub_cancel_left]
        exact thetaAlong_mem ..
      rw [mul_comm, ratio_pull h (hd i) s (by rw [hw, add_sub_cancel_right]; exact hg'),
        h.act_mul hg ht, eq, Mor.seq_assoc, mask_add, mask_single,
        h.act_mul hm ht, Mor.mul_def, Mor.seq_assoc]
    · rintro _ _ ⟨_,ha,ea⟩ ⟨_,hb,eb⟩
      exact ⟨_, S.add_mem ha hb, by rw [h.act_add, ea, eb, Mor.add_seq]⟩

end OAI.NumberTheory.Langlands.ED.Code
