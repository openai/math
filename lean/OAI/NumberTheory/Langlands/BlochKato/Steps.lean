module

public import OAI.NumberTheory.Langlands.BlochKato.Stencil
public import OAI.Analysis.Langlands.Age.Laws
import OAI.NumberTheory.Langlands.BlochKato.RoundSig

/-!
# Finite-signal approximation from below

On coarse profiles, random jitter rounding can preserve a uniform
signal modulus, enough to get convergence in score.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Age TimeGroup Filter _root_.MeasureTheory Set
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def Steps (f : Age G) : Prop := (range f.sig).Finite

namespace Stencil

open Jitter Tick
variable {L : Type} {S : Stencil G L}

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma label_shift (S : Stencil G L) (P : Age.Path G) (t a s z) :
    S.label (Age.shift P t a s z).2 = S.label z.2 := by
  let U := {g | S.label g = S.label z.2}
  have c : Continuous (fun x => (Age.shift P x a s z).2) := by
    cases s <;> simp only [Age.shift, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  change t ∈ (fun x => (Age.shift P x a s z).2) ⁻¹' U
  rw [((show IsClopen U from S.clopen _).preimage c).eq_univ]
  · trivial
  · exact ⟨0, show S.label (Age.shift P 0 a s z).2 = _ by cases s <;> simp [Age.shift]⟩

private def Blind (S : Stencil G L) (F : TimeGroup G → ℝ) : Prop :=
  ∀ z w : TimeGroup G, z.1=w.1 → S.label z.2 = S.label w.2 → F z=F w

private lemma Blind.modulus {F : TimeGroup G → ℝ} (h : Blind S F)
    {B} (ha : ∀ t, amt F t ≤ B * |t|) (P : Age.Path G) :
    Modulus F P (B * |speed P|) := by
  intro t a s ht
  have e z : F (Age.shift P t a s z) = F (go (speed P * t) z) := by
    refine h _ _ ?_ ?_
    · apply Multiplicative.toAdd.injective
      rw [pitch_shift, go, pitch_shift]
      rw [show speed (flow G) = 1 from rfl, one_mul]
    · rw [go, S.label_shift, S.label_shift]
  simp_rw [e, Real.norm_eq_abs]
  simpa only [abs_mul, mul_assoc] using! ha (speed P * t)

private lemma blind_iff {f : Age G} : Blind S f.sig ↔ S.Coarse f := by
  constructor
  · intro h z w a b
    have eq : rt w = rt z := by simp [rt, a]
    exact mul_left_cancel₀ (rt_pos z).ne' (by simpa [sig_apply,eq] using h z w a b)
  · intro h z w a b
    simp [sig_apply,rt,a,h z w a b]

private lemma roll_modulus {F : TimeGroup G → ℝ} (h : Regular F) (nn : ∀ z, 0 ≤ F z)
    {B} (b : 0 ≤ B) (m : Modulus F (flow G) B) {δ : ℝ} (p : 0 < δ) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ᵐ z ∂kappa G, ContinuousAt (fun y => roll δ (F y) t) z) ∧
      ∀ u, amt (fun y => roll δ (F y) t) u ≤ (B + 1) * |u| := by
  let l (n : ℕ) := (n + 1 : ℝ)⁻¹
  have c n := integral_roll_step h.measurable nn h.integrable p (preserve (l n))
  let d (n : ℕ) t := amt (fun y => roll δ (F y) t) (l n) / l n
  have v n : 0 < l (n:ℕ) := by dsimp [l]; positivity
  have pos n t : 0 ≤ d n t :=
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (v n).le
  have gap n : ∫ t, d n t ∂coin ≤ B := by
    unfold d
    rw [integral_div]
    refine (div_le_iff₀ (v n)).mpr ((c n).2.trans ?_)
    have z := m (l n) 1 false (by
      rw [abs_of_pos (v n)]
      exact inv_le_one_of_one_le₀ (by simp))
    simp only [Real.norm_eq_abs,abs_of_pos (v n)] at z
    exact z
  obtain ⟨t,⟨ht,ha⟩,e⟩ := choose_roll d (fun n => (c n).1.div_const _) pos gap
    ((ae_restrict_mem measurableSet_Ioc).and (ae_roll (δ:=δ) h.measurable h.ae_cont))
  refine ⟨t,ht,ha,amt_all ?_ (fun z => roll_nonneg p _ _) ha v
    (by simp_rw [l, ← one_div]; exact tendsto_one_div_add_atTop_nhds_zero_nat)
    (by positivity)
    (e.mono fun n e => (div_le_iff₀ (v n)).mp e)⟩
  refine h.integrable.mono' (measurable_roll _ h.measurable measurable_const).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (roll_nonneg p ..)]
  exact roll_le p (nn _) ht.1.le

private lemma roll_age {f : Age G} (h : S.Coarse f) (nn : 0 ≤ f)
    {B} (b : 0 ≤ B) (m : Modulus f.sig (flow G) B) {δ : ℝ} (p : 0 < δ) :
    ∃ g : Age G, S.Coarse g ∧ Steps g ∧ 0 ≤ g ∧ g ≤ f ∧
      (∀ z, f.sig z < g.sig z + 2 * δ) ∧
      ∀ P : Age.Path G, Modulus g.sig P ((B+1)*|speed P|) := by
  have z : ∀ z, 0 ≤ f.sig z := fun z => by simpa using sig_le_sig.mpr nn z
  obtain ⟨t,ht,ha,k⟩ := roll_modulus f.regular z b m p
  let F x := roll δ (f.sig x) t
  have bh : Blind S F := fun x y a b => by
    unfold F; rw [blind_iff.mpr h x y a b]
  obtain ⟨C,c,j⟩ := f.regular.bound
  have a x : 0 ≤ F x := roll_nonneg p ..
  have e x : F x ≤ f.sig x := roll_le p (z x) ht.1.le
  have r : Regular F := {
    measurable := measurable_roll _ f.regular.measurable measurable_const
    ae_cont := ha
    bound := ⟨C,c, fun x => (abs_of_nonneg (a x)).le.trans <|
      (e x).trans ((le_abs_self _).trans (j x))⟩
    modulus := fun P => ⟨_,mul_nonneg (by linarith : 0 ≤ B+1) (abs_nonneg _),
      bh.modulus k P⟩
  }
  refine ⟨ofSig F r, ?_⟩
  unfold Steps
  rw [← blind_iff, ← sig_le_sig, ← sig_le_sig (g:=f), sig_ofSig]
  refine ⟨bh, finite_roll (B:=C) p (fun x => ?_) t, ?_, e,
    (fun _ => lt_roll p ht.2), bh.modulus k⟩
  · exact (le_abs_self _).trans ((j x).trans
      (mul_le_of_le_one_right c (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))))
  · exact fun z => by simpa using a z

lemma Coarse.shrink {f : Age G} (h : S.Coarse f) (nn : 0 ≤ f)
    {M : Age.Score G} (m : M.Sound) :
    ∃ g : ℕ → Age G,
      (∀ n, S.Coarse (g n) ∧ Steps (g n) ∧ 0 ≤ g n ∧ g n ≤ f) ∧ M.Converges g f := by
  obtain ⟨B,b,z⟩ := f.regular.modulus (flow G)
  choose g hg s a e k r using fun n : ℕ =>
    roll_age h nn b z (δ:=1/((n:ℝ)+1)) (by positivity)
  refine ⟨g,fun n => ⟨hg n,s n,a n,e n⟩,
    m.converges_of_H _ _ ⟨f,fun n => by rw [abs_of_nonneg (a n)]; exact e n⟩ (fun P =>
    ⟨_,fun n => r n P⟩) ?_⟩
  have j n : |g n-f| = f-g n := by rw [abs_of_nonpos (sub_nonpos.mpr (e n)), neg_sub]
  simp_rw [j,H_def]
  rw [show (0:ℝ) = ∫ _ : TimeGroup G, (0:ℝ) ∂kappa G by simp]
  refine tendsto_integral_of_dominated_convergence f (fun n => (f-g n).integrable.1)
    f.integrable ?_ ?_
  · exact fun n => .of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (f-g n) z from (sub_nonneg.mpr (e n)) z)]
      exact (sub_le_self _ (a n)) z
  · refine .of_forall fun z => ?_
    have lim : Tendsto (fun n : ℕ => 2*(1/((n:ℝ)+1))/rt z) atTop (𝓝 0) := by
      have c : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (c.const_mul 2).div_const (rt z)
    refine squeeze_zero (fun n => (sub_nonneg.mpr (e n)) z) (fun n => ?_) lim
    rw [le_div_iff₀' (rt_pos _), ← sig_apply]
    rw [sig_sub]
    exact sub_le_iff_le_add'.mpr (k n z).le

end Stencil
end OAI.NumberTheory.Langlands.BlochKato
