module
public import OAI.NumberTheory.HeckeWeil.EN.SystemAPI
public import OAI.NumberTheory.HeckeWeil.G.Refraction
public import OAI.NumberTheory.BSD.RADCOM.C02.Lift
import OAI.NumberTheory.BSD.RADCOM.C02.LiftBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Link
import OAI.NumberTheory.HeckeWeil.G.Cylinder

set_option linter.unusedSectionVars false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift

open OAI.NumberTheory.HeckeWeil AR G ProbabilityTheory OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

variable [RecognitionAPI.{1}] [StrikeAPI] [ScoreAPI.{1}] [DisplAPI.{1}] [CutAPI.{1}]
variable {P : Type} {ν : P → ℝ} {T : Stage ν}
variable {A B : T.F}

private lemma center_of_normal {x : T.X A} (hx : Normal x) : Center x := by
  apply TrivialCenter.center
  have h := @displ_mean _ (by infer_instance) (by infer_instance) 0 x
  rw [hx.displ_eq, G.gauss, integral_id_gaussianReal, len_zero, sub_zero] at h
  exact h.symm

private lemma normal_zero : Normal (0 : T.X A) := by
  intro t
  rw [← displ_call, displ_self, Lat.rate_one]
  simp only [ENNReal.ofReal_one, one_smul, size_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Real.toNNReal_zero, gaussianReal_zero_var]
  rfl

private lemma normal_ten {x : T.X A} {y : T.X B} (hx : Normal x) (hy : Normal y) :
    Normal (x ⊗ᵍ y) := by
  intro t
  rw [← displ_call, displ_ten, hx.displ_eq, hy.displ_eq, G.gauss, G.gauss,
    gaussianReal_conv_gaussianReal, add_zero,
    (center_of_normal hx).size_sq_ten, Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]
  rfl

private lemma normal_act {x : T.X A} (g : A ⟶ᵍ B) (hx : Normal x) : Normal (g ▷ᵍ x) := by
  intro t
  rw [Web.size_act, ← hx, ← T.X.act_zero g]
  simp only [call, gap, ← Lat.act_shift, ← Lat.act_inf, len_act]

private def collect : ∀ {n}, (Fin n → T.X A) → T.X (powReg A n)
  | 0, _ => 0
  | _+1, x => x 0 ⊗ᵍ collect (fun i => x i.succ)

private lemma collect_diag (n) (x : T.X A) :
    collect (fun _ : Fin n => x) = powPt x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [collect, ih, powPt_succ]

private lemma collect_normal {n} (x : Fin n → T.X A) (hx : ∀ i, Normal (x i)) :
    Normal (collect x) := by
  induction n with
  | zero => exact normal_zero
  | succ n ih => exact normal_ten (hx 0) (ih (fun i => x i.succ) (fun i => hx _))

private lemma collect_dist {n} (x y : Fin n → T.X A)
    (hx : ∀ i, Normal (x i)) (hy : ∀ i, Normal (y i)) :
    dist (collect x) (collect y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect, collect, (center_of_normal (hx 0)).dist_sq_ten (center_of_normal (hy 0)),
        Fin.sum_univ_succ, ih _ _ (fun i => hx _) (fun i => hy _)]

open Ent Find

variable [SysAPI] {s : Scale} {S : Sys s ν} (g : GaussianLift S T) (D : Reg s)

private lemma tuple (n : ℕ) (hn : 0 < n) :
    ∃ F : (Fin n → S.G D) → T.X (g.r D),
      (∀ x, F (fun _ => x) = g.gen x) ∧
      (∀ x, Normal (F x)) ∧
      (∀ x y, dist (F x) (F y) ^ 2 = 𝔼 i, dist (x i) (y i) ^ 2) := by
  obtain ⟨A, f, he⟩ := g.refines D n hn
  choose r hr hpow using he
  have he (x) : f ▷ᵍ collect (fun _ : Fin n => r x) = g.gen x := by
    rw [collect_diag, hpow]
  have hd (x y) : dist x y ^ 2 = n * dist (r x) (r y) ^ 2 := by
    rw [← g.gen.dist, ← he, ← he, Web.dist_act, collect_dist _ _ (fun _ => hr _) (fun _ => hr _)]
    simp
  refine ⟨fun x => f ▷ᵍ collect (fun i => r (x i)), he,
    fun x => normal_act _ (collect_normal _ (fun _ => hr _)), ?_⟩
  intro x y
  rw [Web.dist_act, collect_dist _ _ (fun _ => hr _) (fun _ => hr _)]
  simp_rw [hd]
  simp [Finset.expect_eq_sum_div_card, ← Finset.mul_sum, hn.ne']

/-- In particular, no change of rank units if tape total is arranged to be 1. -/
public theorem isLink (one : total (S.arith D).L = 1) :
    IsLink (S.arith D) (T.arch (g.r D)) (fun x => g.gen x.val) where
  gauss := by
    refine ⟨one, total_obj.trans (Lat.rate_one _), ?_⟩
    intro k
    obtain ⟨F', hd, hn, hm⟩ := tuple g D (2 ^ k) (by positivity)
    let φ (x : F (Obj (Em S.G D))) := ((canonicalEquiv _).symm x).val
    have diag (x) := congrArg canonical (hd (φ x))
    refine ⟨⟨fun x => canonical (F' (fun i => φ (x i))), ?_, ?_, ?_⟩, diag⟩
    · have hz : φ 0 = 0 := by
        unfold φ
        conv_lhs => rw [← canonical_zero, show canonical (0 : Em S.G D) = (canonicalEquiv _) 0 from rfl,
          OrderIso.symm_apply_apply]
        exact Em.val_zero
      exact (diag 0).trans (by rw [hz, g.gen.zero, canonical_zero])
    · intro x y
      rw [isometry_canonical.dist_eq, hm]
      apply Finset.expect_congr rfl
      intro i _
      have w (z) : canonical ((canonicalEquiv (Em S.G D)).symm z) = z :=
        (canonicalEquiv _).apply_symm_apply z
      unfold φ
      rw [Em.dist_val, ← isometry_canonical.dist_eq, w, w]
    · intro x t
      rw [cut_canonical, ← tail_displ, (hn _).displ_eq, size, size, ← canonical_zero, isometry_canonical.dist_eq]
      rfl
  solar_dist v x y := by
    change dist (T.R v _) (T.R v _) = dist (S.emR v x) (S.emR v y)
    rw [← g.solar, ← g.solar, (g.loc v).dist]
    exact Em.dist_val (S.emR v x) (S.emR v y)
  spike {x} hx z := by
    rw [← Em.size_val x] at hx ⊢
    exact g.spike hx z

end OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift
