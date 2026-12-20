module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.ShadowVac
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Eval
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.TestsSections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.LineDetect
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiniteDetect
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPull
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Pure
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTwist

/-!
# Vacuum guarantees

Pass from a vacuum reservoir on the surface to the corner/vacuum
guarantees on a thickened curve, uniformly for all announced bounds.

We use:
* eventual section stability on the surface vs all sufficiently high
  thickenings; this also gives stability when thinning.
* eventual detection of H¹ by coordinate powers, or by finite covering.
* section realization descends to the thickening via stability.
-/

open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

@[expose] public def VacuumLaw (b : ℤ) (T A : ℕ) (c : ℤ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : ℝ}
    {E : B.X.Mod}, B.Reservoir b T ρ E →
    ∀ {V : (B.D (q*A)).TB ι}, B.Shadow E V →
      B.VacuumBase A c ρ V ∧ B.EvalGood A T V

open ModSh

private lemma stable (b : ℤ) :
    ∀ᶠ n in atTop, Stable B.F.H b (B.ι n) 0 :=
  B.pure_X.stable_thick B.π B.surface.ample B.reg_x_H B.surface.x_regular b (by decide)

private lemma scalar (T : ℕ) : ∀ᶠ A in atTop, B.ScalarGood A T := by
  have per (t : ℕ) : ∀ᶠ A in atTop, ∀ {n : ℕ} (h : A ≤ n),
      Function.Bijective (B.secThin h (B.more t (1 : (B.D n).TB Unit))) := by
    obtain ⟨c,_,b⟩ := (B.F.H ^ t).vb.exists_bound B.polarized_X
    filter_upwards [eventually_forall_ge_atTop.mpr (stable B c)] with A ha n h
    exact (B.shadow_line n t).secThin b h (ha n h) (ha A le_rfl)
  filter_upwards [eventually_all.mpr (fun m : Fin 5 => per (m.val * (3*T)))] with A ha n h _ m hm
  exact ha ⟨m,by omega⟩ h

private lemma sections (b : ℤ) (T : ℕ) :
    ∀ᶠ n in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {E : B.X.Mod},
        B.Reservoir b T ρ E → ∀ {V : (B.D n).TB ι},
          B.Shadow E V → B.TestsSections T V := by
  obtain ⟨c,_,bd⟩ := (B.F.H ^ T).vb.exists_bound B.polarized_X
  filter_upwards [stable B b, stable B c] with n hb hc ι _ _ ρ E r V h
  obtain ⟨u,hu⟩ := h.pb
  obtain ⟨v,hv⟩ := (B.shadow_line n T).pb
  exact B.testsSections_of_evalComplete h.neutral
    (r.eval.pull hu (hb.sections r.bound hu).2 (hc.sections bd hv).2)

private lemma coeff_unit (T : ℕ) (x : B.X) :
    ∃ j, IsUnit (B.coeff T j x) := by
  by_cases hz : IsUnit (B.F.z x)
  · exact ⟨2,hz.pow T⟩
  by_cases hy : IsUnit (B.F.y x)
  · exact ⟨1,hy.pow T⟩
  have hx : IsUnit (B.F.x x) := by rw [B.F.normalize_x x hz hy]; exact isUnit_one
  exact ⟨0,hx.pow T⟩

private lemma testsH (b : ℤ) (T : ℕ) :
    ∀ᶠ n in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {E : B.X.Mod},
        B.Reservoir b T ρ E → ∀ {V : (B.D n).TB ι},
          B.Shadow E V → B.TestsH (3*T) V := by
  filter_upwards [line_detect_thick B.pure_X B.π B.surface.ample B.reg_x_H B.surface.x_regular
    (B.reg_coeff (3*T)) (coeff_unit B (3*T)) b (show (1:ℤ) < _ by decide)]
    with n hn ι _ _ ρ E r V h
  obtain ⟨u,hu⟩ := h.pb
  exact hn r.bound r.van hu (map_pow (B.ι n).lineMap _ _)
    (fun j => (B.coeffHom (3*T) V j).sheaf)
    (h.neutral.twistSheaf _).toHom
    (fun j => h.neutral.twistSheaf_smul _ (B.coeffD n (3*T) j) (B.coeffHom (3*T) V j))

private lemma frob (b : ℤ) (T : ℕ) :
    ∀ᶠ n in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {E : B.X.Mod},
        B.Reservoir b T ρ E → ∀ {V : (B.D n).TB ι},
          B.Shadow E V → B.FrobTestsH (B.more (3*T) V) := by
  let t : ℕ := 3*T
  filter_upwards [cover_detect_thick B.pure_X B.π B.surface.ample B.reg_x_H B.surface.x_regular
    B.Q.hom (b + |(t:ℤ)|) (show (1:ℤ) < _ by decide)]
    with n hn ι _ _ ρ E r V h
  obtain ⟨u,hu⟩ := (h.more t).pb
  have bd := r.bound.twist (t:ℤ)
  rw [zpow_natCast] at bd
  exact hn bd r.more hu (B.Q.totalD_cart n) ((h.more t).neutral.isBC_pull _)

public lemma vacuum (b : ℤ) (T : ℕ) :
    ∀ᶠ A in atTop, ∀ᶠ c in atTop, B.VacuumLaw b T A c := by
  filter_upwards [eventually_gt_atTop 0, eventually_forall_ge_atTop.mpr (stable B b),
    scalar B T, eventually_forall_ge_atTop.mpr (sections B b T),
    eventually_forall_ge_atTop.mpr (testsH B b T), frob B b T] with A hA s sc sect test fr
  obtain ⟨C,_,pull⟩ := B.polarized_X.bound_pull (B.polarized_D (q*A))
  filter_upwards [eventually_ge_atTop (1*(b+C))] with c hc ι _ _ _ ρ E r V h
  have le := Nat.le_mul_of_pos_left A B.Q.pos
  have base := h.thin le
  refine ⟨⟨⟨h.neutral,?_⟩,?_,?_⟩,sc,sect _ le r h,test _ le r h,
    test A le_rfl r base,fr r base⟩
  · obtain ⟨u,hu⟩ := h.pb
    exact ((pull (B.ι _) 1 one_pos (by rw [zpow_one]) r.bound).mono hc).of_equiv
      hu.pbEquiv
  · obtain ⟨z,hz,hz'⟩ := r.density
    unfold Panel.nh
    apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := ι))).mpr
    rw [h.h_eq r.bound (s _ le), h.rank (hA.trans_le le) hz]
    exact hz'
  · intro l hl hlq
    exact h.secThin r.bound _ (s _ le) (s _ (Nat.le_mul_of_pos_left A hl))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
