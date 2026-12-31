module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotations.ModelRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Choosing aligned spatial coordinates
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotations.Rotation

set_option autoImplicit false
noncomputable section

open SmoothBranching.CEFE
open scoped Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching
open scoped SmoothBranching.VRing

/-- Rotation to the coordinates associated to the frame `(f×n, f, n)`. -/
private def rows (f n : V 3) : V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => row3 (dot (cross f n) u) (dot f u) (dot n u)
    map_add' := fun _ _ => by vring
    map_smul' := fun _ _ => by vring
  }

private lemma rows_dot {f n : V 3} (hf : dot f f = 1) (hn : dot n n = 1)
    (ho : dot f n = 0) (u v : V 3) :
    dot (rows f n u) (rows f n v) = dot u v := by
  change dot (cross f n) u * dot (cross f n) v + dot f u * dot f v + dot n u * dot n v = _
  have gram : dot (cross f n) u * dot (cross f n) v =
      (dot f f * dot n n - dot f n ^ 2) * dot u v -
      dot n n * dot f u * dot f v - dot f f * dot n u * dot n v +
      dot f n * (dot f u * dot n v + dot n u * dot f v) := by vring
  rw [gram, hf, hn, ho]
  ring

private lemma rows_cross {f n : V 3} (hf : dot f f = 1) (hn : dot n n = 1)
    (ho : dot f n = 0) (u v : V 3) :
    rows f n (cross u v) = cross (rows f n u) (rows f n v) := by
  let e := cross f n
  have ef : cross e f = n := by
    have h : cross e f = dot f f • n - dot f n • f := by vring
    rw [h, hf, ho, one_smul, zero_smul, sub_zero]
  have ne : cross n e = f := by
    have h : cross n e = dot n n • f - dot f n • n := by vring
    rw [h, hn, ho, one_smul, zero_smul, sub_zero]
  have all : row3 (dot e (cross u v)) (dot (cross n e) (cross u v)) (dot (cross e f) (cross u v)) =
      cross (rows f n u) (rows f n v) := by vring
  rw [ne, ef] at all
  exact all

private lemma perp (n a : V 3) : ∃ f, dot f f = 1 ∧ dot f n = 0 ∧ dot f a = 0 := by
  let L : V 3 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y => (dot y n, dot y a)
      map_add' := fun _ _ => by vring
      map_smul' := fun _ _ => by vring }
  have h : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    decide)
  rw [Ne, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨y, hy, hy₀⟩ := h
  refine ⟨dir y, ?_, ?_⟩
  · rw [dot_eq, ← rad_eq_one, rad_dir hy₀]
  · have h : L (dir y) = 0 := by rw [dir, map_smul, hy, smul_zero]
    exact ⟨(congrArg Prod.fst h : _), (congrArg Prod.snd h : _)⟩

/-- Rotate a unit vector to north, placing a second vector in the 0-2 plane. -/
lemma align {n : V 3} (hn : n ⬝ᵥ n = 1) (a : V 3) :
    ∃ R : Rotation, R.r n = row3 0 0 1 ∧ R.r a 1 = 0 := by
  obtain ⟨f, hf, ho, ha⟩ := perp n a
  rw [← dot_eq] at hn
  let R : Rotation :=
    { r := rows f n
      dot_r := fun u v => by rw [← dot_eq, ← dot_eq, rows_dot hf hn ho]
      cross_r := fun u v => by symm; rw [← cross_eq, ← cross_eq, rows_cross hf hn ho] }
  refine ⟨R, ?_, ha⟩
  change row3 (dot (cross f n) n) (dot f n) (dot n n) = _
  rw [ho, hn, show dot (cross f n) n = 0 by vring]

/-! ## Actions on tractor slots -/

variable (R : Rotation)

lemma cefeDot_r (a b) : dot (R.r a) (R.r b) = dot a b := by
  rw [dot_eq, dot_eq, R.dot_r]

lemma r_injective : Function.Injective R.r := by
  rw [injective_iff_map_eq_zero]
  intro v h
  rw [← rad_eq_zero, ← R.rad_r, h, rad_zero]

lemma tail_r (z : V 4) : tail (R.r4 z) = R.r (tail z) := R.sp_r z

lemma mdot_r (u v : V 4) : mdot (R.r4 u) (R.r4 v) = mdot u v := by
  simp only [mdot, r_time, tail_r, cefeDot_r]

lemma r4_injective : Function.Injective R.r4 := by
  intro u v h
  have h₀ : u 0 = v 0 := congrFun h 0
  have hs : sp u = sp v := by
    apply R.r_injective
    rw [← sp_r, ← sp_r, h]
  exact (tx_sp u).symm.trans (by rw [h₀, hs, tx_sp])

lemma rl_injective : Function.Injective R.rl :=
  fun _ _ h => Prod.ext (R.r_injective (congrArg Prod.fst h))
    (R.r_injective (congrArg Prod.snd h))

def tcr : Tcr →L[ℝ] Tcr :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (R.r4.prodMap (ContinuousLinearMap.id ℝ ℝ))

lemma tcr_apply (a : Tcr) : R.tcr a = (a.Ω, R.r4 a.n, a.s) := rfl

lemma tcr_Ω (a : Tcr) : (R.tcr a).Ω = a.Ω := rfl

lemma tcr_n (a : Tcr) : (R.tcr a).n = R.r4 a.n := rfl

lemma tcr_s (a : Tcr) : (R.tcr a).s = a.s := rfl

lemma tcr_injective : Function.Injective R.tcr := by
  intro a b h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg Tcr.Ω h : _)
  · exact R.r4_injective (congrArg Tcr.n h)
  · exact (congrArg Tcr.s h : _)

def alg : TAlg →L[ℝ] TAlg :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (R.r4.prodMap (R.r4.prodMap R.rl))

lemma alg_apply (a : TAlg) : R.alg a = (a.lam, R.r4 a.e, R.r4 a.p, R.rl a.γ) := rfl

lemma alg_lam (a : TAlg) : (R.alg a).lam = a.lam := rfl

lemma alg_e (a : TAlg) : (R.alg a).e = R.r4 a.e := rfl

lemma alg_p (a : TAlg) : (R.alg a).p = R.r4 a.p := rfl

lemma alg_γ (a : TAlg) : (R.alg a).γ = R.rl a.γ := rfl

lemma alg_injective : Function.Injective R.alg := by
  intro a b h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (congrArg TAlg.lam h : _)
  · exact R.r4_injective (congrArg TAlg.e h)
  · exact R.r4_injective (congrArg TAlg.p h)
  · exact R.rl_injective (congrArg TAlg.γ h)

set_option backward.isDefEq.respectTransparency.types false in
lemma tcr_act (a : TAlg) (i : Tcr) : R.tcr (a.act i) = (R.alg a).act (R.tcr i) := by
  simp only [TAlg.act, alg_lam, alg_e, alg_p, alg_γ, tcr_Ω, tcr_s, tcr_n, mdot_r]
  simp only [tcr_apply, Tcr.Ω, Tcr.n, Tcr.s, map_add, map_smul, ← act_r]

set_option backward.isDefEq.respectTransparency.types false in
lemma alg_br (a b : TAlg) : R.alg (a.br b) = (R.alg a).br (R.alg b) := by
  simp only [TAlg.br, alg_lam, alg_e, alg_p, alg_γ, mdot_r]
  simp only [alg_apply, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ, map_add, map_sub, map_smul,
    ← act_r, ← br_r, ← skew_r]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotations.Rotation
