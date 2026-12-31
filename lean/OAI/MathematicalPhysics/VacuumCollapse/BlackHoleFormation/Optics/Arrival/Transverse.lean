module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot.Force
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transversality at scri

An interior bicharacteristic hitting scri must be transverse, despite the
lack of C² regularity there. Track depth `x` together with error of momentum
direction from the outward radial normal (`dir p - ang z`). This pair has
derivative bounded by itself times a constant; hence if zero at the endpoint
it was already zero just before.

The key estimate is at exact radial momentum: both derivatives are O(x).
Indeed the Hamiltonian evaluated at that momentum is zero on scri, hence
divisible by x with regular quotient in power coordinates (integrate the
regular radial derivative). This gives the depth derivative directly.
Taking angular derivatives gives the estimate for momentum-direction error.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Transverse

set_option autoImplicit false

open scoped Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.Bichar Shoot Kerr.Scri

variable {c : Cyl} {k M : ℕ} {z : V 4} {n p : V 3}

lemma diff (h : c.Good k M) (hz : z ∈ c.dom) : DifferentiableAt ℝ c.g z :=
  (h.smooth _ hz).base.differentiableAt one_ne_zero

lemma wav_grad [Cyl.ScriConeAPI] (h : c.Good k M) (hz : z ∈ c.dom) (hx : x z = 0) :
    wav (c.g z) (ang z) = -grad x z := by
  have m : sp (-grad x z) = ang z := by
    funext i
    change -pd i.succ x z = _
    rw [pd_succ_x (h.depth_lt hz), neg_neg]
  rw [← m]
  exact ((h.wav_scri hz hx).eq (h.sliced hz)).symm

lemma ham_face [Cyl.ScriConeAPI] (h : c.Good k M) (hz : z ∈ c.dom) (hx : x z = 0) :
    ham (c.g z) (ang z) = 0 :=
  neg_injective ((congrFun (wav_grad h hz hx) 0).trans
    (congrArg Neg.neg (pd_zero_x (h.depth_lt hz))))

/-! ### Dividing the Hamiltonian by depth -/

abbrev Arg := ℝ × V 3 × ℝ

def shrink (a : Arg) (s : ℝ) : Arg := (a.1, a.2.1, a.2.2 * s)

def term (c : Cyl) (M : ℕ) (q : Arg × ℝ) : ℝ :=
  let n := dir q.1.2.1
  M * q.2 ^ (M - 1) *
    (jetForce (gw c.g (projects M (shrink q.1 q.2))) n ⬝ᵥ n)

def H (c : Cyl) (M : ℕ) (a : Arg) : ℝ :=
  ∫ s in (0 : ℝ)..1, term c M (a, s)

lemma catCd {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {e : E} {j : ℕ∞ω}
    (hf : ContDiffAt ℝ j f e) (hg : ContDiffAt ℝ j g (f e)) :
    ContDiffAt ℝ j (fun q => g (f q)) e :=
  hg.comp _ hf

structure Valid (c : Cyl) (M : ℕ) (a : Arg) : Prop where
  ok : OK M a
  mem : projects M a ∈ c.dom

variable {a : Arg} {s : ℝ}

lemma Valid.ne (ha : Valid c M a) : dir a.2.1 ≠ 0 :=
  ne_of_unit (rad_dir ha.ok.1)

section
variable (h : c.Good k M) (ha : Valid c M a)
include h ha

lemma shrink_valid (hs : s ∈ uIcc 0 1) : Valid c M (shrink a s) := by
  rw [uIcc_of_le zero_le_one] at hs
  have l : (shrink a s).2.2 ^ M ≤ a.2.2 ^ M :=
    (mul_pow a.2.2 s M).le.trans (mul_le_of_le_one_right (h.even.pow_nonneg _)
      (pow_le_one₀ hs.1 hs.2))
  have o : OK M (shrink a s) := ⟨ha.ok.1, l.trans_lt ha.ok.2⟩
  rw [← x_projects ha.ok] at l
  exact ⟨o, ha.mem.1, by rw [x_projects o]; exact ⟨h.even.pow_nonneg _, l.trans ha.mem.2.2⟩⟩

lemma term_cd (hs : s ∈ uIcc 0 1) : ContDiffAt ℝ k (term c M) (a, s) := by
  have m := shrink_valid h ha hs
  have sh : ContDiffAt ℝ k (fun q => shrink q.1 q.2) (a, s) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
      (contDiffAt_fst.snd.snd.mul contDiffAt_snd))
  have g := catCd sh ((h.smooth _ m.mem).power _ m.ok rfl)
  have n : ContDiffAt ℝ k (fun q => dir q.1.2.1) (a, s) :=
    catCd (e := (a, s)) contDiffAt_fst.snd.fst (contDiffAt_dir ha.ok.1)
  exact (contDiffAt_const.mul (contDiffAt_snd.pow _)).mul
    ((catCd (g.prodMk n) (cd_jetForce (j := gw c.g _) (h.sliced m.mem) ha.ne)).dotProduct n)

lemma H_cd : ContDiffAt ℝ 1 (H c M) a := by
  have l : (1 : ℕ∞ω) ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.order)
  exact contDiffAt_const.integral contDiffAt_const (fun s hs => (term_cd h ha hs).of_le l)
    (by decide)

lemma term_deriv (hs : s ∈ uIcc 0 1) :
    HasDerivAt (fun r => ham (c.g (projects M (shrink a r))) (dir a.2.1))
      (a.2.2 ^ M * term c M (a, s)) s := by
  have m := (shrink_valid h ha hs).mem
  let z r := projects M (shrink a r)
  let n := dir a.2.1
  let d := M * s ^ (M - 1)
  let x₀ := a.2.2 ^ M
  have pow : HasDerivAt (fun r => (a.2.2 * r) ^ M) (x₀ * d) s := by
    simp only [mul_pow]
    exact (hasDerivAt_pow M s).const_mul x₀
  have j : HasDerivAt z (tx 0 (-(x₀ * d) • n)) s :=
    (hasDerivAt_const _ _).tx ((pow.const_sub 2).smul_const n)
  have g := diff h m
  have e : DifferentiableAt ℝ (fun y => ham (c.g y) n) (z s) :=
    ((cd_ham (h.sliced m) ha.ne).differentiableAt one_ne_zero).comp
      (f := fun y => (c.g y, n)) _ (g.prodMk (differentiableAt_const _))
  refine (e.hasFDerivAt.comp_hasDerivAt s j).congr_deriv ?_
  change _ = x₀ * (d * (jetForce (gw c.g (z s)) n ⬝ᵥ n))
  rw [jetForce_eq g (h.sliced m) ha.ne, ← neg_neg (fderiv ℝ _ _ _), ← force_dot,
    dotProduct_smul, smul_eq_mul, neg_mul, neg_neg, mul_assoc]

lemma ham_div [Cyl.ScriConeAPI] :
    ham (c.g (projects M a)) (dir a.2.1) = a.2.2 ^ M * H c M a := by
  have m := shrink_valid h ha left_mem_uIcc
  have x₀ : x (projects M (shrink a 0)) = 0 := by
    rw [x_projects m.ok]
    change (a.2.2 * 0) ^ M = _
    rw [mul_zero, zero_pow h.pos.ne']
  have ham₀ : ham (c.g (projects M (shrink a 0))) (dir a.2.1) = 0 := by
    have e := ham_face h m.mem x₀
    rw [ang_projects m.ok] at e
    exact e
  have cont : ContinuousOn (fun s => a.2.2 ^ M * term c M (a, s)) (uIcc 0 1) :=
    continuousOn_const.mul (fun _ hs => ((term_cd h ha hs).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  rw [H, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ => term_deriv h ha)
      cont.intervalIntegrable, ham₀, sub_zero, show shrink a 1 = a by simp [shrink]]

end

lemma force_var (h : c.Good k M) (m : z ∈ c.dom) (hp : p ≠ 0) (v : V 3) :
    hamVar (c.g z) p (fderiv ℝ c.g z (tx 0 v)) = -(force c.g z p ⬝ᵥ v) := by
  rw [force_dot, neg_neg]
  simpa using (fderiv_ham_apply (diff h m) (differentiableAt_const p)
    (h.sliced_near _ m) hp (tx 0 v)).symm

lemma vary_valid (ha : Valid c M a) (hn : n ≠ 0) : Valid c M (a.1, n, a.2.2) := by
  have o : OK M (a.1, n, a.2.2) := ⟨hn, ha.ok.2⟩
  have l := ha.mem.2
  rw [x_projects ha.ok] at l
  exact ⟨o, ha.mem.1, by rw [x_projects o]; exact l⟩

lemma angular [Cyl.ScriConeAPI] (h : c.Good k M) (ha : Valid c M a) (u : V 3) :
    let z := projects M a
    let n := dir a.2.1
    let v := fderiv ℝ dir a.2.1 u
    let ρ := a.2.2 ^ M;
    -(force c.g z n ⬝ᵥ ((2 - ρ) • v)) + v ⬝ᵥ Bichar.vel (c.g z) n =
      ρ * fderiv ℝ (H c M) a (0, u, 0) := by
  intro z n v ρ
  obtain ⟨q, eq, dq⟩ := exists_curve a.2.1 u
  let A s : Arg := (a.1, q s, a.2.2)
  let P s := dir (q s)
  let Z s := projects M (A s)
  have ea : a = A 0 := Prod.ext rfl (Prod.ext eq rfl)
  have ez : z = Z 0 := congrArg (projects M) ea
  have en : n = P 0 := congrArg dir eq
  have da : HasDerivAt A (0, u, 0) 0 :=
    (hasDerivAt_const ..).prodMk (dq.prodMk (hasDerivAt_const ..))
  have dp : HasDerivAt P v 0 :=
    ((contDiffAt_dir ha.ok.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      0 dq eq
  have dz : HasDerivAt Z (tx 0 ((2 - ρ) • v)) 0 :=
    (hasDerivAt_const ..).tx (dp.const_smul (2 - ρ))
  have ev : ∀ᶠ s in 𝓝 0, Valid c M (A s) :=
    (dq.continuousAt.eventually_ne (eq ▸ ha.ok.1)).mono fun _ => vary_valid ha
  rw [← force_var h ha.mem ha.ne]
  have dg := (diff h ha.mem).hasFDerivAt.comp_hasDerivAt_of_eq 0 dz ez
  have d₁ := deriv_ham dg dp (ev.mono fun _ m => h.sliced m.mem) (en ▸ ha.ne)
  simp only [Function.comp_apply, ← ez, ← en] at d₁
  have d₂ := (((H_cd h ha).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 da ea).const_mul ρ
  exact d₁.unique (d₂.congr_of_eventuallyEq (ev.mono fun _ m => ham_div h m))

/-! ### Error system

`J` gives the derivative of the pair under study, given the current position,
metric jet and (normalized) momentum. It is locally Lipschitz in these data.
-/

abbrev Error := ℝ × V 3

def J (q : (V 4 × Jet) × V 3) : Error :=
  let z := q.1.1
  let j := q.1.2
  let p := q.2
  let v := tang j.1 p
  (fderiv ℝ x z v, fderiv ℝ dir p (jetForce j p) - fderiv ℝ ang z v)

lemma J_cd {j : Jet} (hz : x z < 2) (hj : Sliced j.1) (hp : p ≠ 0) :
    ContDiffAt ℝ 1 J ((z, j), p) := by
  have d := contDiffAt_id (𝕜 := ℝ) (x := ((z, j), p)) (n := 1)
  have dx := catCd d.fst.fst ((contDiffAt_x hz).fderiv_right (le_refl (1 + 1)))
  have da := catCd d.fst.fst ((contDiffAt_ang hz).fderiv_right (le_refl (1 + 1)))
  have dp := catCd d.snd ((contDiffAt_dir hp).fderiv_right (le_refl (1 + 1)))
  have dv := catCd (d.fst.snd.fst.prodMk d.snd) (cd_tang hj hp)
  have df := catCd (d.fst.snd.prodMk d.snd) (cd_jetForce (j := j) hj hp)
  exact (dx.clm_apply dv).prodMk ((dp.clm_apply df).sub (da.clm_apply dv))

abbrev rhs (c : Cyl) (z : V 4) (p : V 3) : Error :=
  J ((z, gw c.g z), p)

lemma rhs_eq (h : c.Good k M) (m : z ∈ c.dom) (hp : p ≠ 0) :
    rhs c z p = (fderiv ℝ x z (tang (c.g z) p),
      fderiv ℝ dir p (force c.g z p) - fderiv ℝ ang z (tang (c.g z) p)) := by
  rw [← jetForce_eq (diff h m) (h.sliced m) hp]
  rfl

lemma rhs_dir (h : c.Good k M) (m : z ∈ c.dom) (hp : p ≠ 0) :
    rhs c z (dir p) = rhs c z p := by
  have pos := inv_pos.mpr (rad_pos_iff.mpr hp)
  have r := rad_dir hp
  have ne := ne_of_unit r
  have t : tang (c.g z) (dir p) = tang (c.g z) p := tang_smul _ _ pos
  have f : force c.g z (dir p) = (rad p)⁻¹ • force c.g z p := force_smul _ _ _ pos.le
  rw [rhs_eq h m ne, rhs_eq h m hp, t, f, map_smul, fderiv_dir ne, fderiv_dir hp,
    dir_eq r, r, inv_one, one_smul]

def coeff (c : Cyl) (M : ℕ) (a : Arg) : Error :=
  (-H c M a, fun i =>
    -(2 - a.2.2 ^ M)⁻¹ * fderiv ℝ (H c M) a (0, Pi.single i 1, 0))

lemma coeff_cont (h : c.Good k M) (ha : Valid c M a) :
    ContinuousAt (coeff c M) a :=
  (H_cd h ha).continuousAt.neg.prodMk (continuousAt_pi.mpr fun _ =>
    ((continuousAt_const.sub (continuousAt_id.snd.snd.pow _)).inv₀
      (sub_pos.mpr ha.ok.2).ne').neg.mul
      (((H_cd h ha).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const))

lemma dir_symm (hn : n ≠ 0) (u v : V 3) :
    fderiv ℝ dir n v ⬝ᵥ u = v ⬝ᵥ fderiv ℝ dir n u := by
  rw [fderiv_dir hn, fderiv_dir hn, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_comm v (dir n),
    smul_eq_mul (dir n ⬝ᵥ v), mul_comm (dir n ⬝ᵥ v)]
  rfl

lemma ang_dir (d : x z < 2) (v : V 4) :
    fderiv ℝ ang z v = (2 - x z)⁻¹ • fderiv ℝ dir (ang z) (sp v) := by
  have r := rad_ang d
  rw [fderiv_ang d, fderiv_dir (ne_of_unit r), dir_eq r, r, inv_one, one_smul]

lemma rearrange {r ρ f v d : ℝ} (nr : r ≠ 0) (eqn : -(r * f) + v = ρ * d) :
    f - r⁻¹ * v = ρ * (-r⁻¹ * d) := by
  field_simp
  linear_combination -eqn

lemma raises_valid (h : c.Good k M) (m : z ∈ c.dom) : Valid c M (raises M z) :=
  ⟨ok_raises h.pos m.2.1 (h.depth_lt m),
    by rwa [projects_raises h.pos m.2.1 (h.depth_lt m)]⟩

lemma model [Cyl.ScriConeAPI] (h : c.Good k M) (m : z ∈ c.dom) :
    rhs c z (ang z) = x z • coeff c M (raises M z) := by
  let a := raises M z
  have ha : Valid c M a := raises_valid h m
  have d := h.depth_lt m
  have ne := ne_of_unit (rad_ang d)
  have ez : projects M a = z := projects_raises h.pos m.2.1 d
  have en : dir a.2.1 = ang z := dir_eq (rad_ang d)
  have ex : a.2.2 ^ M = x z := by rw [← x_projects ha.ok, ez]
  rw [rhs_eq h m ne, fderiv_x d, ang_dir d, sp_tang]
  apply Prod.ext
  · have e := ham_div h ha
    rw [ez, en, ex] at e
    change -(_ ⬝ᵥ _) = x z * -H c M a
    rw [dot_vel (h.sliced m) ne, e, mul_neg]
  · funext i
    change (_ - _ : V 3) i =
      x z * (-(2 - a.2.2 ^ M)⁻¹ * fderiv ℝ (H c M) a (0, Pi.single i 1, 0))
    refine (dotProduct_single_one _ i).symm.trans ?_
    rw [sub_dotProduct, smul_dotProduct, dir_symm ne,
      dir_symm ne _ (Bichar.vel _ _), smul_eq_mul, ex]
    apply rearrange (sub_pos.mpr d).ne'
    rw [dotProduct_comm (Bichar.vel _ _), ← smul_eq_mul (2 - x z), ← dotProduct_smul]
    simpa only [ez, en, ex] using! angular h ha (Pi.single i 1)

variable {r : Ray} {t : ℝ}

def error (r : Ray) (t : ℝ) : Error :=
  (x (r.pos t), dir (r.mom t) - ang (r.pos t))

def changeRate (c : Cyl) (r : Ray) (t : ℝ) : Error :=
  rhs c (r.pos t) (dir (r.mom t))

lemma rate (h : c.Good k M) (e : c.IsRay r) (ht : t ∈ Icc r.a r.b) :
    HasDerivWithinAt (error r) (changeRate c r t) (Icc r.a r.b) t := by
  have m := e.maps ht
  have p := e.mom_ne _ ht
  have d := h.depth_lt m
  have dp := ((contDiffAt_dir p).differentiableAt one_ne_zero).hasFDerivAt
  rw [changeRate, rhs_dir h m p, rhs_eq h m p]
  exact ((differentiableAt_x d).hasFDerivAt.comp_hasDerivWithinAt _ (e.deriv_pos ht)).prodMk
    ((dp.comp_hasDerivWithinAt _ (e.deriv_mom ht)).sub
      ((differentiableAt_ang d).hasFDerivAt.comp_hasDerivWithinAt _ (e.deriv_pos ht)))

variable [Cyl.ScriConeAPI]

lemma bound (h : c.Good k M) (e : c.IsRay r) (tan : dir (r.mom r.b) = ang r.dst) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[Icc r.a r.b] r.b, ‖changeRate c r t‖ ≤ C * ‖error r t‖ := by
  let l := 𝓝[Icc r.a r.b] r.b
  have tz : Tendsto r.pos l (𝓝 r.dst) := (e.deriv_pos e.right).continuousWithinAt
  have tm : Tendsto r.mom l (𝓝 (r.mom r.b)) := (e.deriv_mom e.right).continuousWithinAt
  have d := h.depth_lt e.dst_mem
  have tn := (differentiableAt_ang d).continuousAt.tendsto.comp tz
  have tp := (contDiffAt_dir (k := 0) (e.mom_ne _ e.right)).continuousAt.tendsto.comp tm
  rw [tan] at tp
  have hg := (h.smooth _ e.dst_mem).base
  have tg : Tendsto (gw c.g ∘ r.pos) l (𝓝 (gw c.g r.dst)) :=
    (hg.continuousAt.prodMk (hg.continuousAt_fderiv one_ne_zero)).tendsto.comp tz
  obtain ⟨K, U, nh, lip⟩ := (J_cd (j := gw c.g r.dst) d (h.sliced e.dst_mem)
    (ne_of_unit (rad_ang d))).exists_lipschitzOnWith
  have tc := (coeff_cont h (raises_valid h e.dst_mem)).tendsto.comp
    ((continuousAt_raises M d).tendsto.comp tz)
  obtain ⟨A, ha⟩ := exists_gt ‖coeff c M (raises M r.dst)‖
  refine ⟨K + A, ?_⟩
  have it : ∀ᶠ t in l, t ∈ Icc r.a r.b := self_mem_nhdsWithin
  filter_upwards [it, tc.norm.eventually (ge_mem_nhds ha),
    ((tz.prodMk_nhds tg).prodMk_nhds tp).eventually nh,
    ((tz.prodMk_nhds tg).prodMk_nhds tn).eventually nh] with t ht ca hp hn
  rw [add_mul]
  refine (norm_le_norm_sub_add _ (rhs c (r.pos t) (ang (r.pos t)))).trans (add_le_add ?_ ?_)
  · have b := lip.dist_le_mul _ hp _ hn
    rw [dist_prod_same_left, dist_eq_norm, dist_eq_norm] at b
    exact b.trans (mul_le_mul_of_nonneg_left (le_max_right ..) K.coe_nonneg)
  · rw [model h (e.maps ht), norm_smul, mul_comm]
    exact mul_le_mul ca (le_max_left ..) (norm_nonneg _) ((norm_nonneg _).trans ha.le)

lemma not_radial (e : c.Ends r) (h : c.Good k M) :
    dir (r.mom r.b) ≠ ang r.dst := by
  intro tan
  have eb : error r r.b = 0 := Prod.ext e.dst (sub_eq_zero.mpr tan)
  obtain ⟨K, ev⟩ := bound h e.toIsRay tan
  have ev' := ev.and (show ∀ᶠ t in 𝓝[Icc r.a r.b] r.b, t ∈ Icc r.a r.b from self_mem_nhdsWithin)
  rw [nhdsWithin_Icc_eq_nhdsLE e.lt] at ev'
  obtain ⟨t, lt, ht⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp ev'
  rw [← uIcc_of_ge lt.le] at ht
  have sub : uIcc r.b t ⊆ Icc r.a r.b := fun _ hu => (ht hu).2
  have b : ‖error r t‖ ≤ gronwallBound 0 K 0 |t - r.b| :=
    norm_le_gronwall (fun u hu => (rate h e.toIsRay (sub hu)).mono sub)
      (by rw [eb, norm_zero]) (fun u hu => by rw [add_zero]; exact (ht hu).1)
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at b
  exact (e.positive _ ⟨(sub right_mem_uIcc).1, lt⟩).ne' (congrArg Prod.fst b)

/-! ### Consequences -/

lemma gen_eq (h : c.Good k M) (m : z ∈ c.dom) (hx : x z = 0) :
    tang (c.g z) (ang z) = c.gen z := by
  have s := h.sliced m
  have ne := ne_of_unit (rad_ang (h.depth_lt m))
  have w := wav_tang s ne
  rw [wav_grad h m hx, neg_dotProduct, grad_dot, neg_eq_zero] at w
  simpa only [tang_time, one_smul] using h.dx_tangent m hx (tang_causal s ne) w

lemma transverse (e : c.Ends r) (h : c.Good k M) :
    fderiv ℝ x r.dst (c.vel r r.b) < 0 := by
  have m := e.dst_mem
  have s := h.sliced m
  have p := e.mom_ne _ e.right
  have v := tang_causal s p
  refine (h.dx_nonpos m e.dst v).lt_of_ne (fun eq => not_radial e h ?_)
  have t := congrArg sp (h.dx_tangent m e.dst v eq)
  rw [tang_time, one_smul, ← gen_eq h m e.dst, sp_tang, sp_tang] at t
  have d := rad_ang (h.depth_lt m)
  exact ((vel_eq_iff s p (ne_of_unit d)).mp t).trans (dir_eq d)

omit [Cyl.ScriConeAPI] in
lemma weight_eq (s : Sliced (c.g r.dst)) (p : r.mom r.b ≠ 0) :
    c.weight r = aff (c.g r.dst) (r.mom r.b) *
      bil (c.g r.dst) (c.vel r r.b) (c.gen r.dst) :=
  wav_dot s p _

lemma weight_pos (e : c.Ends r) (h : c.Good k M) : 0 < c.weight r := by
  have s := h.sliced e.dst_mem
  have p := e.mom_ne _ e.right
  have ne := ne_of_unit (rad_ang (h.depth_lt e.dst_mem))
  rw [weight_eq s p, bil_comm s.isSymm, ← gen_eq h e.dst_mem e.dst]
  refine mul_pos_of_neg_of_neg (aff_neg s p) ?_
  by_contra! l
  have q := mul_nonpos_of_nonpos_of_nonneg (aff_neg s ne).le l
  rw [← wav_dot s ne, wav_grad h e.dst_mem e.dst, neg_dotProduct, grad_dot, neg_nonpos] at q
  exact (transverse e h).not_ge q

lemma endCov_gen (e : c.Ends r) (h : c.Good k M) : c.endCov r ⬝ᵥ c.gen r.dst = 1 := by
  rw [Cyl.endCov, smul_dotProduct]
  exact inv_mul_cancel₀ (weight_pos e h).ne'

lemma endCov_wav (e : c.Ends r) (h : c.Good k M) :
    Wav (c.g r.dst) (c.endCov r) :=
  (wav_spec (h.sliced e.dst_mem) (e.mom_ne _ e.right)).smul (inv_pos.mpr (weight_pos e h))

omit [Cyl.ScriConeAPI] in
lemma endCov_vel (e : c.Ends r) (h : c.Good k M) :
    c.endCov r =
      (bil (c.g r.dst) (c.vel r r.b) (c.gen r.dst))⁻¹ • (c.g r.dst *ᵥ c.vel r r.b) := by
  have s := h.sliced e.dst_mem
  have p := e.mom_ne _ e.right
  have w : c.wave r r.b = aff (c.g r.dst) (r.mom r.b) • (c.g r.dst *ᵥ c.vel r r.b) := lower_tang s p
  rw [Cyl.endCov, w, weight_eq s p, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (aff_neg s p).ne, mul_one]

omit [Cyl.ScriConeAPI] in
public lemma first_hit {a b t : ℝ} {γ : ℝ → V 4} (cont : ContinuousOn γ (Icc a b))
    (maps : MapsTo γ (Icc a b) c.dom) (p : 0 < x (γ a)) (ht : t ∈ Icc a b) (q : x (γ t) = 0) :
    ∃ s ∈ Ioc a t, x (γ s) = 0 ∧ ∀ u ∈ Ico a s, 0 < x (γ u) := by
  have k : IsCompact (Icc a b ∩ (x ∘ γ) ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      ((continuous_x.comp_continuousOn cont).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, ⟨hs, qs⟩, least⟩ := k.exists_isLeast ⟨t, ht, q⟩
  change x (γ s) = 0 at qs
  refine ⟨s, ⟨hs.1.lt_of_ne (by rintro rfl; exact p.ne' qs), least ⟨ht, q⟩⟩, qs, ?_⟩
  intro u hu
  have m : u ∈ Icc a b := ⟨hu.1, hu.2.le.trans hs.2⟩
  exact (maps m).2.1.lt_of_ne fun e => hu.2.not_ge (least ⟨m, e.symm⟩)

lemma positive (e : c.IsRay r) (h : c.Good k M) (hx : 0 < x r.src) (ht : t ∈ Ico r.a r.b) :
    0 < x (r.pos t) := by
  have m : t ∈ Icc r.a r.b := ⟨ht.1, ht.2.le⟩
  refine (e.maps m).2.1.lt_of_ne (fun w => ?_)
  obtain ⟨s, hs, qs, p⟩ := first_hit (fun _ hu => (e.deriv_pos hu).continuousWithinAt)
    e.maps hx m w.symm
  have nh := Icc_mem_nhds hs.1 (hs.2.trans_lt ht.2)
  have v := mem_of_mem_nhds nh
  have endS : c.Ends (r.sub r.a s) := ⟨e.sub le_rfl v.1 v.2, hs.1, p, qs⟩
  have loc : IsLocalMin (x ∘ r.pos) s :=
    mem_of_superset nh (fun u hu => qs.le.trans (e.maps hu).2.1)
  exact (transverse endS h).ne (loc.hasDerivAt_eq_zero
    ((differentiableAt_x (h.depth_lt (e.maps v))).hasFDerivAt.comp_hasDerivAt _
      ((e.deriv_pos v).hasDerivAt nh)))

lemma ends (e : c.IsRay r) (h : c.Good k M) (hx : 0 < x r.src) (q : x r.dst = 0) :
    c.Ends r :=
  ⟨e, e.le.lt_of_ne (fun eq => hx.ne' ((congrArg (x ∘ r.pos) eq).trans q)),
    fun _ => positive e h hx, q⟩

public theorem provider : Cyl.TransverseAPI where
  transverse := transverse
  weight_pos := weight_pos
  endCov_gen := endCov_gen
  endCov_wav := endCov_wav
  endCov_vel := endCov_vel
  positive := positive
  ends := ends

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Transverse
