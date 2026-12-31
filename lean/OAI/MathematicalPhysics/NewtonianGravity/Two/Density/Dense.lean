module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Shadow
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Mat

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Pair Filter Topology

/-! ### Generation by shears -/

private def U (t : ℝ) : End := mat 1 t 0 1
private def L (t : ℝ) : End := mat 1 0 t 1

private theorem det_U (t : ℝ) : (U t).det = 1 := by
  rw [U, det_mat, mul_one, mul_zero, sub_zero]

private theorem det_L (t : ℝ) : (L t).det = 1 := by
  rw [L, det_mat, mul_one, zero_mul, sub_zero]

private theorem zero_U : U 0 = 1 := one_eq_mat.symm
private theorem zero_L : L 0 = 1 := one_eq_mat.symm

private theorem add_U (s t : ℝ) : U (s + t) = U s * U t := by
  simp only [U, mat_mul, one_mul, mul_zero, add_zero, mul_one, zero_mul, zero_add]
  rw [add_comm]

private theorem add_L (s t : ℝ) : L (s + t) = L s * L t := by
  simp only [L, mat_mul, one_mul, mul_zero, add_zero, mul_one, zero_mul, zero_add]

private theorem cont_U : Continuous U :=
  cols.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

private theorem cont_L : Continuous L :=
  cols.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)

private theorem factor {a b c d : ℝ} (h : a * d - b * c = 1) (hc : c ≠ 0) :
    mat a b c d = U ((a - 1) / c) * L c * U ((d - 1) / c) := by
  simp only [U, L, mat_mul, one_mul, mul_zero, add_zero, mul_one, zero_add]
  rw [div_mul_cancel₀ _ hc, add_sub_cancel, mul_comm c, div_mul_cancel₀ _ hc, sub_add_cancel]
  congr 2
  field_simp
  linear_combination -h

variable (P : End → Prop) (prod : ∀ ⦃x y⦄, P x → P y → P (x * y))
include prod

private theorem gen_shear (u : ∀ t, P (U t)) (l : ∀ t, P (L t))
    {x : End} (h : x.det = 1) : P x := by
  suffices ∀ y : End, y.det = 1 → (y e₁).2 ≠ 0 → P y by
    by_cases hc : (x e₁).2 = 0
    · rw [← one_mul x, ← zero_L, ← neg_add_cancel (1 : ℝ), add_L, mul_assoc]
      apply prod (l _)
      refine this _ (by rw [det_mul, det_L, h, mul_one]) ?_
      rw [mul_apply_pair, L, mat_apply]
      dsimp only
      rw [hc, mul_zero, add_zero, one_mul]
      rw [det_eq, hc, mul_zero, sub_zero] at h
      exact left_ne_zero_of_mul_eq_one h
    · exact this x h hc
  intro y hy hc
  rw [det_eq] at hy
  rw [← mat_recover y, factor hy hc]
  exact prod (prod (u _) (l _)) (u _)

/-- A neighborhood of identity generates. -/
public theorem gen_near (near : ∀ᶠ x : End in 𝓝 1, x.det = 1 → P x)
    {x : End} (h : x.det = 1) : P x := by
  have step (s : ℝ → End) (cz : Continuous s) (z : s 0 = 1)
      (a : ∀ r t, s (r + t) = s r * s t) (d : ∀ t, (s t).det = 1)
      (t : ℝ) : P (s t) := by
    have hlim : Tendsto (fun n : ℕ => s (t / n)) atTop (𝓝 1) := by
      rw [← z]
      exact cz.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat _)
    obtain ⟨n, hn, hn0⟩ := ((hlim.eventually near).and (eventually_gt_atTop 0)).exists
    have all (m : ℕ) : P (s (t / n * m)) := by
      induction m with
      | zero =>
        rw [Nat.cast_zero, mul_zero, z]
        exact near.self_of_nhds det_one
      | succ _ ih =>
        rw [Nat.cast_succ, mul_add, mul_one, a]
        exact prod ih (hn (d _))
    simpa only [div_mul_cancel₀ t (Nat.cast_ne_zero.mpr hn0.ne')] using all n
  exact gen_shear P prod (step U cont_U zero_U add_U det_U)
    (step L cont_L zero_L add_L det_L) h

omit prod

/-! ### A normal subgroup argument -/

private def D : End := mat 2 0 0 (1 / 2)
private theorem det_D : D.det = 1 := by rw [D, det_mat]; norm_num

private def S : End := mat 4 0 0 (1 / 4)

private theorem stretch : D * J * adj D * J * J * J = S := by
  simp only [D, J, S, adj_mat, mat_mul]
  norm_num

private theorem swap : J * S * adj J = adj S := by
  simp only [J, S, adj_mat, mat_mul]
  norm_num

private theorem shear (t : ℝ) : U (-t / 15) * S * adj (U (-t / 15)) * adj S = U t := by
  simp only [U, S, adj_mat, mat_mul]
  ring_nf

private theorem shear' (t : ℝ) : J * U (-t) * adj J = L t := by
  simp only [J, U, L, adj_mat, mat_mul]
  ring_nf

variable (normal : ∀ ⦃g x : End⦄, g.det = 1 → P x → P (g * x * adj g))

include prod normal in
private theorem gen_J (base : P J)
    {x : End} (h : x.det = 1) : P x := by
  have s : P S := stretch ▸ prod (prod (prod (normal det_D base) base) base) base
  have q : P (adj S) := swap ▸ normal det_J s
  have u (t : ℝ) : P (U t) := shear t ▸ prod (normal (det_U _) s) q
  exact gen_shear P prod u (fun t => shear' t ▸ normal det_J (u _)) h

theorem det_conj {A B : End} (h : B * A = 1) (x : End) :
    (A * x * B).det = x.det := by
  rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, h, det_one, one_mul]

private theorem conj_mul {A B : End} (h : B * A = 1) (x y : End) :
    A * (x * y) * B = A * x * B * (A * y * B) := by
  rw [mul_assoc (A * x)]
  simp only [mul_assoc]
  rw [← mul_assoc B, h, one_mul]

private theorem adj_conj {A B : End} (h : A * B = 1) (h' : B * A = 1) (x : End) :
    adj (A * x * B) = A * adj x * B := by
  rw [adj_eq, adj_eq, tr_mul_comm, ← mul_assoc B, h', one_mul, mul_sub, sub_mul,
    mul_smul_comm, mul_one, smul_mul_assoc, h]

include prod normal in
/-- Any quarter turn (in arbitrary linear coordinates) normally generates SL(2, ℝ).
In fact its conjugacy class generates as a semigroup. -/
theorem gen_quarter {A B : End} (h : A * B = 1) (h' : B * A = 1)
    (base : P (A * J * B)) {x : End} (hx : x.det = 1) : P x := by
  have eq : A * (B * x * A) * B = x := by
    rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
  rw [← eq]
  refine gen_J (fun y => P (A * y * B)) ?_ ?_ base ((det_conj h x).trans hx)
  · intro y z hy hz
    rw [conj_mul h']
    exact prod hy hz
  · intro g y hg hy
    rw [conj_mul h', conj_mul h', ← adj_conj h h']
    exact normal ((det_conj h' g).trans hg) hy

/-! ### Infinitesimal generation -/

/-- Differences by conjugation span the traceless matrices. -/
public theorem gen_trace_zero (add : ∀ ⦃x y⦄, P x → P y → P (x + y))
    (test : ∀ ⦃g x : End⦄, g.det = 1 → tr x = 0 → P (g * x * adj g - x))
    {x : End} (hx : tr x = 0) : P x := by
  suffices ∀ a b c, P (mat a b c (-a)) by
    rw [tr_eq, add_eq_zero_iff_neg_eq] at hx
    rw [← mat_recover x, ← hx]
    exact this _ _ _
  intro a b c
  let d := mat (-a / 2) 0 0 (a / 2)
  let e := mat 0 (b / 3) (-4 * c / 3) 0
  have eq : J * d * adj J - d + (D * e * adj D - e) = mat a b c (-a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ d, ← neg_one_smul ℝ e]
    simp only [J, D, d, e, adj_mat, mat_mul, smul_mat, mat_add]
    ring_nf
  rw [← eq]
  exact add (test det_J (by rw [tr_mat, neg_div, neg_add_cancel]))
    (test det_D (by rw [tr_mat, add_zero]))

/-! ### Rotation and spin tests -/

open Real

/-- Adjusting a rotation for trace zero. -/
theorem rotate_trace (x y : End) : ∃ t, tr (x * rot t * y) = 0 := by
  let f (t : ℝ) := tr (x * rot t * y)
  have fc : Continuous f :=
    tr.continuous.comp ((continuous_const.mul
      (contDiff_rot (n := 0)).continuous).mul continuous_const)
  have odd : f π = -f 0 := by
    simp only [f, rot_pi, rot_zero, mul_neg, neg_mul, map_neg]
  have incl : 0 ∈ Set.uIcc (f 0) (f π) := by
    rw [odd, Set.mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · exact .inl ⟨h, neg_nonneg.mpr h⟩
    · exact .inr ⟨neg_nonpos.mpr h, h⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc fc.continuousOn incl
  exact ⟨t, ht⟩

private theorem tr_mat_J (a b c d : ℝ) : tr (mat a b c d * J) = b - c := by
  rw [J, mat_mul, tr_mat, mul_zero, mul_one, zero_add, mul_zero, add_zero, mul_neg_one]
  rfl

theorem test_elliptic {x : End} (hx : x.det = 1) (h : |tr x| < 2) :
    tr (x * J) ≠ 0 := by
  suffices ∀ a b c d : ℝ, a * d - b * c = 1 → |a + d| < 2 → b - c ≠ 0 by
    rw [det_eq] at hx
    rw [tr_eq] at h
    rw [← mat_recover x, tr_mat_J]
    exact this _ _ _ _ hx h
  intro a b c d e lt eq
  obtain rfl := sub_eq_zero.mp eq
  have q := sq_lt_sq' (abs_lt.mp lt).1 (abs_lt.mp lt).2
  linarith only [q, e, sq_nonneg (a - d), sq_nonneg b]

theorem test_hyperbolic {t : ℝ} (ht : t ≠ 0) :
    ∃ x : End, x.det = 1 ∧ 2 < tr x ∧ 0 < t * tr (x * J) := by
  refine ⟨mat 2 t 0 (1 / 2), ?_⟩
  rw [det_mat, mul_zero, sub_zero, tr_mat, tr_mat_J, sub_zero]
  exact ⟨by norm_num, by norm_num, mul_self_pos.mpr ht⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Frm Pair Filter
open scoped Topology FrameCache

@[expose] public section

/-- The closure of available values. -/
def semigroup (S : Station) (σs : ℕ → ℝ) : Set Frm :=
  closure {p | ∃ f, Available S σs f ∧ p = f (1, 0)}

end

variable {S : Station} {σs : ℕ → ℝ} (R : Input S σs) {f g : Shape} {x y : Frm}

local notation "G" => semigroup S σs

theorem value (hf : Available S σs f) : f (1, 0) ∈ G :=
  subset_closure ⟨_, hf, rfl⟩

public theorem Available.base (hf : Available S σs f) : (f (1, 0)).Good :=
  hf.good.self_of_nhds

theorem good_of_mem : G ⊆ {z | z.Good} := by
  refine closure_minimal ?_ Frm.isClosed_good
  rintro _ ⟨_, hf, rfl⟩
  exact hf.base

include R in
theorem Input.mul (hx : x ∈ G) (hy : y ∈ G) : x ⊚ y ∈ G := by
  refine map_mem_closure₂ ((smooth_after (n := 0)).continuous) hx hy ?_
  rintro _ ⟨g, hg, rfl⟩ _ ⟨f, hf, rfl⟩
  exact ⟨_, hf.join hg R.good, rfl⟩

theorem closed : IsClosed G := isClosed_closure

/-! ### Tunable turns -/

variable {A B : Shape} {θ : ℝ → Pair}

theorem Turns.tune (t : Turns S σs A B θ) (a b : ℝ) :
    A (1, 0) ⊚ rotations (a, b) ⊚ B (1, 0) ∈ G := by
  obtain ⟨m, _, ha, hb⟩ := t.phases.dense a b
  have lim : Tendsto (fun n => rotations ((m n : ℝ) • θ 1)) atTop
      (𝓝 (rotations (a, b))) :=
    tendsto_const_nhds.prodMk_nhds (ha.prodMk_nhds hb)
  refine closed.mem_of_tendsto (Filter.Tendsto.frmAfter (Filter.Tendsto.frmAfter tendsto_const_nhds
    lim) tendsto_const_nhds)
    (Eventually.of_forall fun n => ?_)
  exact value (t.avail (m n))

theorem rotations_zero : rotations (0, 0) = neutral :=
  Prod.ext rfl (Prod.ext rot_zero rot_zero)

theorem Turns.flat (t : Turns S σs A B θ) :
    A (1, 0) ⊚ B (1, 0) ∈ G := by
  simpa only [rotations_zero, after_neutral] using t.tune 0 0

theorem Turns.product_good (t : Turns S σs A B θ) :
    (A (1, 0) ⊚ B (1, 0)).Good :=
  good_of_mem t.flat

/-! ### The semigroup closure is a group -/

theorem antipode_sq (h₁ : x.2.1 = -1) (h₂ : x.2.2 = -1) : x ⊚ x = neutral := by
  have h {a : End} (ha : a = -1) : a * a = 1 := by rw [ha, neg_mul_neg, one_mul]
  refine Prod.ext ?_ (Prod.ext (h h₁) (h h₂))
  rw [after_fst, h₁]
  exact add_neg_cancel _

theorem fourth (hx : x.Good) (ha : tr x.2.1 = 0) (hb : tr x.2.2 = 0) :
    (x ⊚ x) ⊚ (x ⊚ x) = neutral := by
  have h {a : End} (d : a.det = 1) (t : tr a = 0) : a * a = -1 := by
    rw [← sq, cayley_hamilton, t, zero_smul, d, one_smul, zero_sub]
  exact antipode_sq (h hx.1 ha) (h hx.2 hb)

include R in
theorem Input.inv (hx : x ∈ G) : x.undo ∈ G := by
  obtain ⟨A, B, θ, t⟩ := R.turns
  let h := A (1, 0)
  let k := B (1, 0)
  obtain ⟨a, ha⟩ := rotate_trace h.2.1 (k ⊚ x).2.1
  obtain ⟨b, hb⟩ := rotate_trace h.2.2 (k ⊚ x).2.2
  let y := h ⊚ rotations (a, b) ⊚ k
  let p := y ⊚ x
  have hy : y ∈ G := t.tune a b
  have hp : p ∈ G := R.mul hy hx
  have pe : p = h ⊚ rotations (a, b) ⊚ (k ⊚ x) := after_assoc ..
  have pow := fourth (good_of_mem hp)
    (by rw [pe]; exact ha)
    (by rw [pe]; exact hb)
  have good : x.Good := good_of_mem hx
  have left : (p ⊚ p) ⊚ (p ⊚ y) ⊚ x = neutral := by
    rw [after_assoc, after_assoc p y]
    exact pow
  rw [good.undo_eq left]
  exact R.mul (R.mul hp hp) (R.mul hp hy)

include R in
theorem Input.one : neutral ∈ G := by
  obtain ⟨_, _, _, t⟩ := R.turns
  rw [← t.product_good.after_undo]
  exact R.mul t.flat (R.inv t.flat)

/-! ### Pure normal rotations -/

theorem right_inverse {a b : End} (h : a * b = 1) : b * a = 1 := by
  have e : b.toLinearMap * a.toLinearMap = 1 :=
    mul_eq_one_symm (congrArg ContinuousLinearMap.toLinearMap h)
  exact ContinuousLinearMap.ext fun _ => DFunLike.congr_fun e _

/-- Element acting only in the normal plane. -/
@[expose] public def normal (b : End) : Frm := (0, 1, b)

public theorem good_normal {b : End} (hb : b.det = 1) : (normal b).Good :=
  ⟨det_one, hb⟩

theorem normal_left (b : End) (x : Frm) :
    normal b ⊚ x = (x.1, x.2.1, b * x.2.2) :=
  Prod.ext (zero_add _) (Prod.ext (one_mul _) rfl)

theorem normal_right (x : Frm) (b : End) :
    x ⊚ normal b = (x.1, x.2.1, x.2.2 * b) := by
  refine Prod.ext ?_ (Prod.ext (mul_one _) rfl)
  change x.1 + x.2.1 0 = x.1
  rw [map_zero, add_zero]

theorem intertwines (x : Frm) (b c : End) (cx : c * x.2.2 = 1) :
    normal (x.2.2 * b * c) ⊚ x = x ⊚ normal b := by
  rw [normal_left, normal_right, mul_assoc, cx, mul_one]

include R in
theorem Input.div (hy : y ∈ G) (hxy : x ⊚ y ∈ G) : x ∈ G := by
  have good : y.Good := good_of_mem hy
  simpa only [after_assoc, good.after_undo, after_neutral] using R.mul hxy (R.inv hy)

include R in
theorem Input.normal_rot :
    ∃ a b : End, a * b = 1 ∧ ∀ θ, normal (a * rot θ * b) ∈ G := by
  obtain ⟨A, B, _, t⟩ := R.turns
  let x := A (1, 0)
  let y := B (1, 0)
  let b := y.2.2 * adj (x ⊚ y).2.2
  have e : x.2.2 * b = 1 :=
    (mul_assoc ..).symm.trans (mul_adj_cancel t.product_good.2)
  refine ⟨_, _, e, fun θ => ?_⟩
  apply R.div (y := x ⊚ y) t.flat
  rw [← after_assoc, intertwines _ _ _ (right_inverse e)]
  rw [show normal (rot θ) = rotations (0, θ) by
    exact Prod.ext rfl (Prod.ext rot_zero.symm rfl)]
  exact t.tune 0 θ

/-! ### The diagonal subgroup -/

open Loss.Hol
open scoped Matrix.Norms.Operator

/-- Embed a holonomy matrix by duplicating its linear part. -/
def duplicate : Mat →L[ℝ] Frm :=
  shift.prod (lin.prod lin)

theorem duplicate_apply (a : Mat) : duplicate a = (shift a, lin a, lin a) := rfl

theorem duplicate_one : duplicate 1 = neutral :=
  Prod.ext shift_one (Prod.ext lin_one lin_one)

theorem duplicate_mul (a : Mat) {b : Mat} (hb : Special b) :
    duplicate (a * b) = duplicate a ⊚ duplicate b :=
  Prod.ext ((hb.shift_mul a).trans (add_comm ..)) (Prod.ext (hb.lin_mul a) (hb.lin_mul a))

theorem duplicate_inv {a : Mat} (ha : Special a) :
    duplicate a⁻¹ = (duplicate a).undo := by
  have good : (duplicate a).Good := ⟨ha.lin_det, ha.lin_det⟩
  exact (good.undo_eq (by rw [← duplicate_mul _ ha, ha.unit.inv_mul, duplicate_one])).symm

include R in
theorem Input.duplicate_all (a : Mat) (ha : Special a) : duplicate a ∈ G := by
  obtain ⟨P, h⟩ := R.hol
  let H := {m | Special m} ∩ duplicate ⁻¹' G
  suffices a ∈ H from this.2
  refine h.rich.generates H
    (isClosed_special.inter (closed.preimage duplicate.continuous))
    ?_ Set.inter_subset_left ?_ ?_ ?_ ha
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨h.dock.special hf, show duplicate _ ∈ G from ?_⟩
    obtain ⟨g, hg, hgs⟩ := h.lifts _ hf
    have hv := value hg
    rw [hgs.self_of_nhds] at hv
    exact hv
  · exact ⟨Special.one, show duplicate 1 ∈ G by rw [duplicate_one]; exact R.one⟩
  · rintro m ⟨hm, hv⟩
    refine ⟨Special.inv hm, show duplicate _ ∈ G from ?_⟩
    rw [duplicate_inv hm]
    exact R.inv hv
  · rintro m ⟨hm, hv⟩ n ⟨hn, hw⟩
    refine ⟨Special.mul hm hn, show duplicate _ ∈ G from ?_⟩
    rw [duplicate_mul _ hn]
    exact R.mul hv hw

include R in
theorem Input.diagonal (p : Pair) (b : End) (hb : b.det = 1) : (p, b, b) ∈ G := by
  have h := R.duplicate_all _ (special_aff hb p)
  rwa [duplicate_apply, shift_aff, lin_aff] at h

/-! ### Conclusion -/

include R

theorem Input.normal_all {b : End} (hb : b.det = 1) : normal b ∈ G := by
  obtain ⟨a, c, e, h⟩ := R.normal_rot
  refine gen_quarter (fun x => normal x ∈ G) ?_ ?_ e (right_inverse e)
    (by rw [← rot_pi_div_two]; exact h _) hb
  · intro x y hx hy
    have h := R.mul hx hy
    rw [normal_left] at h
    exact h
  · intro g x hg hx
    apply R.div (R.diagonal 0 _ hg)
    rw [intertwines (0, g, g) x (Pair.adj g) (adj_mul_cancel hg)]
    exact R.mul (R.diagonal 0 _ hg) hx

public theorem Input.dense (hx : x.Good) : x ∈ G := by
  have e := R.mul (R.diagonal x.1 _ hx.1)
    (R.normal_all (b := Pair.adj x.2.1 * x.2.2)
      (by rw [det_mul, det_adj, hx.1, hx.2, one_mul]))
  rw [normal_right] at e
  dsimp only at e
  rwa [← mul_assoc, mul_adj_cancel hx.1, one_mul] at e

/-- Availability with values in any neighborhood of the target. -/
public theorem Input.hit (x : Frm) (hx : x.Good) {P : Frm → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) : ∃ f, Available S σs f ∧ P (f (1, 0)) := by
  obtain ⟨_, hp, f, hf, rfl⟩ := mem_closure_iff_nhds.mp (R.dense hx) _ h
  exact ⟨f, hf, hp⟩

/-- We may prescribe a prefix. -/
public theorem Input.suffix (x : Frm) (hx : x.Good) (p : Frm) (hp : p.Good)
    {P : Frm → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ f, Available S σs f ∧ P (f (1, 0) ⊚ p) := by
  apply R.hit (P := fun y => P (y ⊚ p)) _ (hx.after hp.undo)
  have ht : Tendsto (fun y => y ⊚ p) (𝓝 (x ⊚ p.undo)) (𝓝 x) := by
    nth_rw 2 [← after_neutral x]
    rw [← hp.undo_after, ← after_assoc]
    exact Filter.Tendsto.frmAfter tendsto_id tendsto_const_nhds
  exact ht.eventually h

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Frm Pair Filter
open scoped Topology ContDiff FrameCache

/-! ### Velocity transport -/

/-- Diagonal dependence of linear parts at base spin. -/
@[expose] public def Along (f : Shape) : Prop :=
  ∀ᶠ z in 𝓝 0, (f (1, z)).2.2 = (f (1, z)).2.1

section

open Loss.Hol
open scoped Matrix.Norms.Operator

lemma duplicate_carry (m : Mat) {d : Mat} (hd : HasSpin d 0) :
    duplicate (m * d) = carry (duplicate m) (duplicate d) := by
  change (shift (m * d), lin (m * d), lin (m * d)) =
    (lin m (shift d), lin m * lin d, lin m * lin d)
  rw [hd.shift_mul, zero_smul, add_zero, hd.lin_mul]

lemma spin_vel {m : Pair → Mat} (hm : ∀ᶠ z in 𝓝 0, Special (m z))
    (md : DifferentiableAt ℝ m 0) : HasSpin (vel m 0) 0 := by
  have h : HasSpin (dx m 0) 0 := by
    refine hasSpin_zero_iff.mpr fun i => ?_
    have c : (elem 2 i) ∘ m =ᶠ[𝓝 0] fun _ => (1 : Mat) 2 i :=
      hm.mono fun _ hz => hz.row i
    have eq := ((elem 2 i).hasFDerivAt.comp 0 md.hasFDerivAt).unique
      ((hasFDerivAt_const _ _).congr_of_eventuallyEq c)
    exact DFunLike.congr_fun eq (1, 0)
  simpa only [vel, mul_zero] using hm.self_of_nhds.inv.spin.mul h

lemma lift_drift (m : Pair → Mat)
    (hm : ∀ᶠ z in 𝓝 0, Special (m z)) (md : DifferentiableAt ℝ m 0) :
    Drift (fun t => duplicate (m (t, 0))) (duplicate (vel m 0)) := by
  have eq : m (0, 0) * vel m 0 = dx m 0 :=
    hm.self_of_nhds.unit.mul_inv_cancel _
  have hd : HasDerivAt (fun t => m (t, 0)) (dx m 0) 0 :=
    (md.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, 0)) 0
      (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.hasDerivAt :)
  rw [Drift, ← duplicate_carry _ (spin_vel hm md), eq]
  exact (duplicate.hasFDerivAt.comp_hasDerivAt 0 hd :)

variable {S : Station} {σs : ℕ → ℝ}

/-- A body velocity avoiding one affine constraint. -/
theorem Input.moves (R : Input S σs) (L : Frm →ₗ[ℝ] ℝ)
    (hL : ∃ (z : Pair) (A : End), tr A = 0 ∧ L (z, A, A) ≠ 0) (c : ℝ) :
    ∃ (g : Shape) (v : Frm), Available S σs g ∧ Along g ∧
      Drift (fun t => g (1, t, 0)) v ∧ L v ≠ c := by
  obtain ⟨_, h⟩ := R.hol
  let M := L.comp duplicate.toLinearMap
  have hm : ∃ d ∈ lieSpace, M d ≠ 0 := by
    obtain ⟨z, A, t, e⟩ := hL
    refine ⟨_, (pack_mem_lieSpace A z).2 t, ?_⟩
    change L (duplicate _) ≠ 0
    rwa [duplicate_apply, shift_pack, lin_pack]
  obtain ⟨f, hf, moves⟩ := h.rich.moves M hm c
  obtain ⟨g, hg, hg'⟩ := h.lifts f hf
  refine ⟨g, _, hg, hg'.mono fun _ eq => by rw [eq], ?_, moves⟩
  refine (lift_drift (fun z => (f z).2)
    ((h.dock.persists hf).mono fun _ h' => h.dock.special h')
    ((h.dock.smooth hf).snd.differentiableAt (by simp))).congr ?_
  have lim : Tendsto (fun t : ℝ => (t, 0)) (𝓝 0) (𝓝 (0 : Pair)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact lim.eventually hg'

end

variable {S : Station} {σs : ℕ → ℝ} {f g : Shape}

theorem Shape.Smooth.diff (h : f.Smooth) : DifferentiableAt ℝ f (1, 0) :=
  h.self_of_nhds.differentiableAt (by simp)

/-- Add a suffix giving a fresh velocity, outside `V`, at the shared dial.
For this it suffices that, after conjugation into the body frame,
the diagonal tangent space is not yet contained in `V`. -/
public theorem Input.fresh (R : Input S σs) (hf : Available S σs f)
    {V : Submodule ℝ Frm} {z : Pair} {A : End}
    (t : tr A = 0) (he : conjug (f (1, 0)) (z, A, A) ∉ V) :
    ∃ (g : Shape) (v : Frm),
      Available S σs g ∧ Along g ∧ Drift (dial f g 1) v ∧ v ∉ V := by
  let F := fun t => f (1, 0, t)
  have good : (F 0).Good := hf.base
  obtain ⟨w, d⟩ := drift_exists good
    (hf.smooth.diff.comp (f := fun t => (1, 0, t)) 0
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)))
  obtain ⟨ℓ, hℓ, ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  obtain ⟨g, v, hg, a, e, h⟩ := R.moves
    (ℓ.comp (conjug (F 0)).toLinearMap) ⟨z, A, t, hℓ⟩ (-ℓ w)
  refine ⟨g, _, hg, a, e.after d good, fun hv => h ?_⟩
  have mem := Submodule.mem_map_of_mem (f := ℓ) hv
  rw [ker, Submodule.mem_bot, map_add] at mem
  exact eq_neg_of_add_eq_zero_left mem

/-! ### One active dial -/

theorem Input.move_east (R : Input S σs) (hf : Available S σs f) :
    ∃ (g : Shape) (v : Frm),
      Available S σs g ∧ Along g ∧ Drift (dial f g 1) v ∧ v.2.1 ≠ 0 := by
  let E := LinearMap.fst ℝ End End ∘ₗ LinearMap.snd ℝ Pair FrmLin
  refine R.fresh hf (V := LinearMap.ker E) (z := 0) tr_J (fun hv => ?_)
  change (conjug (f (1, 0)) (0, J, J)).2.1 = 0 at hv
  rw [conjug_snd] at hv
  have j : FrmLin.Good (J, J) := ⟨det_J, det_J⟩
  have h := (hf.base.lin.adj.mul (j.mul hf.base.lin)).1
  rw [hv] at h
  exact zero_ne_one ((mul_zero _).symm.trans (adj_mul_cancel h))

theorem drift_diag {z : ℝ → Frm} {v : Frm} (hz : (z 0).Good)
    (d : Drift z v) (h : ∀ᶠ t in 𝓝 0, (z t).2.2 = (z t).2.1) :
    v.2.1 = v.2.2 := by
  have d₁ : HasDerivAt (fun t => (z t).2.1) ((z 0).2.1 * v.2.1) 0 :=
    ((ContinuousLinearMap.fst ℝ End End).hasFDerivAt.comp_hasDerivAt 0 d.snd :)
  have d₂ : HasDerivAt (fun t => (z t).2.2) ((z 0).2.2 * v.2.2) 0 :=
    ((ContinuousLinearMap.snd ℝ End End).hasFDerivAt.comp_hasDerivAt 0 d.snd :)
  have e := d₂.unique (d₁.congr_of_eventuallyEq h)
  rw [← h.self_of_nhds] at e
  calc v.2.1
    _ = adj (z 0).2.2 * ((z 0).2.2 * v.2.1) := by rw [← mul_assoc, adj_mul_cancel hz.2, one_mul]
    _ = v.2.2 := by rw [← e, ← mul_assoc, adj_mul_cancel hz.2, one_mul]

theorem Input.start (R : Input S σs) : ∃ f, Available S σs f := by
  obtain ⟨_, _, _, t⟩ := R.turns
  exact ⟨_, t.avail 0⟩

theorem Input.active_dial (R : Input S σs) :
    ∃ f g v, Available S σs f ∧ Available S σs g ∧ Drift (dial f g 1) v ∧
      v.2.1 ≠ 0 ∧ v.2.1 = v.2.2 ∧ tr v.2.1 = 0 := by
  obtain ⟨_, hk⟩ := R.start
  obtain ⟨f, _, hf, af, _⟩ := R.move_east hk
  obtain ⟨g, v, hg, ag, dd, nz⟩ := R.move_east hf
  have lf : Tendsto (fun t : ℝ => (0, t)) (𝓝 0) (𝓝 (0 : Pair)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have lg : Tendsto (fun t : ℝ => (t, 0)) (𝓝 0) (𝓝 (0 : Pair)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have gg : ∀ᶠ t in 𝓝 0, (dial f g 1 t).Good := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds lf).eventually hf.good,
      (tendsto_const_nhds.prodMk_nhds lg).eventually hg.good] with t h₁ h₂
    exact h₂.after h₁
  refine ⟨f, g, v, hf, hg, dd, nz, drift_diag gg.self_of_nhds dd ?_, dd.trace gg⟩
  filter_upwards [lf.eventually af, lg.eventually ag] with t h₁ h₂
  exact (congrArg₂ (· * ·) h₂ h₁ :)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Frm Pair Filter
open scoped Topology ContDiff FrameCache

/-! ### Leading trace derivative -/

theorem slope_core (k : ℝ → End) (θ : ℝ → ℝ)
    (dk : DifferentiableAt ℝ k 1) (dt : DifferentiableAt ℝ θ 1)
    (r : ℕ → ℝ) (rr : Tendsto r atTop atTop)
    (hr : Tendsto (fun n => rot (r n * θ 1)) atTop (𝓝 1)) :
    Tendsto (fun n => (r n)⁻¹ * deriv (fun u => tr (k u * rot (r n * θ u))) 1)
      atTop (𝓝 (deriv θ 1 * tr (k 1 * J))) := by
  let f : (ℝ × End) → ℝ := fun x =>
    x.1 * tr (deriv k 1 * x.2) + deriv θ 1 * tr (k 1 * (x.2 * J))
  have fc : Continuous f :=
    (continuous_fst.mul (tr.continuous.comp (continuous_const.mul continuous_snd))).add
      (continuous_const.mul (tr.continuous.comp
        (continuous_const.mul (continuous_snd.mul continuous_const))))
  have eq : f (0, 1) = deriv θ 1 * tr (k 1 * J) := by
    simp only [f, zero_mul, one_mul, zero_add]
  rw [← eq]
  refine ((fc.tendsto _).comp ((tendsto_inv_atTop_zero.comp rr).prodMk_nhds hr)).congr' ?_
  filter_upwards [rr.eventually (eventually_gt_atTop 0)] with n hn
  have d : HasDerivAt (fun u => tr (k u * rot (r n * θ u)))
      (tr (deriv k 1 * rot (r n * θ 1) +
        k 1 * ((r n * deriv θ 1) • (rot (r n * θ 1) * J)))) 1 :=
    (tr.hasFDerivAt.comp_hasDerivAt 1 (dk.hasDerivAt.mul
      ((hasDerivAt_rot _).scomp 1 (dt.hasDerivAt.const_mul (r n)))) :)
  rw [d.deriv, mul_smul_comm, map_add, map_smul, smul_eq_mul, mul_add,
    mul_assoc (r n), inv_mul_cancel_left₀ hn.ne']
  rfl

/-- Leading coefficient functional in terms of the resulting value; `W` the linear part
before the rotation, `U` its inverse. -/
def lead (ν : ℝ) (W U x : End) : ℝ :=
  ν * tr (W * x * U * J)

theorem lead_lim (v w : ℝ → End) (θ : ℝ → ℝ)
    (dv : DifferentiableAt ℝ v 1) (dw : DifferentiableAt ℝ w 1)
    (dt : DifferentiableAt ℝ θ 1) {U} (hU : w 1 * U = 1)
    (r : ℕ → ℝ) (rr : Tendsto r atTop atTop)
    (hr : Tendsto (fun n => rot (r n * θ 1)) atTop (𝓝 1)) :
    Tendsto (fun n => (r n)⁻¹ * deriv (fun u => tr (v u * rot (r n * θ u) * w u)) 1)
      atTop (𝓝 (lead (deriv θ 1) (w 1) U (v 1 * w 1))) := by
  have identity (x y z : End) : tr (x * y * z) = tr (z * x * y) := by rw [tr_mul_comm, ← mul_assoc]
  rw [lead, mul_assoc (w 1), mul_assoc (v 1), hU, mul_one]
  simp_rw [identity _ (rot _)]
  exact slope_core (fun u => w u * v u) θ (dw.mul dv) dt r rr hr

theorem continuous_lead (ν : ℝ) (W U : End) : Continuous (lead ν W U) :=
  ((tr.continuous.comp (((continuous_id.const_mul W).mul_const U).mul_const J)).const_mul ν :)

theorem tr_conj {A B : End} (h : B * A = 1) (x : End) :
    tr (A * x * B) = tr x := by rw [tr_mul_comm, ← mul_assoc, h, one_mul]

theorem lead_elliptic {ν : ℝ} (hν : ν ≠ 0) {W U x : End}
    (h : U * W = 1) (hx : x.det = 1) (t : |tr x| < 2) :
    lead ν W U x ≠ 0 :=
  mul_ne_zero hν (test_elliptic ((det_conj h x).trans hx) (by rwa [tr_conj h]))

theorem lead_hyperbolic {ν : ℝ} (hν : ν ≠ 0) {W U : End} (h : W * U = 1) :
    ∃ x : End, x.det = 1 ∧ 2 < tr x ∧ 0 < lead ν W U x := by
  obtain ⟨x, d, t, v⟩ := test_hyperbolic hν
  refine ⟨U * x * W, (det_conj h x).trans d, by rwa [tr_conj h], ?_⟩
  have e : W * (U * x * W) * U = x := by
    rw [← mul_assoc W, ← mul_assoc W, h, one_mul, mul_assoc, h, mul_one]
  rwa [lead, e]

def slope (g : ℝ → Frm) : Pair :=
  (deriv (fun u => tr (g u).2.1) 1, deriv (fun u => tr (g u).2.2) 1)

def principal (θ : ℝ → Pair) (W U : FrmLin) (x : Frm) : Pair :=
  (lead (deriv (fun u => (θ u).1) 1) W.1 U.1 x.2.1,
   lead (deriv (fun u => (θ u).2) 1) W.2 U.2 x.2.2)

theorem continuous_principal (θ : ℝ → Pair) (W U : FrmLin) :
    Continuous (principal θ W U) :=
  ((continuous_lead ..).comp continuous_snd.fst).prodMk
    ((continuous_lead ..).comp continuous_snd.snd)

/-- With fixed left and right factors, choose a recurrence yielding the joint asymptotic. -/
theorem recurrence (Q : Frm × Pair → Prop)
    (v w : ℝ → Frm) (θ : ℝ → Pair) (phases : Turn.Phases θ)
    (dv : DifferentiableAt ℝ v 1) (dw : DifferentiableAt ℝ w 1)
    (U : FrmLin) (hU : (w 1).2 * U = 1)
    (near : ∀ᶠ z in 𝓝 (v 1 ⊚ w 1, principal θ (w 1).2 U (v 1 ⊚ w 1)), Q z) :
    ∃ (m : ℕ) (c : ℝ), 0 < c ∧
      let g u := v u ⊚ rotations ((m : ℝ) • θ u) ⊚ w u
      Q (g 1, c • slope g) := by
  obtain ⟨m, mm, r₁, r₂⟩ := phases.dense 0 0
  rw [rot_zero] at r₁ r₂
  let r : ℕ → ℝ := fun n => m n
  have rr : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.comp mm
  let g (n : ℕ) (u : ℝ) := v u ⊚ rotations (r n • θ u) ⊚ w u
  have recur : Tendsto (fun n => rotations (r n • θ 1)) atTop (𝓝 neutral) :=
    tendsto_const_nhds.prodMk_nhds (r₁.prodMk_nhds r₂)
  have val : Tendsto (fun n => g n 1) atTop (𝓝 (v 1 ⊚ w 1)) := by
    rw [← after_neutral (v 1)]
    exact Filter.Tendsto.frmAfter (Filter.Tendsto.frmAfter tendsto_const_nhds recur) tendsto_const_nhds
  have d := phases.smooth.self_of_nhds.differentiableAt (by simp)
  have h : Tendsto (fun n => (r n)⁻¹ • slope (g n)) atTop
      (𝓝 (principal θ (w 1).2 U (v 1 ⊚ w 1))) :=
    ((lead_lim _ _ _ dv.snd.fst dw.snd.fst d.fst (U := U.1) (congrArg Prod.fst hU) r rr r₁)
      |>.prodMk_nhds
      (lead_lim _ _ _ dv.snd.snd dw.snd.snd d.snd (U := U.2) (congrArg Prod.snd hU) r rr r₂) :)
  obtain ⟨n, hn, hn'⟩ := (((val.prodMk_nhds h).eventually near).and
    (rr.eventually (eventually_gt_atTop 0))).exists
  exact ⟨m n, _, inv_pos.mpr hn', hn⟩

/-! ### The insertion argument -/

variable {S : Station} {σs : ℕ → ℝ}

def base (f : Shape) (u : ℝ) : Frm := f (u, 0)

theorem diff {f : Shape} (h : f.Smooth) :
    DifferentiableAt ℝ (base f) 1 :=
  (h.diff.comp (f := fun u : ℝ => (u, (0 : Pair))) 1
    (differentiableAt_id.prodMk (differentiableAt_const (0 : Pair))) :)

theorem reverse_inv {x y : FrmLin} (h : x * y = 1) : y * x = 1 :=
  Prod.ext (right_inverse (congrArg Prod.fst h)) (right_inverse (congrArg Prod.snd h))

theorem diff_after {f g : ℝ → Frm} (df : DifferentiableAt ℝ f 1)
    (dg : DifferentiableAt ℝ g 1) :
    DifferentiableAt ℝ (fun u => f u ⊚ g u) 1 :=
  (((smooth_after (n := 1)).differentiable one_ne_zero _).comp 1 (df.prodMk dg) :)

theorem insert (R : Input S σs) (f : Shape) (hf : Available S σs f)
    (Q : Frm × Pair → Prop)
    (possible : ∀ (θ : ℝ → Pair), Turn.Phases θ →
      ∀ W U : FrmLin, W * U = 1 →
      ∃ x : Frm, x.Good ∧ ∀ᶠ z in 𝓝 (x, principal θ W U x), Q z) :
    ∃ (g : Shape) (c : ℝ), Available S σs g ∧ 0 < c ∧
      Q (base (join f g) 1, c • slope (base (join f g))) := by
  obtain ⟨A, B, θ, t⟩ := R.turns
  let w u := base B u ⊚ base f u
  let p := base A 1 ⊚ w 1
  have good : p.Good := by
    change Good (_ ⊚ (_ ⊚ _))
    rw [← after_assoc]
    exact t.product_good.after hf.base
  let W := (w 1).2
  let U := FrmLin.adj p.2 * (base A 1).2
  have hU : W * U = 1 :=
    reverse_inv ((mul_assoc ..).trans good.lin.adj_mul)
  obtain ⟨x, hx, h⟩ := possible θ t.phases W U hU
  have near : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 (y, principal θ W U y), Q z :=
    ((continuous_id.prodMk (continuous_principal ..)).tendsto x).eventually
      (eventually_eventually_nhds.mpr h)
  obtain ⟨s, hs, qs⟩ := R.suffix x hx p good near
  let v u := base s u ⊚ base A u
  have near' : ∀ᶠ z in 𝓝 (v 1 ⊚ w 1, principal θ W U (v 1 ⊚ w 1)), Q z := by
    unfold v
    rw [after_assoc]
    exact qs
  obtain ⟨m, c, hc, q⟩ := recurrence Q v w θ t.phases
    (diff_after (diff hs.smooth) (diff t.smoothA))
    (diff_after (diff t.smoothB) (diff hf.smooth)) U hU near'
  refine ⟨_, c, (t.avail m).join hs R.good, hc, ?_⟩
  have e : base (join f (join (repeatTurn A B θ m) s)) =
      fun u => v u ⊚ rotations ((m : ℝ) • θ u) ⊚ w u := by
    funext u
    simp only [base, join, repeatTurn, v, w, after_assoc]
    rfl
  rw [e]
  exact q

/-! ### Hyperbolic and elliptic applications -/

theorem Input.expanding (R : Input S σs) :
    ∃ g, Available S σs g ∧ Expanding (fun u => (g (u, 0)).2) := by
  obtain ⟨f, hf⟩ := R.start
  let Q (z : Frm × Pair) :=
    2 < tr z.1.2.1 ∧ 2 < tr z.1.2.2 ∧ 0 < z.2.1 ∧ 0 < z.2.2
  have op : IsOpen {z | Q z} :=
    (isOpen_lt continuous_const (tr.continuous.comp continuous_fst.snd.fst)).inter
      ((isOpen_lt continuous_const (tr.continuous.comp continuous_fst.snd.snd)).inter
        ((isOpen_lt continuous_const continuous_snd.fst).inter
          (isOpen_lt continuous_const continuous_snd.snd)))
  obtain ⟨g, c, hg, hc, t₁, t₂, h₁, h₂⟩ := insert R f hf Q (by
    intro θ t W U e
    obtain ⟨x, dx, tx, lx⟩ := lead_hyperbolic t.east (W := W.1) (U := U.1) (congrArg Prod.fst e)
    obtain ⟨y, dy, ty, ly⟩ := lead_hyperbolic t.north (W := W.2) (U := U.2) (congrArg Prod.snd e)
    exact ⟨(0, x, y), ⟨dx, dy⟩, op.mem_nhds ⟨tx, ty, lx, ly⟩⟩)
  exact ⟨_, hf.join hg R.good, t₁, t₂, (mul_pos_iff_of_pos_left hc).mp h₁,
    (mul_pos_iff_of_pos_left hc).mp h₂⟩

theorem dial_join (f g k : Shape) (u e : ℝ) :
    dial f (join g k) u e = k (u, 0) ⊚ dial f g u e :=
  after_assoc ..

public theorem Input.twist (R : Input S σs) : TwistInput S σs := by
  obtain ⟨f, g, v, hf, hg, d, nz, e, t⟩ := R.active_dial
  refine ⟨_, nz, t, ?_⟩
  intro p hp ell s hs
  let Q (z : Frm × Pair) := z.1 ∈ s ∧ z.2.1 ≠ 0
  obtain ⟨k, c, hk, hc, val, spin⟩ := insert R (join f g) (hf.join hg R.good) Q (by
    intro θ t W U h
    have n : (principal θ W U p).1 ≠ 0 :=
      lead_elliptic t.east (congrArg Prod.fst (reverse_inv h)) hp.1 ell
    exact ⟨p, hp, (continuousAt_fst.eventually_mem hs).and
      (continuousAt_snd.fst.eventually (eventually_ne_nhds n))⟩)
  have eq (u : ℝ) : dial f (join g k) u 0 = base (join (join f g) k) u :=
    dial_join f g k u 0
  have d' : Drift (dial f (join g k) 1) v :=
    (d.const_after (k (1, 0))).congr (Eventually.of_forall (dial_join f g k 1))
  refine ⟨_, _, hf, hg.join hk R.good, hf.good, (hg.join hk R.good).good, ?_, ?_, ?_⟩
  · rw [eq]; exact val
  · rw [show (v.2.1, v.2.1) = v.2 from Prod.ext rfl e]
    exact d'.snd
  · simp_rw [eq]
    exact right_ne_zero_of_mul (a := c) spin

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Filter Frm Pair
open scoped Topology ContDiff FastNormed PortCache FrameCache

lemma Expanding.persists {M : ℝ → FrmLin} (h : Expanding M)
    {N : ℕ → ℝ → FrmLin} (c : CConv ∞ atTop 1 N M) :
    ∀ᶠ n in atTop, Expanding (N n) := by
  have e := c.fst.clm tr
  have n := c.snd.clm tr
  filter_upwards [e.tendsto_center.eventually (lt_mem_nhds h.east),
    n.tendsto_center.eventually (lt_mem_nhds h.north),
    (e.deriv (k' := ∞) (by simp)).tendsto_center.eventually (lt_mem_nhds h.slopeEast),
    (n.deriv (k' := ∞) (by simp)).tendsto_center.eventually (lt_mem_nhds h.slopeNorth)]
    with _ h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Planar and at zero exterior bindings. -/
def here (x : Pair) : Port 3 := ((x, 0), 0)

lemma here_smul (a : ℝ) (x : Pair) : here (a • x) = portScale a (here x) :=
  Prod.ext (Prod.ext rfl (smul_zero _).symm) rfl

variable {S : Station} {σs : ℕ → ℝ}

public theorem Input.saddle (R : Input S σs) :
    ∀ᶠ r in atTop, ∀ᶠ n in atTop, Saddle (S.setup (σs n) r) := by
  obtain ⟨f, hf, hyp⟩ := R.expanding
  have good := hf.base
  obtain ⟨x, hx⟩ := good.fixed hyp.east.ne'
  obtain ⟨F, G, sh, eq⟩ := hf.shadow (x, 0)

  -- Continue the planar fixed point.
  let proj (H : ℝ → Cross 3) (z : ℝ × Pair) := (H z.1 (here z.2)).1.1
  have cv : CConv ∞ atTop (1, x) (fun n => proj (F n)) (proj G) := by
    have arg := (cConv_id (x := ((1 : ℝ), x)) (k := ∞) (l := (atTop : Filter ℕ))).fst.prodMk
      ((cConv_id.snd.prodMk (cConv_zero (F := Pair))).prodMk (cConv_zero (F := Pair)))
    exact ((arg.post sh.conv).fst.fst :)
  have base : ∀ᶠ y in 𝓝 x, proj G (1, y) = (f (1, 0)).planar y := by
    have lim : Tendsto (fun y : Pair => (y, (0 : Pair))) (𝓝 x) (𝓝 (x, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (lim.eventually (affine_center eq)).mono fun _ e => congrArg Prod.fst e
  obtain ⟨c, d, fix, _⟩ := continuation good hyp.east.ne' hx cv base
  obtain rfl := fix.center

  have graph : CConv ∞ atTop 1 (fun n u => (u, here (c n u)))
      (fun u => (u, here (d u))) :=
    cConv_id.prodMk ((fix.conv.prodMk cConv_zero).prodMk cConv_zero)
  have gen := graph.tendsto_nhds.eventually sh.genuine

  -- Derivative blocks in physical units still converge.
  let H n u := (F n u).rescale (σs n)
  let y n u := σs n • c n u
  have cb : CConv ∞ atTop 1 (fun n u => FrmLin.restrict ((H n u).block (here (y n u))))
      (fun u => (f (u, 0)).2) := by
    apply ((graph.post (sh.conv.crossBlock (by simp))).clm FrmLin.restrict).congr
    · filter_upwards [gen] with ⟨n, u⟩ hu
      have hd : DifferentiableAt ℝ (F n u)
          (portScale (σs n)⁻¹ (portScale (σs n) (here (c n u)))) := by
        rw [portScale_inv hu.ne]
        exact hu.passes.diff
      dsimp only [H, y]
      rw [here_smul, Cross.block_rescale hu.ne hd, portScale_inv hu.ne]
    · have lim := graph.contDiffAt.continuousAt.tendsto
      filter_upwards [lim.eventually sh.eventually, lim.eventually eq.eventually_nhds]
        with u shu equ
      rw [here, block_affine shu.diff (affine_center equ), FrmLin.restrict_full]
      rfl

  filter_upwards [eventually_gt_atTop ‖d 1‖] with r hr
  filter_upwards [hyp.persists cb, fix.conv.tendsto_center.norm.eventually (gt_mem_nhds hr),
    fix.conv.eventually_contDiffAt.curry, gen.curry, fix.fixed.curry]
    with n hex hi hd hg he
  have hpos := R.small.pos n
  refine ⟨H n, y n, ?_, hd.mono (fun _ hc => (contDiffAt_const (c := σs n)).smul hc), ?_, ?_, hex⟩
  · have h : (S.setup (σs n) r).Scaled (F n) (𝓝 (1, here (c n 1))) := hg.self_of_nhds
    change (S.setup (σs n) r).Realizes _ (𝓝 (1, here (σs n • c n 1)))
    rw [here_smul]
    exact h.physical
  · change ‖σs n • c n 1‖ < r * σs n
    rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_comm r]
    exact mul_lt_mul_of_pos_left hi hpos
  · filter_upwards [hg, he] with u hu eu
    have scaled : (F n u (here (c n u))).1 = (c n u, 0) :=
      Prod.ext eu (hu.passes.planarAt.self rfl)
    change ((F n u).rescale (σs n) (here (σs n • c n u))).1 = (σs n • c n u, 0)
    rw [here_smul, Cross.rescale_apply _ hpos.ne']
    change σs n • (F n u (here (c n u))).1 = _
    rw [scaled]
    exact Prod.ext rfl (smul_zero _)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density
