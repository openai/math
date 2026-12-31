module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Round spheres

`sph n` is the round unit n-sphere in `V (n+1)`. We set it up here with an explicit
two-chart atlas: in `sph.stereo true` (resp. false), zero represents the pole with last
coordinate +1 (resp. -1), and \(y\) represents the point

    (c y, ±(c - 1)),  c = 2/(1 + y ⬝ᵥ y).

The preferred chart at a point is chosen so c ≥ 1 (in particular, always near
a compact part of that chart). `sph.incl` is the inclusion; `sph.round` is the
metric in preferred frames via this inclusion.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set TopologicalSpace
open scoped ContDiff

variable {n : ℕ}

namespace sph

abbrev Points (n : ℕ) := {x : V (n+1) // x ⬝ᵥ x = 1}

def sign (b : Bool) : ℝ := if b then 1 else -1

def denom (b : Bool) (x : V (n+1)) : ℝ := 1 + sign b * x (Fin.last n)

def factor (y : V n) : ℝ := 2 / (1 + y ⬝ᵥ y)

def proj (b : Bool) (x : V (n+1)) : V n :=
  (denom b x)⁻¹ • fun i => x i.castSucc

def param (b : Bool) (y : V n) : V (n+1) :=
  Fin.snoc (factor y • y) (sign b * (factor y - 1))

theorem one_add_dot_pos (y : V n) : 0 < 1 + y ⬝ᵥ y :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))

theorem factor_pos (y : V n) : 0 < factor y :=
  div_pos (by norm_num) (one_add_dot_pos y)

theorem factor_mul (y : V n) : factor y * (1 + y ⬝ᵥ y) = 2 :=
  div_mul_cancel₀ _ (one_add_dot_pos y).ne'

variable (b : Bool)

theorem sign_mul_self : sign b * sign b = 1 := by cases b <;> simp [sign]

theorem dot_snoc (x y : V n) (a c : ℝ) :
    (Fin.snoc x a : V (n+1)) ⬝ᵥ (Fin.snoc y c : V (n+1)) = x ⬝ᵥ y + a * c := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, dotProduct]

theorem param_castSucc (y : V n) (i : Fin n) :
    param b y i.castSucc = factor y * y i := Fin.snoc_castSucc ..

theorem param_last (y : V n) :
    param b y (Fin.last n) = sign b * (factor y - 1) := Fin.snoc_last ..

theorem param_unit (y : V n) : param b y ⬝ᵥ param b y = 1 := by
  rw [param, dot_snoc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination factor y * factor_mul y + (factor y - 1)^2 * sign_mul_self b

theorem denom_param (y : V n) : denom b (param b y) = factor y := by
  rw [denom, param_last, ← mul_assoc, sign_mul_self, one_mul]
  ring

theorem proj_param (y : V n) : proj b (param b y) = y := by
  funext i
  change (denom b (param b y))⁻¹ * param b y i.castSucc = _
  rw [denom_param, param_castSucc]
  exact inv_mul_cancel_left₀ (factor_pos y).ne' _

theorem factor_proj {x : V (n+1)} (hx : x ⬝ᵥ x = 1) (hd : denom b x ≠ 0) :
    factor (proj b x) = denom b x := by
  let z : V n := fun i => x i.castSucc
  rw [dotProduct, Fin.sum_univ_castSucc] at hx
  change z ⬝ᵥ z + _ = _ at hx
  rw [factor, div_eq_iff (one_add_dot_pos _).ne', proj,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_add,
    mul_inv_cancel_left₀ hd]
  apply mul_left_cancel₀ hd
  rw [mul_add, mul_inv_cancel_left₀ hd]
  change _ = _ + z ⬝ᵥ z
  unfold denom
  linear_combination -hx - (x (Fin.last n))^2 * sign_mul_self b

theorem param_proj {x : V (n+1)} (hx : x ⬝ᵥ x = 1) (hd : denom b x ≠ 0) :
    param b (proj b x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [param_last, factor_proj _ hx hd, denom, add_sub_cancel_left, ← mul_assoc, sign_mul_self,
      one_mul]
  · rw [param_castSucc, factor_proj _ hx hd]
    exact mul_inv_cancel_left₀ hd _

theorem contDiff_denom (k : ℕ∞ω) : ContDiff ℝ k (@denom n b) :=
  contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ _))

theorem contDiff_factor (k : ℕ∞ω) : ContDiff ℝ k (@factor n) := by
  have h : ContDiff ℝ k (fun y : V n => 1 + y ⬝ᵥ y) := by unfold dotProduct; fun_prop
  exact contDiff_const.div h (fun y => (one_add_dot_pos y).ne')

theorem contDiff_param (k : ℕ∞ω) : ContDiff ℝ k (@param n b) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp_rw [param_last]
    exact contDiff_const.mul ((contDiff_factor k).sub contDiff_const)
  · simp_rw [param_castSucc]
    exact (contDiff_factor k).mul (contDiff_apply ℝ ℝ _)

theorem contDiffAt_proj (k : ℕ∞ω) {x : V (n+1)} (hd : denom b x ≠ 0) :
    ContDiffAt ℝ k (proj b) x :=
  ((contDiff_denom b k).contDiffAt.inv hd).smul <|
    (contDiff_pi.mpr fun i : Fin n => contDiff_apply ℝ ℝ i.castSucc).contDiffAt

/-- Preferred side. -/
def side (x : Points n) : Bool := decide (0 ≤ x.1 (Fin.last n))

theorem denom_side (x : Points n) : 1 ≤ denom (side x) x.1 := by
  by_cases h : 0 ≤ x.1 (Fin.last n)
  · simp [denom, side, sign, h]
  · simpa [denom, side, sign, h] using le_of_not_ge h

/-- The two stereographic charts. -/
def stereo : OpenPartialHomeomorph (Points n) (V n) where
  toFun x := proj b x.1
  invFun y := ⟨param b y, param_unit b y⟩
  source := {x | denom b x.1 ≠ 0}
  target := univ
  map_source' _ _ := trivial
  map_target' y _ := ne_of_eq_of_ne (denom_param b y) (factor_pos y).ne'
  left_inv' x hx := Subtype.ext (param_proj b x.2 hx)
  right_inv' y _ := proj_param b y
  open_source :=
    isOpen_ne_fun ((contDiff_denom b 1).continuous.comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun _ hx :=
    ((contDiffAt_proj b 1 hx).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := ((contDiff_param b 1).continuous.subtype_mk _).continuousOn

theorem stereo_target : (stereo (n := n) b).target = univ := rfl

theorem mem_stereo_source {x : Points n} :
    x ∈ (stereo b).source ↔ denom b x.1 ≠ 0 := Iff.rfl

theorem stereo_apply (x : Points n) : stereo b x = proj b x.1 := rfl

theorem val_stereo_symm (y : V n) : ((stereo b).symm y).1 = param b y := rfl

theorem transition (c : Bool) (k : ℕ∞ω) (y : V n)
    (h : (stereo b).symm y ∈ (stereo c).source) :
    ContDiffAt ℝ k (stereo c ∘ (stereo b).symm) y :=
  show ContDiffAt ℝ k (proj c ∘ param b) y from
    (contDiffAt_proj c k h).comp y (contDiff_param b k).contDiffAt

end sph

/-- The sphere manifold in a stereographic atlas. -/
abbrev sph (n : ℕ) : Mfd n where
  carrier := sph.Points n
  chart x := sph.stereo (sph.side x)
  mem x := (zero_lt_one.trans_le (sph.denom_side x)).ne'
  compat _ _ y h := (sph.transition _ _ 1 y h.2).contDiffWithinAt

namespace sph

theorem chart (x : sph n) : (sph n).chart x = stereo (side x) := rfl

theorem reg (n : ℕ) (k : ℕ∞ω) : Reg (sph n) k := by
  intro x
  refine ⟨continuousWithinAt_id, ?_⟩
  intro p q hp hq
  exact (transition _ _ k _ (by rwa [(stereo _).left_inv hp])).contDiffWithinAt

theorem isChart (b : Bool) (k : ℕ∞ω) : IsChart (sph n) k (stereo b) where
  cdOn x hx := by
    refine ⟨(stereo b).continuousOn x hx, ?_⟩
    intro p q hp _
    exact (transition _ _ k _ (by rwa [(stereo _).left_inv hp])).contDiffWithinAt
  symm_cdOn y hy := ⟨(stereo b).symm.continuousOn y hy, fun _ _ _ hq =>
    (transition _ _ k y hq).contDiffWithinAt⟩

def incl (x : sph n) : V (n+1) := x.1

theorem cd_incl (k : ℕ∞ω) : Cd (sph n) (flat _) k incl := fun _ =>
  ⟨continuous_subtype_val.continuousAt.continuousWithinAt, fun _ _ _ _ =>
    (contDiff_param _ k).contDiffAt.contDiffWithinAt⟩

/-- The inclusion of the tangent plane, from preferred coordinates to ambient coordinates. -/
def frame (x : sph n) : Mat (n+1) n :=
  jac (sph n) (flat _) incl x

/-- The round metric in preferred coordinates. -/
def round (x : sph n) : Mat n n :=
  (frame x).transpose * frame x

/-- The two poles. -/
def pole (b : Bool) : sph n := (stereo b).symm 0

theorem pole_castSucc (b : Bool) (i : Fin n) :
    (pole b).1 i.castSucc = 0 := by rw [pole, val_stereo_symm, param_castSucc]; simp

theorem pole_last (b : Bool) :
    (pole b).1 (Fin.last n) = sign b := by
  rw [pole, val_stereo_symm, param_last]
  norm_num [factor]

theorem side_pole (b : Bool) : side (n := n) (pole b) = b := by
  cases b <;> simp [side, pole_last, sign]

theorem abs_le_one (x : sph n) (i : Fin (n+1)) : |x.1 i| ≤ 1 := by
  have h : x.1 i * x.1 i ≤ 1 :=
    (Finset.single_le_sum (f := fun j => x.1 j * x.1 j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans (le_of_eq x.2)
  exact le_of_sq_le_sq (by rw [sq_abs, pow_two, one_pow]; exact h) zero_le_one

theorem norm_le_one (x : sph n) : ‖x.1‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => abs_le_one x i

instance : Nonempty (sph n) := ⟨pole true⟩

instance : CompactSpace (sph n) := by
  refine (isCompact_iff_compactSpace (s := {x : V (n+1) | x ⬝ᵥ x = 1})).mp ?_
  refine (isCompact_closedBall (0 : V (n+1)) 1).of_isClosed_subset
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_one ⟨x, hx⟩

theorem continuous_stereo_symm (b : Bool) :
    Continuous (stereo (n := n) b).symm := continuousOn_univ.mp (stereo b).symm.continuousOn

theorem range_stereo_symm (b : Bool) : range (stereo (n := n) b).symm = (stereo b).source := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact (stereo b).map_target (mem_univ y)
  · intro hx; exact ⟨_, (stereo b).left_inv hx⟩

theorem mem_stereo_iff_ne_pole (b : Bool) (x : sph n) :
    x ∈ (stereo b).source ↔ x ≠ pole (!b) := by
  rw [mem_stereo_source, not_iff_not]
  constructor
  · intro h
    have last : x.1 (Fin.last n) = sign (!b) := by
      cases b <;> simp [denom, sign] at * <;> linarith
    have hx := x.2
    rw [dotProduct, Fin.sum_univ_castSucc, last, sign_mul_self] at hx
    have hr : ∑ i : Fin n, x.1 i.castSucc * x.1 i.castSucc = 0 :=
      (add_eq_right.mp hx)
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [pole_last, last]
    · rw [pole_castSucc]
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_self_nonneg (x.1 k.castSucc))).mp hr j (Finset.mem_univ _))
  · rintro rfl
    cases b <;> simp [denom, pole_last, sign]

theorem stereo_cover :
    (stereo (n := n) true).source ∪ (stereo false).source = univ :=
  eq_univ_of_forall fun x => by
    have hx := (sph n).mem x
    rw [chart] at hx
    revert hx
    cases side x
    · exact Or.inr
    · exact Or.inl

instance [NeZero n] : PathConnectedSpace (sph n) := by
  have pc (b : Bool) : IsPathConnected (stereo (n := n) b).source := by
    rw [← range_stereo_symm]
    exact isPathConnected_range (continuous_stereo_symm b)
  apply pathConnectedSpace_iff_univ.mpr
  rw [← stereo_cover]
  refine (pc true).union (pc false) ?_
  let y : V n := fun _ => 1
  have h : (stereo true).symm y ≠ pole true := by
    intro he
    have H : y = 0 :=
      ((stereo true).right_inv (mem_univ y)).symm.trans (he.symm ▸
        (stereo true).right_inv (mem_univ 0))
    exact one_ne_zero (congrFun H 0)
  exact ⟨_, (stereo true).map_target (mem_univ y), (mem_stereo_iff_ne_pole ..).mpr h⟩

end sph

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
