module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Repetition and sums of pulse fields

For combining the single-vertex constructions, it is convenient to
work with a slot loop and lifted copies of the fields (Ml, Mn to Mp).
The sum is pointwise and will be used with locally finite supports.
Scale indices count *periods*, with the fundamental echo translating
outwards.

Also parameter pairs for linearized tests: only value and first derivatives
at zero represent data, but we will estimate by full jets of smooth families.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Cyl Set Filter
open scoped Topology

/-- One field per site copy. -/
abbrev Fans (E : Type*) := Lift → V 4 → E

/-- Take the next copy. -/
def bump (i : Lift) : Lift := (i.1, i.2 + 1)

@[simp] theorem bump_fst (i : Lift) : (bump i).1 = i.1 := rfl
@[simp] theorem bump_snd (i : Lift) : (bump i).2 = i.2 + 1 := rfl

theorem bump_bijective : Function.Bijective bump :=
  ⟨fun _ _ h => by
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    exact Prod.ext hf (add_right_cancel hs),
   fun i => ⟨(i.1, i.2 - 1), Prod.ext rfl (sub_add_cancel ..)⟩⟩

@[simp] theorem bump_eq_bump {i j : Lift} : bump i = bump j ↔ i = j :=
  bump_bijective.1.eq_iff

@[simp] theorem has_bump (d : Kit) (i : Lift) : d.has (bump i) ↔ d.has i := Iff.rfl
@[simp] theorem big_bump (d : Kit) (i : Lift) : d.big (bump i) ↔ d.big i := Iff.rfl

theorem vertex_bump (d : Kit) (i : Lift) :
    d.vertex (bump i) = (d.vertex i).scale (2 ^ d.period) := by
  unfold Kit.vertex Vertex.scale
  rw [bump_fst, bump_snd, add_comm i.2, add_mul, one_mul,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_smul, mul_assoc]

theorem vertex_bump_x (d : Kit) (i : Lift) :
    (d.vertex (bump i)).x = dy d.period (d.vertex i).x := by
  rw [vertex_bump, dy, zpow_natCast]
  rfl

variable {E : Type*} {p : ℕ}

/-- Pointwise sum over lifted sites. -/
def chorus [AddCommMonoid E] (f : Fans E) (x : V 4) :=
  ∑ᶠ i, f i x

/-- Echo rule for per-site fields (which will be zero at absent slots). -/
def OnBeat (p : ℕ) (f : Fans E) : Prop :=
  ∀ i x, f (bump i) (dy p x) = f i x

section
variable [AddCommMonoid E] {f : Fans E} {x : V 4}

protected theorem OnBeat.chorus (hf : OnBeat p f) : Echo p (chorus f) :=
  fun _ => (finsum_eq_of_bijective _ bump_bijective (fun i => (hf i _).symm)).symm

theorem chorus_eq {s : Finset Lift} (h : ∀ i, i ∉ s → f i x = 0) :
    chorus f x = ∑ i ∈ s, f i x :=
  finsum_eq_sum_of_support_subset _ fun i hi =>
    of_not_not fun hs => hi (h i hs)

theorem chorus_ev {s : Finset Lift}
    (h : ∀ᶠ y in 𝓝 x, ∀ i, i ∉ s → f i y = 0) :
    chorus f =ᶠ[𝓝 x] ∑ i ∈ s, f i :=
  h.mono fun _ hy => (chorus_eq hy).trans (Finset.sum_apply ..).symm

theorem chorus_eq_zero (h : ∀ i, f i x = 0) :
    chorus f x = 0 :=
  (chorus_eq (s := ∅) (fun i _ => h i)).trans Finset.sum_empty

@[simp] theorem chorus_zero : chorus (0 : Fans E) = 0 :=
  funext fun _ => chorus_eq_zero fun _ => rfl
end

protected theorem OnBeat.rpd [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fans E}
    (hf : OnBeat p f) (i : Fin 4) :
    OnBeat p (fun k => rpd i (f k)) := by
  intro k x
  have h : recenter p (f (bump k)) = f k := funext (hf k)
  change recenter p (rpd i (f (bump k))) x = _
  rw [← rpd_recenter, h]

/-! ## A uniform finite list over a range of log-scales -/

/-- Slots and lift numbers with `|shift − a| ≤ w`. -/
def rollCall (s : Finset ℕ) (p : ℕ) (a w : ℝ) : Finset Lift :=
  s ×ˢ Finset.Icc ⌈(a - w) / shift p⌉ ⌊(a + w) / shift p⌋

theorem mem_rollCall {s : Finset ℕ} {a w : ℝ} {i : Lift} (hp : 0 < p) :
    i ∈ rollCall s p a w ↔ i.1 ∈ s ∧ |shift (i.2 * p) - a| ≤ w := by
  have h := shift_pos (Int.natCast_pos.mpr hp)
  rw [rollCall, Finset.mem_product, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, div_le_iff₀ h, le_div_iff₀ h, shift_mul, abs_le,
    sub_eq_add_neg a, le_sub_iff_add_le', sub_le_iff_le_add']

private theorem card_aux {x y : ℝ} (h : x ≤ y) :
    ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) ≤ y - x + 1 := by
  have hz : ⌈x⌉ ≤ ⌊y⌋ + 1 := by
    rw [Int.ceil_le, Int.cast_add, Int.cast_one]
    exact h.trans (Int.lt_floor_add_one y).le
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ hz, Int.cast_sub,
    Int.cast_add, Int.cast_one, add_sub_right_comm]
  exact add_le_add_left (sub_le_sub (Int.floor_le _) (Int.le_ceil _)) _

theorem card_rollCall (s : Finset ℕ) (hp : 0 < p) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ((rollCall s p a w).card : ℝ) ≤ s.card * (2 * w / Real.log 2 + 1) := by
  have h := shift_pos (Int.natCast_pos.mpr hp)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have p1 : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hlog' : Real.log 2 ≤ shift p := by
    rw [shift, Int.cast_natCast]
    exact le_mul_of_one_le_left hlog.le p1
  rw [rollCall, Finset.card_product, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (card_aux ((div_le_div_iff_of_pos_right h).mpr
    ((sub_le_self a hw).trans (le_add_of_nonneg_right hw)))).trans
  rw [← sub_div, add_sub_sub_cancel, ← two_mul]
  exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) hlog hlog') _

theorem vertex_ell {d : Kit} {i : Lift} (hv : (d.v i.1).x ≠ 0) :
    ell (d.vertex i).x = ell (d.v i.1).x + shift (i.2 * d.period) :=
  ell_dy hv _

theorem rollCall_of_vertex {d : Kit} (hp : 0 < d.period) {i : Lift} (hi : d.has i)
    (hv : (d.v i.1).x ≠ 0) {a b w : ℝ}
    (hb : |ell (d.v i.1).x| ≤ b) (hw : |ell (d.vertex i).x - a| ≤ w) :
    i ∈ rollCall d.slots d.period a (w + b) := by
  refine (mem_rollCall hp).mpr ⟨hi, ?_⟩
  have h := (abs_sub _ _).trans (add_le_add hw hb)
  rwa [vertex_ell hv, add_sub_assoc, add_sub_cancel_left] at h

/-! ## Twist tests -/

abbrev Nil (E : Type*) := V 2 → V 4 → E
abbrev Gusts (E : Type*) := Lift → Nil E

/-- Linear action on test parameters, using the transposed twist. -/
def turn (z : Circle) : V 2 →L[ℝ] V 2 :=
  LinearMap.toContinuousLinearMap {
    toFun t j := ∑ i, cscaleMat z i j * t i
    map_add' _ _ := funext fun _ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' b _ := funext fun _ => by
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ b _
  }

theorem turn_apply (z : Circle) (t : V 2) (j : Fin 2) :
    turn z t j = ∑ i, cscaleMat z i j * t i := rfl
attribute [irreducible] turn

/-- A nonlinear test family obeying echo symmetry with twist. -/
def Tilt (p : ℕ) (z : Circle) (u : Nil E) : Prop :=
  ∀ t x, u t (dy p x) = u (turn z t) x

def vari [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (u : Nil E) (x : V 4) : E :=
  pd i (fun t => u t x) 0

variable {u : Nil E} {z : Circle}

theorem Tilt.echo (h : Tilt p z u) : Echo p (u 0) := by
  intro x
  rw [h, map_zero]

theorem tilt_chorus [AddCommMonoid E] {k : Gusts E}
    (h : ∀ i t x, k (bump i) t (dy p x) = k i (turn z t) x) :
    Tilt p z (fun t => chorus (fun i => k i t)) :=
  fun _ _ => (finsum_eq_of_bijective _ bump_bijective (fun i => (h i _ _).symm)).symm

theorem Tilt.twists [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Tilt p z u)
    (hu : ∀ x, DifferentiableAt ℝ (fun t => u t x) 0) :
    Twists p z (fun i => vari i u) := by
  rw [twists_iff]
  intro i x
  have hx : DifferentiableAt ℝ (fun t => u t x) (turn z 0) := by
    rw [map_zero]; exact hu x
  rw [vari, show (fun t => u t (dy p x)) = (fun t => u t x) ∘ turn z from
    funext fun t => h t x, pd_comp hx (turn z).differentiableAt, map_zero, pd,
    (turn z).fderiv, fderiv_apply_eq_sum_pd, cscale_apply]
  simp only [turn_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, vari]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tilt_affine {e : V 4 → E} (h : Echo p e)
    {du : Fin 2 → V 4 → E} (hd : Twists p z du) :
    Tilt p z (fun t x => e x + ∑ i, t i • du i x) := by
  intro t x
  dsimp only
  rw [h]
  simp_rw [twists_iff.mp hd, cscale_apply, turn_apply, Finset.smul_sum, Finset.sum_smul,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (t _)]

theorem vari_affine (e : V 4 → E) (du : Fin 2 → V 4 → E) (i : Fin 2) :
    vari i (fun t x => e x + ∑ j, t j • du j x) = du i := by
  funext x
  have hc (j : Fin 2) : DifferentiableAt ℝ (fun t : V 2 => t j) 0 :=
    (ContinuousLinearMap.proj j : V 2 →L[ℝ] ℝ).differentiableAt
  rw [vari, pd_const_add, pd_fun_sum (fun j _ => (hc j).smul_const (du j x))]
  simp only [pd_smul_const (hc _), pd_proj, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem vari_chorus {k : Gusts E} {x : V 4}
    (hk : ∀ j, DifferentiableAt ℝ (fun t => k j t x) 0)
    {s : Finset Lift} (hs : ∀ j, j ∉ s → ∀ t, k j t x = 0) (i : Fin 2) :
    vari i (fun t => chorus (fun j => k j t)) x =
      chorus (fun j => vari i (k j)) x := by
  have hz (j : Lift) (hj : j ∉ s) : vari i (k j) x = 0 := by
    simp only [vari, hs j hj, pd_const]
  rw [vari, show (fun t => chorus (fun j => k j t) x) = (fun t => ∑ j ∈ s, k j t x) from
    funext fun t => chorus_eq fun j hj => hs j hj t, pd_fun_sum (fun j _ => hk j)]
  exact (chorus_eq hz).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
