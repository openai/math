module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.API
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

def t := e.s⁻¹ ^ 100

theorem t_pos : 0 < t e := pow_pos (inv_pos.mpr e.s_pos) _

theorem double_pos : 0 < 2 * U e := mul_pos zero_lt_two (U_pos e)

theorem ssmall : 0 < e.s ∧ e.s ≤ 1/1000000 := ⟨e.s_pos,e.s_small⟩

theorem dim_le : (dim (I e) : ℝ) + 1 ≤ e.s⁻¹ := by
  simp [dim, I, Axis, Tag]
  lcash [e.valid.s_hi,e.d_large,ssmall e]

theorem trim {n : ℕ} (hn : n ≤ dim (I e) + 1) :
    1 - e.s^30 ≤ (1 - e.s^40)^n := by
  refine le_trans (b := 1 + (n : ℝ)*(-e.s^40)) ?_
    (one_add_mul_le_pow (by lcash [ssmall e]) n)
  have : (n:ℝ) ≤ e.s⁻¹ := le_trans (by exact_mod_cast hn) (dim_le e)
  lcash only [ssmall e,this]

namespace Target
variable {e} {Z : Sector (I e)} (T : Target e Z)

def n (i : I e) := ⌈2 * U e * (1+t e) / T.w i⌉₊
abbrev Key := ∀ i : I e, Fin (T.n i)
def side (i) := 2 * U e / T.n i
def center (k : T.Key) (i) := knot (2*U e) (k i)

theorem w_pos (i) : 0 < T.w i := e.eps_pos.trans_le (T.range i).1

theorem n_pos (i) : 0 < T.n i :=
  Nat.ceil_pos.mpr <| div_pos (mul_pos (double_pos e) (by linarith [t_pos e])) (T.w_pos i)

theorem side_pos (i) : 0 < T.side i :=
  div_pos (double_pos e) (by exact_mod_cast T.n_pos i)

theorem side_upper (i) : (1+t e) * T.side i ≤ T.w i := by
  have h : 2 * U e * (1+t e) / T.w i ≤ T.n i := Nat.le_ceil _
  rw [div_le_iff₀ (T.w_pos i)] at h
  rw [side, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast T.n_pos i)]
  simpa [mul_comm] using h

theorem side_small (i) : T.side i ≤ e.s^100 := by
  lcash [T.side_upper i, (T.range i).2, ssmall e] unfold [t]

theorem side_lower (i) : (1-e.s^40)*T.w i ≤ t e * T.side i := by
  have h : (T.n i:ℝ) * T.w i ≤ 2 * U e * (1+t e) + T.w i := by
    cash [T.w_pos i, t_pos e, U_pos e] unfold [n]
  rw [side, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast T.n_pos i), mul_assoc,
    mul_comm (T.w i)]
  refine (mul_le_mul_of_nonneg_left h (by lcash only [ssmall e])).trans ?_
  have a : 3 ≤ e.s^40 * t e := by lcash only [ssmall e] unfold [t]
  have b : 1 ≤ U e := by lcash only [ssmall e] unfold [U]
  cash only [a,b,T.w_pos i,(T.range i).2,e.s_pos]

theorem side_eps (i) : e.eps^2 ≤ T.side i := by
  have a : e.eps/2 ≤ t e * T.side i := by
    have : 1/2 ≤ 1-e.s^40 := by lcash [ssmall e]
    cash [T.side_lower i, (T.range i).1, e.eps_pos]
  lcash [eps_small e] unfold [t]

theorem bound (k : T.Key) (i) : |T.center k i| + T.side i/2 ≤ U e := by
  simpa [center,side] using abs_knot_add (double_pos e) (k i)

theorem center_le (k : T.Key) (i) : |T.center k i| ≤ U e := by
  linarith [T.bound k i, T.side_pos i]

/-- Source tiles, widths about destination widths divided by `1+t`. -/
def tile (k : T.Key) := Sector.ofRect (T.center k) T.side T.side_pos

open Set MeasureTheory

theorem cover :
    (source e : Set (Slope (I e))) ⊆ ⋃ k, (T.tile k : Set (Slope (I e))) := by
  intro x hx
  choose k hk using fun i => knot_cover (double_pos e) (T.n_pos i)
    (x := x i) (by simpa using hx i)
  exact mem_iUnion.mpr ⟨k,hk⟩

theorem tiles_lower : (source e).mass ≤ ∑ k, (T.tile k).mass :=
  (measureReal_mono T.cover).trans (measureReal_iUnion_fintype_le _)

theorem apart : Pairwise (Function.onFun Disjoint
    (fun k => interior (T.tile k : Set (Slope (I e))))) := by
  intro k j h
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  apply h
  have hx' : x ∈ interior (rect (T.center k) T.side) := hx
  funext i
  exact knot_unique (rect_interior.mp hx' i) (interior_subset hy i)

theorem tiles_upper : (∑ k, (T.tile k).mass) ≤ 1 := by
  have mass_int (K : Sector (I e)) :
      K.mass = (angular _).real (interior (K : Set (Slope (I e)))) := by
    rw [Sector.mass,measureReal_def,measureReal_def,
      measure_interior_of_null_frontier (angular_frontier K.convex)]
  simp_rw [mass_int]
  rw [← measureReal_iUnion_fintype T.apart (fun _ => isOpen_interior.measurableSet)]
  exact measureReal_le_one

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
