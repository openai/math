module

public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Constants
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Subdivision

/-!
# Thin beam geometry: primal calculation

On a matched pair (frame) in a thin box, prove the cone geometry inequalities used
for both the main beam and its auxiliary prism. Length bounds concerning
the prism use single-pair tangent at horizontal depth just below the pack depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare.BeamAux

open Cones Cones.Single Set

def tiny : ℝ := 1 / 10^220

structure Narrow (B : Box) (b : ℝ) : Prop where
  lo : B.nuLo = b
  hi : B.nuHi ≤ (1 + tiny) * b
  ht : B.h ≤ tiny

abbrev price (b e : ℝ) : Price := ⟨fun _ => e, fun _ => 2 * b⟩

abbrev Range (b e : ℝ) : Prop := e ∈ Ioo (0.001 * b) (0.001000001 * b)

namespace Narrow

variable {B : Box} {b e t : ℝ} {x : ℝ × ℝ} (h : Narrow B b)
include h

theorem pos : 0 < b := B.band.nuLo_pos.trans_le h.lo.le

theorem low (ht : t ∈ B.cc) : b ≤ Real.exp t :=
  h.lo.ge.trans (Real.exp_le_exp.mpr ht.1)

theorem high (ht : t ∈ B.cc) : Real.exp t ≤ (1 + tiny) * b :=
  (Real.exp_le_exp.mpr ht.2).trans h.hi

theorem high' (ht : t ∈ B.cc) : Real.exp t ≤ 2 * b :=
  (h.high ht).trans (mul_le_mul_of_nonneg_right (by norm_num [tiny]) h.pos.le)

theorem valid : (price b e).Valid B.band :=
  ⟨continuous_const, continuous_const, fun _ ht => h.high' ht⟩

theorem cap_low (ht : t ∈ B.cc) : b / 2 ≤ cap 1 b t := by
  rw [cap, mul_one, harm]
  apply (le_div_iff₀ (add_pos (Real.exp_pos _) h.pos)).mpr
  linarith only [mul_le_mul_of_nonneg_left (h.low ht) h.pos.le]

theorem q_le (he : 0 ≤ e) (hx : 0 ≤ x.2) : (price b e).q x ≤ e :=
  max_le (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) hx)) he

theorem q_le' {u : ℝ} (hu : 0 ≤ u) (he : e ≤ u * b) (hx : 0 ≤ x.2) :
    (price b e).q x ≤ u * b :=
  max_le ((sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) hx)).trans he)
    (mul_nonneg hu h.pos.le)

theorem paid {y z u : ℝ} (he : u * b ≤ e) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hle : (1 + tiny) * y + z ≤ u - 2 * tiny) :
    Paid (price b e) y (z * b) B := by
  refine ⟨hy, mul_nonneg hz h.pos.le, ?_⟩
  intro t ht
  change Real.exp t * y + z * b ≤ e - 2 * b * B.h
  linarith only [he, mul_le_mul_of_nonneg_right hle h.pos.le,
    mul_le_mul_of_nonneg_right (h.high ht) hy, mul_le_mul_of_nonneg_left h.ht h.pos.le]

theorem frac_upper (hx : x ∈ B.cell.closed) : (price b (τ*b)).frac 1 b x ≤ 2 * τ := by
  apply min_le_of_right_le
  apply (div_le_iff₀ (cap_pos zero_lt_one h.pos _)).mpr
  apply (h.q_le (mul_nonneg τ_pos.le h.pos.le) hx.2.1).trans
  linarith only [mul_le_mul_of_nonneg_left (h.cap_low hx.1) τ_pos.le]

theorem q_lower (hx : x ∈ B.cell.closed) :
    Real.exp x.1 * σ ≤ (price b (τ*b)).q x := by
  apply le_max_of_le_left
  change _ ≤ τ*b - 2*b*x.2
  have num : (1 + tiny) * σ ≤ τ - 2 * tiny := by norm_num [tiny, σ, τ]
  linarith only [mul_le_mul_of_nonneg_right (h.high hx.1) σ_pos.le,
    mul_le_mul_of_nonneg_right num h.pos.le,
    mul_le_mul_of_nonneg_left (hx.2.2.trans h.ht) h.pos.le]

theorem density_lower (hx : x ∈ B.cell.closed) :
    pack * τ - 2 * τ^2 ≤
      touchDensity (price b (τ*b)) .horiz ((pack - τ)*b) 1 b x := by
  unfold touchDensity
  simp only [mul_one, Side.scale, one_mul]
  have cp := mul_pos (Real.exp_pos x.1) h.pos
  apply (le_div_iff₀ cp).mpr
  have num : pack * τ - 2 * τ^2 ≤ σ * (pack - τ) := by norm_num [pack, σ, τ]
  linarith only [mul_le_mul_of_nonneg_right num cp.le,
    mul_le_mul_of_nonneg_right (h.q_lower hx) (mul_nonneg
      (sub_nonneg.mpr τ_lt_pack.le) h.pos.le)]

theorem δ_small (ht : t ∈ B.cc) : Real.exp t * δ ≤ 0.0001 * b := by
  have num : δ ≤ 0.00005 := by norm_num [δ, τ]
  linarith only [mul_le_mul_of_nonneg_left num (Real.exp_pos t).le, h.high' ht]

theorem surplus_δ (he : Range b e) (hx : x ∈ B.cell.closed) :
    (price b e).q x + Real.exp x.1 * δ ≤ 0.002 * b := by
  linarith only [h.q_le' (by norm_num) he.2.le hx.2.1, h.δ_small hx.1, h.pos]

end Narrow

variable {Λ L : Type*} [Lattice L] [InfSet L] [SupSet L]

/-- Settings for the primal calculation. -/
structure Focus (F : Frame Λ L) (B : Box) (r : L → ℝ) (m b : ℝ) : Prop
    extends Narrow B b where
  reg : F.Regular B r m 1 b
  law : F.Law B r m 1 b

namespace Focus

variable {B : Box} {b e : ℝ} {F : Frame Λ L} {r : L → ℝ} {m : ℝ}
  (h : Focus F B r m b)

include h

theorem ambient (u : ℝ) :
    u * (r F.hi - r F.lo) = m * B.cell.integral (fun _ => u) := by
  rw [← h.reg.grid.root, h.reg.mass.mass le_rfl, Cell.integral_const]
  change u * (m * (B.h * B.ell)) = m * (B.ell * (B.h - 0) * u)
  ring

theorem cone_le : F.cone (price b e) B ≤ F.hi :=
  h.reg.span_le_hi le_rfl

theorem root_rect (g y z) : F.rect g y z B = F.y g y ⊔ F.z g z := by
  rw [Frame.rect, h.reg.grid.root, sup_eq_right.mpr (h.reg.fans.left.mem g y).1]

theorem root_touch (g d) :
    F.touch (price b e) .horiz g d B.cell = F.cone (price b e) B ⊔ F.z g d := by
  rw [h.reg.touch_cell le_rfl, Frame.slab, Frame.packet, h.reg.grid.root,
    sup_eq_right.mpr (h.reg.fans.right.mem g d).1]

theorem contains_of_paid {y z : ℝ} (g : Λ) (py : Paid (price b e) y z B) :
    F.cone (price b e) B ≤ F.y g y ⊔ F.z g z :=
  (h.reg.cone_le_rect le_rfl le_rfl py).trans (h.root_rect ..).le

theorem contains (he : Range b e) (g : Λ) :
    F.cone (price b e) B ≤ F.y g 0.00099 ⊔ F.z g (1 / 10^8 * b) :=
  h.contains_of_paid g (h.paid he.1.le (by norm_num) (by norm_num) (by norm_num [tiny]))

theorem left (g : Λ) :
    F.cone (price b (τ*b)) B ≤ F.y g δ ⊔ F.z g (σ * b) :=
  h.contains_of_paid g (h.paid le_rfl δ_pos.le σ_pos.le (by norm_num [tiny, δ, σ, τ]))

theorem right (g : Λ) :
    F.cone (price b (τ*b)) B ≤ F.y g σ ⊔ F.z g (δ * b) :=
  h.contains_of_paid g (h.paid le_rfl σ_pos.le δ_pos.le (by norm_num [tiny, δ, σ, τ]))

/-- Horizontal tangency and the vertical lower bound for touch. -/
theorem touch {d s : ℝ} (g : Λ) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hs : e + d ≤ s * b) (hs' : s ≤ 0.1) :
    F.TouchRank r m 1 b B.cell (price b e) .horiz g d ∧
    F.y g s ≤ F.touch (price b e) .horiz g d B.cell := by
  have small : TangentSmall (price b e) .horiz d B.cell 1 b := by
    intro x hx
    rw [Side.scale, one_mul]
    linarith only [h.q_le he hx.2.1, h.cap_low hx.1, hs,
      mul_le_mul_of_nonneg_right hs' h.pos.le, h.pos]
  obtain ⟨rk, tan, -⟩ := h.law.tangent (D := B.cell) le_rfl h.valid g hd small
  rw [h.reg.nested_strip.onCell_cell h.reg.grid le_rfl] at tan
  refine ⟨rk, le_trans ?_ tan⟩
  apply h.reg.le_span le_rfl (h.reg.fans.left.mem g s).2
  rintro _ y z ⟨rfl, -⟩ X hX py
  refine le_sup_of_le_left (le_sup_of_le_right (h.reg.fans.left.anti _ ?_))
  have hz := py.le X.lo X.band.lo_mem_cc
  change Real.exp X.lo * y + z ≤ e + 1 * d - 2*b*X.h at hz
  have xlo := h.low (Band.cc_mono hX.1 X.band.lo_mem_cc)
  apply (mul_le_mul_iff_left₀ h.pos).mp
  linarith only [hz, hs, py.z_nonneg, mul_nonneg h.pos.le X.h_nonneg,
    mul_le_mul_of_nonneg_right xlo py.y_nonneg]

theorem inf_le (he : Range b e) (g : Λ) :
    F.y g 0.00105 ≤ F.cone (price b e) B ⊔ F.z g (1 / 10^8 * b) := by
  rw [← h.root_touch]
  exact (h.touch g (by linarith only [he.1, h.pos])
    (mul_nonneg (by norm_num) h.pos.le) (by linarith only [he.2, h.pos]) (by norm_num)).2

theorem grid [Infinite Λ] (he : Range b e) {w : L} {s : Finset Λ}
    (hs : 3 ≤ (s.card : ℝ) * δ)
    (whi : w ≤ F.hi)
    (test : ∀ g ∈ s, w ≤ F.y g δ ⊔ F.z g (0.002 * b)) :
    w ≤ F.cone (price b e) B := by
  refine h.reg.subdivide (s := s) (d := δ) h.law le_rfl h.valid ?_ ?_ ?_ whi ?_
  · intro t ht
    linarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos t).le, h.low ht, h.pos]
  · intro t ht
    linarith only [h.δ_small ht, h.cap_low ht, h.pos]
  · intro x hx
    rw [Side.scale]
    linarith only [h.surplus_δ he hx, h.cap_low hx.1, h.pos]
  · intro g hg X hX z _ hz
    apply (test g hg).trans
    rw [← h.root_rect]
    apply h.reg.rect_le_rect le_rfl hX le_rfl
    apply (hz X.lo X.band.lo_mem_cc).trans
    have xc : (X.lo, X.h) ∈ B.cell.closed :=
      ⟨Band.cc_mono hX.1 X.band.lo_mem_cc, X.h_nonneg, hX.2⟩
    exact le_trans (add_le_add_left (le_max_left ..) _) (h.surplus_δ he xc)

theorem cost :
    r F.hi - r (F.cone (price b (τ*b)) B) ≤ 2 * τ * (r F.hi - r F.lo) := by
  have rk := h.law.rank (D := B.cell) le_rfl (h.valid (e := τ*b))
  rw [h.reg.nested_cone.amount_cell h.reg.grid le_rfl] at rk
  rw [h.ambient, rk]
  apply mul_le_mul_of_nonneg_left _ h.reg.mass.nonneg
  exact Cell.integral_mono (h.valid.frac zero_lt_one h.pos).continuousOn
    continuousOn_const (fun _ hx => h.frac_upper hx)

theorem meet (g : Λ) :
    (pack * τ - 2 * τ^2) * (r F.hi - r F.lo) ≤
      r F.hi - r (F.cone (price b (τ*b)) B ⊔ (F.y g pack ⊔ F.z g (pack * b))) := by
  let d := (pack - τ) * b
  let P := price b (τ*b)
  let T := F.touch P .horiz g d B.cell
  have te : T = F.cone P B ⊔ F.z g d := h.root_touch ..
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr τ_lt_pack.le) h.pos.le
  obtain ⟨rk, low⟩ := h.touch (s := pack) g (mul_nonneg τ_pos.le h.pos.le) hd
    (by dsimp [d]; exact le_of_eq (by ring)) (by linarith only [pack_small])
  unfold Frame.TouchRank at rk
  rw [h.reg.grid.cell_floor le_rfl] at rk
  change r F.hi - r T = m * B.cell.integral (touchDensity P .horiz d 1 b) at rk
  refine le_trans (b := r F.hi - r T) ?_ (sub_le_sub le_rfl ?_)
  · rw [rk, h.ambient]
    apply mul_le_mul_of_nonneg_left _ h.reg.mass.nonneg
    exact Cell.integral_mono continuousOn_const
      (continuous_touchDensity h.valid zero_lt_one h.pos).continuousOn
      (fun _ hx => h.density_lower hx)
  · have bd : F.cone P B ⊔ (F.y g pack ⊔ F.z g (pack * b)) ≤ T := by
      refine sup_le (te.symm ▸ le_sup_left) (sup_le low ?_)
      rw [te]
      exact le_sup_of_le_right (h.reg.fans.right.anti g (mul_le_mul_of_nonneg_right
        (sub_le_self _ τ_pos.le) h.pos.le))
    have mem : T ∈ Icc F.lo F.hi := h.reg.touch_mem (D := B.cell) le_rfl
    exact h.reg.val.mono
      ⟨le_sup_of_le_right (le_sup_of_le_left (h.reg.fans.left.mem g pack).1),
        bd.trans mem.2⟩ mem bd

end Focus
end OAI.NumberTheory.BSD.RADCOM.Compare.BeamAux
