module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Stretch.LoftTest
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps
import Mathlib.Tactic.Linarith

/-!
# Length and slicing of lofts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Topology
namespace RadAux.Stretch

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable {A : Shape B ℕ} {D : Band → U → ℝ → ℝ} (h : A.Integral E D)
variable {I J : Band} {p q : U} {s t : ℝ} {x y : R}
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]

theorem wider (hi : I.Pos) (hj : J.Pos) (e : I ≤ J) :
    loft h hi p t ≤ loft h hj p t := by
  intro x hx
  rw [test] at hx ⊢
  intro n hn k hk
  apply h.mono (hj.stretch ..) _ le_rfl le_rfl (hx n hn k hk)
  constructor
  · simpa using mul_le_mul_of_nonneg_left e.1 (Nat.cast_nonneg (α := ℝ) n)
  · simpa using mul_le_mul_of_nonneg_left e.2 (Nat.cast_nonneg (α := ℝ) n)

variable (hr : B.Radial E)
include hr

theorem dime (hi : I.Pos) (p : U) (ht : 0 ≤ t) :
    E.dime (loft h hi p t) = D I p t := by
  have e (n : ℕ) (hn : 0 < n) : E.dime (loft h hi p t) =
      E.dime (loft h (hi.stretch n hn) (n • p) (n • t)) :=
    congrArg ENNReal.toReal (calibrated h hr hi p t n hn).symm
  apply le_antisymm
  · refine ge_of_tendsto (lim h hi p ht 1) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [e n hn, Nat.cast_one, ← h.dime hi p _ n hn, ← integer h (hi.stretch ..)]
    exact (tidy ..).dime_le (lower h _ (ceil_minus (nsmul_nonneg ht _)))
  · refine le_of_tendsto (lim h hi p ht 0) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [e n hn, Nat.cast_zero, sub_zero, ← h.dime hi p _ n hn, ← integer h (hi.stretch ..)]
    exact (tidy ..).dime_le (lower h _ (Nat.le_ceil _))

omit hr [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R] in
theorem part (hi : I.Pos) : loft h hi p t ≤ B.part I :=
  (le_wire ..).trans inf_le_left

theorem divide (hi : I.Pos) {K : Band} (e : I.Split J K)
    (hx : x ∈ loft h hi p t) :
    B.slice J x ∈ loft h (hi.mono e.left) p t ∧ B.slice K x ∈ loft h (hi.mono e.right) p t := by
  have hj := hi.mono e.left
  have hk := hi.mono e.right
  have eq : loft h hj p t ⊔ loft h hk p t = loft h hi p t := by
    refine ((tidy ..).sup (tidy ..)).eq_of_le (tidy ..)
      (sup_le (wider h hj hi e.left) (wider h hk hi e.right)) ?_
    rw [Spectrum.dime_sup (tidy ..) (tidy ..) (part ..) (part ..) e.mid.le]
    simp_rw [← pos h _ p t, dime h hr _ p (posPart_nonneg t)]
    exact (h.add hi e p (posPart_nonneg t)).le
  rw [← eq] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
  have ha' := part h hj ha
  have hb' := part h hk hb
  have e₁ : B.slice J b = 0 :=
    B.slice_zero_of_above (by rw [e.mid]; exact B.above_of_mem_part hb')
  have e₂ : B.slice K a = 0 :=
    B.slice_zero_of_below (by rw [← e.mid]; exact B.below_of_mem_part ha')
  rw [map_add, map_add, B.mem_part.mp ha', B.mem_part.mp hb', e₁,e₂, add_zero, zero_add]
  exact ⟨ha,hb⟩

theorem slice (hi : I.Pos) (hj : J.Pos) (hx : x ∈ loft h hi p t) :
    B.slice J x ∈ loft h hj p t := by
  let a := min I.lo J.lo
  let b := max I.hi J.hi
  have ha : 0 < a := lt_min hi hj
  have hb : 0 < b := J.hi_pos.trans_le (le_max_right ..)
  let L : Band := ⟨a,J.lo,ha.le,min_le_right ..,hj⟩
  let M : Band := ⟨J.lo,b,J.lo_nonneg,J.lo_le_hi.trans (le_max_right ..),hb⟩
  let H : Band := ⟨J.hi,b,J.hi_pos.le,le_max_right ..,hb⟩
  let W : Band := ⟨a,b,ha.le,L.lo_le_hi.trans M.lo_le_hi,hb⟩
  have e : W.Split L M := ⟨rfl,rfl,rfl⟩
  have f : M.Split J H := ⟨rfl,rfl,rfl⟩
  have hx' := wider h hi (show W.Pos from ha) ⟨min_le_left ..,le_max_left ..⟩ hx
  have z := (divide h hr _ f (divide h hr _ e hx').2).1
  rwa [B.slice_slice_left f.left] at z

end RadAux.Stretch
end OAI.NumberTheory.Langlands.BlochKato.TP
