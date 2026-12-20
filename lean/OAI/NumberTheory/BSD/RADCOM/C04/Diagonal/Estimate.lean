module
import Mathlib.Order.Filter.AtTopBot.Archimedean

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Bound
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Stair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Anchor forcing implies diagonal estimate
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Set DiagBound

variable {L : Type*} [Lattice L] {α : Type*}

/-- Anchor forcing condition, using kernel cuts in a lattice.

* `f` is a prefix kernel; whole-object kernel ambient is `f 0`.
* `r i y z` is a rectangular vanishing kernel on the whole age interval,
  at label `i`, with vertical depth `y`, horizontal depth `z`.

We require: given *anchors* `s`, with positive weights `d` of sum
strictly greater than the critical value, there are kernels `K` at
each anchor with a triangular-barrier property, such that vanishing
on all of them implies vanishing on every rectangle at any label,
through a slightly lower triangle.
-/
@[expose] public def Forcing (B : Box) (a c : ℝ) (f : ℝ → L)
    (r : α → ℝ → ℝ → L) : Prop :=
  ∀ (T : ℝ) (s : Finset α) (d : α → ℝ), (∀ i ∈ s, 0 < d i) →
    B.nuHi * a + c < ∑ i ∈ s, d i →
    ∃ K : α → L,
      (∀ i ∈ s, K i ≤ f 0 ∧
        Barrier f (fun y => r i y (d i)) B.h ((T + d i) / B.nuLo) (K i)) ∧
      ∀ X : L, (∀ i ∈ s, X ≤ K i) →
        ∀ i y z h, 0 ≤ y → 0 ≤ z → h ∈ Icc 0 B.h →
          B.nuLo * (h + y) + z ≤ T →
          X ≤ f h ⊔ r i y z

variable [OrderBot L]

/-- Geometric bounds. D is ambient rank density. -/
public structure Geometry (B : Box) (a c D : ℝ) (v : L → ℝ) (f : ℝ → L)
    (r : α → ℝ → ℝ → L) : Prop where
  a_pos : 0 < a
  c_pos : 0 < c
  D_nonneg : 0 ≤ D
  val (X Y) : v (X ⊓ Y) + v (X ⊔ Y) = v X + v Y
  mono : Monotone v
  anti : AntitoneOn f (Icc 0 B.h)
  last : f B.h = ⊥
  rect_le i y z : r i y z ≤ f 0
  rect_anti (i) {y y' z z'} : y ≤ y' → z ≤ z' → r i y' z' ≤ r i y z
  length (u) : u ∈ Icc 0 B.h → v (f u) = D * ((B.h - u) * a * c)
  width (i y z) (hz : 0 ≤ z) {u t : ℝ} : 0 ≤ u → u ≤ t → t ≤ B.h →
    v (f u ⊔ r i y z) - v (f t ⊔ r i y z) ≤
      D * z * ((t - u) * max y 0)

variable {B : Box} {a c D : ℝ} {v : L → ℝ} {f : ℝ → L} {r : α → ℝ → ℝ → L}

namespace Geometry
variable (g : Geometry B a c D v f r)
include g

variable {u t : ℝ}

private theorem rect_area (hu : u ∈ Icc 0 B.h) (i : α) (y : ℝ) (hy : 0 ≤ y)
    (z : ℝ) (hz : 0 ≤ z) :
    v (f u) - v (f u ⊓ r i y z) ≤ D * z * ((B.h - u) * y) := by
  have h := g.width i y z hz hu.1 hu.2 le_rfl
  rw [g.last, bot_sup_eq, max_eq_left hy] at h
  linear_combination h - g.val (f u) (r i y z)

private theorem triangle_area [IsModularLattice L] {i : α} {z : ℝ}
    (hu : u ∈ Icc 0 B.h) (ht : 0 ≤ t) (hz : 0 ≤ z) {X}
    (hb : Barrier f (fun y => r i y z) B.h ((B.nuLo * u + t) / B.nuLo) X) :
    v (f u) - v (f u ⊓ X) ≤ D * z * (area B u t / B.nuLo) := by
  have l : Line v f (f 0) B.h := ⟨g.val, fun h _ => g.mono h, g.anti, le_rfl⟩
  have hf {x} (h : x ∈ Icc 0 B.h) : f x ≤ f 0 :=
    g.anti ⟨le_rfl, B.h_nonneg⟩ h h.1
  have h := l.upper hb (mul_nonneg g.D_nonneg hz) (by
    intro y a b ha hab hb
    rw [growth, growth, sup_of_le_right (hf ⟨ha.trans hab, hb⟩),
      sup_of_le_right (hf ⟨ha, hab.trans hb⟩), sub_sub_sub_cancel_left]
    exact g.width _ _ _ hz ha hab hb) hu
  have hp := B.nuLo_pos
  rw [growth, growth, sup_of_le_right (hf hu), g.last, bot_sup_eq, bot_sup_eq,
    sub_sub_sub_cancel_left,
    show (B.nuLo * u + t) / B.nuLo - u = t / B.nuLo by field_simp; ring,
    show (B.nuLo * u + t) / B.nuLo - B.h =
      (t - B.nuLo * (B.h - u)) / B.nuLo by field_simp; ring,
    max_eq_left (div_nonneg ht hp.le),
    show max ((t - B.nuLo * (B.h - u)) / B.nuLo) 0 =
        max (t - B.nuLo * (B.h - u)) 0 / B.nuLo by
      rw [← max_div_div_right hp.le, zero_div],
    div_pow, div_pow, ← sub_div] at h
  refine le_trans ?_ (le_trans h ?_)
  · linear_combination -g.val (f u) X
  unfold area
  exact le_of_eq (by ring)

private theorem impose {ι : Type*} (s : Finset ι) (P : ι → L) (X : L) (hX : X ≤ f u)
    (M : ι → ℝ)
    (h : ∀ i ∈ s, v (f u) - v (f u ⊓ P i) ≤ M i) :
    ∃ Y ≤ X, (∀ i ∈ s, Y ≤ P i) ∧ v X - v Y ≤ ∑ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Y, hy, hys, hv⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨Y ⊓ P i, inf_le_left.trans hy, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (hys j hj)
    rw [Finset.sum_insert hi]
    have hm := g.mono (sup_le_sup (hy.trans hX) (le_refl (P i)))
    linear_combination hv + h i (Finset.mem_insert_self ..) + hm -
      g.val Y (P i) + g.val (f u) (P i)

variable [IsModularLattice L] [Infinite α]
variable (force : Forcing B a c f r)
variable {s : Finset α} {d : α → ℝ}

private def sumMain (B : Box) (D u t : ℝ) (s : Finset α) (d : α → ℝ) (ε : ℝ) :=
  ∑ i ∈ s, D * (d i + ε) * ((B.h - u) * ((t + (d i + ε)) / B.nuLo))

private def extra (B : Box) (D u t m δ : ℝ) :=
  D * m * (area B u (t + δ) / B.nuLo)

include force

private theorem approx
    (h : Valid B a c u t s d) (depth : ℝ → Prop)
    {ε m δ : ℝ} (he : 0 < ε) (hδ : 0 < δ) (n : ℕ) (hn : n * δ = m)
    (hm : B.nuHi * a + c - ∑ i ∈ s, d i < m) :
    ∃ X ≤ f u,
      (∀ j : Test α, Allowed B depth u t s d j → X ≤ f j.h ⊔ r j.g j.y j.z) ∧
      v (f u) - v X ≤
        sumMain B D u t s d ε + extra B D u t m δ := by
  classical
  have hu : u ∈ Icc 0 B.h := ⟨h.u_nonneg, h.u_le⟩
  obtain ⟨w, hw, hwc⟩ := s.finite_toSet.infinite_compl.exists_subset_card_eq n
  have hdj : Disjoint s w := Finset.disjoint_left.mpr fun _ hi hj => hw hj hi
  let d' i := d i + ε
  have hpos i (hi : i ∈ s) : 0 < d' i := add_pos_of_nonneg_of_pos (h.d_nonneg i hi) he
  let d'' i := if i ∈ s then d' i else δ
  have hL i (hi : i ∈ s) : d'' i = d' i := ite_eq_left hi
  have hR i (hi : i ∈ w) : d'' i = δ := ite_eq_right (hw hi)
  obtain ⟨K, hbar, hK⟩ := force (B.nuLo * u + t) (s ∪ w) d'' (by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [hL i hi]; exact hpos i hi
    · rw [hR i hi]; exact hδ) (by
      rw [Finset.sum_union hdj, Finset.sum_congr rfl hL, Finset.sum_congr rfl hR,
        Finset.sum_const, hwc, nsmul_eq_mul, hn]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mp hm) (add_le_add
        (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right he.le) le_rfl))
  have hp := B.nuLo_pos
  let y i := (t + d' i) / B.nuLo
  let P i := r i (y i) (d' i)
  obtain ⟨Y, hy, hys, hY⟩ := g.impose s P (f u) le_rfl
    (fun i => D * (d' i) * ((B.h - u) * (y i)))
    (fun i hi => g.rect_area hu i (y i)
      (div_nonneg (add_nonneg h.t_nonneg (hpos i hi).le) hp.le) _ (hpos i hi).le)
  obtain ⟨X, hx, hxw, hX⟩ := g.impose w K Y hy
    (fun _ => D * δ * (area B u (t + δ) / B.nuLo)) (by
      intro i hi
      have hb := (hbar i (Finset.mem_union_right _ hi)).2
      rw [hR i hi, add_assoc] at hb
      exact g.triangle_area hu (add_nonneg h.t_nonneg hδ.le) hδ.le hb)
  have hinc (i) (hi : i ∈ s ∪ w) : X ≤ K i := by
    rcases Finset.mem_union.mp hi with hi' | hi'
    · have hb := (hbar i hi).2 _ hu
      rw [hL i hi', show (B.nuLo * u + t + d' i) / B.nuLo - u = y i by
        dsimp only [y]; field_simp; ring] at hb
      exact hx.trans ((le_inf hy (hys i hi')).trans hb)
    exact hxw i hi'
  refine ⟨X, hx.trans hy, ?_, ?_⟩
  · intro j hj
    rcases hj.small with he | ⟨hi, hjy, hjz⟩
    · exact hK X hinc _ _ _ _ hj.y_nonneg hj.z_nonneg
        ⟨hj.h_nonneg, hj.h_le⟩ (by linear_combination he)
    have hy' : j.y ≤ y j.g :=
      (le_div_iff₀' hp).mpr (hjy.trans (add_le_add le_rfl (le_add_of_nonneg_right he.le)))
    have hz' := hjz.trans (le_add_of_nonneg_right he.le)
    exact (hx.trans (hys _ hi)).trans ((g.rect_anti _ hy' hz').trans le_sup_right)
  · rw [Finset.sum_const, hwc, nsmul_eq_mul] at hX
    change v (f u) - v Y ≤ sumMain B D u t s d ε at hY
    rw [extra, ← hn]
    linear_combination hX + hY

end Geometry

omit [OrderBot L] in
private theorem meet_exists {ι : Type*} (s : Finset ι) (b : L) (x : ι → L) :
    ∃ M : L, ∀ X, X ≤ M ↔ X ≤ b ∧ ∀ i ∈ s, X ≤ x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨x i ⊓ M, by intro X; simp [hM, and_left_comm]⟩

open Geometry Filter Topology

public theorem estimate [IsModularLattice L] [Infinite α]
    (g : Geometry B a c D v f r) (force : Forcing B a c f r) (depth : ℝ → Prop) :
    DiagBound B a c depth v (f 0) f (fun h i y z => f h ⊔ r i y z) := by
  intro u t s d h tests ht
  obtain ⟨X, hX⟩ := meet_exists tests (f u) (fun j => f j.h ⊔ r j.g j.y j.z)
  obtain ⟨hX1, hX2⟩ := (hX X).mp le_rfl
  have h0 : 0 ∈ Icc 0 B.h := ⟨le_rfl, B.h_nonneg⟩
  have hu : u ∈ Icc 0 B.h := ⟨h.u_nonneg, h.u_le⟩
  refine ⟨X, hX1.trans (g.anti h0 hu h.u_nonneg), hX1, hX2, ?_⟩
  let k := B.nuHi * a + c - ∑ i ∈ s, d i
  let ε (n : ℕ) := ((n : ℝ)+1)⁻¹
  let F e := sumMain B D u t s d e + extra B D u t (k+e) (e*(k+e))
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hF : Continuous F := by
    dsimp [F, sumMain, extra, area]
    fun_prop
  have hlim : v (f u) - v X ≤ F 0 := by
    apply ge_of_tendsto' ((hF.tendsto 0).comp hε)
    intro n
    have hk : 0 ≤ k := sub_nonneg.mpr h.sum_le
    have hn : 0 < (n : ℝ)+1 := by positivity
    have he : 0 < ε n := inv_pos.mpr hn
    obtain ⟨Y, hy, hyt, hY⟩ := g.approx force h depth he
      (mul_pos he (add_pos_of_nonneg_of_pos hk he)) (n+1) (by
        rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, show _ * ε n = 1 from
          mul_inv_cancel₀ hn.ne', one_mul]) (lt_add_of_pos_right k he)
    have hyx := (hX _).mpr ⟨hy, fun i hi => hyt i (ht i hi)⟩
    exact (sub_le_sub le_rfl (g.mono hyx)).trans hY
  have heq : F 0 =
      (D * (B.h - u) / B.nuLo) * (∑ i ∈ s, (t + d i) * d i) +
      extra B D u t k 0 := by
    dsimp only [F, sumMain]
    rw [zero_mul, add_zero, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← sub_add_sub_cancel (v (f 0)) (v (f u))]
  refine le_trans (add_le_add le_rfl hlim) (le_of_eq ?_)
  rw [heq, extra, add_zero, g.length 0 h0, g.length u hu, sub_zero, frac]
  dsimp only [k]
  have hp := B.nuLo_pos
  have ha := g.a_pos
  have hc := g.c_pos
  have hh := h.h_pos
  field_simp
  ring

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
