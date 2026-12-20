module
public import OAI.NumberTheory.BSD.C04.Wall.GOp
import OAI.NumberTheory.BSD.C04.Wall.Koszul
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Analysis.PSeries

/-!
# Covering pencil plus monic operator implies joint monicity

Suppose x,y,z commute (degree 1), x,y cover at target grades ≥2,
and z is monic. The joint kernel has nondecreasing length by z.
It in fact vanishes on grades ≥0.

Write v(k) for volume in grade k. By `GOp.mul_drop_le`,
k·(v(k+1)+δ) ≤ (k+1)·v(k),
where δ is the joint kernel length at grade 0. Thus v(k)/k
drops by at least δ/(k+1) per step for k>0.
The harmonic series diverges, so δ cannot be positive.
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.GOp

variable {I : Type*} [AddCommGroup I] {C : Stage} {W : I → C.Obj}
    {x y z : GOp W W}

private theorem harmonic (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) {δ : ℝ}
    (h : ∀ k : ℕ, (k : ℝ) * (v (k+1) - v k + δ) ≤ v k) : δ ≤ 0 := by
  by_contra! hδ
  have b (n : ℕ) : (∑ i ∈ Finset.range n, 1 / ((i : ℝ)+1)) * (δ/2) ≤
      v 1 - v (n+1) / (n+1 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul]
      apply le_trans (add_le_add_left ih _)
      cash only [h (n+1), hδ]
  have hp : 0 < δ/2 := half_pos hδ
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (v 1 / (δ/2)))).exists
  exact not_lt_of_ge ((b n).trans (sub_le_self _ (div_nonneg (hv _) (by positivity))))
    ((div_lt_iff₀ hp).mp hn)

theorem inf_ker_eq_bot_of_cover [C.Strict]
    (hxy : Commute x y) (hxz : Commute x z) (hyz : Commute y z)
    (dy : y.deg = x.deg) (dz : z.deg = x.deg) (hz : z.Mono)
    (j : I) (hc : ∀ k : ℕ, x.Cover y (j + (k+2) • x.deg)) :
    x.ker j ⊓ y.ker j = ⊥ := by
  let i (k : ℕ) := j + k • x.deg
  let v (k) := (W (i k)).vol
  let d (k) := len (x.ker (i k) ⊓ y.ker (i k))
  have dx (k) : i k + x.deg = i (k+1) := by unfold i; rw [add_assoc, ← succ_nsmul]
  have hd : Monotone d := by
    refine monotone_nat_of_le_succ fun k => ?_
    have inj := hz (show i k + z.deg = i (k+1) by rw [dz, dx])
    unfold d
    rw [← Hom.len_map_of_injective inj]
    exact len_mono (le_inf ((Hom.map_mono _ inf_le_left).trans (ker_sq hxz.eq _ _))
      ((Hom.map_mono _ inf_le_right).trans (ker_sq hyz.eq _ _)))
  symm
  apply eq_of_len_eq bot_le
  rw [Cut.len_bot]
  refine (Cut.len_nonneg _).antisymm ?_
  rw [show j = i 0 from by simp [i]]
  change d 0 ≤ 0
  refine harmonic v (fun k => vol_nonneg _) fun k => ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (hd (Nat.zero_le k)) _) (Nat.cast_nonneg k)).trans
    (mul_drop_le hxy (dx k) (by rw [dy, dx]) k ?_)
  intro n hn
  unfold i
  rw [show k+1 = k-(n+1)+2+n by omega, add_nsmul, ← add_assoc, add_sub_cancel_right]
  exact hc _

private theorem descend {U : ∀ i, (W i).Cut}
    (h : ∀ ⦃i j⦄, i + x.deg = j → U i ≤ (x.run i j).comap (U j)) :
    let q : GOp W (fun i => (U i).quot) := lift (fun i => (U i).proj)
    ∃ x', q ∘g x = x' ∘g q := by
  dsimp only
  have le {i j} (e : i+x.deg=j) : U i ≤ ((U j).proj ∘ₒ x.run i j).ker :=
    fun _ hw => ((U j).proj_eq_zero _).mpr (h e hw)
  refine ⟨create x.deg (fun i j e => ((U j).proj ∘ₒ x.run i j).descend (U i) (le e)),
    ext_on (add_comm ..) ?_⟩
  intro i j e
  rw [deg_comp, deg_lift, add_zero] at e
  rw [run_lift_comp, run_comp_lift, run_create _ _ e]
  ext w
  exact (Hom.descend_proj ..).symm

private theorem commute_epimorphic {Y : I → C.Obj} {q : GOp W Y} {x' y' : GOp Y Y}
    (h : Commute x y) (hq : q.Epi)
    (hx : q ∘g x = x' ∘g q) (hy : q ∘g y = y' ∘g q) :
    Commute x' y' := by
  change x' ∘g y' = y' ∘g x'
  change x ∘g y = y ∘g x at h
  apply hq.cancel
  rw [assoc, ← hy, ← assoc, ← hx, assoc, h, ← assoc, hy, assoc, hx, assoc]

/-- Relative version on a quotient by the given family of cuts. -/
theorem inf_comap_of_cover [C.Strict] {U : ∀ i, (W i).Cut}
    (hxy : Commute x y) (hxz : Commute x z) (hyz : Commute y z)
    (dy : y.deg = x.deg) (dz : z.deg = x.deg)
    (hx : ∀ ⦃i j⦄, i + x.deg = j → U i ≤ (x.run i j).comap (U j))
    (hy : ∀ ⦃i j⦄, i + y.deg = j → U i ≤ (y.run i j).comap (U j))
    (hz : ∀ ⦃i j⦄, i + z.deg = j → (z.run i j).comap (U j) = U i)
    {i j : I} (e : i + x.deg = j) (hc : ∀ k : ℕ, x.Cover y (i + (k+2) • x.deg)) :
    (x.run i j).comap (U j) ⊓ (y.run i j).comap (U j) = U i := by
  let q := lift (fun i => (U i).proj)
  obtain ⟨x', ex⟩ : ∃ x', q ∘g x = x' ∘g q := descend hx
  obtain ⟨y', ey⟩ : ∃ y', q ∘g y = y' ∘g q := descend hy
  obtain ⟨z', ez⟩ : ∃ z', q ∘g z = z' ∘g q := descend fun _ _ h => (hz h).ge
  have dq (i) : i + q.deg = i := add_zero i
  have kq (i) : q.ker i = U i := by rw [q.ker_eq (dq i)]; simp [q]
  have hq : q.Epi := by
    intro i j h
    rw [dq] at h
    subst j
    simp only [q, run_lift]
    exact Cut.proj_surjective _
  have hz' : z'.Mono := by
    rw [mono_iff]
    intro k
    rw [← Hom.map_comap_of_surjective (hq (dq k)) (z'.ker k),
      ← ker_comp _ _ (dq k), ← ez, ker_comp _ _ rfl, kq, (hz rfl).trans (kq k).symm,
      q.ker_eq (dq k), ← Hom.comap_bot, Hom.map_comap_of_surjective (hq (dq k))]
  have hj : x'.ker i ⊓ y'.ker i = ⊥ := by
    apply inf_ker_eq_bot_of_cover (commute_epimorphic hxy hq ex ey)
      (commute_epimorphic hxz hq ex ez) (commute_epimorphic hyz hq ey ez)
      (by rwa [← intertwine_deg ex, ← intertwine_deg ey])
      (by rwa [← intertwine_deg ex, ← intertwine_deg ez]) hz'
    intro k
    rw [← intertwine_deg ex]
    refine top_le_iff.mp ?_
    rw [← Hom.range_eq_top.mpr (hq (dq _)), ← Hom.map_top, ← hc k, Hom.map_sup]
    exact sup_le_sup (range_sq ex _ _) (range_sq ey _ _)
  rw [← kq i, ← kq j, ← ker_comp _ _ e, ← ker_comp _ _ (by rwa [dy]), ex, ey,
    ker_comp _ _ (dq i), ker_comp _ _ (dq i), ← Hom.comap_inf, hj,
    Hom.comap_bot, ← q.ker_eq (dq i)]

end OAI.NumberTheory.BSD.GOp
