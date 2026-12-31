module

public import OAI.NumberTheory.Langlands.BLine.PSH
public import Mathlib.Analysis.Convex.Function

/-! # Scalar convexity from subharmonic tests -/

@[expose] public section

noncomputable section
open Topology Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- Radial functions extend faithfully at strict vertices. -/
theorem WPSHAt.extend_radial {d : Disk K} {f : ℝ → ℝ}
    (h : WPSHAt d.g (fun z ↦ f (dist z d.c))) :
    extend (fun z ↦ f (dist z d.c)) d.g = f d.r := by
  obtain ⟨t, ht⟩ := d.strict
  let e := { d with c := t + d.c }
  have hc : dist e.c d.c = d.r := by simpa [e, dist_eq_norm_sub] using ht
  have he : e.g = d.g := gauss_congr hc.le
  rw [← he] at h ⊢
  have hp (z : K) (hz : pt z ∈ e.opened) : dist z d.c = d.r :=
    (eval_of_lt_dist (x := pt z) (a := e.c) (b := d.c) (hc.symm ▸ hz)).trans hc
  rw [← extend_const (x := e.g) (f d.r)]
  exact le_antisymm (h.extend_mono_of_opened (wpshAt_const _) (by intros; rw [hp _ ‹_›]))
    ((wpshAt_const _).extend_mono_of_opened h (by intros; rw [hp _ ‹_›]))

variable {s : Set ℝ} {f : ℝ → ℝ}

theorem midpoint_of_wpsh (hs : Convex ℝ s)
    (h : ∀ (x : BLine K) u, HarmAt x u → extend u x ∈ s → WPSHAt x (f ∘ u))
    {a b} (ha : a ∈ s) (hb : b ∈ s) :
    f ((a + b) / 2) ≤ (f a + f b) / 2 := by
  classical
  obtain ⟨t, ht⟩ := NontriviallyNormedField.non_trivial (α := K)
  let R := ‖t‖ ^ 2
  have hR : 1 < R := one_lt_pow₀ ht (by decide)
  let D : Disk K := ⟨0, R, zero_lt_one.trans hR, t ^ 2, norm_pow ..⟩
  let d : Disk K := ⟨0, 1, zero_lt_one, 1, norm_one⟩
  let B : Box K := ⟨D, {d}, by simpa [D, d] using And.intro D.pos.le hR.le, by simp⟩
  have m (x) : x ∈ B.set ↔ x 0 ≤ R ∧ 1 ≤ x 0 := by simp [B, d, D, Box.set]
  have p (x) (hx : x ∈ B.set) : 0 < x 0 := zero_lt_one.trans_le ((m x).mp hx).2
  let l (a b r : ℝ) := a + ((b - a) / Real.log R) * Real.log r
  let u (a b : ℝ) (z : K) := l a b (dist z 0)
  have hu (a b) : HarmOn B.set (u a b) :=
    fun x hx ↦ (harmAt_const _).add ((harmAt_log_dist (p x hx)).const_mul _)
  have eu (a b x) (hx : x ∈ B.set) : extend (u a b) x = l a b (x 0) := by
    unfold u l
    have e := harmAt_log_dist (p x hx)
    rw [(harmAt_const _).extend_add (e.const_mul _), extend_const, e.extend_const_mul,
      extend_log_dist (p x hx)]
  have hn := Real.log_pos hR
  have hf : WPSHOn B.set (f ∘ u a b) := by
    intro x hx
    apply h x _ (hu a b x hx)
    rw [eu a b x hx]
    let v := Real.log (x 0) / Real.log R
    obtain ⟨h₁, h₂⟩ := (m x).mp hx
    have hv : 0 ≤ 1 - v := sub_nonneg.mpr ((div_le_one hn).mpr (Real.log_le_log (p x hx) h₁))
    convert hs ha hb hv (div_nonneg (Real.log_nonneg h₂) hn.le) (sub_add_cancel ..) using 1
    simp only [l, v, smul_eq_mul]
    ring
  have lR (a b) : l a b R = b := by unfold l; field_simp; ring
  have ht' : pt t ∈ B.set := by
    rw [m, pt_apply, dist_zero_right]
    exact ⟨by unfold R; nlinarith, ht.le⟩
  have le : extend (f ∘ u a b) (pt t) ≤ extend (u (f a) (f b)) (pt t) := by
    refine hf.box_le (hu _ _) ?_ _ ht'
    intro x hx
    have hx' := B.bd_subset hx
    rw [eu _ _ _ hx']
    rcases B.mem_bd.mp hx with rfl | ⟨e, he, rfl⟩
    · have q := WPSHAt.extend_radial (d := D) (f := f ∘ l a b) (hf _ hx')
      exact q.le.trans (by simp [B, D, Disk.g_apply, D.pos.le, lR])
    · obtain rfl : e = d := Finset.mem_singleton.mp he
      have q := WPSHAt.extend_radial (d := d) (f := f ∘ l a b) (hf _ hx')
      exact q.le.trans (by simp [d, Disk.g_apply, l])
  rw [(hf _ ht').extend_pt, (hu _ _ _ ht').extend_pt] at le
  have lt (a b) : u a b t = (a + b) / 2 := by
    simp [u, l, R, Real.log_pow]
    have := Real.log_pos ht
    field_simp
    ring
  simpa only [Function.comp_apply, lt] using le

private theorem attenuate (g : ℝ → ℝ)
    (hg : BddAbove (g '' Icc 0 1)) (g0 : g 0 ≤ 0) (g1 : g 1 ≤ 0)
    (hm : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g ((x + y) / 2) ≤ (g x + g y) / 2) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ 0 := by
  let M := sSup (g '' Icc 0 1)
  have hM (x) (hx : x ∈ Icc (0 : ℝ) 1) : g x ≤ M :=
    le_csSup hg (mem_image_of_mem _ hx)
  have : M ≤ M / 2 := by
    apply csSup_le ((nonempty_Icc.mpr zero_le_one).image g)
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    obtain h | h := le_total (2 * x) 1
    · have he : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h⟩
      have := hm _ he 0 (by simp)
      rw [show (2 * x + 0) / 2 = x by ring] at this
      linarith [hM _ he]
    · have he : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have := hm _ he 1 (by simp)
      rw [show (2 * x - 1 + 1) / 2 = x by ring] at this
      linarith [hM _ he]
  intro x hx
  linarith [hM _ hx]

theorem convexOn_of_wpsh (hs : Convex ℝ s) (hb : ∃ C, ∀ z ∈ s, f z ≤ C)
    (h : ∀ (x : BLine K) u, HarmAt x u → extend u x ∈ s → WPSHAt x (f ∘ u)) :
    ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro a ha b hb' u v hu hv he
  obtain rfl : v = 1 - u := by linarith
  let p (x : ℝ) := x • a + (1 - x) • b
  let q (x : ℝ) := x • f a + (1 - x) • f b
  have hp (x) (hx : x ∈ Icc (0 : ℝ) 1) : p x ∈ s :=
    hs ha hb' hx.1 (sub_nonneg.mpr hx.2) (add_sub_cancel ..)
  refine sub_nonpos.mp (attenuate (fun x ↦ f (p x) - q x) ?_ (by simp [p, q]) (by simp [p, q])
    ?_ u ⟨hu, by linarith⟩)
  · obtain ⟨C, hC⟩ := hb
    have hq : Continuous q := by fun_prop
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.image hq).bddBelow
    use C-D
    rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub (hC _ (hp x hx)) (hD (mem_image_of_mem _ hx))
  · intro x hx y hy
    rw [show p ((x + y) / 2) = (p x + p y) / 2 by simp [p]; ring,
        show q ((x + y) / 2) = (q x + q y) / 2 by simp [q]; ring]
    linarith [midpoint_of_wpsh hs h (hp x hx) (hp y hy)]

end OAI.NumberTheory.Langlands.BLine
