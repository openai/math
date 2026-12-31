module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Planet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

/-!
# The regularized radius and cutoffs

Smoothness and estimates for:

* the positive inner radial scale `rho` (matches `rad` above radius 3/4);
* the incoming phase cutoff on either face.

Use `innerCost` even through the center.
-/

open Gauge Topology Filter

/-- Regularized costs in inner variables. -/
def innerCost (x : Pt) (i : Fin 4) : ℝ := if i = 0 then 1 else (1 + rad x)⁻¹

variable {x : Pt}

theorem innerCost_pos (x : Pt) (i : Fin 4) : 0 < innerCost x i := by
  unfold innerCost; split <;> price [rad_nonneg x]

theorem awaken_zero (hx : rad x ≤ 1/2) : awaken x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by price)

theorem awaken_one (hx : 3/4 ≤ rad x) : awaken x = 1 :=
  Real.smoothTransition.one_of_one_le (by price)

theorem rho_eq (hx : 3/4 ≤ rad x) : rho x = rad x := by rw [rho, awaken_one hx]; ring

theorem awaken_germ (hx : 1 ≤ rad x) : ∀ᶠ y in 𝓝 x, awaken y = 1 := by
  filter_upwards [continuous_rad.continuousAt.eventually
    (lt_mem_nhds (show (3:ℝ)/4 < rad x by price))] with y hy
  exact awaken_one hy.le

theorem rho_germ (hx : 1 ≤ rad x) : rho =ᶠ[𝓝 x] rad := by
  filter_upwards [awaken_germ hx] with y hy
  simp [rho, hy]

theorem rho_range (x : Pt) : (1 + rad x)/4 ≤ rho x ∧ rho x ≤ 1 + rad x := by
  have h : 0 ≤ awaken x := Real.smoothTransition.nonneg _
  have l : awaken x ≤ 1 := Real.smoothTransition.le_one _
  have := rad_nonneg x
  rcases le_total (3/4) (rad x) with a|a
  · rw [rho_eq a]; price
  rcases le_total (1/2) (rad x) with b|b
  · unfold rho; price
  · rw [rho, awaken_zero b]; price

theorem rho_pos (x : Pt) : 0 < rho x := by price [rho_range x, rad_nonneg x]

private theorem via_zero (u : Pt → ℝ)
    (hp : ∀ x, 0 < rad x → CAt ⊤ u x)
    (c : ℝ) (hz : ∀ x, rad x ≤ 1/2 → u x = c) :
    CAt ⊤ u x := by
  by_cases h : rad x < 1/2
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun y hy => hz y hy.le)
  · exact hp x (by price)

theorem cat_awaken : CAt ⊤ awaken x := by
  refine via_zero awaken ?_ 0 (fun _ => awaken_zero)
  intro y hy
  exact Real.smoothTransition.contDiff.contDiffAt.comp _
    (((contDiffAt_const (c := 4)).mul (cat_rad hy)).sub (contDiffAt_const (c := 2)))

theorem cat_rho : CAt ⊤ rho x := by
  refine via_zero rho ?_ 1 ?_
  · intro y hy
    exact (contDiffAt_const (c := 1)).add
      (cat_awaken.mul ((cat_rad hy).sub (contDiffAt_const (c := 1))))
  · intro y hy; simp [rho, awaken_zero hy]

variable {h : Hub}

private def sel (h : Hub) : X 3 → ℝ := fun y => Real.smoothTransition (1/2 - dotProduct y h.d)

private theorem sel_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (sel h) :=
  Real.smoothTransition.contDiff.comp <|
    (contDiff_const (c := 1/2)).sub <|
      contDiff_dot.comp <| contDiff_id.prodMk (contDiff_const (c := h.d))

theorem cat_selector (hx : 0 < rad x) : CAt ⊤ (selector h) x :=
  (sel_smooth (h := h)).contDiffAt.comp _ (cat_dir hx)

theorem cat_inner_cut : CAt ⊤ (Face.inner.cut h) x := by
  refine via_zero (Face.inner.cut h) ?_ 0 ?_
  · intro y hy
    exact cat_awaken.mul (cat_selector hy)
  · intro y hy; simp [Face.cut, awaken_zero hy]

theorem cut_germ (hx : 1 ≤ rad x) : Face.inner.cut h =ᶠ[𝓝 x] selector h := by
  filter_upwards [awaken_germ hx] with y hy
  simp [Face.cut, hy]

theorem selector_dilate {s : ℝ} (hs : 0 < s) :
    selector h (dilate s x) = selector h x := by
  simp only [selector, dir_dilate hs]

theorem Hub.Good.selector_zero (hh : h.Good) (hx : len (dir x - h.d) ≤ 1/2) :
    selector h x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hd : h.d ∈ shell 3 := hh.label
  have := abs_dot_le (dir x - h.d) h.d
  rw [sub_dotProduct, dot_of_mem_shell hd, len_of_mem_shell hd] at this
  price!

theorem Hub.Good.selector_one (hh : h.Good) (hx : len (dir x + h.d) ≤ 1/2) :
    selector h x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hd : h.d ∈ shell 3 := hh.label
  have := abs_dot_le (dir x + h.d) h.d
  rw [add_dotProduct, dot_of_mem_shell hd, len_of_mem_shell hd] at this
  price!

section

variable {G : Gauge} {x : ℋ Pt}

theorem sym_selector (hx : Ev (0 < rad x)) : G.Sym ⊤ (selector h) x (cost x) 1 :=
  (sym_dir hx).smooth (g := sel h) (fun _ _ => sel_smooth.contDiffAt)
    (.of_compact (isCompact_shell _) (hx.mono fun p => ang_mem (rad_pos.mp p)))

theorem innerCost_near (hx : Ev (rad x ≤ 1)) (i : Fin 4) :
    G.Dom (1 : ℋ ℝ) (innerCost x i) := by
  apply Dom.of_const (C := 2)
  evt [hx]; unfold innerCost; split <;> price [rad_nonneg x]

theorem innerCost_far (hx : Ev (1 ≤ rad x)) (i : Fin 4) :
    G.Dom (cost x i) (innerCost x i) := by
  apply Dom.of_const (C := 2)
  evt [hx]; unfold innerCost cost; split <;> price

theorem drift_inner_time : G.Drift ⊤ (fun y => y 0) x (innerCost x) 1 := by
  apply Drift.coord_self 0
  simpa [innerCost] using Dom.const _

theorem sym_inner_tail : G.Sym ⊤ X.tail x (innerCost x) (1 + rad x) :=
  sym_tail_scale (by evt []; price [rad_nonneg x])

private theorem near (hx : Ev (x ∈ h.cyl)) (he : Ev (rad x ≤ 1))
    {u : Pt → ℝ} (hu : ∀ y, CAt ⊤ u y) :
    G.Sym ⊤ u x (innerCost x) 1 := by
  have b : G.Safe (h.barrel 1) x := .of_compact (h.compact_barrel 1) (by
    evt [hx, he]; exact h.barrel_mem hx he)
  exact (b.sym fun y _ => hu y).cost (innerCost_near he)

theorem sym_inner_cut (hx : Ev (x ∈ h.cyl)) :
    G.Sym ⊤ (Face.inner.cut h) x (innerCost x) 1 := by
  obtain hn|hf := Ev.or_iff.mp (Ev.all <| le_total (rad x) 1)
  · exact near hx hn (fun _ => cat_inner_cut)
  · exact ((sym_selector (hf.mono fun p => zero_lt_one.trans_le p)).congr
      (hf.mono fun p => cut_germ p)).cost (innerCost_far hf)

theorem sym_rho (hx : Ev (x ∈ h.cyl)) :
    G.Sym ⊤ rho x (innerCost x) (1 + rad x) := by
  obtain hn|hf := Ev.or_iff.mp (Ev.all <| le_total (rad x) 1)
  · apply (near hx hn (fun _ => cat_rho)).mono
    apply Dom.of_le; evt []; price [rad_nonneg x]
  · have hs : G.Sym ⊤ rho x (innerCost x) (rad x) :=
      ((sym_rad (hf.mono fun p => zero_lt_one.trans_le p)).congr
        (hf.mono fun p => rho_germ p)).cost (innerCost_far hf)
    apply hs.mono
    apply Dom.of_le; evt []; price [rad_nonneg x]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
