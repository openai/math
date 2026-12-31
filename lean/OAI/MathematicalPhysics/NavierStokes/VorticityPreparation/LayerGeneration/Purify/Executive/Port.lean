module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Executive.Schedule

/-!
# Sites and geometry of port passage

## Geometric cost of localization

The physical "sites" appear in the Cartesian screen. Throughout the
schedule we can use the same original data/pilot positions for reference:
in each phase, our criterion for a site is that after UNdoing the
corresponding shear it is near one of these positions.

In particular, after a tilt and an opposite tilt we have not paid two
factors on the thickness. Even many rounds remain cheap.
-/

open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Executive

open Set Metric Filter LocalizedVorticity Lens
open scoped Topology ContDiff FastVector

variable {p : TierBudgets}

section

/-- Phase of site geometry, recording the shear excursion not yet undone. -/
inductive Phase
  | flat
  | tilt
  | parking

inductive Switch : Shear → Phase → Phase → Prop
  | mask {v} : Switch .mask v v
  | amp {v b} : Switch (.amplify b) v v
  | tilt : Switch (.tilt false) .flat .tilt
  | untilt : Switch (.tilt true) .tilt .flat
  | slide : Switch .slide .flat .parking

/-- Per-point thickening budget in cells. -/
def step (p : TierBudgets) := p.κ ^ (-0.98145 : ℝ)
/-- Cumulative thickening budget, including initial thickening. -/
def padding (p : TierBudgets) (i : ℕ) := (1 + i : ℝ) * step p

attribute [scoped trop_rule] step.eq_1 width.eq_1

variable {i j : ℕ}

lemma padding_le (hi : i ≤ points p) :
    padding p i ≤ p.κ ^ (-0.98144 : ℝ) := by
  have hi' : (i : ℝ) ≤ 20 * count p := by exact_mod_cast hi
  rw [padding]
  payfund [hi', Tuned.tiny_count (p := p)]

lemma padding_step (p : TierBudgets) (h : i < j) :
    step p + padding p i ≤ padding p j := by
  rw [padding, padding, ← one_add_mul]
  gcongr
  · payfund []
  · exact_mod_cast (Nat.add_comm 1 i).trans_le h

namespace Run
variable (r : Run p)
variable {X Y : R3}

def rewind : Phase → R3 → R3
  | .flat => id
  | .tilt => (Shear.tilt false).back r.s
  | .parking => Shear.slide.back r.s

/-- Paid sites in (current) Cartesian frame by undoing that excursion. -/
def sites (v : Phase) (i : ℕ) :=
  r.rewind v ⁻¹' (thickening (padding p i) (r.K ∪ pilots p r.d))

lemma sites_zero : r.sites .flat 0 = initialSites p r.d r.K := by
  rw [sites, rewind, Set.preimage_id, padding, Nat.cast_zero, add_zero, one_mul]
  rfl

lemma y_rewind (v : Phase) (X) : r.rewind v X 1 = X 1 := by
  cases v
  · rfl
  · exact (Shear.tilt false).back_coord ..
  · exact Shear.slide.back_coord ..

lemma coord_dist (X Y : R3) (k : Fin 3) : |X k - Y k| ≤ dist X Y :=
  PiLp.dist_apply_le X Y k

/-- On rows: a little inside the flat slide profiles. -/
def OnSeat (p : TierBudgets) (X : R3) : Prop :=
  InRow p dataRow 0.03 X ∨ ∃ b, InRow p (pilotRow b) 0.03 X

lemma mask_id (hx : OnSeat p X) : Shear.mask.jump r.s X = 0 := by
  have h : OnRows 0.04 (X 1 / p.stripe) := by
    rcases hx with ⟨k, h⟩ | ⟨b, k, h⟩
    · exact ⟨k, .inl (h.trans (by norm_num))⟩
    · exact ⟨k, .inr ⟨b, h.trans (by norm_num)⟩⟩
  rw [Shear.jump, Shear.u, r.plates.mask_zero h, mul_zero, zero_smul]
  simp

lemma slide_jump (X) : Shear.slide.jump r.s X =
    (-(p.pilotDist / r.d.h) * slideProfile (X 1 / p.stripe)) • unitVec 0 := rfl

lemma slide_zero (hx : InRow p dataRow 0.04 X) :
    Shear.slide.jump r.s X = 0 := by
  obtain ⟨k, hk⟩ := hx
  rw [r.slide_jump, r.plates.slide_data k hk, mul_zero, zero_smul]

lemma slide_pilot {b} (hx : InRow p (pilotRow b) 0.04 X) :
    Shear.slide.jump r.s X = r.d.h⁻¹ • p.pilot := by
  obtain ⟨k, hk⟩ := hx
  rw [r.slide_jump, r.plates.slide_pilot k b hk, mul_one,
    TierBudgets.pilot, TierBudgets.pilotDist, smul_smul, mul_neg, div_eq_mul_inv, mul_comm]

lemma slide_const (hx : OnSeat p X) (hy : dist Y X ≤ 2000) :
    Shear.slide.jump r.s Y = Shear.slide.jump r.s X := by
  have hy' := (coord_dist Y X 1).trans hy
  have hx' : |X 1 - X 1| ≤ 2000 := by rw [sub_self]; norm_num
  rcases hx with hx | ⟨_, hx⟩
  · rw [r.slide_zero (InRow.enlarge hx hy' (by norm_num)),
      r.slide_zero (InRow.enlarge hx hx' (by norm_num))]
  · rw [r.slide_pilot (InRow.enlarge hx hy' (by norm_num)),
      r.slide_pilot (InRow.enlarge hx hx' (by norm_num))]

lemma slide_mat (hx : OnSeat p X) (b) :
    Shear.slide.mat r.s b X = 1 := by
  have he : Shear.slide.jac r.s 1 X = 1 := by
    apply (r.plates.fwd .slide X).unique
    apply ((hasFDerivAt_id X).add_const (Shear.slide.jump r.s X)).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds X (by norm_num : (0 : ℝ) < 2000)] with Y hy
    simp only [r.slide_const hx hy, id]
  have he' := Shear.slide.jac_mul r.s X 1
  rw [he, mul_one] at he'
  simp [Shear.mat, he, he']

lemma norm_center (hx : X ∈ r.K ∪ pilots p r.d) :
    r.d.h * ‖X‖ ≤ p.tierBudget 31000 := by
  have hb (k) : |r.d.h * X k| ≤ 0.08 * r.d.δ := by
    rcases hx with hx | hx
    · exact (r.canvas.box X hx k).trans
        (mul_le_mul_of_nonneg_right (by norm_num) r.delta.le)
    · exact hx.2.1 k
  rw [← Real.norm_of_nonneg r.pos.le, ← norm_smul]
  apply (norm_le_sum_coord _).trans
  apply (Finset.sum_le_sum (g := fun _ => 0.08 * r.d.δ) (fun k _ => hb k)).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  payfund []

lemma mem_site (v : Phase) (i : ℕ) (X) : X ∈ r.sites v i ↔
    ∃ Y ∈ r.K ∪ pilots p r.d, dist (r.rewind v X) Y < padding p i := by
  rw [sites, mem_preimage, mem_thickening_iff]

variable {v t : Phase}

lemma site_close (hi : i ≤ points p) (hx : X ∈ r.sites v i) :
    ∃ Y ∈ r.K ∪ pilots p r.d,
      dist (r.rewind v X) Y ≤ p.κ ^ (-0.98144 : ℝ) ∧ |X 1 - Y 1| ≤ 2000 := by
  obtain ⟨Y, hy, h⟩ := (r.mem_site _ _ _).mp hx
  have hb := h.le.trans (padding_le hi)
  refine ⟨Y, hy, hb, ?_⟩
  rw [← r.y_rewind v X]
  exact (coord_dist ..).trans (by payfund [hb])

lemma norm_site (hi : i ≤ points p) (hx : X ∈ r.sites v i) :
    r.d.h * ‖X‖ ≤ p.tierBudget 35500 := by
  obtain ⟨Y, hy, h, -⟩ := r.site_close hi hx
  have hshift (w : Shear) : dist X (w.back r.s X) ≤ p.pilotDist / r.d.h := by
    rw [dist_eq_norm, Shear.back, sub_sub_cancel]
    exact r.plates.shift w X
  have hdist : dist X (r.rewind v X) ≤ p.pilotDist / r.d.h := by
    cases v
    · rw [rewind, id_eq, dist_self]
      payfund []
    · exact hshift _
    · exact hshift _
  payfund [hdist, h, r.norm_center hy,
    norm_le_norm_add_const_of_dist_le (dist_triangle X (r.rewind v X) Y)]

lemma site_hall (hi : i ≤ points p) : r.sites v i ⊆ r.hallSet :=
  fun _ hx => (r.norm_site hi hx).trans (by payfund [])

lemma site_dom (hi : i ≤ points p) : r.sites v i ⊆ r.C.dom :=
  (r.site_hall hi).trans r.hall_dom

lemma site_seat (hi : i ≤ points p) (hx : X ∈ r.sites v i) :
    OnSeat p X := by
  obtain ⟨Y, hy, -, hy'⟩ := r.site_close hi hx
  rcases hy with hy | hy
  · exact .inl (InRow.enlarge (r.canvas.seat Y hy) hy' (by norm_num))
  · obtain ⟨b, hb⟩ := hy.1
    exact .inr ⟨b, InRow.enlarge hb hy' (by norm_num)⟩

lemma parked (hi : i ≤ points p) (hx : X ∈ r.sites .parking i) :
    r.d.h • X ∈ closedBall p.pilot (p.tierBudget 31400) ∨
      ∃ Y ∈ r.K, dist X Y ≤ p.κ ^ (-0.98144 : ℝ) := by
  obtain ⟨Y, hy, h, hy'⟩ := r.site_close hi hx
  rcases hy with hy | hy
  · have he := r.slide_zero (InRow.enlarge (r.canvas.seat Y hy) hy' (by norm_num))
    rw [rewind, Shear.back, he, sub_zero] at h
    exact .inr ⟨Y, hy, h⟩
  · obtain ⟨_, hb⟩ := hy.1
    have he := r.slide_pilot (InRow.enlarge hb hy' (by norm_num))
    left
    have hr : ‖r.d.h • r.rewind .parking X‖ ≤ p.tierBudget 31400 := by
      payfund [norm_le_norm_add_const_of_dist_le h, r.norm_center (.inr hy)]
    rw [rewind, Shear.back, he, smul_sub, smul_inv_smul₀ r.pos.ne'] at hr
    rwa [mem_closedBall, dist_eq_norm]

lemma parked_small (hi : i ≤ points p) (hx : X ∈ r.sites .parking i)
    (hx' : r.d.h * ‖X‖ ≤ p.tierBudget 34000) :
    ∃ Y ∈ r.K, dist X Y ≤ p.κ ^ (-0.98144 : ℝ) := by
  apply (r.parked hi hx).resolve_left
  intro h
  rw [mem_closedBall, dist_comm] at h
  have hb : ‖p.pilot‖ < p.pilotDist := by payfund [hx', norm_le_norm_add_const_of_dist_le h]
  exact hb.ne p.norm_pilot

lemma rewind_lip (v : Phase) (hx : OnSeat p X) (hy : dist Y X ≤ 2000) :
    dist (r.rewind v Y) (r.rewind v X) ≤ p.hard * dist Y X := by
  have hlow : dist Y X ≤ p.hard * dist Y X := by payfund []
  cases v
  · exact hlow
  · let w := Shear.tilt false
    rw [dist_eq_norm, dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun Z _ => (r.plates.bwd w Z).hasFDerivWithinAt)
      (fun Z _ => by
        rw [← norm_transp]
        exact (r.plates.mat w false 0 Z).norm_le.trans (mul_one _).le)
      (mem_univ X) (mem_univ Y)
  · rw [rewind, Shear.back, Shear.back, r.slide_const hx hy, dist_sub_right]
    exact hlow

lemma grow (hij : i < j) (hj : j ≤ points p) (hx : X ∈ r.sites v i)
    (hy : dist Y X ≤ 2 * width p) :
    Y ∈ r.sites v j := by
  have he : dist (r.rewind v Y) (r.rewind v X) ≤ step p := by
    apply (r.rewind_lip v (r.site_seat (hij.le.trans hj) hx) (by payfund [hy])).trans
    payfund [hy]
  obtain ⟨Z, hz, h⟩ := (r.mem_site ..).mp hx
  exact (r.mem_site ..).mpr ⟨Z, hz, lt_of_lt_of_le
    ((dist_triangle ..).trans_lt (add_lt_add_of_le_of_lt he h)) (padding_step p hij)⟩

variable {w : Shear}

lemma tilt_undo (X) :
    (Shear.tilt false).back r.s X = X + (Shear.tilt true).jump r.s X := by
  simp [Shear.back, Shear.jump, Shear.u, face, sub_eq_add_neg]

lemma cross (hi : i ≤ points p) (hw : Switch w v t)
    (hx : X ∈ r.sites v i) :
    ∃ Y ∈ r.sites t i, dist (X + w.jump r.s X) Y ≤ width p := by
  have aux {t : Phase} {Z : R3} (he : r.rewind t Z = r.rewind v X) :
      ∃ Y ∈ r.sites t i, dist Z Y ≤ width p := by
    have hZ : Z ∈ r.sites t i := by
      rw [r.mem_site, he]
      exact (r.mem_site ..).mp hx
    exact ⟨Z, hZ, by rw [dist_self]; payfund []⟩
  cases hw with
  | mask => exact aux (by rw [r.mask_id (r.site_seat hi hx), add_zero])
  | @amp _ b =>
    refine ⟨X, hx, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    payfund [r.plates.tiny b X]
  | tilt => exact aux ((Shear.tilt false).back_jump ..)
  | untilt => exact aux (r.tilt_undo X).symm
  | slide => exact aux (Shear.slide.back_jump ..)

lemma warm_from (hij : i < j) (hj : j ≤ points p)
    {A : Set R3} (hA : ∀ X ∈ A, ∃ Y ∈ r.sites v i, dist X Y ≤ width p) :
    Warm r.s r.C A (r.sites v j) := by
  have hg {X Z} (hx : X ∈ A) (hz : dist Z X ≤ width p) : Z ∈ r.sites v j := by
    obtain ⟨Y, hy, h⟩ := hA X hx
    apply r.grow hij hj hy
    rw [two_mul]
    exact (dist_triangle Z X Y).trans (add_le_add hz h)
  exact {
    grow := by
      intro Z hz
      obtain ⟨X, hx, h⟩ := mem_thickening_iff.mp hz
      exact hg hx h.le
    inject := by
      intro X hx Y hy
      change dist Y (r.d.h • X) ≤ _ at hy
      refine ⟨r.d.h⁻¹ • Y, hg hx ?_, smul_inv_smul₀ r.pos.ne' _⟩
      rw [← inv_smul_smul₀ r.pos.ne' X, dist_smul₀]
      payfund [hy]
    inside := r.site_dom hj
  }

lemma warm (v) (hij : i < j) (hj : j ≤ points p) :
    Warm r.s r.C (r.sites v i) (r.sites v j) :=
  r.warm_from hij hj (fun X hx => ⟨X, hx, by rw [dist_self]; payfund []⟩)

lemma warm_switch (hw : Switch w v t) (hij : i < j) (hj : j ≤ points p) :
    Warm r.s r.C (w.back r.s ⁻¹' r.sites v i) (r.sites t j) := by
  apply r.warm_from hij hj
  intro X hx
  have h := r.cross (hij.le.trans hj) hw (X := w.back r.s X) hx
  rwa [w.jump_back] at h

lemma norm_mat_no_slide (hw : w ≠ .slide) (X b) :
    ‖w.mat r.s b X‖ ≤ p.tierBudget 210000 := by
  have hs : w.surge r.s ≤ p.tierBudget 200000 := by
    cases w with
    | mask | tilt => show 1 ≤ _; payfund []
    | amplify =>
      exact (Tuned.gain (s := r.s) r.legal).2.trans (by payfund [])
    | slide => exact (hw rfl).elim
  apply (r.plates.mat w b 0 X).norm_le.trans
  payfund [hs]

lemma norm_mat (w : Shear) (X b) :
    ‖w.mat r.s b X‖ ≤ p.V := by
  by_cases hw : w = .slide
  · subst w
    apply (r.plates.mat .slide b 0 X).norm_le.trans
    rw [Shear.surge]
    payfund []
  · exact (r.norm_mat_no_slide hw X b).trans (by payfund [])

lemma norm_mat_site (hi : i ≤ points p) (hx : w.back r.s X ∈ r.sites v i) (b) :
    ‖w.mat r.s b X‖ ≤ p.tierBudget 210000 := by
  rw [← w.mat_congr r.s b (w.back_coord r.s X)]
  by_cases h : w = .slide
  · subst w
    rw [r.slide_mat (r.site_seat hi hx), norm_one]
    payfund []
  exact r.norm_mat_no_slide h _ _

lemma ball_site (hi : i ≤ points p) (hx : X ∈ r.sites v i) :
    ball X 200 ⊆ r.hallSet := by
  intro Y hy
  rw [mem_ball] at hy
  show r.d.h * ‖Y‖ ≤ _
  payfund [r.norm_site hi hx, norm_le_norm_add_const_of_dist_le hy.le]

lemma hall_back (w : Shear) (hx : X ∈ r.hallSet) : w.back r.s X ∈ r.C.dom := by
  change r.d.h * ‖X‖ ≤ _ at hx
  rw [r.mem_dom, Shear.back]
  payfund [hx, r.plates.shift w X]

end Run
end

/-!
## Geometry at the split to the port screen

`bar` is the linear window on labels. To define new sites in port
labels, simply pull back neighborhoods by it. This fits in the window.

Slices: going the other way through the port (to Cartesian labels),
if we're close to data, we're actually in the linear window up to a
period (here we use chart injectivity; the circular chart can curve
quite severely). The linear window is important for curl fidelity:
on it the horizontal curl component and horizontal derivatives are
just transported.

Off that window we don't need detailed transfer of fields,
but do need the slice relation in x, for spectrum.

-/

namespace Run
variable (r : Run p)
variable {X Y Z : R3}

lemma bar_onto : Function.Surjective bar :=
  fun Y => ⟨Y - Y 2 • unitVec 1, by simp [bar_apply]⟩

lemma period_pos : 0 < r.d.period := by payfund []

lemma window_fit (hy : Y ∈ r.K) (h : dist (bar X) Y ≤ 2000) :
    ∀ k, |X k| ≤ 0.044 * r.d.period := by
  have hy' (k) : |Y k| ≤ 0.02 * r.d.period := by
    rw [Port.period, ← mul_div_assoc, le_div_iff₀ r.pos, mul_comm,
      ← abs_of_pos r.pos, ← abs_mul]
    exact r.canvas.box Y hy k
  have hb (k) : |bar X k| ≤ 0.022 * r.d.period := by
    have := (coord_dist _ _ k).trans h
    have ht : 2000 ≤ 0.002 * r.d.period := by payfund []
    linarith only [this, ht, hy' k, abs_sub_abs_le_abs_sub (bar X k) (Y k)]
  have hz : |X 2| ≤ 0.022 * r.d.period := by simpa [bar_apply] using hb 2
  intro k
  rw [show X = bar X - X 2 • unitVec 1 by rw [bar_apply, add_sub_cancel_right],
    PiLp.sub_apply]
  apply (abs_sub _ _).trans
  have h2 := PiLp.norm_apply_le (X 2 • (unitVec 1 : R3)) k
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  linarith only [hb k, hz, h2]

lemma on_window (hy : Y ∈ r.K) (h : dist (bar X) Y ≤ 2000) :
    X ∈ r.d.inside ∧ r.d.cart X = bar X := by
  have hf := r.window_fit hy h
  have hw (k) : |X k| ≤ 0.1 * r.d.period := (hf k).trans
    (mul_le_mul_of_nonneg_right (by norm_num) r.period_pos.le)
  have hx : X ∈ r.d.inside := ⟨hw _, hw _⟩
  refine ⟨hx, ?_⟩
  have hz : |(r.d.h • X) 2| ≤ 0.05 * r.d.δ := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos r.pos,
      mul_comm, ← le_div_iff₀ r.pos, mul_div_assoc]
    exact (hf 2).trans (mul_le_mul_of_nonneg_right (by norm_num) r.period_pos.le)
  rw [← smul_right_inj r.pos.ne', ← hatch_cart, hatch_label, Function.comp_apply,
    r.ok.window _ (r.dome (r.inside_dom hx)) hz, bar_apply]
  ext k
  fin_cases k <;> simp

/-- Sites in port labels, for two slight enlargements of data. -/
def front (ε : ℝ) : Set R3 := {X | ∃ Y ∈ r.K, dist (bar X) Y ≤ ε}

lemma front_window {ε} (he : ε ≤ 2000) (hx : X ∈ r.front ε) :
    X ∈ r.d.inside ∧ r.H.label X = r.d.h • bar X := by
  obtain ⟨_, hy, h⟩ := hx
  obtain ⟨hx, hx'⟩ := r.on_window hy (h.trans he)
  exact ⟨hx, by rw [hatch_cart, hx']⟩

lemma seat {i} (hi : i ≤ points p) :
    ∃ A B, Seat r.s r.d r.K (r.sites .parking i) A B := by
  let δ := p.κ ^ (-0.98144 : ℝ)
  let ε := p.κ ^ (-0.9814 : ℝ)
  have hd : δ ≤ 2000 := by unfold δ; payfund []
  have he : ε ≤ 2000 := by unfold ε; payfund []
  have bw : r.front ε ⊆ r.d.inside := fun _ hx => (r.front_window he hx).1
  refine ⟨r.front δ, r.front ε, {
    inside := bw.trans r.inside_dom
    port := bw
    grow := ?_
    inject := ?_
    near := ?_
    origin := r.site_dom hi
    carries := ?_
  }⟩
  · intro Z hz
    obtain ⟨X, ⟨Y, hy, h⟩, hz⟩ := mem_thickening_iff.mp hz
    refine ⟨Y, hy, (dist_triangle _ (bar X) _).trans ?_⟩
    rw [dist_eq_norm, ← map_sub]
    rw [dist_eq_norm] at hz
    unfold ε; unfold δ at h
    payfund [bar_norm, hz, h]
  · intro X hx y hy
    change dist y (r.H.label X) ≤ _ at hy
    rw [(r.front_window hd hx).2] at hy
    obtain ⟨Y, hY, h⟩ := hx
    obtain ⟨Z, hz⟩ := bar_onto (r.d.h⁻¹ • y)
    have hz' : r.d.h • bar Z = y := by rw [hz, smul_inv_smul₀ r.pos.ne']
    have hb : Z ∈ r.front ε := by
      refine ⟨Y, hY, (dist_triangle _ (bar X) _).trans ?_⟩
      rw [← hz', dist_smul₀] at hy
      unfold ε; unfold δ at h
      payfund [hy, h]
    exact ⟨Z, hb, (r.front_window he hb).2.trans hz'⟩
  · intro X hx
    have hw := (r.front_window he hx).2
    obtain ⟨Y, hy, h⟩ := hx
    refine ⟨Y, hy, ?_⟩
    change dist (r.H.label X) (r.d.h • Y) ≤ r.d.h * ε
    rw [hw, dist_smul₀, Real.norm_of_nonneg r.pos.le]
    gcongr
    exact r.pos.le
  · intro X hx
    refine (r.parked hi hx).imp_right ?_
    rintro ⟨Y, hy, h⟩
    obtain ⟨Z, rfl⟩ := bar_onto X
    have ha : Z ∈ r.front δ := ⟨Y, hy, h⟩
    exact ⟨Z, ha, (r.front_window hd ha).2⟩

/-! ## Linear windows from the other side -/

lemma inside_room (hx : X ∈ r.d.inside) :
    closedBall X (p.V ^ (0.66 : ℝ)) ⊆ r.H.dom := by
  intro Y hy
  have h : dist Y X ≤ 0.1 * r.d.period := (mem_closedBall.mp hy).trans (by payfund [])
  have hw (k) (hk : |X k| ≤ 0.1 * r.d.period) : |Y k| < 0.25 * r.d.period := by
    linarith only [hk, (coord_dist Y X k).trans h, abs_sub_abs_le_abs_sub (Y k) (X k),
      r.period_pos]
  exact r.mem_H.mpr ⟨hw _ hx.1, hw _ hx.2⟩

lemma cart_rel (hx : X ∈ r.H.dom) (hy : Y ∈ r.H.dom) :
    r.d.cart X = r.d.cart Y ↔ r.d.chart.Rel (r.d.h • X) (r.d.h • Y) := by
  rw [← smul_right_inj r.pos.ne', ← hatch_cart, ← hatch_cart, hatch_label]
  exact r.ok.chart.eqv _ (mem_univ 0) _ (r.dome hx) _ (r.dome hy)

/-- If a nearby chart image is data-like, we are on a linear window. -/
lemma bounce (hx : X ∈ r.d.inside) (hz : dist Z X ≤ 100)
    (hy : Y ∈ r.K) (h : dist (r.d.cart Z) Y ≤ 100) :
    ∀ z, ‖z‖ ≤ 100 → r.d.cart (X + z) = r.d.cart X + bar z ∧ r.gate (X + z) = bar := by
  have hdom {T} (ht : dist T X ≤ 200) : T ∈ r.H.dom :=
    r.inside_room hx (ht.trans (by payfund []))
  obtain ⟨W, hw⟩ := bar_onto (r.d.cart Z)
  rw [← hw] at h
  obtain ⟨hw', he⟩ := r.on_window hy (h.trans (by norm_num))
  have hr := (r.cart_rel (hdom (hz.trans (by norm_num))) (r.inside_dom hw')).mp
    (hw.symm.trans he.symm)
  let c := W - Z
  have rule {T} (ht : dist T X ≤ 200) : r.d.cart T = bar (c + T) := by
    rw [show c + T = W + (T - Z) by unfold c; abel]
    have ht' : dist (bar (W + (T - Z))) Y ≤ 2000 := by
      have hd : ‖T - Z‖ ≤ 200 + 100 := by
        rw [← dist_eq_norm]
        exact (dist_triangle _ X _).trans (add_le_add ht (by rwa [dist_comm]))
      rw [map_add]
      apply (dist_triangle _ (bar W) _).trans
      rw [dist_eq_norm, add_sub_cancel_left]
      have hb := bar.le_of_opNorm_le bar_norm (T - Z)
      linarith only [hb, hd, h]
    obtain ⟨ht', ht''⟩ := r.on_window hy ht'
    rw [← ht'', r.cart_rel (hdom ht) (r.inside_dom ht')]
    have hr' := hr.add (r.d.h • (T - Z))
    rwa [← smul_add, add_sub_cancel, ← smul_add] at hr'
  intro z hz
  have hs : X + z ∈ ball X 200 := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hz.trans_lt (by norm_num)
  have hs' := (mem_ball.mp hs).le
  constructor
  · rw [rule hs', rule (by rw [dist_self]; norm_num), ← add_assoc, map_add]
  · apply (r.D_cart (hdom hs')).unique
    have hd : HasFDerivAt (fun T => bar (c + T)) bar (X + z) :=
      bar.hasFDerivAt.comp (X + z) ((hasFDerivAt_id _).const_add c)
    apply hd.congr_of_eventuallyEq
    exact (isOpen_ball.eventually_mem hs).mono fun T ht => rule (mem_ball.mp ht).le

lemma cart_first (hx : X ∈ r.H.dom) : r.d.cart X 0 = X 0 := by
  apply mul_left_cancel₀ r.pos.ne'
  show (r.d.h • r.d.cart X) 0 = (r.d.h • X) 0
  rw [← hatch_cart, hatch_label]
  exact r.ok.first _ (r.dome hx)

lemma cart_slice {t : ℝ} (hx : X ∈ r.H.dom) (hy : X + t • unitVec 0 ∈ r.H.dom) :
    r.d.cart (X + t • unitVec 0) = r.d.cart X + t • unitVec 0 := by
  have h := r.ok.axis _ _ (r.dome hy) (r.dome hx) (by simp) (by simp)
  rw [smul_add, add_sub_cancel_left, ← smul_add] at h
  rw [← smul_right_inj r.pos.ne', smul_add, ← hatch_cart, ← hatch_cart, hatch_label]
  exact sub_eq_iff_eq_add'.mp h

lemma gate_slice {t : ℝ} (hx : X ∈ r.H.dom) (hy : X + t • unitVec 0 ∈ r.H.dom) :
    r.gate (X + t • unitVec 0) = r.gate X := by
  let u := t • (unitVec 0 : R3)
  have hd : HasFDerivAt (fun Z => r.d.cart (Z + u)) (r.gate (X + u)) X :=
    HasFDerivAt.comp X (𝕜 := ℝ) (f := fun Z => Z + u) (g := r.d.cart) (r.D_cart hy)
      ((hasFDerivAt_id X).add_const u)
  apply hd.unique
  apply ((r.D_cart hx).add_const u).congr_of_eventuallyEq
  filter_upwards [r.port_open.eventually_mem hx,
    (continuousAt_id.add_const u).eventually (r.port_open.eventually_mem hy)] with Z h h'
  exact r.cart_slice h h'

/-! ## Changing charts -/

/-- Transfer from Cartesian to port labels. -/
def Link (P C : Pair) :=
  ∀ X ∈ r.H.dom, ∀ j, P.get j X = pull (r.gate X) j (C.get j (r.d.cart X))

lemma link {m m'} {t : ℝ} (he : EqOn (m t) (m' t) (ball 0 (p.tierBudget 32000))) :
    r.Link (r.H.pair r.s Motion.refl m t) (r.C.pair r.s Motion.refl m' t) := by
  intro X hx j
  have h : r.H.place Motion.refl t X ∈ ball 0 (p.tierBudget 32000) :=
    mem_ball_zero_iff.mpr ((r.hatch_size hx).trans_lt (by payfund []))
  apply pair_change (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds h))
  · exact r.hatch_cart X
  change fderiv ℝ r.H.label X = fderiv ℝ r.C.label _ * _
  rw [(r.D_label hx).fderiv, r.cart_D]
  exact ContinuousLinearMap.ext fun _ => rfl

lemma cart_size (hx : X ∈ r.H.dom) : r.d.h * ‖r.d.cart X‖ ≤ p.tierBudget 32000 := by
  have h := r.hatch_size hx
  rw [r.hatch_cart, norm_smul, Real.norm_of_nonneg r.pos.le] at h
  payfund [h]

variable {r} {P C : Pair}

lemma Link.slices (h : r.Link P C) (hx : X ∈ r.d.inside)
    (hy : Y ∈ closedBall X (p.V ^ (0.655 : ℝ))) :
    r.d.h * ‖r.d.cart Y‖ ≤ p.tierBudget 32000 ∧ r.d.cart Y 0 = Y 0 ∧
    From P Y C (r.d.cart Y) (p.tierBudget 110000) := by
  rw [mem_closedBall] at hy
  have hy' := r.inside_room hx (hy.trans (by payfund []))
  refine ⟨r.cart_size hy', r.cart_first hy', fun j =>
    ⟨_, (norm_pull (r.norm_gate hy') j).trans (by payfund []), fun t ht => ?_⟩⟩
  have hz : Y + t • unitVec 0 ∈ r.H.dom := by
    apply r.inside_room hx
    apply (dist_triangle _ Y _).trans
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec]
    payfund [ht, hy]
  rw [h _ hz, r.cart_slice hy' hz, r.gate_slice hy' hz]

lemma Link.window (h : r.Link P C) {i} (hi : i ≤ points p)
    (he : PairBound C (r.C.dom \ r.sites .parking i) (cold p)) (hx : X ∈ r.d.inside) :
    Straight P X C (r.d.cart X) ∨
      (PairBound P (closedBall X 100) (p.V ^ (-200 : ℝ)) ∧
       ∀ y ∈ r.K, 100 ≤ dist (r.d.cart X) y) := by
  have hr : closedBall X 100 ⊆ r.H.dom :=
    (closedBall_subset_closedBall (by payfund [])).trans (r.inside_room hx)
  by_cases near : ∃ Z, dist Z X ≤ 100 ∧ ∃ Y ∈ r.K, dist (r.d.cart Z) Y ≤ 100
  · obtain ⟨Z, hz, Y, hy, hzy⟩ := near
    left
    intro z hz'
    obtain ⟨hc, hg⟩ := r.bounce hx hz hy hzy z hz'
    have hm := h (X + z) (hr (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]))
    rw [hg, hc] at hm
    exact ⟨hm false, hm true⟩
  right
  push Not at near
  refine ⟨?_, fun y hy => (near _ (by simp) y hy).le⟩
  intro j Z hz
  have hcost := r.cart_size (hr hz)
  have hdom := r.mem_dom.mpr (hcost.trans_lt (by payfund []))
  have hout : r.d.cart Z ∉ r.sites .parking i := by
    intro hsite
    obtain ⟨Y, hy, hY⟩ := r.parked_small hi hsite (hcost.trans (by payfund []))
    exact (near Z hz Y hy).not_ge (hY.trans (by payfund []))
  rw [h Z (hr hz)]
  payfund [he j _ ⟨hdom, hout⟩, norm_pull (r.norm_gate (hr hz)) j]

variable (r)

/-! ## The slide across the pilots -/

def Off (p : TierBudgets) (X : R3) := ∀ b, ¬InRow p (pilotRow b) 0.03 X

include r in
lemma off_data (hx : InRow p dataRow 0.03 X) : Off p X := by
  obtain ⟨k, hk⟩ := hx
  have hd := r.plates.slide_data k (hk.trans (by norm_num))
  rintro b ⟨j, hj⟩
  exact zero_ne_one (hd.symm.trans (r.plates.slide_pilot j b (hj.trans (by norm_num))))

lemma left_slide : X 0 ≤ Shear.slide.back r.s X 0 := by
  rw [Shear.back, PiLp.sub_apply, r.slide_jump, PiLp.smul_apply, smul_eq_mul,
    show (unitVec 0 : R3) 0 = 1 by simp,
    mul_one, le_sub_self_iff, neg_mul, neg_nonpos]
  exact mul_nonneg (by payfund []) (r.plates.slide_unit _).1

lemma across {i : r.ι} {u v : Log} {k} (hk : k ≤ points p)
    (hs : u.Swap v r.s .slide r.hallSet)
    (he : PairBound u.stop (r.C.dom \ r.sites .flat k) (cold p))
    (hfit : ∀ x, r.d.h * ‖x‖ ≤ p.tierBudget 36000 → Off p x →
      ‖u.start.m x - r.v i x‖ ≤ p.D ^ (1.87 : ℝ))
    (hx : r.d.h * ‖X‖ ≤ p.tierBudget 33000) :
    ((∀ x ∈ closedBall X 1000, ∀ j, v.start.get j x = u.stop.get j x) ∧
      ∀ x ∈ closedBall X 1000, ‖u.start.m x - r.v i x‖ ≤ p.D ^ (1.87 : ℝ)) ∨
    (r.v i X = 0 ∧ PairBound v.start (closedBall X 1000) (p.V ^ (-200 : ℝ)) ∧
      ∃ Y, r.d.h * ‖Y‖ ≤ p.tierBudget 35500 ∧ X 0 ≤ Y 0 ∧ From v.start X u.stop Y p.V) := by
  have cost {x} (hz : x ∈ closedBall X 1000) : r.d.h * ‖x‖ ≤ p.tierBudget 34000 := by
    payfund [hx, norm_le_norm_add_const_of_dist_le (mem_closedBall.mp hz)]
  have hall : closedBall X 1000 ⊆ r.hallSet := fun _ hz => (cost hz).trans (by payfund [])
  by_cases hd : InRow p dataRow 0.02 X
  · have row {x} (hz : x ∈ closedBall X 1000) : InRow p dataRow 0.03 x :=
      InRow.enlarge hd
        ((coord_dist ..).trans ((mem_closedBall.mp hz).trans (by norm_num))) (by norm_num)
    refine .inl ⟨?_, fun x hz =>
      hfit x ((cost hz).trans (by payfund [])) (r.off_data (row hz))⟩
    intro x hz j
    obtain ⟨k, hk⟩ := row hz
    rw [hs x (hall hz), r.slide_mat (.inl (row hz)), Shear.back,
      r.slide_zero ⟨k, hk.trans (by norm_num)⟩, sub_zero]
    rfl
  have far {y} (hy : y ∈ r.K) : 2000 < dist X y := by
    by_contra! h
    exact hd (InRow.enlarge (r.canvas.seat y hy) ((coord_dist ..).trans h) (by norm_num))
  refine .inr ⟨?_, ?_, Shear.slide.back r.s X, ?_, r.left_slide, fun j =>
    ⟨_, r.norm_mat .slide X j, fun t ht => ?_⟩⟩
  · by_contra h
    obtain ⟨y, hy, hy'⟩ := (r.last i).supp X h
    exact (far hy).not_ge (hy'.trans (by payfund []))
  · intro j x hz
    have hn : Shear.slide.back r.s x ∉ r.sites .flat k := by
      intro hsite
      have hp : x ∈ r.sites .parking k := hsite
      obtain ⟨y, hy, h⟩ := r.parked_small hk hp (cost hz)
      apply (far hy).not_ge
      apply (dist_triangle _ x _).trans
      rw [dist_comm X]
      exact (add_le_add (mem_closedBall.mp hz)
        (h.trans (show _ ≤ (1000 : ℝ) by payfund []))).trans (by norm_num)
    rw [hs _ (hall hz)]
    payfund [r.norm_mat .slide x j, he j _ ⟨r.hall_back _ (hall hz), hn⟩]
  · rw [Shear.back]
    payfund [hx, r.plates.shift .slide X]
  · have hz : X + t • unitVec 0 ∈ closedBall X 1000 := by
      rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
    exact hs.line (hall hz) j

end Run
end VorticityPreparation.LayerGeneration.Purify.Executive

end

end OAI.MathematicalPhysics.NavierStokes
