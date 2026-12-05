module

public import OAI.GeometricTopology.Shrinking.GeneralPositionFamily

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking

/-!
# A shrinkable plugged torus

In a TOP neighborhood of the cap disk for a *model* gap, the plugged hole will
have the following profile: full annular band (positive inner radius) in one
factor, normal profile which is star-convex and allowed to *turn* with angle
(rotation from the framing is absolutely OK), and a central core disk running
from radius zero to the innermost circle of the band. Don't expect the template
to already be starlike in such a chart! We'll squeeze in two layers.
-/
open Set Function Topology TopologicalSpace Metric Filter
open scoped unitInterval
set_option autoImplicit false
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace PluggedTorus

local notation "B" => Ball (E × F)
variable {r : ℝ} (h : 0 < r) (d : r < 1)

def radialScale (r t : ℝ) (s : ℝ) := t+(1-t) * ((max 0 (s-r))/(1-r))/(max r s)

def push (r : ℝ) (x : E × F) : E × F := (radialScale r ‖x.2‖ ‖x.1‖ • x.1, x.2)

def collapsedRadius (r t s : ℝ) := t*s+(1-t) * (max 0 (s-r)/(1-r))
include h d

lemma scale_nonneg {s t} (p : 0 ≤ t) (q : t ≤ 1) :
    0 ≤ radialScale r t s := by unfold radialScale; positivity

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma norm_push {x : E × F} (q : ‖x.2‖ ≤ 1) : ‖(push r x).1‖= collapsedRadius r ‖x.2‖ ‖x.1‖ := by
  change ‖radialScale r _ _ • x.1‖ = _
  rw [norm_smul_of_nonneg (scale_nonneg h d (norm_nonneg _) q)]
  by_cases p : ‖x.1‖ ≤ r
  · simp [collapsedRadius, radialScale, max_eq_left (sub_nonpos.mpr p)]
  unfold collapsedRadius radialScale; rw [max_eq_right (le_of_not_ge p), add_mul, div_mul_cancel₀ _ (h.trans (lt_of_not_ge p)).ne']

omit h in
theorem monotone_radius {t} (p : 0 ≤ t) (q : t ≤ 1) : Monotone (collapsedRadius r t) := fun x y hx => by unfold collapsedRadius; gcongr
omit h in
theorem strictMono_radius (t) (p : 0<t) (q : t ≤ 1) : StrictMono (collapsedRadius r t) := by
  intro x y k
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left k p)
  gcongr
omit h in
theorem injective_off_center {x y : ℝ} (p : r ≤ x) (q : r ≤ y)
    (u : collapsedRadius r 0 x = collapsedRadius r 0 y) : x = y := by
  simp [collapsedRadius, max_eq_right (sub_nonneg.mpr p), max_eq_right (sub_nonneg.mpr q),
    div_left_inj' (sub_pos.mpr d).ne'] at u; exact u

omit h in
lemma collapsedRadius_one {t} : collapsedRadius r t 1 = 1 := by
  rw [collapsedRadius, max_eq_right (sub_nonneg.mpr d.le), div_self (sub_pos.mpr d).ne']; ring
omit d in
lemma collapsedRadius_zero {t} : collapsedRadius r t 0 = 0 := by simp [collapsedRadius, h.le]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma push_map (x : B) : push r x.val ∈ Metric.closedBall 0 1 := by
  have g := ball_bound x; rw [Prod.norm_def, max_le_iff] at g
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨ (norm_push h d g.2) ▸ ((monotone_radius d (norm_nonneg _) g.2) g.1 |>.trans (le_of_eq (collapsedRadius_one d))), g.2⟩

def collapseMap (x : B) : B := ⟨push r x.val, push_map h d x⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma crush_cont : Continuous (collapseMap (E := E) (F := F) h d) := by
  refine (Continuous.comp (show Continuous (push r : E×F→ E×F) from ?_) continuous_subtype_val).subtype_mk _ -- push continuity
  unfold push radialScale; fun_prop (disch := first | exact sub_ne_zero.mpr d.ne' | intros; exact (h.trans_le (le_max_left ..)).ne')

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma norm_first_coord (x : B) :
    ‖(collapseMap h d x).val.1‖ = collapsedRadius r ‖x.val.2‖ ‖x.val.1‖ := norm_push h d
  ((le_max_right ..).trans (ball_bound x))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma from_range (x : B) (s : ℝ) (m : 0<s) (u : s ≤ 1) (p : collapsedRadius r ‖x.val.2‖ s = ‖x.val.1‖)
    (o : x.val.1 ≠ 0) : ∃ y : B, collapseMap h d y = x ∧ y.val.1 = (s/‖x.val.1‖) • x.val.1 ∧
      ‖y.val.1‖= s ∧ y.val.2 = x.val.2 := by
  have a := norm_pos_iff.mpr o
  let b := s/‖x.val.1‖
  have v : 0 < b := by unfold b; positivity
  have t : ‖b • x.val.1‖ = s := by rw [norm_smul_of_nonneg v.le]; exact div_mul_cancel₀ _ a.ne'
  let y : B := ⟨(b • x.val.1, x.val.2), mem_closedBall_zero_iff.mpr (max_le (t.le.trans u)
    ((le_max_right ..).trans (ball_bound x)))⟩
  have c : ‖y.val.1‖= s := t
  let f := radialScale r ‖x.val.2‖ s
  have g : (collapseMap h d y).val.1 = (f*b) • x.val.1 := by
    change radialScale r _ _ • _ = _; rw [c]
    exact smul_smul ..
  refine ⟨y, Subtype.ext (Prod.ext ?_ rfl), rfl, t, rfl⟩
  have H : (f*b) * ‖x.val.1‖ = 1* ‖x.val.1‖ := by rw [one_mul, ← norm_smul_of_nonneg
      (mul_nonneg (scale_nonneg h d (norm_nonneg _) ((le_max_right ..).trans (ball_bound x))) v.le), ← g, norm_first_coord, c]; exact p
  rw [g, mul_right_cancel₀ a.ne' H, one_smul]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem surj : Surjective (collapseMap (E := E) (F := F) h d) := by
  intro x
  rcases eq_or_ne x.val.1 0 with e|e
  · refine ⟨x, Subtype.ext (Prod.ext ?_ rfl)⟩; change radialScale _ _ _ • x.val.1 = _; rw [e, smul_zero]
  obtain ⟨t, a, b⟩ := intermediate_value_Icc zero_le_one (show ContinuousOn (collapsedRadius r ‖x.val.2‖) _ from (show Continuous _ from by unfold collapsedRadius; fun_prop).continuousOn) (show ‖x.val.1‖ ∈ _ from
    ⟨ (collapsedRadius_zero h).le.trans (norm_nonneg _), (le_max_left ‖x.val.1‖ _).trans ((ball_bound x).trans (collapsedRadius_one d).ge)⟩)
  refine (from_range h d x t ?_ a.2 b e).imp fun _ t => t.1
  exact lt_of_le_of_ne a.1 (by intro l; rw [← l, collapsedRadius_zero h] at b; exact (norm_pos_iff.mpr e).ne b)

def centralDisk (r : ℝ) : Set B := {x | ‖x.val.1‖ ≤ r ∧ x.val.2 = 0}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem mem_centerFiber (x : B) : x ∈ centralDisk r ↔ collapseMap h d x = center := by
  constructor
  · rintro ⟨k, v⟩; refine Subtype.ext (Prod.ext (norm_eq_zero.mp ?_) v)
    rw [norm_first_coord, v]; simp [collapsedRadius, max_eq_left (sub_nonpos.mpr k)]
  intro b
  have v : x.val.2 = 0 := congrArg (fun y : B => y.val.2) b
  refine ⟨?_, v⟩
  have c := norm_first_coord h d x; rw [b, v] at c; by_contra! k
  simp [collapsedRadius, center, max_eq_right (sub_nonneg.mpr k.le), div_eq_zero_iff, (sub_pos.mpr d).ne', eq_comm (a := (0 : ℝ)), (sub_pos.mpr k).ne'] at c

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem collapses_centralDisk : CollapsesExactly (centralDisk (E := E) (F := F) r)
    (collapseMap h d) := by
  refine ⟨crush_cont h d, surj h d, fun x y => ?_⟩; constructor
  · intro t
    have s : x.val.2 = y.val.2 := (show (collapseMap h d x).val.2 = (collapseMap h d y).val.2 from congrArg (fun y : B => y.val.2) t)
    have a := (le_max_right ‖x.val.1‖ _).trans (ball_bound x)
    by_cases g : x ∈ centralDisk r
    · exact Or.inr ⟨g, (mem_centerFiber h d y).2 (t.symm.trans ((mem_centerFiber h d x).1 g))⟩
    -- same radius and roll >0
    have V : collapsedRadius r ‖x.val.2‖ ‖x.val.1‖ = collapsedRadius r ‖x.val.2‖ ‖y.val.1‖ := by rw [←norm_first_coord h d, s, t, norm_first_coord h d]
    have v : ‖x.val.1‖ = ‖y.val.1‖ := by
      by_cases x0 : x.val.2 = 0
      · have g1 : y ∉ centralDisk r := fun k => g ((mem_centerFiber h d x).2 (t.trans ((mem_centerFiber h d y).1 k)))
        rw [x0, norm_zero] at V; apply PluggedTorus.injective_off_center d _ _ V
        · exact le_of_not_ge (fun t => g ⟨t, x0⟩)
        exact le_of_not_ge (fun t => g1 ⟨t, s.symm.trans x0⟩)
      exact (strictMono_radius d _ (norm_pos_iff.mpr x0) a).injective V
    refine Or.inl (Subtype.ext (Prod.ext ?_ s))
    have H : radialScale r ‖x.val.2‖ ‖x.val.1‖ ≠ 0 := by
      by_cases u : x.val.2 = 0
      · have b : r<‖x.val.1‖ := lt_of_not_ge fun v => g ⟨v, u⟩
        rw [radialScale, u, norm_zero, max_eq_right b.le, max_eq_right (sub_nonneg.mpr b.le)]
        simp only [zero_add, sub_zero, one_mul]; exact (div_pos (div_pos (sub_pos.mpr b) (sub_pos.mpr d)) (h.trans b)).ne'
      have q := norm_pos_iff.mpr u; unfold radialScale; positivity
    apply smul_right_injective E H
    convert! congrArg (fun y : B => y.val.1) t using 1
    change _ = radialScale r _ _ • _; rw [s, v]
  rintro (rfl|u); rfl; rw [(mem_centerFiber h d _).1 u.1, (mem_centerFiber h d _).1 u.2]
omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem norm_le (x : B) : ‖(collapseMap h d x).val‖ ≤ ‖x.val‖ := by
  simp_rw [Prod.norm_def]; refine max_le_max ?_ le_rfl
  rw [norm_first_coord]
  have v : ‖x.val.2‖ ≤ 1 := (le_max_right ..).trans (ball_bound x)
  have u : ‖x.val.1‖ ≤ 1 := (le_max_left ..).trans (ball_bound x)
  unfold collapsedRadius
  calc
    _ ≤ ‖x.val.2‖*‖x.val.1‖ + (1-‖x.val.2‖)*‖x.val.1‖ := by
      gcongr; apply (div_le_iff₀ (sub_pos.mpr d)).mpr; refine max_le ?_ ?_
      · positivity
      nlinarith
    _ = _ := by ring

omit h d
/-- Variations on the plugged torus. Require cylindrical downward closure in the annular
profile, not constancy around the core circle. -/
structure Profile (A : Set B) (r : ℝ) : Prop where
  compact : IsCompact A
  avoids_rim : A ⊆ rimᶜ
  contains_centralDisk (x : B) : ‖x.val.1‖ ≤ r → x.val.2 = 0 → x ∈ A
  radius_bound (x : B) : x ∈ A → x.val.2 ≠ 0 → r ≤ ‖x.val.1‖
  radial_closure (x y : B) (b t : I) : x ∈ A → r ≤‖y.val.1‖ → y.val.1 = t.val • x.val.1 →
    y.val.2 = b.val • x.val.2 → y ∈ A

namespace Profile
variable {A : Set (Ball (E × F))} (p : Profile A r)
include h d

theorem radius_scaling_bound (x : ℝ) (m : r ≤ x) {k b : ℝ} (_u : 0 ≤ k) (w : k ≤ 1) (_t : 0 ≤ b) :
    k * collapsedRadius r b x ≤ collapsedRadius r (k*b) x := by
  unfold collapsedRadius; rw [max_eq_right (sub_nonneg.mpr m)]
  let a := (x-r)/(1-r); have i : 0 ≤ a := by unfold a; positivity
  change k*(b*x+(1-b)*a) ≤ _
  change _ ≤ _ + (1-k*b)*a; nlinarith

include p
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma radiallyClosed_image : RadiallyClosed (collapseMap h d '' A) := by
  have H : (center : B) ∈ centralDisk r := ⟨by simpa [center] using h.le, rfl⟩
  have D : center ∈ collapseMap h d '' A := ⟨center, p.contains_centralDisk _ H.1 H.2, (mem_centerFiber h d _).1 H⟩
  refine ⟨p.compact.image (crush_cont h d), D, ?_⟩
  intro x y t a e; obtain ⟨u, m, rfl⟩ := a
  rcases eq_or_ne (collapseMap h d u) center with v|v
  · rw [v] at e; rw [← (show center = y from Subtype.ext (by simpa [center] using e))]; exact D
  rcases eq_or_ne t.val 0 with v0|v0
  · rw [v0, zero_smul] at e; exact (show center = y from Subtype.ext e) ▸ D
  have F := congrArg Prod.fst e; have G := congrArg Prod.snd e
  change t.val • u.val.2 = y.val.2 at G
  have L : ‖y.val.2‖ = t.val*‖u.val.2‖ := (congrArg Norm.norm G.symm).trans (norm_smul_of_nonneg t.prop.1 _)
  have R : ‖y.val.1‖ = t.val*collapsedRadius r ‖u.val.2‖ ‖u.val.1‖ := by
    rw [← show t.val • (collapseMap h d u).val.1 = y.val.1 from F, norm_smul_of_nonneg t.prop.1, norm_first_coord]
  have o := (le_max_right ‖u.val.1‖ _).trans (ball_bound u)
  have Y : r ≤‖u.val.1‖ := by
    by_contra a
    apply v; apply (mem_centerFiber h d u).1
    refine ⟨le_of_not_ge a, Classical.byContradiction (fun w => a (p.radius_bound u m w))⟩
  have k : 0<t.val := lt_of_le_of_ne t.prop.1 (Ne.symm v0)
  have l : ‖y.val.1‖ ∈ Icc (collapsedRadius r ‖y.val.2‖ r) (collapsedRadius r ‖y.val.2‖ ‖u.val.1‖) := by
    rw [R, L]; refine ⟨?_, radius_scaling_bound h d _ Y t.prop.1 t.prop.2 (norm_nonneg _)⟩
    have H := mul_le_mul_of_nonneg_left ((monotone_radius d (norm_nonneg _) o) Y) t.prop.1
    refine le_trans (le_of_eq ?_) H; unfold collapsedRadius; simp; ring
  by_cases g : y.val.1 = 0
  · exfalso
    by_cases b : y.val.2 = 0
    · have d0 : y = center := Subtype.ext (Prod.ext g b)
      rw [d0] at e; exact v (Subtype.ext ((smul_eq_zero.mp e).resolve_left v0))
    have a := norm_pos_iff.mpr b; have c := l.1; rw [g, norm_zero, collapsedRadius] at c
    simp only [sub_self, le_refl, max_eq_left, zero_div, mul_zero, add_zero] at c
    exact not_le_of_gt (mul_pos a h) c
  obtain ⟨s, w, e⟩ := intermediate_value_Icc Y
    (show ContinuousOn (collapsedRadius r ‖y.val.2‖) _ from (show Continuous _ from by unfold collapsedRadius; fun_prop).continuousOn) l
  obtain ⟨x, W, b, E, Z⟩ := from_range h d y s (h.trans_le w.1) ((w.2).trans ((le_max_left ..).trans (ball_bound u))) e g
  refine ⟨x, p.radial_closure u _ t ⟨s/‖u.val.1‖, div_nonneg (h.trans_le w.1).le (norm_nonneg _),
    (div_le_one (h.trans_le Y)).mpr w.2⟩ m (le_trans w.1 E.ge) ?_ (Z.trans G.symm), W⟩
  have i := h.trans_le Y
  let f := radialScale r ‖u.val.2‖ ‖u.val.1‖
  have v : x.val.1 = (s/‖y.val.1‖* (t.val*f)) • u.val.1 := by
    rw [b]; simp only [← smul_smul]; exact congrArg _ (Eq.symm (show t.val • (f • u.val.1) = _ from F))
  rw [v]; apply congrArg (fun (s : ℝ) => s • u.val.1)
  change _ = s/‖u.val.1‖
  apply mul_right_cancel₀ i.ne'
  rw [← norm_smul_of_nonneg (by have b : 0 ≤ f := scale_nonneg h d (norm_nonneg _) o; exact mul_nonneg (div_nonneg (h.trans_le w.1).le (norm_nonneg _)) (mul_nonneg k.le b)), ← v, E,
    div_mul_cancel₀ _ i.ne']

/-- Plugged solid torus with the given annular profile: squeezable in a ball. -/
theorem collapsible : Collapsible A := by
  have e : centralDisk r ⊆ A := fun x h => p.contains_centralDisk _ h.1 h.2
  have F : RadiallyClosed (centralDisk r : Set B) := ⟨((isClosed_le ((continuous_fst.comp continuous_subtype_val).norm)
    continuous_const).inter (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)).isCompact,
    ⟨by simpa [center] using h.le, rfl⟩, fun x y t v a => ?_⟩
  · apply Collapsible.layer e (collapses_centralDisk h d) (F.collapsible (e.trans p.avoids_rim)) ((p.radiallyClosed_image h d).collapsible ?_)
    rintro _ ⟨x, a, rfl⟩; exact (within_ball _).2 ((norm_le h d x).trans_lt ((within_ball _).1 (p.avoids_rim a)))
  change ‖y.val.1‖ ≤ r ∧ y.val.2 = 0
  rw [← (show t.val • x.val.1 = y.val.1 from congrArg Prod.fst a),← show t.val • x.val.2 = y.val.2 from congrArg Prod.snd a] -- unfold centre
  refine ⟨?_,?_⟩
  · rw [norm_smul_of_nonneg t.prop.1]; simpa using (mul_le_mul t.prop.2 v.1 (norm_nonneg _) zero_le_one)
  rw [v.2, smul_zero]
end Profile
end PluggedTorus
end
end GeometricTopology.Shrinking

end

end OAI
