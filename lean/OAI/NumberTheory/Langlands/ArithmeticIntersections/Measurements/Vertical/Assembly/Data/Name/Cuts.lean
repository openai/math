module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Project
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellSeparation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Cell projection system with product law and vertical halves
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] [Nontrivial N] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

variable {a : Apt N} {c e : Cell Plane} {b : ℝ} {l : Plane}

lemma Beam.sep (h : Beam a X (l,-b)) (hl : l ≠ 0)
    (sep : ∀ z ∈ c, b < ⟪l,z⟫) :
    project a c X = 0 := by
  have can : c.CanCut l b := by
    by_cases hc : c.IsCentral
    · have : b < 0 := by simpa using sep 0 hc
      exact Or.inl this.ne
    · exact Or.inr ⟨hl,hc⟩
  refine Supp.bot (((h.bound.pr a c).cut can hl ((h.bound.pass _ _).beam h)).mono ?_)
  intro z hz
  obtain ⟨hz,lt⟩ := Cell.mem_cut.mp hz
  exact (lt.asymm (sep _ hz)).elim

variable {ι : Type}

lemma beam_prod (l) (s : Finset ι) (x : ι → d.Name w t) (r : ι → ℝ)
    (h : ∀ i ∈ s, Beam a (x i) (l,-r i)) :
    Beam a (∏ i ∈ s, x i) (l,-∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, neg_zero, ← map_one (algebraMap (Cp p) _)]
    exact beam_scalar 1 le_rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma product_supp (a) (s : Finset ι) {π : ι → Cell Plane} {x : ι → d.Name w t}
    (hx : ∀ i ∈ s, Supp a (π i) (x i))
    (h : ∀ z : ι → Plane, (∀ i ∈ s, z i ∈ π i) → (∑ i ∈ s, z i) ∉ c) :
    project a c (∏ i ∈ s, x i) = 0 := by
  by_cases hc : c = ⊥
  · rw [hc, project_bot]
  by_cases all : ∀ i ∈ s, π i ≠ ⊥
  · obtain ⟨l,r,hl,hr,sep⟩ := Cell.separate_sum all hc h
    refine Beam.sep (beam_prod l s x r (fun i hi => ?_)) hl sep
    exact (hx i hi).beam (fun z hz => by simpa [eval] using (hr i hi z hz).le)
  push Not at all
  obtain ⟨i,hi,bot⟩ := all
  rw [Finset.prod_eq_zero hi (Supp.bot (bot ▸ hx i hi)), map_zero]

lemma limits_prod (s : Finset ι) {seq : ι → ℕ → d.Name w t} {x : ι → d.Name w t}
    (h : ∀ i ∈ s, Limits (seq i) (x i)) :
    Limits (fun n => ∏ i ∈ s, seq i n) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact limits_const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

def cuts (a : Apt N) : CellCuts Plane (d.Name w t) where
  proj := project a
  proj_top := project_top a
  proj_bot := project_bot a
  proj_proj := project_project a
  sum_proj h x := h.sum_of_cut (fun c => project a c x) (project_bot a x)
    (fun _ _ _ _ can => project_cut a can x)
  prod_disjoint := by
    intro ι s π c x hx h
    have lim := limits_prod s (fun i _ => (limits_trunc (x i)).pr a (π i))
    rw [Finset.prod_congr rfl hx] at lim
    exact (lim.pr a c).eq (limits_const _) (Eventually.of_forall fun _ =>
      product_supp _ _ (fun _ _ => (trunc_bound _ _).pr _ _) h)

/-! ## Support reflection -/

/-- The same as `project` but in cuts notation. -/
lemma proj_eq (a c) : (cuts (w := w) (t := t) a).proj c = project a c := rfl

lemma on_iff : (cuts a).On c X ↔ project a c X = X := Iff.rfl

lemma Bound.on_iff (hx : Bound X) : (cuts a).On c X ↔ Supp a c X :=
  ⟨fun h => (Name.on_iff.mp h ▸ hx.pr a c), Supp.on⟩

lemma on_val (hx : d.Compact w x) (t a) (c : Cell Plane)
    (s : Finset Price) (hn : ∀ f ∈ s, f.1 ≠ 0)
    (hc : (c : Set Plane) = region s)
    (hgap : c.IsCentral ∨ (∃ f ∈ s, 0 < f.2)) :
    (cuts a).On c (val w t x) ↔ ∀ f ∈ s, d.Ray w a x f := by
  rw [(bound_val hx t).on_iff]
  constructor
  · intro h f hf
    refine (beam_val_iff (t := t) hx).mp (h.beam (fun z hz => ?_))
    exact ((hc ▸ hz : z ∈ region s) f hf).le
  · intro h
    exact ⟨bound_val hx t, s, hc.symm, hn, fun f hf =>
      (beam_val_iff hx).mpr (h f hf), hgap⟩

/-! ## Half projections -/

lemma project_half (a l) (hb : b ≠ 0) (X : d.Name w t) :
    project a (Cell.halfCell l b hb) X +
    project a (Cell.halfCell (-l) (-b) (neg_ne_zero.mpr hb)) X = X := by
  have h : (⊤ : Cell Plane).CanCut l b := Or.inl hb
  have eq := project_cut a h X
  rwa [Cell.cut_eq_inf_halfCell h hb, Cell.cut_eq_inf_halfCell h.neg (neg_ne_zero.mpr hb),
    top_inf_eq, top_inf_eq, project_top] at eq

open Complex (I)

lemma Bound.low_pr (hx : Bound X) (a) (hb : b ≠ 0) :
    low hb X = project a (Cell.halfCell I b hb) X := by
  nth_rw 1 [← project_half a I hb X]
  have l := supp_half.mp (hx.pr a (Cell.halfCell I b hb))
  have r := supp_half.mp (hx.pr a (Cell.halfCell (-I) (-b) (neg_ne_zero.mpr hb)))
  rw [show (I,-b) = vert 1 (-b) by simp [vert]] at l
  rw [show (-I,- -b) = vert (-1) b by simp [vert]] at r
  rw [map_add, l.low_eq hb, r.low_eq_zero hb, add_zero]

lemma project_vert (a) (hb : b ≠ 0) (X : d.Name w t) :
    project a (Cell.halfCell I b hb) X = low hb X :=
  ((limits_trunc X).pr _ _).eq ((limits_trunc X).low_map hb)
    (Eventually.of_forall fun n => ((trunc_bound X n).low_pr _ hb).symm)

lemma on_right {r} (hx : d.Right w t x r b) (a) (hb : b ≠ 0) :
    (cuts a).On (Cell.halfCell I b hb) (val w t x) := by
  rw [on_iff, project_vert]
  exact (rep_val (hx t le_rfl).1).low_eq cost_refl hx.low hb

lemma on_left {r} (hx : d.Left w t x r b) (a) (hb : b ≠ 0) :
    (cuts a).On (Cell.halfCell (-I) (-b) (neg_ne_zero.mpr hb)) (val w t x) := by
  have eq := project_half a I hb (val w t x)
  have h := (rep_val (hx t le_rfl).1).low_eq_zero cost_refl hx.high hb
  rwa [project_vert, h, zero_add] at eq

open Model (band radius radius_pos)

lemma project_band (a) (n) (X : d.Name w t) :
    project a (band n) X = trunc n X := by
  have le : Cell.halfCell I (-radius n) (radius_neg_ne n) ≤
      Cell.halfCell I (radius n) (radius_pos n).ne' := fun z hz =>
    Cell.mem_halfCell.mpr ((Cell.mem_halfCell.mp hz).trans
      ((neg_neg_of_pos (radius_pos n)).trans (radius_pos n)))
  have eq := project_half a I (radius_neg_ne n) X
  simp only [neg_neg] at eq
  apply_fun project a (Cell.halfCell I (radius n) (radius_pos n).ne') at eq
  rw [map_add, project_project, inf_eq_right.mpr le, project_project,
    project_vert, project_vert] at eq
  exact eq_sub_iff_add_eq'.mpr eq

lemma project_trunc (a c n) (X : d.Name w t) :
    project a c (trunc n X) = trunc n (project a c X) := by
  rw [← project_band a, ← project_band a, project_project, project_project, inf_comm]

lemma on_trunc :
    (cuts a).On c X ↔ ∀ n, (cuts a).On c (trunc n X) := by
  simp only [on_iff]
  exact ⟨fun h n => by rw [project_trunc, h], fun h =>
    ((limits_trunc X).pr _ _).eq (limits_trunc X) (Eventually.of_forall h)⟩

lemma on_band (a c) (X : d.Name w t) :
    (cuts a).On c X ↔ ∀ n, (cuts a).On c ((cuts a).proj (band n) X) := by
  simp only [proj_eq, project_band]
  exact on_trunc

private def scale (r : ℝ) : RayStar N → RayStar N
  | .center => .center
  | .tip i u _ => RayStar.ray i (r*u)

omit [Nontrivial N] in
private lemma star_scale (a : Apt N) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    a.star (r*s) = scale r (a.star s) := by
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · rw [a.star_of_nonpos hs.le, a.star_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hs.le),
      RayStar.ray_of_pos a.neg (neg_pos.mpr hs), scale, mul_neg]
  · rw [mul_zero, Apt.star_zero]
    rfl
  · rw [a.star_of_nonneg hs.le, a.star_of_nonneg (mul_nonneg hr hs.le),
      RayStar.ray_of_pos _ hs, scale]

lemma Beam.overlap (h : Beam a X (l,b)) {a' : Apt N} {l'}
    (eq : a.site l = a'.site l') : Beam a' X (l',b) := by
  simp only [Apt.site, Prod.mk.injEq] at eq
  obtain ⟨s,g⟩ := exists_grade X
  refine ⟨vert t s, fun r hr => ?_⟩
  obtain ⟨u,c,x,xr,sec⟩ := (h.bound.vertical a g).along h hr
  refine ⟨u,c,x,xr,?_⟩
  simpa [Secured, Apt.site, vert, star_scale _ hr, eq.1, eq.2] using sec

lemma half_iff {a' : Apt N} {l'} {hb : b ≠ 0}
    (eq : a.site l = a'.site l') (X : d.Name w t) :
    (cuts a).On (Cell.halfCell l b hb) X ↔ (cuts a').On (Cell.halfCell l' b hb) X := by
  rw [on_trunc, on_trunc (a := a')]
  refine forall_congr' fun n => ?_
  rw [(trunc_bound X n).on_iff, (trunc_bound X n).on_iff, supp_half, supp_half]
  exact ⟨fun h => h.overlap eq, fun h => h.overlap eq.symm⟩

lemma secant {s} {Z : d.Name w s} (h : Rel Z X) (a) {r r'}
    (le : ∀ z ∈ c, r' ≤ r - (t-s) * z.im)
    (hx : Grade (project a c Z) r) :
    Grade (project a c X) r' := by
  have supp := h.bound.pr a c
  have g := supp.bound.vertical a hx
  refine Sec.grade (a := a) ((rel_project a c h).pass a _ (g.of_fence supp.fence ?_))
  intro z hz
  specialize le z hz
  simp [eval, vert]
  linarith

lemma rel_compactVert {s} {Z : d.Name w s} (hu : d.Free w u)
    (hx : X.Rep u x) (hz : Z.Rep u x) (a) (hc : c.CompactVert) :
    Rel (project a c X) (project a c Z) := by
  obtain ⟨r,hr⟩ := hc
  obtain ⟨n,hn⟩ := (tendsto_radius.eventually (eventually_gt_atTop r)).exists
  have le : c ≤ band n := by
    intro z hz
    obtain ⟨h,h'⟩ := abs_lt.mp ((hr z hz).trans_lt hn)
    simp [band]
    constructor <;> linarith
  have rel := rel_project a c (rel_trunc hu hx hz n)
  rwa [← project_band a, ← project_band a,
    project_of_le a le, project_of_le a le] at rel

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
