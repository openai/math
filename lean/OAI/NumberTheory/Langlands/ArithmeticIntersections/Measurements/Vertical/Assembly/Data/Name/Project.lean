module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Support

/-!
# Projections by cost limits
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

variable {a : Apt N} {c e : Cell Plane} {b ε : ℝ}

/-! ## On bounded elements, then limits -/

def small (a : Apt N) (c : Cell Plane) : d.Name w t → d.Name w t :=
  (exists_goodProj a c).choose

lemma good_small (a) (c) : GoodProj a ⊤ c (small (w := w) (t := t) a c) :=
  (exists_goodProj a c).choose_spec

lemma small_add (a c) (hx : Bound X) (hy : Bound Y) :
    small a c (X+Y) = small a c X + small a c Y :=
  (good_small a c).add (hx.top a) (hy.top a)

lemma small_sub (a c) (hx : Bound X) (hy : Bound Y) :
    small a c (X-Y) = small a c X - small a c Y := by
  rw [eq_sub_iff_add_eq, ← small_add _ _ (hx.sub hy) hy, sub_add_cancel]

lemma small_pass (a c) (hx : Bound X) :
    Pass a X (small a c X) :=
  (good_small a c).pass (hx.top a)

lemma small_off (hx : Supp a e X) (dis : Disjoint c e) :
    small a c X = 0 :=
  ((good_small a c).supp (hx.bound.top a)).disjoint
    (hx.pass (small_pass a c hx.bound)) dis

lemma small_map (a c) (h : w ≤ u) (hx : Bound X) :
    map h (small a c X) = small a c (map h X) := by
  apply hx.test a c
  · intro Y hy
    rw [(good_small _ _).eq hy, (good_small _ _).eq (hy.extend h)]
  · intro _ dis Y hy
    rw [small_off hy dis, map_zero, small_off (hy.extend h) dis]
  · intro Y Z hy hz hY hZ
    rw [small_add _ _ hy hz, map_add, hY, hZ, map_add,
      small_add _ _ (hy.extend h) (hz.extend h)]

lemma Close.small_sub (a c) (h : Close ε b (X-Y)) (hx : Bound X) (hy : Bound Y) :
    Close ε b (small a c X - small a c Y) := by
  rw [← Name.small_sub a c hx hy]
  refine h.transfer (fun _ k g => ?_)
  rw [small_map a c k (hx.sub hy)]
  have bound := (hx.sub hy).extend k
  exact (small_pass a c bound).grade bound g

lemma small_limit (a c) (X : d.Name w t) :
    ∃ Y, Limits (fun n => small a c (trunc n X)) Y := by
  obtain ⟨b,g⟩ := exists_grade X
  refine CostCauchy.exists_limit ?_ (b := b) (Eventually.of_forall fun n =>
    (small_pass _ _ (trunc_bound _ _)).grade (trunc_bound _ _) (trunc_grade n g))
  intro ε he b'
  filter_upwards [(limits_trunc X).cauchy ε he b'] with i hi
  exact fun j hj => (hi j hj).small_sub _ _ (trunc_bound _ _) (trunc_bound _ _)

lemma small_limit_add (a c) (X Y : d.Name w t) :
    (small_limit a c (X+Y)).choose =
      (small_limit a c X).choose + (small_limit a c Y).choose := by
  refine (small_limit _ _ _).choose_spec.eq
    ((small_limit _ _ _).choose_spec.add (small_limit _ _ _).choose_spec) ?_
  filter_upwards with n
  rw [map_add, small_add _ _ (trunc_bound _ _) (trunc_bound _ _)]

def project (a : Apt N) (c : Cell Plane) : d.Name w t →+ d.Name w t where
  toFun X := (small_limit a c X).choose
  map_add' := small_limit_add a c
  map_zero' := by simpa using small_limit_add a c (0 : d.Name w t) 0

lemma limits_project (a c) (X : d.Name w t) :
    Limits (fun n => small a c (trunc n X)) (project a c X) :=
  (small_limit a c X).choose_spec

lemma Bound.project_eq (hx : Bound X) (a c) :
    project a c X = small a c X := by
  refine (limits_project _ _ _).unique fun ε he b => ?_
  filter_upwards [limits_trunc X ε he b] with n hn
  exact hn.small_sub _ _ (trunc_bound _ _) hx

lemma project_grade (a c) (g : Grade X b) : Grade (project a c X) b :=
  (limits_project a c X).grade (Eventually.of_forall fun n =>
    (small_pass _ _ (trunc_bound _ _)).grade (trunc_bound _ _) (trunc_grade n g))

lemma map_project (h : w ≤ u) (a c) (X : d.Name w t) :
    map h (project a c X) = project a c (map h X) := by
  refine ((limits_project _ _ _).extend h).eq (limits_project _ _ _) ?_
  filter_upwards with n
  rw [small_map a c h (trunc_bound _ _), map_trunc]

lemma Close.project_map (h : Close ε b X) (a c) :
    Close ε b (project a c X) := by
  refine h.transfer (fun _ k g => ?_)
  rw [map_project]
  exact project_grade _ _ g

lemma Limits.pr {seq} (h : Limits seq X) (a c) :
    Limits (fun n => project a c (seq n)) (project a c X) := by
  intro ε he b
  filter_upwards [h ε he b] with n hn
  rw [← map_sub]
  exact hn.project_map _ _

lemma Bound.pass (hx : Bound X) (a c) : Pass a X (project a c X) := by
  rw [hx.project_eq]
  exact small_pass a c hx

lemma Sec.project_sec {f} (h : Sec a X f) (c) : Sec a (project a c X) f :=
  h.bound.pass a c _ h

lemma Bound.pr (hx : Bound X) (a c) : Supp a c (project a c X) := by
  rw [hx.project_eq]
  exact (good_small a c).supp (hx.top a)

lemma Supp.pr (hx : Supp a c X) (e) : Supp a c (project a e X) :=
  hx.pass (hx.bound.pass a e)

lemma Supp.on (hx : Supp a c X) : project a c X = X := by
  rw [hx.bound.project_eq, (good_small _ _).eq hx]

lemma Supp.off (hx : Supp a c X) (dis : Disjoint e c) : project a e X = 0 := by
  rw [hx.bound.project_eq, small_off hx dis]

lemma project_top (a) (X : d.Name w t) : project a ⊤ X = X :=
  ((limits_trunc X).pr _ _).eq (limits_trunc X) (Eventually.of_forall fun n =>
    ((trunc_bound X n).top a).on)

lemma project_bot (a) (X : d.Name w t) : project a ⊥ X = 0 :=
  ((limits_trunc X).pr _ _).eq (limits_const _) (Eventually.of_forall fun n =>
    ((trunc_bound X n).pr a ⊥).bot)

lemma Bound.smul_pr (hx : Bound X) (a c) (r : Cp p) :
    project a c (r • X) = r • project a c X := by
  apply hx.test a c
  · intro Y hy
    rw [(hy.smul r).on, hy.on]
  · intro _ dis Y hy
    rw [(hy.smul r).off dis, hy.off dis, smul_zero]
  · intro Y Z _ _ h k
    rw [map_add, smul_add, smul_add, map_add, h, k]

lemma project_smul (a c) (r : Cp p) (X : d.Name w t) :
    project a c (r • X) = r • project a c X :=
  (((limits_trunc X).smul r).pr _ _).eq (((limits_trunc X).pr _ _).smul r)
    (Eventually.of_forall fun n => (trunc_bound X n).smul_pr _ _ _)

lemma Bound.inf_pr (hx : Bound X) (a c e) :
    project a c (project a e X) = project a (c ⊓ e) X := by
  apply hx.test a (c ⊓ e)
  · intro Y hy
    rw [(hy.mono inf_le_right).on, (hy.mono inf_le_left).on, hy.on]
  · intro _ dis Y hy
    rw [hy.off dis]
    have h := hy.bound.pr a e
    exact ((h.bound.pr a c).inf (h.pr c)).disjoint ((hy.pr e).pr c) dis
  · intro Y Z _ _ h k
    rw [map_add, map_add, h, k, map_add]

lemma project_project (a c e) (X : d.Name w t) :
    project a c (project a e X) = project a (c ⊓ e) X :=
  (((limits_trunc X).pr a e).pr a c).eq ((limits_trunc X).pr _ _)
    (Eventually.of_forall fun n => (trunc_bound X n).inf_pr _ _ _)

lemma project_of_le (a) (h : c ≤ e) (X : d.Name w t) :
    project a c (project a e X) = project a c X := by
  rw [project_project, inf_eq_left.mpr h]

lemma Bound.cut_pr (hx : Bound X) (a) {l} (h : c.CanCut l b) :
    project a (c.cut l b h) X + project a (c.cut (-l) (-b) h.neg) X = project a c X := by
  obtain ⟨Y,Z,E,y,z,-⟩ := (hx.pr a c).split h
  have dis := Cell.disjoint_cut h
  rw [← project_of_le a (Cell.cut_le h), ← project_of_le a (Cell.cut_le h.neg), E,
    map_add, map_add, y.on, z.off dis, y.off dis.symm, z.on, add_zero, zero_add]

lemma project_cut (a) {l} (h : c.CanCut l b) (X : d.Name w t) :
    project a (c.cut l b h) X + project a (c.cut (-l) (-b) h.neg) X = project a c X :=
  (((limits_trunc X).pr _ _).add ((limits_trunc X).pr _ _)).eq ((limits_trunc X).pr _ _)
    (Eventually.of_forall fun n => (trunc_bound X n).cut_pr _ h)

lemma rel_project (a c) {s} {Z : d.Name w s} (h : Rel X Z) :
    Rel (project a c X) (project a c Z) := by
  suffices ∀ Z : d.Name w s, Rel X Z → Rel (project a c X) (project a c Z) from this Z h
  apply h.bound.test a c
  · intro Y hy Z r
    rw [hy.on, (hy.pass (r.pass a)).on]
    exact r
  · intro _ dis Y hy Z r
    rw [hy.off dis, (hy.pass (r.pass a)).off dis]
    exact rel_zero
  · intro R S hr hs hR hS Z r
    obtain ⟨R',h⟩ := hr.rel s
    obtain ⟨S',k⟩ := hs.rel s
    rw [r.unique (h.add k), map_add, map_add]
    exact (hR _ h).add (hS _ k)

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
