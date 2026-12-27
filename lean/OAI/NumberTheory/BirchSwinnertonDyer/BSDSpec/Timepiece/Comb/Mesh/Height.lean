module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Pinch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Net.Slopes
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mix

/-!
# Grading by heights
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Filter Topology
open scoped Classical
variable {C D : Type*} [Category* C] [Abelian C] [Length C]
  [Category* D] [Abelian D] [Length D]
  {X : C} {Y : D} {I : Type}
open BSD.P3.Radial Function Keys

variable [Fintype I] (g : Loupe X Y) (d : Geometry I X)

@[expose] def Loupe.geo : Geometry I Y where
  c := d.c
  pos := d.pos
  cut s := LM.mapRing (param g.lim) (d.cut s)
  cut_top := by simp
  cut_compl s := by rw [d.cut_compl, map_sub, map_one]
  cut_inf s t := by rw [d.cut_inf, map_mul]
  cut_cell m := by simp
  mass s m := by
    rw [LM.entry_mapRing, g.len_eq]
    exact (g.rank_param _).trans (d.mass s m)

@[expose] def gates (z : Key → Zone I) : Keys I (End X) where
  cut a := d.cut (z a)
  diag _ := d.cut_diagonal _
  idem _ := d.cut_idem _
  comm _ _ := d.commute _ _

lemma grade_cut (z : Key → Zone I) (s) :
    (gates d z).grade g.lim (d.cut s) = (g.geo d).cut s :=
  grade_fixed _ _ (fun _ => d.commute ..)

lemma grade_comm (z : Key → Zone I) {x s}
    (h : (gates d z).Up x) (c : Commute x (d.cut s)) :
    Commute ((gates d z).grade g.lim x) ((g.geo d).cut s) := by
  have r : (gates d z).Up (d.cut s) := by
    intro a; change Triangular (d.cut (z a)) _
    rw [Triangular, ← d.cut_inf, ← d.cut_compl, ← d.cut_inf, inf_comm s, ← inf_assoc]
    simp
  rw [Commute, SemiconjBy, ← grade_cut g d z, ← grade_mul _ _ h r, ← grade_mul _ _ r h, c.eq]

lemma grade_level (z : Key → Zone I) {x f}
    (h : (gates d z).Up x) (c : d.Level x f) :
    (g.geo d).Level ((gates d z).grade g.lim x) f :=
  fun t => grade_comm g d z h (c t)

lemma level_keys (z : Key → Zone I) {x f}
    (h : (gates d z).Up x) (all : ∀ t, ∃ a, z a = high f t) :
    (g.geo d).Level ((gates d z).grade g.lim x) f := by
  intro t
  obtain ⟨a,e⟩ := all t
  rw [← e]
  exact (grade_commute _ _ g.sat h a).symm

@[expose] def full :=
  gates d fun k => high total k.2

lemma tri_of_raises {x f} (h : d.Raises x f 0) (t) :
    Triangular (d.cut (high f t)) x := by
  have e := h t
  rw [add_zero] at e
  rw [Triangular, sub_mul, one_mul, e, sub_self]

lemma full_up {x} (h : d.Raises x total 0) :
    (full d).Up x :=
  fun _ => tri_of_raises d h _

lemma full_level {x} (h : (full d).Up x) :
    (g.geo d).Level ((full d).grade g.lim x) total :=
  level_keys _ _ _ h (fun t => ⟨(false,t), rfl⟩)

lemma boxRank_full {x} (h : (full d).Up x) (s t) :
    ((full d).grade g.lim x).boxRank s t ≤ x.boxRank s t :=
  let b : Stencil I Unit s t := ⟨Subtype.val,Subtype.val,fun _ _ => ()⟩
  b.grade_le g (full d) (x := fun _ => x) (fun _ => h)

lemma match_height (z : Key → Zone I)
    (f : Form I)
    (two : ∀ k, ∃ t, z k = high f t ∨ z k = high (total - f) t)
    (all : ∀ t, ∃ k, z k = high f t)
    {x} (rt : d.Raises x total 0) (c : d.Level x (total - f)) :
    (full d).Match g (gates d z) x := by
  have rf := c.raises_iff.mpr rt
  have rf' : (gates d z).Up x := by
    intro k
    change Triangular (d.cut (z k)) x
    obtain ⟨t,e | e⟩ := two k
    · rw [e]
      exact tri_of_raises d rf t
    · rw [e]
      exact tri_of_raises d c.raises t
  refine ⟨⟨full_up d rt, ?_⟩, ⟨rf', ?_⟩⟩
  · have ct := grade_level g d _ (full_up d rt) c
    have lf := ct.level_iff.mpr (full_level _ _ (full_up d rt))
    intro k
    change Commute ((g.geo d).cut (z k)) _
    obtain ⟨t,e | e⟩ := two k
    · rw [e]; exact (lf t).symm
    · rw [e]; exact (ct t).symm
  · have cs := grade_level g d z rf' c
    have lt := cs.level_iff.mp (level_keys g d z rf' all)
    exact fun k => (lt k.2).symm

end BSDSpec.Timepiece.Comb.Mesh

/-!
# Grading nets
-/

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Function Keys
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  {D : Type*} [Category* D] [Abelian D] [Length D]
  {X : C} {Y : D} {I : Type}

private lemma tap_stable (p x : End X) (hp : p*p=p) (h : Triangular p x) :
    stableRank (tap p x) = stableRank x := by
  have e : p*x*p = x*p := (mul_assoc ..).trans h.hi
  simpa only [tap, e, h.lo] using stableRank_pinch p x hp e

private lemma pinch_stable {k : Keys I (End X)} {x} (h : k.Up x) (l i) :
    stableRank ((k.pinch l x).entry i i) = stableRank (x.entry i i) := by
  induction l with
  | nil => rw [nil]
  | cons a l ih =>
    rw [cons, tap_entry (k.diag _)]
    refine (tap_stable _ _ ?_ (tri_entry (k.diag _) (k.up h l a) i i)).trans ih
    rw [← (k.diag _).mul_entry, k.idem]

variable (g : Loupe X Y)

lemma stable_le_grade {k : Keys I (End X)} {x} (h : k.Up x) (i) :
    stableRank (x.entry i i) ≤ stableRank ((k.grade g.lim x).entry i i) := by
  refine le_stableRank fun n => ?_
  rw [entry_grade, ← map_pow]
  refine ge_of_tendsto' (g.rank _) fun l => ?_
  rw [← pinch_stable h l]
  exact stableRank_le_rk_pow _ n

variable [Fintype I] (N : Net I X)

private def w (e r a) := (full N.toGeometry).grade g.lim (N.wr e r a)

private lemma equiv (t) :
    Term.eval (g.geo N.toGeometry).cut (w g N) t =
      (full N.toGeometry).grade g.lim (N.eval t) := by
  induction t with
  | negOne => simp only [map_neg, map_one, grade_neg, grade_one]
  | cut => rw [Term.eval_cut, Net.eval_cut, full, grade_cut]
  | wr => rw [Term.eval_wr, Net.eval_wr]; rfl
  | add _ _ h k => rw [map_add, map_add, grade_add, h, k]
  | mul _ _ h k =>
    rw [map_mul, map_mul, grade_mul, h, k] <;> exact full_up _ (N.filtered_eval _)

def gradedNet : Net I Y :=
  Net.build.{v,u} (g.geo N.toGeometry) (w g N)
    (fun _ _ h => by rw [equiv, equiv, h.eval N])

lemma gr_sizes : (gradedNet g N).c = N.c := by rfl

lemma gr_eval (t) :
    (gradedNet g N).eval t = (full N.toGeometry).grade g.lim (N.eval t) :=
  equiv g N t

lemma gr_graded : (gradedNet g N).Graded :=
  fun e r a => full_level g _ (full_up _ (N.filtered e r a))

lemma gr_trans (r) (h : N.Transitive r) : (gradedNet g N).Transitive r := by
  have transfer (t s : Term I) (h : N.eval t = N.eval s) :
      (gradedNet g N).eval t = (gradedNet g N).eval s := by rw [gr_eval, gr_eval, h]
  intro e f k path a b c
  have key := transfer (.wr f r b * .wr e r a * .wr k r c) (.wr f r b * .wr e r a)
  simp only [map_mul, Net.eval_wr] at key
  exact key (h path a b c)

lemma gr_box (t s u) :
    ((gradedNet g N).eval t).boxRank s u ≤ (N.eval t).boxRank s u := by
  rw [gr_eval]
  exact boxRank_full _ _ (full_up _ (N.filtered_eval _)) s u

lemma gr_stable (t m) :
    stableRank ((N.eval t).entry m m) ≤ stableRank (((gradedNet g N).eval t).entry m m) := by
  rw [gr_eval]
  exact stable_le_grade _ (full_up _ (N.filtered_eval _)) m

variable {J : Type} [Fintype J]

/-- Active height for a local term. -/
@[expose] def active (e : J ↪ I) := total.comp (restrict e)

/-- An alternative grading uses the active-height thresholds and possibly also
spectator-height thresholds. -/
structure Separate (e : J ↪ I) (z : Key → Zone I) : Prop where
  cuts (k) : ∃ t, z k = high (active e) t ∨ z k = high (total - active e) t
  all (t) : ∃ k, z k = high (active e) t

private lemma coeff_spectator (e : J ↪ I) (j) :
    coeff (total - active e) (e j) = 0 := by
  classical
  rw [coeff_sub, coeff_total, coeff]
  simp [active, total_apply, Pi.single_apply]

private lemma spectator (e : J ↪ I) (t : Term J) :
    N.Level (N.eval (Term.onAxes e t)) (total - active e) := N.level_eval_onAxes (coeff_spectator e) t

lemma match_axes {e : J ↪ I} {z} (h : Separate e z) (t : Term J) :
    (full N.toGeometry).Match g (gates N.toGeometry z) (N.eval (Term.onAxes e t)) :=
  match_height g N.toGeometry z (active e)
    h.cuts h.all (N.filtered_eval _) (spectator N e t)

/-- A local term after finite separate pinching is again a local term. -/
lemma pinch_axes {e : J ↪ I} {z} (h : Separate e z) (t : Term J) (l) :
    ∃ s, (gates N.toGeometry z).pinch l (N.eval (Term.onAxes e t)) = N.eval (Term.onAxes e s) := by
  induction l with
  | nil => exact ⟨t, by rw [nil]⟩
  | cons k l ih =>
    obtain ⟨s,ih⟩ := ih
    simp only [cons, ih]
    change ∃ u, tap (N.cut (z k)) _ = _
    obtain ⟨a,ha|ha⟩ := h.cuts k
    · let p := Term.cut (high (total (ι := J)) a)
      exact ⟨tap p s, by simp [ha, tap, p, pull_high, active]⟩
    · exact ⟨s, by rw [ha]; exact tap_fixed (spectator N e s a).symm⟩

private lemma axes_zero (e : J ↪ I) (t : Term J)
    (scale : ℝ → ℝ) (h : Surjective scale) :
    (gradedNet g N).eval (Term.onAxes e t) = 0 ↔
    (gates N.toGeometry (fun k => high (active e) (scale k.2))).grade g.lim
      (N.eval (Term.onAxes e t)) = 0 := by
  rw [gr_eval]
  refine grade_zero_iff (fun _ _ => N.commute ..) (match_axes g N ⟨fun _ => ⟨_,.inl rfl⟩, ?_⟩ t)
  intro a
  obtain ⟨b,rfl⟩ := h a
  exact ⟨(false,b),rfl⟩

/-- Local vanishing tests agree after grading even across two nets as soon as
the operators agree before grading, and active cuts match at corresponding thresholds. -/
lemma rescale (N' : Net I X) (e : J ↪ I) {d : ℝ} (ne : d ≠ 0)
    (cuts : ∀ a, N.cut (high (active e) a) = N'.cut (high (active e) (d*a)))
    (t s : Term J) (h : N.eval (Term.onAxes e t) = N'.eval (Term.onAxes e s)) :
    (gradedNet g N).eval (Term.onAxes e t) = 0 ↔
    (gradedNet g N').eval (Term.onAxes e s) = 0 := by
  have key : gates N.toGeometry (fun k => high (active e) (id k.2)) =
      gates N'.toGeometry (fun k => high (active e) (d*k.2)) := by
    unfold gates
    congr 1
    exact funext fun k => cuts _
  rw [axes_zero g N e _ id surjective_id,
    axes_zero g N' e _ (d * ·) (fun a => ⟨a/d, by field_simp⟩), key, h]

end BSDSpec.Timepiece.Comb.Mesh

end OAI.NumberTheory.BirchSwinnertonDyer
