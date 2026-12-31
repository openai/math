module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Arrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tagging probes

The tag operation carries no arrows; at each label its tensor has one unit entry
at the prescribed tag. Thus it makes a local record in the sense of the paper,
or more generally a family of records with scores.

The arrow and tag operations suffice to build all probes (using pushforward,
multiplication and arbitrary joins). Specifically, to make the probe of a labeled
experiment, expand labels to include leg indices; take the arrow probe of its entries,
multiply by tags at those legs and retract by pushforward. The high-level API
is to use tag and arrow probes with expanded labels directly, so that probe
arithmetic does much of the work. For instance, `push_arrow` is addition
of terms, `tag_select` is a local selection, and `tag_le` is a tagging comparison
by local readability.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {A B A' B' : Ports C} {I J L M : Type}

open Classical in
/-- A single-entry array. -/
@[no_expose]
def spot {V : Type*} [Zero V] (i : I) (v : V) (j : I) := if i = j then v else 0

section
variable {V : Type*} [Zero V]

theorem spot_def [DecidableEq I] (i j : I) (v : V) : spot i v j = if i = j then v else 0 := by
  rw [spot]
  congr

@[simp] theorem spot_same (i : I) (v : V) : spot i v i = v := by simp [spot]

theorem spot_ne {i j : I} (h : i ≠ j) (v : V) : spot i v j = 0 := ite_eq_right h
end

theorem Runnable.spot {f} (h : Runnable good A B f) {F : Format (H × ℝ) I} {s}
    (hs : F.LocalSum s) (a : L → I) :
    Legal good A B F s (fun l => spot (a l) (f l)) where
  source := h.source
  target := h.target
  scores := hs
  runs l i := by
    by_cases he : a l = i
    · rw [← he, spot_same]
      exact h.runs l
    · rw [spot_ne he]
      exact .zero ..

namespace Scene

open Analysis.Langlands

variable [Zero H] (p : Scene C H good) [Finite L] [Finite M] [Finite I] [Finite J]
variable {F : Format (H × ℝ) I} {G : Format (H × ℝ) J} {s : I → ℝ} {t : J → ℝ}
variable {f : L → Mor A.obj B.obj}

/-- A (possibly scored, multileg) tag. -/
def tag (F : Format (H × ℝ) I) (s : I → ℝ) (a : L → I) : Probe p.data L :=
  p.token .one .one F s (fun l => spot (a l) (aid _))

theorem pull_tag (hs : F.LocalSum s) (a : L → I) (r : M → L) :
    (p.tag F s a).pull r = p.tag F s (fun m => a (r m)) :=
  p.pull_token ((Runnable.scalar ..).spot hs a) r

theorem tag_shift (hs : F.LocalSum s) (a : L → I) (c : ℝ) :
    p.tag F (fun i => s i + c) a = (p.tag F s a).shift c :=
  p.token_shift ((Runnable.scalar ..).spot hs a) c

theorem arrow_tag (h : Runnable good A B f) (hs : F.LocalSum s) (a : L → I) :
    p.arrow A B f * p.tag F s a = p.token A B F s (fun l => spot (a l) (f l)) := by
  rw [tag, p.arrow_token h ((Runnable.scalar ..).spot hs a)]
  rw [← p.token_rewire (h.spot hs a) (.runit A) (.symm (.runit B))]
  congr 1
  funext l i
  change _ = (tRUnit _).hom ≫ₐ _ ≫ₐ (tRUnit _).inv
  by_cases he : a l = i
  · rw [← he, spot_same, spot_same, ← Mor.seq_assoc, ← tRUnit_nat]
    simp
  · simp [spot_ne he]

theorem token_tag {g} (h : Legal good A B F s g) (ht : G.LocalSum t) (b : L → J) :
    p.token A B F s g * p.tag G t b =
      p.token A B (F.prod G) (fun i => s i.1 + t i.2)
        (fun l i => spot (b l) (g l i.1) i.2) := by
  rw [tag, ← p.token_tensor h ((Runnable.scalar ..).spot ht b)]
  refine p.token_align (h.tensor ((Runnable.scalar ..).spot ht b))
    (.runit A) (.runit B) (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) ?_
  intro l i
  rw [Equiv.refl_apply]
  by_cases he : b l = i.2
  · rw [← he, spot_same, spot_same]; exact tRUnit_nat _
  · simp [spot_ne he]

theorem tag_mul (hs : F.LocalSum s) (ht : G.LocalSum t) (a : L → I) (b : L → J) :
    p.tag F s a * p.tag G t b =
      p.tag (F.prod G) (fun i => s i.1 + t i.2) (fun l => (a l, b l)) := by
  classical
  rw [tag, p.token_tag ((Runnable.scalar ..).spot hs a) ht, tag]
  congr 1
  funext l i
  rcases i with ⟨i, j⟩
  by_cases h : b l = j <;> simp [spot_def, h]

theorem price_arrow_tag (h : Runnable good A B f) (hs : F.LocalSum s) (a : L → I) :
    (p.arrow A B f * p.tag F s a).price = wExtend (p.val A B F s (gather a f)) := by
  classical
  rw [p.arrow_tag h hs, p.price_token (h.spot hs a)]
  congr 2
  ext i
  simp only [gather_finsum, spot_def]

theorem price_arrow_tag_id {f : I → Mor A.obj B.obj} (h : Runnable good A B f)
    (hs : F.LocalSum s) :
    (p.arrow A B f * p.tag F s id).price = wExtend (p.val A B F s f) := by
  rw [p.price_arrow_tag h hs]
  congr 2
  funext i
  exact gather_single i rfl (fun _ e ne => (ne e).elim)

theorem price_tag_id (hs : F.LocalSum s) :
    (p.tag F s id).price = wExtend (p.val .one .one F s (fun _ => aid _)) := by
  simpa using p.price_arrow_tag_id (Runnable.scalar _ (fun _ => aid _)) hs

theorem tag_one : p.tag .triv 0 (fun _ : L => ()) = 1 := by
  rw [tag, ← p.token_one]
  congr 1
  funext l i
  exact spot_same _ _

/-- Tag comparison. The tag `b` can locally be computed from the tag `a`, and
has per-label scores no higher. -/
theorem tag_le (hs : F.LocalSum s) (ht : G.LocalSum t) {a : L → I} {b : L → J}
    (h : ∀ x l l', F.eqAt x (a l) (a l') → G.eqAt x (b l) (b l'))
    (score : ∀ l, t (b l) ≤ s (a l)) :
    p.tag G t b ≤ p.tag F s a := by
  classical
  let r (i) := if hi : i ∈ Set.range a then some (b hi.choose) else none
  have hr (l) : r (a l) = some (b l) := by
    have hi := Set.mem_range_self (f := a) l
    rw [show r _ = _ from dite_eq_left hi]
    congr 1
    exact G.sep fun x => h x _ _ (by rw [hi.choose_spec])
  let v (l) := spot (a l) (aid (tUnit C))
  have live (l i) (hi : v l i ≠ 0) : a l = i := by
    by_contra hn; exact hi (spot_ne hn _)
  have eq (l) : eraseSum r (v l) = spot (b l) (aid _) := by
    funext j
    by_cases hj : b l = j
    · subst j
      rw [eraseSum_eq_single (a l) (hr _) (fun i _ ne => spot_ne (Ne.symm ne) _)]
      simp
    · rw [spot_ne hj]
      refine eraseSum_zero fun i e => spot_ne (fun ei => hj ?_) _
      exact Option.some.inj ((hr l).symm.trans ((congrArg r ei).trans e))
  rw [tag, tag, ← funext eq]
  refine p.token_erase ((Runnable.scalar ..).spot hs a) r ?_ ht ?_
  · constructor
    · rintro i ⟨l, hi⟩ e
      rw [← live l i hi, hr] at e
      cases e
    · rintro i i' ⟨l, hi⟩ ⟨l', hi'⟩ j j'
      rw [← live l i hi, ← live l' i' hi', hr, hr]
      rintro ⟨⟩ ⟨⟩
      exact fun x => h x l l'
  · intro l i hi j
    rw [← live l i hi, hr]
    rintro ⟨⟩
    exact score l

theorem tag_eq (hs : F.LocalSum s) (ht : G.LocalSum t) {a : L → I} {b : L → J}
    (h : ∀ x l l', F.eqAt x (a l) (a l') ↔ G.eqAt x (b l) (b l'))
    (score : ∀ l, s (a l) = t (b l)) :
    p.tag F s a = p.tag G t b :=
  le_antisymm (p.tag_le ht hs (fun x l l' => (h x l l').mpr) (fun l => (score l).le))
    (p.tag_le hs ht (fun x l l' => (h x l l').mp) (fun l => (score l).ge))

theorem tag_const (hs : F.LocalSum s) (i : I) :
    p.tag F s (fun _ : L => i) = Probe.scalar (s i) := by
  rw [← one_mul (Probe.scalar (s i) : Probe p.data L), ← Probe.shift_eq, ← p.tag_one,
      ← p.tag_shift (s := 0) (.const 0)]
  exact p.tag_eq hs (.const _) (by simp) (fun _ => (zero_add _).symm)

theorem point_tag (hs : F.LocalSum s) (a : L → I) (l) :
    (p.tag F s a).point l = s (a l) := by
  rw [Probe.point_eq, p.pull_tag hs, p.tag_const hs, Probe.price_unit_scalar]

/-- Local tag selection can only lower price, robustly. -/
theorem tag_select (hs : F.LocalSum s) (a : L → I)
    {r : M → L} (inj : Function.Injective r)
    (h : ∀ l, l ∉ Set.range r → ∃ x, ∀ m, ¬F.eqAt x (a l) (a (r m))) :
    ((p.tag F s a).pull r).push r ≤ p.tag F s a := by
  classical
  let S := Set.range (a ∘ r)
  let d (i) := if i ∈ S then some i else none
  let v (l) := spot (a l) (aid (tUnit C))
  have mem m : a (r m) ∈ S := ⟨m, rfl⟩
  have live (l i) (hi : v l i ≠ 0) : a l = i := by
    by_contra hn; exact hi (spot_ne hn _)
  have hd i j : d i = some j ↔ i ∈ S ∧ i = j := by simp [d]
  have eq : (fun l i => gather r (fun m => v (r m) i) l) =
      (fun l => eraseSum d (v l)) := by
    funext l i
    by_cases hl : l ∈ Set.range r
    · obtain ⟨m, rfl⟩ := hl
      rw [gather_single m rfl (fun _ e ne => (ne (inj e)).elim)]
      by_cases hi : i ∈ S
      · exact (eraseSum_eq_single i ((hd _ _).mpr ⟨hi, rfl⟩)
          (fun _ e ne => (ne ((hd _ _).mp e).2).elim)).symm
      · rw [eraseSum_zero]
        · exact spot_ne (by rintro rfl; exact hi (mem m)) _
        · intro j e
          obtain ⟨hj, rfl⟩ := (hd _ _).mp e
          contradiction
    · rw [gather_zero (fun m e => (hl ⟨m, e⟩).elim)]
      symm
      obtain ⟨x, hx⟩ := h l hl
      refine eraseSum_zero fun j e => spot_ne ?_ _
      obtain ⟨m, hm⟩ := ((hd _ _).mp e).1
      intro he
      exact hx m (by rw [show a (r m) = a l from hm.trans he.symm])
  have k : Legal good .one .one F s v := (Runnable.scalar ..).spot hs a
  unfold tag
  rw [p.pull_token k, p.push_token (k.pull r), eq]
  refine p.token_erase k d ?_ hs ?_
  · constructor
    · rintro i ⟨l, hi⟩
      rw [← live l i hi]
      simp only [d, ite_eq_right_iff, reduceCtorEq]
      intro hl
      obtain ⟨x, hx⟩ := h l (by rintro ⟨m, rfl⟩; exact hl (mem m))
      refine ⟨x, ?_⟩
      rintro j _ he ⟨m, rfl⟩
      exact hx m he
    · simp only [hd]
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ _ he
      exact he
  · simp only [hd]
    rintro _ _ _ _ ⟨_, rfl⟩
    exact le_rfl

theorem tag_select_mul (hs : F.LocalSum s) (a : L → I)
    {r : M → L} (inj : Function.Injective r)
    (h : ∀ l, l ∉ Set.range r → ∃ x, ∀ m, ¬F.eqAt x (a l) (a (r m))) (x : Probe p.data L) :
    ((p.tag F s a * x).pull r).push r ≤ p.tag F s a * x := by
  rw [Probe.pull_mul, Probe.projection]
  exact mul_le_mul_left (p.tag_select hs a inj h) x

/-- Produce a probe given a decomposition of each entry as a sum, by
issuing one arrow and one tag per term and then summing over terms. -/
theorem push_arrow_tag (h : Runnable good A B f) (hs : F.LocalSum s) (a : L → I)
    (r : L → M) :
    (p.arrow A B f * p.tag F s a).push r =
      p.token A B F s (fun m i => gather (fun l => (r l, a l)) f (m, i)) := by
  classical
  rw [p.arrow_tag h hs, p.push_token (h.spot hs a)]
  congr 1
  funext m i
  simp [gather_finsum, spot_def, ite_and]

theorem token_expand {g} (h : Legal good A B F s g) :
    p.token A B F s g =
      (p.arrow A B (fun i : L × I => g i.1 i.2) * p.tag F s Prod.snd).push Prod.fst := by
  have k : Runnable good A B (fun i : L × I => g i.1 i.2) :=
    ⟨h.source, h.target, fun _ => h.runs ..⟩
  rw [p.push_arrow_tag k h.scores]
  congr 1
  funext l i
  symm
  exact gather_single (l,i) rfl (fun _ e ne => (ne e).elim)

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
