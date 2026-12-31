module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Tracking leading error on a probe cube

Cd3 and Xp. Used to show that an actual-minus-model field, at its first
possibly unmatched probe coefficient, satisfies the linearized
equation up to tiny error.

A score relates:
* an actual quantity throughout a cube,
* its value at the root,
* modeled square-free coefficients through order at most two,
  correct up to tiny discrepancy **except** for
* an added term at the top (the leading error).

Pushing through a smooth function, we transform the modeled
coefficients by the chain rule and the leading term by
linearization at the root. Also track a pair of quantities
(value and variation), with an error allowed in the variation.

Work with a fixed `Rhythm`: the axes chosen to detect first
mismatch, and whether we look for mismatch in variation (if
not, use dummy variation).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Generic

open Finset SmoothBranching.Ultra Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

structure Rhythm where
  axes : Finset ℕ
  subset : axes ⊆ two
  nonempty : axes.Nonempty
  voice : Bool

namespace Rhythm

structure Part (r : Rhythm) (t : Finset ℕ) : Prop where
  subset : t ⊆ r.axes
  nonempty : t.Nonempty

lemma top (r : Rhythm) : Part r r.axes := ⟨Subset.rfl, r.nonempty⟩

lemma card (r : Rhythm) : r.axes.card ≤ 2 := card_le_card r.subset

lemma Part.cases {r : Rhythm} {t} (h : Part r t) :
    t = {0} ∨ t = {1} ∨ t = two := by
  have hm := mem_powerset.mpr (h.subset.trans r.subset)
  rw [show two.powerset = {∅,{0},{1},two} by decide] at hm
  simpa only [mem_insert, mem_singleton, h.nonempty.ne_empty, false_or] using hm

lemma not_two (i : ℕ) : ({i} : Finset ℕ) ≠ two := by
  intro h
  have e := congrArg Finset.card h
  rw [card_singleton] at e
  exact (by decide : 1 ≠ two.card) e

/-! ## Basic score -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Model (E : Type) := Finset ℕ → E

structure Score (r : Rhythm) (x : HC E) (o : Hy E) (p : Hy (Model E)) (e : Hy E) :
    Prop where
  regular : Regular r.axes x
  root : Ev (vertex ∅ x = o)
  modest : Modest e
  top : Close (coef r.axes x) (p r.axes + e)
  lower {t : Finset ℕ} : r.Part t → t ≠ r.axes → Close (coef t x) (p t)

variable {r : Rhythm} {x x' : HC E} {o o' e e' : Hy E} {p p' : Hy (Model E)}
  {y : HC F} {u d : Hy F} {q : Hy (Model F)}

section
omit [NormedSpace ℝ E] in
def accent (r : Rhythm) (t : Finset ℕ) (e : E) := if t = r.axes then e else 0

end

namespace Score

lemma base (h : r.Score x o p e) : Modest o :=
  (Close.of_ev h.root).symm.modest h.regular.base

lemma coeff (h : r.Score x o p e) {t} (ht : r.Part t) :
    Close (coef t x) (p t + r.accent t e) := by
  by_cases he : t = r.axes
  · subst t; simpa only [accent, ite_true] using h.top
  · simpa only [accent, ite_eq_right he, add_zero] using h.lower ht he

lemma make (hr : Regular r.axes x) (ho : Ev (vertex ∅ x = o)) (he : Modest e)
    (h : ∀ t, r.Part t → Close (coef t x) (p t + r.accent t e)) :
    r.Score x o p e where
  regular := hr
  root := ho
  modest := he
  top := by simpa only [accent, ite_true] using h _ r.top
  lower ht ne := by simpa only [accent, ite_eq_right ne, add_zero] using h _ ht

lemma model (h : r.Score x o p e) {t} (ht : r.Part t) : Modest (p t) := by
  have hc := h.regular t ht.subset
  by_cases he : t = r.axes
  · subst t
    simpa only [add_sub_cancel_right] using (h.top.symm.modest hc).sub h.modest
  · exact (h.lower ht he).symm.modest hc

lemma match_lower (h : r.Score x o 0 e) {t} (ht : t ⊂ r.axes) : Match t x o := by
  intro s hs
  rcases eq_empty_or_nonempty s with rfl | hn
  · simp only [coef_empty]; exact Close.of_ev h.root
  · simp only [coef_const, hn]
    exact h.lower ⟨hs.trans ht.1, hn⟩ fun he => ht.2 (he ▸ hs)

lemma const (hm : Modest o) : r.Score o o 0 0 :=
  make (.of_modest hm) (.of_forall rfl) (.const _) fun t ht => by
    simp only [coef_const, ht.nonempty, Pi.zero_apply, accent, ite_self, add_zero]
    exact .rfl

lemma congr (h : r.Score x o p e)
    (hx : Ev (OnCube r.axes (x = x')))
    (ho : Ev (o = o'))
    (hp : ∀ t, r.Part t → Close (p t) (p' t))
    (he : Close e e') :
    r.Score x' o' p' e' where
  regular := h.regular.congr hx
  root := by
    filter_upwards [(ev_cube.mp hx) ∅ (empty_subset _), h.root, ho]
      with i hx hr ho using hx.symm.trans (hr.trans ho)
  modest := he.symm.modest h.modest
  top := (((Match.of_ev hx).symm _ Subset.rfl).trans h.top).trans ((hp _ r.top).add he)
  lower ht ne := (((Match.of_ev hx).symm _ ht.subset).trans (h.lower ht ne)).trans (hp _ ht)

lemma extract (h : r.Score x o p e)
    (hclose : Close (coef r.axes x) (p r.axes)) : Close e 0 := by
  simpa only [add_sub_cancel_left, sub_self] using
    (h.top.symm.trans hclose).sub (Close.refl (p r.axes))

lemma pair (h : r.Score x o p e) (k : r.Score y u q d) :
    r.Score (x, y) (o, u) (fun t => (p t, q t)) (e, d) where
  regular := h.regular.pair k.regular
  root := (h.root.and k.root).mono fun hh => Prod.ext hh.1 hh.2
  modest := h.modest.pair k.modest
  top := by simp only [coef_pair]; exact h.top.pair k.top
  lower ht ne := by simp only [coef_pair]; exact (h.lower ht ne).pair (k.lower ht ne)

lemma map (h : r.Score x o p e) {L : Hy (E →L[ℝ] F)} (hl : Modest L) :
    r.Score (L x) (L o) (fun t => L (p t)) (L e) where
  regular := (Regular.of_modest hl).app h.regular
  root := h.root.mono fun hv => congrArg L hv
  modest := hl.app h.modest
  top := by
    simp only [coef_map, ← map_add]
    exact Close.app_right hl h.top
  lower ht ne := by
    simp only [coef_map]
    exact Close.app_right hl (h.lower ht ne)

lemma add (h : r.Score x o p e) (k : r.Score x' o' p' e') :
    r.Score (x + x') (o + o') (p + p') (e + e') :=
  (h.pair k).map (.const (.coprod (.id ..) (.id ..)))

end Score

/-! ## Chain rule -/

def Room (m : ℕ) (f : Hy (E → F)) (o : Hy E) : Prop :=
  ∀ y : Hy E, Close y o → JetAt poly m 1 f y

variable {f : Hy (E → F)}

namespace Room

variable {m n : ℕ}

lemma jet (h : Room m f o) : JetAt poly m 1 f o := h o .rfl

lemma value (h : Room m f o) : Modest (f o) :=
  (JAt.of_jet h.jet).value.1

lemma deriv (h : Room (m+1) f o) : Room m (fderiv ℝ f) o :=
  fun y hy => (JAt.of_jet (h y hy)).deriv.jet

lemma of_le (h : Room m f o) (hn : n ≤ m) : Room n f o :=
  fun y hy => (h y hy).of_le (.of_forall hn)

lemma localJ (h : Room m f o) (s : Finset ℕ) : LocalJ False s m f o :=
  LocalJ.const fun y hy => JAt.of_jet (h y hy)

private lemma delta_chain {s : Finset ℕ} {i : ℕ} (hi : i ∉ s)
    (h : Room (s.card+2) f o) (hx : Regular (insert i s) x)
    (he : Close (vertex ∅ x) o) :
    Match s (delta i (f x)) (fderiv ℝ f x (delta i x)) := by
  have d := hx.delta_apply hi ((h.localJ _).move he)
  simpa [delta, cshift, vertex] using d

lemma single {i : ℕ} (h : Room 2 f o) (hx : Regular {i} x) (he : Ev (vertex ∅ x = o)) :
    Close (coef {i} (f x)) (fderiv ℝ f o (coef {i} x)) := by
  simp only [coef_singleton]
  exact (delta_chain (notMem_empty i) h hx (.of_ev he)).base.trans
    (.of_ev (he.mono fun e => congrArg (fun z => fderiv ℝ f z _) e))

lemma double {i j : ℕ} (hij : i ≠ j) (h : Room 3 f o) (hx : Regular {j,i} x)
    (he : Ev (vertex ∅ x = o)) :
    Close (coef {j,i} (f x)) (fderiv ℝ f o (coef {j,i} x) +
      fderiv ℝ (fderiv ℝ f) o (coef {i} x) (coef {j} x)) := by
  have hj : j ∉ ({i} : Finset ℕ) := by simpa using hij.symm
  have hi := notMem_empty i
  have h0 := hx.subset (subset_insert ..)
  have e := Close.of_ev he
  have d := (delta_chain hj (by simpa using h) hx e).diff hi
  have rd := h0.apply (((h.deriv.of_le (by simp)).localJ {i}).move e)
  have m := d.trans (Regular.delta_app rd (hx.diff hj) hi)
  have md := delta_chain hi h.deriv h0 e
  have c := m.base.trans ((Close.refl _).add (md.base.app_left (hx.diff hj).base))
  refine (Close.of_ev (.of_forall (coef_two hij.symm _))).trans (c.trans (.of_ev ?_))
  filter_upwards [he] with _ g
  rw [coef_two hij.symm, coef_singleton, coef_singleton, ← g]
  rfl

end Room

def send (f : E → F) (o : E) (p : Model E) : Model F :=
  fun t => fderiv ℝ f o (p t) + if t = two then
    fderiv ℝ (fderiv ℝ f) o (p {0}) (p {1}) else 0

lemma send_single (f : E → F) (o : E) (p : Model E) (i : ℕ) :
    send f o p {i} = fderiv ℝ f o (p {i}) := by
  rw [send, ite_eq_right (not_two i), add_zero]

lemma send_two (f : E → F) (o : E) (p : Model E) :
    send f o p two = fderiv ℝ f o (p two) +
      fderiv ℝ (fderiv ℝ f) o (p {0}) (p {1}) := by rw [send, ite_eq_left rfl]

lemma send_zero (f : E → F) (o : E) : send f o 0 = 0 := by
  funext t; simp [send]

namespace Score

private lemma linear (h : r.Score x o p e) {L : Hy (E →L[ℝ] F)} (hl : Modest L)
    {t} (ht : r.Part t) :
    Close (L (coef t x)) (L (p t) + r.accent t (L e)) := by
  refine (Close.app_right hl (h.coeff ht)).trans (.of_ev (.of_forall ?_))
  intro
  rw [map_add]
  unfold accent
  split
  · rfl
  · rw [map_zero]

lemma push (h : r.Score x o p e) (hf : Room 3 f o) :
    r.Score (f x) (f o) (send f o p) (fderiv ℝ f o e) := by
  have L := hf.deriv.value
  have B := hf.deriv.deriv.value
  refine make (h.regular.apply (((hf.of_le (le_trans r.card (by decide))).localJ _).move
    (.of_ev h.root))) (h.root.mono fun g => congrArg f g) (L.app h.modest) ?_
  have one {i : ℕ} (hi : r.Part {i}) :
      Close (coef {i} (f x)) (send f o p {i} + r.accent {i} (fderiv ℝ f o e)) := by
    simp only [send_single]
    exact ((hf.of_le (by decide)).single (h.regular.subset hi.subset) h.root).trans
      (h.linear L hi)
  intro t ht
  rcases ht.cases with rfl | rfl | rfl
  · exact one ht
  · exact one ht
  · have a : r.Part {0} := ⟨Subset.trans (by decide) ht.subset, by decide⟩
    have b : r.Part {1} := ⟨Subset.trans (by decide) ht.subset, by decide⟩
    have axes := Subset.antisymm r.subset ht.subset
    have quad :=
      (Close.app_right B (h.lower a (by rw [axes]; exact not_two _))).app
        (h.lower b (by rw [axes]; exact not_two _)) (B.app (h.model a)) (h.model b)
    have R := h.regular.subset ht.subset
    have eq : ({1,0} : Finset ℕ) = two := by decide
    have taylor := hf.double (by decide : 0 ≠ 1) (by rwa [eq]) h.root
    rw [eq] at taylor
    refine taylor.trans (((h.linear L ht).add quad).trans (.of_ev (.of_forall ?_)))
    intro
    rw [send_two, add_right_comm]

lemma move {g : HC (E → F)} (h : r.Score x o 0 e) (k : r.Score (g o) u q d)
    (hg : LocalJ False r.axes 3 g o) :
    r.Score (g x) u q (d + fderiv ℝ (vertex ∅ g) o e) := by
  have m := match_apply_top r.nonempty (y := o)
    (hg.of_le (Nat.succ_le_succ r.card)) h.regular (.of_modest h.base)
    (fun _ ht => h.match_lower ht)
  have L : Modest (fderiv ℝ (vertex ∅ g) o) :=
    (hg.deriv o .rfl).val.base
  refine make (h.regular.apply ((hg.of_le (le_trans r.card (by decide))).move
    (.of_ev h.root))) ?_ (k.modest.add (L.app h.modest)) ?_
  · filter_upwards [h.root, k.root] with i hx hy
    exact (congrArg (vertex ∅ g) hx).trans hy
  intro t ht
  have mt : Close (coef t (g x) - coef t (g o)) (r.accent t (fderiv ℝ (vertex ∅ g) o e)) := by
    have a : Close (coef t (g x) - coef t (g o)) (fderiv ℝ (vertex ∅ g) o (coef t x)) := by
      have b := m t ht.subset
      simp only [coef_map, coef_sub, coef_const, ht.nonempty, sub_zero] at b
      exact b
    refine a.trans ?_
    simpa only [Pi.zero_apply, map_zero, zero_add] using h.linear L ht
  have s := (k.coeff ht).add mt
  simp only [add_sub_cancel] at s
  refine s.trans (.of_ev (.of_forall ?_))
  intro
  rw [add_assoc]
  unfold accent
  split
  · rfl
  · rw [add_zero]

end Score

lemma Score.push_zero (h : r.Score x o 0 e) (hf : Room 3 f o) :
    r.Score (f x) (f o) 0 (fderiv ℝ f o e) := by
  simpa only [send_zero] using h.push hf

open ContinuousLinearMap

lemma Score.app {L : HC (E →L[ℝ] F)} {A B : Hy (E →L[ℝ] F)}
    (k : r.Score L A 0 B) (h : r.Score x o 0 e) :
    r.Score (L x) (A o) 0 (A e + B o) := by
  let ev : (E →L[ℝ] F) × E → F := fun z => z.1 z.2
  have hf : Room 3 ev (A,o) := by
    intro y hy
    have j := JetAt.id (k := 3) (hy.modest (k.pair h).base)
    exact (j.fst.clm_apply j.snd (.const 3)).mono (.of_ev_eq (.of_forall (one_mul _)))
  have m : r.Score (L,x) (A,o) 0 (B,e) := k.pair h
  have he : (fderiv ℝ ev (A,o) (B,e) : Hy F) = (A e + B o : Hy F) := by
    funext i
    have hd := ((hasFDerivAt_id (𝕜 := ℝ) (A,o)).fst.clm_apply
      (hasFDerivAt_id (A,o)).snd).fderiv
    exact congrArg (fun d : _ →L[ℝ] F => d (B,e)) hd
  rw [← he]
  exact m.push_zero hf

/-! ## Tangent pairs -/

abbrev Duo (E : Type) := E × E

/-- First variation by prolongation. -/
def lift (f : E → F) (x : Duo E) : Duo F := (f x.1, fderiv ℝ f x.1 x.2)

def eval (a : Duo (E →L[ℝ] F)) (x : Duo E) : Duo F :=
  (a.1 x.1, a.1 x.2 + a.2 x.1)

def right (x : Duo E) : Duo (E →L[ℝ] F) →L[ℝ] Duo F :=
  ContinuousLinearMap.prod ((apply ℝ F x.1).comp (fst ..))
    (((apply ℝ F x.2).comp (fst ..)) + ((apply ℝ F x.1).comp (snd ..)))

lemma right_apply (x : Duo E) (a : Duo (E →L[ℝ] F)) : right x a = eval a x := rfl

lemma lift_cd {f : E → F} {x : Duo E} {n : ℕ}
    (h : ContDiffAt ℝ (n+1 : ℕ) f x.1) : ContDiffAt ℝ n (lift f) x :=
  ((h.of_le (by exact_mod_cast Nat.le_succ n)).comp x contDiffAt_id.fst).prodMk
    (((h.fderiv_right (by simp)).comp x contDiffAt_id.fst).clm_apply contDiffAt_id.snd)

/-- Prolongation commutes with differentiation, under the tangent flips. -/
lemma lift_deriv {f : E → F} {x : Duo E} (h : ContDiffAt ℝ 2 f x.1) (v : Duo E) :
    fderiv ℝ (lift f) x v = eval (lift (fderiv ℝ f) x) v := by
  have id' := hasFDerivAt_id (𝕜 := ℝ) x
  have df := ((h.differentiableAt (by decide)).hasFDerivAt.comp x id'.fst).prodMk
    ((((h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt.comp
      x id'.fst).clm_apply id'.snd)
  refine (congrArg (fun L : _ →L[ℝ] _ => L v) df.fderiv).trans ?_
  exact Prod.ext rfl (congrArg (_ + ·) (h.isSymmSndFDerivAt (by simp) v.1 x.2))

lemma deriv_square {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : E} {f : E → F} {g : E → G}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (L : F →L[ℝ] V) (M : G →L[ℝ] V)
    (he : (L ∘ f) =ᶠ[𝓝 x] (M ∘ g)) (v : E) :
    L (fderiv ℝ f x v) = M (fderiv ℝ g x v) :=
  congrArg (fun d : E →L[ℝ] V => d v) ((L.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((M.hasFDerivAt.comp x hg.hasFDerivAt).congr_of_eventuallyEq he))

lemma lift_second {f : E → F} {x : Duo E} (h : ContDiffAt ℝ 3 f x.1) (u v : Duo E) :
    fderiv ℝ (fderiv ℝ (lift f)) x u v =
    eval (eval (lift (fderiv ℝ (fderiv ℝ f)) x) u) v := by
  have hx : ContDiffAt ℝ 2 (lift f) x := lift_cd (n := 2) h
  have hy : ContDiffAt ℝ 2 (fderiv ℝ f) x.1 := h.fderiv_right (by decide)
  have e : (apply ℝ _ v ∘ fderiv ℝ (lift f)) =ᶠ[𝓝 x]
      (right v ∘ lift (fderiv ℝ f)) := by
    filter_upwards [continuousAt_fst (h.eventually (by decide))] with y h
    change ContDiffAt ℝ 3 f y.1 at h
    exact lift_deriv (x := y) (h.of_le (by decide)) v
  have hx' := (hx.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hy' := (lift_cd (x := x) (n := 1) hy).differentiableAt (by decide)
  have he := deriv_square hx' hy' _ _ e u
  exact he.trans (congrArg (right v) (lift_deriv hy u))

lemma Room.prolong {n : ℕ} {a : Hy (Duo E)} (h : Room (n+1) f a.1) (hm : Modest a) :
    Room n (lift f) a := by
  intro y hy
  have H0 := Close.app_right (.const (fst ℝ E E)) hy
  have H : Close y.1 a.1 := H0
  have id' := JetAt.id (k := n) (hy.modest hm)
  have p := id'.fst.comp_left (h.of_le (Nat.le_succ n) _ H) (.const _)
  have q := id'.fst.comp_left (h.deriv _ H) (.const _)
  exact p.prodMk ((q.clm_apply id'.snd (.const _)).mono (.of_ev_eq (.of_forall (one_mul _))))

/-! ## Paired score -/

/-- Error allowed in value only for the base comparison. -/
def main (r : Rhythm) {A : Type} [Zero A] (a : A) : A := if r.voice then 0 else a

def echo (r : Rhythm) {A : Type} [Zero A] (a : A) : A := if r.voice then a else 0

/-- Paired score (value and variation), with an error budgeted
in just the component under comparison. -/
structure Strikes (r : Rhythm) (x : HC (Duo E)) (o : Hy (Duo E)) (p : Hy (Model (Duo E)))
    (e : Hy E) : Prop where
  val : r.Score x.1 o.1 (fun t => (p t).1) (r.main e)
  dot : r.Score x.2 o.2 (fun t => (p t).2) (r.echo e)
  dummy : r.voice = false → Ev (o.2 = 0)

def inject (r : Rhythm) {A : Type} [Zero A] (a : A) : Duo A := (r.main a, r.echo a)

def observe (r : Rhythm) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Duo E →L[ℝ] E :=
  if r.voice then snd .. else fst ..

lemma observe_inject (r : Rhythm) (a : E) : r.observe E (r.inject a) = a := by
  unfold observe inject echo main
  split <;> rfl

omit [NormedSpace ℝ E] in
lemma close_inject (r : Rhythm) (h : Close e e') : Close (r.inject e) (r.inject e') := by
  cases hrv : r.voice
  · simpa only [inject, main, echo, hrv, Bool.false_eq_true, ite_false] using
      h.pair (Close.refl (0 : Hy E))
  · simpa only [inject, main, echo, hrv, ite_true] using (Close.refl (0 : Hy E)).pair h

variable {X X' : HC (Duo E)} {O O' : Hy (Duo E)} {P P' : Hy (Model (Duo E))}
  {Y : HC (Duo F)} {U : Hy (Duo F)} {Q : Hy (Model (Duo F))}

namespace Strikes

lemma together (h : r.Strikes X O P e) :
    r.Score X O P (r.inject e) := h.val.pair h.dot

lemma of_together (h : r.Score X O P (r.inject e)) (hd : r.voice = false → Ev (O.2 = 0)) :
    r.Strikes X O P e :=
  ⟨h.map (.const (fst ..)), h.map (.const (snd ..)), hd⟩

lemma seen (h : r.Strikes X O P e) :
    r.Score (r.observe E X) (r.observe E O) (fun t => r.observe E (P t)) e := by
  simpa only [observe_inject] using h.together.map (.const (r.observe E))

lemma congr (h : r.Strikes X O P e) (hx : Ev (OnCube r.axes (X = X')))
    (ho : Ev (O = O')) (hp : ∀ t, r.Part t → Close (P t) (P' t))
    (he : Close e e') : r.Strikes X' O' P' e' := by
  refine of_together (h.together.congr hx ho hp (close_inject r he)) fun hv => ?_
  filter_upwards [h.dummy hv, ho] with i hd ho
  exact ho ▸ hd

lemma adjust (h : r.Strikes X O P e) (hp : ∀ t, r.Part t → Close (P t) (P' t)) :
    r.Strikes X O P' e :=
  h.congr (.of_forall fun _ => rfl) (.of_forall rfl) hp .rfl

lemma const (ho : Modest O) (hd : r.voice = false → Ev (O.2 = 0)) :
    r.Strikes O O 0 0 := by
  refine of_together ?_ hd
  have h : r.inject (0 : E) = 0 := by simp [inject, main, echo]
  simpa only [h] using Score.const (r := r) ho

lemma extract (h : r.Strikes X O P e) (hx : Close (coef r.axes X) (P r.axes)) :
    Close e 0 := by
  have c := Close.app_right (.const (r.observe E)) (h.together.extract hx)
  simpa only [observe_inject, map_zero] using c

end Strikes

def zip {A B : Type} (x : Duo A) (y : Duo B) : Duo (A × B) :=
  ((x.1, y.1), (x.2, y.2))

lemma Strikes.pair (h : r.Strikes X O P e) (k : r.Strikes Y U Q d) :
    r.Strikes (zip X Y) (zip O U) (fun t => zip (P t) (Q t)) (e,d) where
  val := by
    have he : ∀ a : E, ∀ b : F, r.main (a,b) = (r.main a, r.main b) := by
      intros; unfold main; split <;> rfl
    simp only [he]
    exact h.val.pair k.val
  dot := by
    have he : ∀ a : E, ∀ b : F, r.echo (a,b) = (r.echo a, r.echo b) := by
      intros; unfold echo; split <;> rfl
    simp only [he]
    exact h.dot.pair k.dot
  dummy hv := ((h.dummy hv).and (k.dummy hv)).mono fun hh => Prod.ext hh.1 hh.2

def both (L : E →L[ℝ] F) (x : Duo E) : Duo F := (L x.1, L x.2)

lemma Strikes.map (h : r.Strikes X O P e) {L : Hy (E →L[ℝ] F)} (hl : Modest L) :
    r.Strikes (both L X) (both L O) (fun t => both L (P t)) (L e) where
  val := by
    have he (A : E →L[ℝ] F) (a) : r.main (A a) = A (r.main a) := by
      unfold main; split <;> simp
    simp only [he]
    exact h.val.map hl
  dot := by
    have he (A : E →L[ℝ] F) (a) : r.echo (A a) = A (r.echo a) := by
      unfold echo; split <;> simp
    simp only [he]
    exact h.dot.map hl
  dummy hv := (h.dummy hv).mono fun ho => (congrArg L ho).trans (map_zero _)

lemma Strikes.add (h : r.Strikes X O P e) (k : r.Strikes X' O' P' e') :
    r.Strikes (X+X') (O+O') (P+P') (e+e') :=
  (h.pair k).map (.const (.coprod (.id ..) (.id ..)))

lemma lift_inject {f : E → F} {o : Duo E} (hf : ContDiffAt ℝ 2 f o.1)
    (hd : r.voice = false → o.2 = 0) (e : E) :
    fderiv ℝ (lift f) o (r.inject e) = r.inject (fderiv ℝ f o.1 e) := by
  rw [lift_deriv hf]
  cases hr : r.voice
  · simp [eval, lift, inject, main, echo, hd hr, hr]
  · simp [eval, lift, inject, main, echo, hr]

namespace Strikes

lemma push (h : r.Strikes X O P e) (hf : Room 4 f O.1) :
    r.Strikes (lift f X) (lift f O) (send (lift f) O P) (fderiv ℝ f O.1 e) := by
  have hs := h.together.push (hf.prolong h.together.base)
  refine of_together (hs.congr (.of_forall fun _ => rfl) (.of_forall rfl)
    (fun _ _ => .rfl) (.of_ev ?_)) ?_
  · have hd : Ev (r.voice = false → O.2 = 0) :=
      ev_imp.mpr fun hv => h.dummy (ev_const.mp hv)
    filter_upwards [(hf.of_le (by decide : 2 ≤ 4)).jet.cd, hd] with i hi hd
    exact lift_inject hi hd _
  · intro hv
    filter_upwards [h.dummy hv] with i ho
    exact (congrArg (fderiv ℝ f O.1) ho).trans (map_zero _)

lemma push_zero (h : r.Strikes X O 0 e) (hf : Room 4 f O.1) :
    r.Strikes (lift f X) (lift f O) 0 (fderiv ℝ f O.1 e) := by
  simpa only [send_zero] using h.push hf

/-! ## Moving evaluation

Suppose the model scores for position, value and derivative have
zero probes. Then also at the moving point there are zero probes;
leading error is the usual sum of value error and position contribution.
-/

private lemma move_val (r : Rhythm) (a : E) (b : F) (L L' : E →L[ℝ] F) (h : L' = L) :
    r.main b + L' (r.main a) = r.main (b + L a) := by
  subst L'
  unfold main; split <;> simp

private lemma move_dot {r : Rhythm} (a v : E) (b : F) (L M N : E →L[ℝ] F)
    (H : E →L[ℝ] E →L[ℝ] F)
    (hd : r.voice = false → v = 0 ∧ M = 0) :
    r.echo b + M (r.main a) + (L (r.echo a) + (r.main N + H (r.main a)) v) =
    r.echo (b + L a) := by
  cases hv : r.voice
  · obtain ⟨rfl, rfl⟩ := hd hv
    simp [main, echo, hv]
  · simp [main, echo, hv]

lemma move {u v : HC (E → F)} {L : Hy (Duo (E →L[ℝ] F))} {N : Hy (E →L[ℝ] F)}
    (h : r.Strikes X O 0 e)
    (hu : LocalJ False r.axes 4 u O.1) (hv : LocalJ False r.axes 3 v O.1)
    (k : r.Strikes (u O.1, v O.1) U 0 d)
    (kd : r.Strikes (fderiv ℝ u O.1, fderiv ℝ v O.1) L 0 N) :
    r.Strikes (u X.1, v X.1 + fderiv ℝ u X.1 X.2)
      (U.1, U.2 + L.1 O.2) 0 (d + L.1 e) where
  val := (h.val.move k.val (hu.of_le (by decide))).congr
    (.of_forall fun _ => rfl) (.of_forall rfl) (fun _ _ => .rfl)
    (.of_ev (kd.val.root.mono fun g => move_val r _ _ _ _ g))
  dot := by
    have hd : Ev (r.voice = false → O.2 = 0 ∧ fderiv ℝ (vertex ∅ v) O.1 = 0) := by
      rw [ev_imp]
      intro hf
      filter_upwards [h.dummy (ev_const.mp hf), kd.dummy (ev_const.mp hf), kd.dot.root]
        with i h0 hL hl using ⟨h0, hl.trans hL⟩
    refine ((h.val.move k.dot hv).add ((h.val.move kd.val hu.deriv).app h.dot)).congr
      (.of_forall fun _ => rfl) (.of_forall rfl) ?_
      (.of_ev (hd.mono fun g => move_dot _ _ _ _ _ _ _ g))
    exact fun _ _ => .of_ev (.of_forall (zero_add _))
  dummy hf := by
    filter_upwards [k.dummy hf, h.dummy hf] with i hk hx
    simp [hk, hx]

end Strikes

end Rhythm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
