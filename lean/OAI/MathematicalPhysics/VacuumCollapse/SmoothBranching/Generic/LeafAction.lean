module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf.Active
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth

/-!
# Probe action on a potential

For a probe pair inserted on a slab, assuming single responses at exit are
negligible (to appropriate jets), we have schematically

  [mixed response of potential](u) = λ_exit [mixed response at exit](launch(u))

modulo negligible terms. Here λ is the tautological form and frequencies are
cut-normalized at the potential. This form works across caustics (Ce).

We test in jets at a reference incidence. Perturbations are through a smooth
family and are required to be supported, along the reference ray, in the
open slab (and not perturb a bridge neighborhood). The agreement along the
ray need only be as germs; widths needn't be uniform.

We include a bit of calculus of pair readings in this regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Filter Finset
open scoped Topology FastInstances FastInstances.Normed

local notation "pair" => ({0, 1} : Finset ℕ)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Through jets of order k, single coefficients tiny and pair coefficient
equal to T modulo tiny errors. -/
structure PairJet (k : ℕ) (f : HC (E → F)) (x : Hy E) (T : Hy (E → F)) : Prop where
  left : JSmall k (coef {0} f) x
  right : JSmall k (coef {1} f) x
  error : JSmall k (coef pair f - T) x

variable {k m : ℕ}

namespace PairJet

variable {f g : HC (E → F)} {x : Hy E} {S T : Hy (E → F)}

lemma of_le (h : PairJet m f x T) (hk : k ≤ m) : PairJet k f x T :=
  ⟨h.left.of_le hk, h.right.of_le hk, h.error.of_le hk⟩

lemma congr (h : PairJet k f x T) (e : Ev (OnCube pair (g =ᶠ[𝓝 x] f))) :
    PairJet k g x T where
  left := h.left.congr (e.mono fun h => coef_congr_germ (h.subset (by decide)))
  right := h.right.congr (e.mono fun h => coef_congr_germ (h.subset (by decide)))
  error := h.error.congr (e.mono fun h => (coef_congr_germ h).sub (.refl ..))

lemma adjust (h : PairJet k f x T) (e : JSmall k (T-S) x) : PairJet k f x S where
  left := h.left
  right := h.right
  error := by simpa only [sub_add_sub_cancel] using h.error.add e

lemma const (k : ℕ) (f : Hy (E → F)) (x : Hy E) : PairJet k f x 0 := by
  constructor <;> simp [coef_const] <;> exact JAt.zero

lemma add (h : PairJet k f x S) (h' : PairJet k g x T) :
    PairJet k (f+g) x (S+T) where
  left := by simpa only [coef_add] using h.left.add h'.left
  right := by simpa only [coef_add] using h.right.add h'.right
  error := by simpa only [coef_add, add_sub_add_comm] using h.error.add h'.error

lemma sub (h : PairJet k f x S) (h' : PairJet k g x T) :
    PairJet k (f-g) x (S-T) where
  left := by simpa only [coef_sub] using h.left.sub h'.left
  right := by simpa only [coef_sub] using h.right.sub h'.right
  error := by simpa only [coef_sub, sub_sub_sub_comm] using h.error.sub h'.error

lemma precomp {a : Hy (G → E)} {z : Hy G} (h : PairJet k f (a z) T)
    (ha : JetAt poly k 1 a z) : PairJet k (f ∘ a) z (T ∘ a) where
  left := by simpa only [coef_precomp] using h.left.comp ha
  right := by simpa only [coef_precomp] using h.right.comp ha
  error := by simp only [coef_precomp]; exact h.error.comp ha

private lemma single (hf : JRegular pair k f x) (h0 : JSmall k (vertex ∅ f) x)
    {i : ℕ} (hi : {i} ⊆ pair) (hs : JSmall k (coef {i} f) x) :
    JZero {i} k f x where
  cd := (hf.subset hi).cd
  cost t ht := by
    rcases subset_singleton_iff.mp ht with rfl|rfl
    · simpa only [coef_empty] using h0
    · exact hs

/-- Transport a pair coefficient through an outer linear factor,
when the value at the base vertex is itself tiny through jets. -/
lemma app (h : PairJet k f x T) (hf : JRegular pair k f x)
    (h0 : JSmall k (vertex ∅ f) x)
    {L : HC (E → F →L[ℝ] G)} (hL : JRegular pair k L x) :
    PairJet k (fun y => L y (f y)) x (fun y => vertex ∅ L y (T y)) := by
  have l := single hf h0 (by decide) h.left
  have r := single hf h0 (by decide) h.right
  constructor
  · exact ((hL.subset (by decide)).app_right l).tiny _ (Subset.refl _)
  · exact ((hL.subset (by decide)).app_right r).tiny _ (Subset.refl _)
  have e := (JBound.delta_two_pass (s := ∅) (i := 0) (j := 1)
    (by decide) (by decide) hL hf l r).base
  have e' := (hL.base.app h.error).weaken Or.inr
  refine (e.add e').congr (.of_forall (.of_forall ?_))
  intro y
  simp only [coef_two (show 0 ≠ 1 by decide), vertex, Pi.sub_apply, Pi.add_apply, map_sub,
    sub_add_sub_cancel]

end PairJet

namespace Leaf

private lemma family_jet {s : Finset ℕ} {f : E → F → G} {v : HC E}
    {e : E} {x : F} (hv : Regular s v) (he : Ev (vertex ∅ v = e))
    (hf : ContDiffAt ℝ (s.card+k : ℕ) (fun y => f y.1 y.2) (e, x)) :
    JRegular s k (f v) x :=
  ((hv.const_jet k x).pair (JBound.of_cd contDiffAt_id s)).comp
    ((localJ_const hf).move ((Close.of_ev he).pair (Close.refl x)))

private lemma family_ev {s : Finset ℕ} {P : E → Prop} {v : HC E} {e : E}
    (hv : Regular s v) (he : Ev (vertex ∅ v = e)) (h : ∀ᶠ y in 𝓝 e, P y) :
    Ev (OnCube s (P v)) :=
  ev_cube.mpr fun _ ht => ((hv.close_vertex ht).trans (.of_ev he)).tendsto.eventually h

open Bichar hiding Regular

/-- Imprint of a phase-space map. -/
def imprint (f : HC (Phase → Phase)) : Hy (Phase → ℝ) :=
  fun z => -taut (vertex ∅ f z) (coef pair f z)

/-- Imprint equal to P modulo tiny, when single variations are tiny. -/
structure Fires (k : ℕ) (f : HC (Phase → Phase)) (z : Hy Phase)
    (P : Hy (Phase → ℝ)) : Prop where
  left : JSmall k (coef {0} f) z
  right : JSmall k (coef {1} f) z
  error : JSmall k (imprint f - P) z

variable [CompleteSpace E] {p : Patch} {α : Album E} {e : E} {v : HC E} {V : Set (SmoothBranching.V 4)}

/-- Exact quiet through a cube (any axes). -/
lemma Album.Live.silent_cube [Activity] {s : Finset ℕ}
    (h : α.Live m e) (home : p.Home (α.read e))
    (pin : (α.read e).Pinned) (protect : (α.read e).Protection V)
    (hv : Regular s v) (he : Ev (vertex ∅ v = e))
    (hush : Ev (OnCube s ((α.read e).Hushed (α.read v) V)))
    (quiet : Ev (OnCube s (p.Quiet (α.read e) (α.read v)))) :
    Ev (OnCube s (p.Silent (α.read e) (α.read v))) := by
  filter_upwards [hush, quiet, family_ev hv he (h.quiet home pin protect)] with _ h1 h2 h3
  exact fun _ ht => h3 ht (h1 ht) (h2 ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
lemma Patch.Home.pair_zero (home : p.Home (α.read e))
    (hs : Ev (OnCube pair (p.Silent (α.read e) (α.read v)))) (k : ℕ) :
    PairJet k (p.page (α.read e) (α.read v)) (p.root (α.read e)) 0 :=
  (PairJet.const k _ _).congr (hs.mono fun h _ ht => home.page_eq (h ht))

variable [Activity] [Response]

/-- Pair test on the leaf through a private slab.
There is a minus sign because the imprint uses −taut. -/
theorem Album.Live.respond {a b : ℝ} {P : Hy (Phase → ℝ)}
    (h : α.Live m e) (home : p.Home (α.read e))
    (pin : (α.read e).Pinned) (protect : (α.read e).Protection V)
    (slab : p.Slab (α.read e) a b) (hm : k+3 ≤ m)
    (hv : Regular pair v) (he : Ev (vertex ∅ v = e))
    (hush : Ev (OnCube pair ((α.read e).Hushed (α.read v) V)))
    (act : Ev (OnCube pair (p.Active (α.read e) a b (α.read v))))
    (fires : Fires k ((α.read v).sail a b)
      (p.orbit (α.read e) a (p.root (α.read e))) P) :
    PairJet k (p.page (α.read e) (α.read v)) (p.root (α.read e))
      (-(P ∘ p.orbit (α.read e) a)) := by
  let x := p.root (α.read e)
  let A := p.orbit (α.read e) a
  let B := p.orbit (α.read e) b
  let sail (y : E) := (α.read y).sail a b
  let dep : HC (U → Phase) := sail v ∘ A - B
  let top : Hy (U → Phase) := coef pair (sail v) ∘ A
  obtain ⟨L, fac⟩ := Response.factor h home pin protect slab
  have ha := h.along home pin
  have hm' : (pair).card + k ≤ m-1 := by simp; omega
  have hm'' : k ≤ m := by omega
  have cA : ContDiffAt ℝ k A x := (ha.cd slab.input).of_le (Nat.cast_le.mpr hm'')
  have jA : JetAt poly k 1 A x := (JBound.of_cd cA pair).base.jet
  have jB := JBound.of_cd ((ha.cd slab.before).of_le (Nat.cast_le.mpr hm'')) pair
  have js : JRegular pair k (sail v) (A x) := by
    have c := h.joined.cd_ray (ha.sails slab.input slab.before)
    refine family_jet hv he (ContDiffAt.of_le ?_ (Nat.cast_le.mpr (hm'.trans (Nat.sub_le ..))))
    exact c.comp (e, A x) (f := fun z => (z.1, a, z.2, b)) (contDiffAt_fst.prodMk
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))
  have jd : JRegular pair k dep x := (js.precomp jA).sub jB
  have jL : JRegular pair k (L v) x := family_jet hv he (fac.cd.of_le (Nat.cast_le.mpr hm'))
  have move : Ev (∀ᶠ u in 𝓝 x, sail (vertex ∅ v) (A u) = B u) := by
    filter_upwards [he] with _ he
    rw [he]
    exact ha.move slab.input slab.before
  have j0 : JSmall k (vertex ∅ dep) x := JAt.zero.congr (move.mono fun h =>
    h.mono fun _ he => sub_eq_zero.mpr he)
  have pj : PairJet k dep x top := by
    have p0 : PairJet k (sail v) (A x) (coef pair (sail v)) :=
      ⟨fires.left, fires.right, by simp only [sub_self]; exact JAt.zero⟩
    simpa only [sub_zero] using (p0.precomp jA).sub (PairJet.const k B x)
  have pal := pj.app jd j0 jL
  have response : PairJet k (fun u => L v u (dep u)) x (-(P ∘ A)) := by
    refine pal.adjust ((fires.error.comp jA).neg.congr ?_)
    filter_upwards [he, move] with _ he hmv
    filter_upwards [hmv, fac.base] with u hu hL
    change L (vertex ∅ v) u (top u) - -P (A u) =
      -(-taut (sail (vertex ∅ v) (A u)) (top u) - P (A u))
    rw [hu, he, hL]
    change taut (B u) _ - _ = _
    abel
  have r := response.add (PairJet.const k (p.leaf (α.read e)) x)
  simp only [add_zero] at r
  refine r.congr ?_
  filter_upwards [hush, act, family_ev hv he fac.eq] with _ h1 h2 h3
  intro _ ht
  filter_upwards [h3 ht (h1 ht) (h2 ht)] with u hu
  exact sub_eq_iff_eq_add.mp hu

end Leaf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
