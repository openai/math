module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Scroll
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.MonorTransfer

/-!
# Split comparison

A treaty plus marker seal gives **exact comparison isomorphisms**
and splitting after completion. Both the quotient comparison and
its lift are realized via projection; modulo the split piece the
comparison works on all raw classes. The lift uses a choice of marker
section. It need not factor directly out of observing projected raw
classes—there we only show this modulo the split piece.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Function Filter
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

    {L : Type} [AddCommGroup L] [Module E.R L]

namespace Scroll

variable {V : Type} [AddCommGroup V] [Module E.R V]

/-- Comparison isomorphism at observed level, and its lift.

* `σ` is observation of a raw solution.
* `f` is projection to a full test.
* `j` is a marker wire mapping into raw solutions.
* `e` is the comparison equivalence, working modulo the split piece
  (the hem). It is induced on observations *by projection*.
* `a` is the lift, also via projection: use the representatives
  from marker wire, available uniquely. Dependence on representatives
  is not ruled out (using other representatives could a priori give
  different lifts).
-/
@[expose] def Compared (s : Scroll E)
    (σ : X →ₗ[E.R] V) (f : X →ₗ[E.R] s.H) (j : L →ₗ[E.R] X) : Prop :=
  Bijective (σ ∘ₗ j) ∧
  ∃ (e : V ≃ₗ[E.R] s.Y) (a : V →ₗ[E.R] s.H),
    (∀ x, e (σ x) = s.peel (f x)) ∧
    (∀ v, s.peel (a v) = e v) ∧
    (∀ l, a (σ (j l)) = f (j l)) ∧
    Bijective (a.coprod s.hem.subtype)

private theorem split_iso {s : Scroll E} (a : V →ₗ[E.R] s.H)
    (h : Bijective (s.peel ∘ₗ a)) :
    Bijective (a.coprod s.hem.subtype) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨v, k⟩ (he : a v + k.val = 0)
    have vk : v = 0 := by
      apply h.1
      have key := congrArg s.peel he
      rw [map_add, show s.peel k = 0 from k.property, add_zero, map_zero] at key
      rw [map_zero]
      exact key
    subst v
    rw [map_zero, zero_add] at he
    exact Prod.ext rfl (Subtype.ext he)
  intro x
  obtain ⟨v, hv⟩ := h.2 (s.peel x)
  have hem : x - a v ∈ s.hem := by
    rw [LinearMap.mem_ker, map_sub, ← hv]
    exact sub_self _
  exact ⟨(v, ⟨x - a v, hem⟩), add_sub_cancel _ _⟩

theorem compare {s : Scroll E} {σ : X →ₗ[E.R] V}
    {f : X →ₗ[E.R] s.H} {j : L →ₗ[E.R] X}
    (h : Bijective (σ ∘ₗ j)) (ker : (s.peel ∘ₗ f).ker ≤ σ.ker)
    (v : E.Stone V) (y : E.Stone s.Y)
    (fin : E.length V ≠ ⊤) (b : E.length s.Y ≤ E.length V) :
    s.Compared σ f j := by
  let image := LinearEquiv.ofBijective (σ ∘ₗ j) h
  let r : V →ₗ[E.R] X := j ∘ₗ image.symm
  have rep x : σ (r x) = x := image.apply_symm_apply x
  let a := f ∘ₗ r
  let p := s.peel ∘ₗ a
  have recover z x (h : p z = s.peel (f x)) : z = σ x := by
    rw [← rep z, ← sub_eq_zero, ← map_sub]
    apply ker
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr h
  have inj : Injective p := fun z _ e ↦ (recover z _ e).trans (rep _)
  have onto : Surjective p := by
    rw [← LinearMap.range_eq_top]
    have n := E.length_range_of_injective p inj
    apply y.eq_of_length_le (v.linear_range p) (n ▸ fin) le_top
    rwa [E.length_top, n]
  refine ⟨h, .ofBijective p ⟨inj, onto⟩, a, ?_, fun _ ↦ rfl, ?_,
    split_iso a ⟨inj, onto⟩⟩
  · intro x
    obtain ⟨z, hz⟩ := onto (s.peel (f x))
    rw [← recover _ _ hz]
    exact hz
  · intro l
    exact congrArg (fun t ↦ f (j t)) (image.symm_apply_apply l)

variable {I : Type} {u : Ultrafilter I} {κ}

/-- Complete a family of tests and its quotient map. -/
@[expose, instance_reducible]
def finish (s : I → Scroll E) (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ) :
    Scroll T.target where
  H := Ob.of _ (T.Obj fun i ↦ (s i).H)
  Y := Ob.of _ (T.Obj fun i ↦ (s i).Y)
  peel := T.lin fun i ↦ (s i).peel
  onto := T.surjective_map (Point.Transfer.linearStable _) (.of_forall fun i ↦ (s i).onto)

end Scroll

variable {I Δ : Type} {u : Ultrafilter I} {κ}
    {s : I → Scroll E} {g : Gaze E X} {l : Filter I}
    (hu : (u : Filter I) ≤ l)
    (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ)

abbrev Arrival (s : I → Scroll E) (Δ : Type)
    (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ) :=
  Scroll.finish (fun i ↦ (s i).bill Δ) T

include hu in
theorem Leads.ker {f : Ray X Δ s} (h : Leads g l s f) :
    ((Arrival s Δ T).peel ∘ₗ T.lin f).ker ≤ ((g.batch Δ).see T).ker := by
  rw [LinearMap.ker_comp, Gaze.see, Submodule.ker_mkQ, Gaze.blur]
  change Submodule.comap _ (T.lin _).ker ≤ _
  rw [← T.submodule_ker, ← T.submodule_comap]
  apply le_iInf
  intro d
  rw [T.submodule_le_iff, ENNReal.tendsto_nhds_zero]
  simp_rw [one_mul, ← LinearMap.ker_comp]
  intro ε hε
  obtain ⟨δ, hd, hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  filter_upwards [(h d δ (by simpa using hd)).filter_mono hu] using fun _ hi ↦ hi.trans hd'.le


/-- Completion roomy enough for all modules occurring in comparison. -/
structure Roomy (s : I → Scroll E) (Δ X L : Type)
    (u : Ultrafilter I) (κ : I → Cardinal.{0}) : Prop where
  solution : ∀ᶠ i in u, Cardinal.mk (Δ → X) ≤ κ i
  wire : ∀ᶠ i in u, Cardinal.mk (Δ → L) ≤ κ i
  test : ∀ᶠ i in u, Cardinal.mk ((s i).bill Δ).H ≤ κ i

variable [Fintype Δ] {w r : ℕ}

/-- Literal split comparison after completion. The archimedean side is
the batch observed at all standard depths. **Any** projection meeting
the leading condition induces the comparison, and the lift is
available using **any** marker section. -/
structure Unfurled (g : Gaze E X) (L : Type) [AddCommGroup L] [Module E.R L]
    (Δ : Type) [Fintype Δ] (l : Filter I) (s : I → Scroll E) (w r : ℕ)
    (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ) : Prop where
  hasProjection : ∃ f : Ray X Δ s, Leads g l s f
  hasWire : ∃ j : L →ₗ[E.R] X, g.Wire j
  sightStone : T.target.Stone ((g.batch Δ).Sight T)
  fullStone : T.target.Stone (Arrival s Δ T).H
  shavedStone : T.target.Stone (Arrival s Δ T).Y
  rank : T.target.length ((g.batch Δ).Sight T) = Fintype.card Δ * w
  shaved : T.target.length (Arrival s Δ T).Y = Fintype.card Δ * w
  full : T.target.length (Arrival s Δ T).H = Fintype.card Δ * (w + 2*r)
  split : T.target.length (Arrival s Δ T).hem = Fintype.card Δ * (2*r)
  compared : ∀ (f : Ray X Δ s) (j : L →ₗ[E.R] X), Leads g l s f → g.Wire j →
    (Arrival s Δ T).Compared ((g.batch Δ).see T) (T.lin f)
      (T.lin fun _ ↦ LinearMap.piMap fun _ ↦ j)

private lemma twice : (2 : ℝ≥0∞) * (↑w / 2) = w :=
  ENNReal.mul_div_cancel (by simp) (by simp)

include hu in
private lemma target
    (h : Treaty g Δ l s w r) :
    T.target.length (Arrival s Δ T).Y = Fintype.card Δ * w ∧
    T.target.length (Arrival s Δ T).H = Fintype.card Δ * (w + 2*r) := by
  have amplify (f : I → ℝ≥0∞) (v) (hv : Tendsto f l (𝓝 v)) :
      Tendsto (fun i ↦ Fintype.card Δ * (2 * f i)) u (𝓝 (Fintype.card Δ * (2 * v))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hv.mono_left hu)
      (.inr (by simp))) (.inr (by simp))
  constructor
  · refine tendsto_nhds_unique (T.tendsto_length (fun i ↦ ((s i).bill Δ).Y)) ?_
    simp_rw [one_mul, Scroll.bill_Y]
    simpa only [twice] using amplify _ _ h.shaved
  · refine tendsto_nhds_unique (T.tendsto_length (fun i ↦ ((s i).bill Δ).H)) ?_
    simp_rw [one_mul, Scroll.bill_H]
    simpa only [mul_add, twice] using amplify _ _ h.full

include hu in
theorem Treaty.unfurls (h : Treaty g Δ l s w r) (stamp : g.Seal L w)
    (room : Roomy s Δ X L u κ) :
    Unfurled g L Δ l s w r T := by
  obtain ⟨ny, nh⟩ := target hu T h
  have y : T.target.Stone (Arrival s Δ T).Y := T.stone _
    (room.test.mono fun i hi ↦
      (Cardinal.mk_le_of_surjective ((s i).bill Δ).onto).trans hi)
  have v := (g.batch Δ).stone T room.solution
  have m : (g.batch Δ).mass = Fintype.card Δ * w := by rw [g.batch_mass, h.rank]
  have n := ((g.batch Δ).length T room.solution).trans m
  have fin : (Fintype.card Δ : ℝ≥0∞) * w ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (by simp)
  refine ⟨h.sends, stamp.connects, v, T.stone _ room.test, y, n, ny, nh, ?_, ?_⟩
  · apply (ENNReal.add_right_inj (ny ▸ fin)).mp
    rw [(Arrival s Δ T).width, nh, ny, mul_add]
  · intro f j hf hj
    refine Scroll.compare ((g.batch Δ).wire_iso T room.solution (m ▸ fin)
      (g.batch_wire Δ hj) ?_ room.wire)
      (hf.ker hu T) v y (n ▸ fin) (ny.trans n.symm).le
    rw [E.length_pi]
    simp_rw [stamp.exact_length, m]
    simp

/-- Existence, in particular. -/
theorem Treaty.exists_unfurled [l.NeBot] (h : Treaty g Δ l s w r)
    (stamp : g.Seal L w) (complete : Point.Completion) :
    ∃ (u : Ultrafilter I) (κ : I → Cardinal.{0}) (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ),
      (u : Filter I) ≤ l ∧ Roomy s Δ X L u κ ∧ Unfurled g L Δ l s w r T := by
  let u := Ultrafilter.of l
  have hu : (u : Filter I) ≤ l := Ultrafilter.of_le l
  let κ := fun i ↦ Cardinal.mk (Δ → X) ⊔ Cardinal.mk (Δ → L) ⊔
    Cardinal.mk ((s i).bill Δ).H
  have room : Roomy s Δ X L u κ :=
    ⟨Eventually.of_forall fun _ ↦ le_sup_left.trans le_sup_left,
     Eventually.of_forall fun _ ↦ le_sup_right.trans le_sup_left,
     Eventually.of_forall fun _ ↦ le_sup_right⟩
  obtain ⟨T⟩ := complete (fun _ ↦ E) u (fun _ ↦ 1) κ (by simp) (by simp)
  exact ⟨u, κ, T, hu, room, h.unfurls hu T stamp room⟩

/-! ### Exam side -/

variable {Z : Type} [AddCommGroup Z] [Module E.R Z]

omit [Fintype Δ] in
include hu in
/-- The eventual exam spans in fact become isomorphisms after
completion. We do **not** assert canonicity. -/
theorem Treaty.diplomacy (h : Treaty g Δ l s w r)
    (worth : E.length Z = w / 2 + r)
    {P : I → Submodule E.R Z} (f : ∀ i, P i →ₗ[E.R] (s i).H)
    (hf : ∀ᶠ i in l, Surjective (f i)) :
    Surjective (T.lin f) ∧
    ∃ e : T.Obj (fun i ↦ (s i).H) ≃ₗ[T.target.R] T.Obj (fun _ ↦ Z),
      ∀ x, e (T.lin f x) = T.lin (fun i ↦ (P i).subtype) x := by
  have fin : (w / 2 + r : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by simp) (by simp), by simp⟩
  refine T.comparison_iso f _ fin ?_ ?_ (hf.filter_mono hu) ?_
  · simp_rw [one_mul]
    exact h.full.mono_left hu
  · simp_rw [one_mul, worth]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr fun i ↦ ?_
    rw [one_mul, (P i).ker_subtype, Submodule.map_bot, E.length_bot]

omit [Fintype Δ] in
include hu in
theorem Treaty.honor (h : Treaty g Δ l s w r) (hon : Honor Z l s w r) :
    Nonempty (T.Obj (fun i ↦ (s i).H) ≃ₗ[T.target.R] T.Obj (fun _ ↦ Z)) := by
  classical
  let claim := fun i ↦ ∃ (P : Submodule E.R Z) (f : P →ₗ[E.R] (s i).H), Surjective f
  have a i : ∃ (P : Submodule E.R Z) (f : P →ₗ[E.R] (s i).H), claim i → Surjective f := by
    by_cases ha : claim i
    · obtain ⟨P,f,hf⟩ := ha
      exact ⟨P,f,fun _ ↦ hf⟩
    · exact ⟨⊥, 0, fun c ↦ (ha c).elim⟩
  choose P f hf using a
  exact (h.diplomacy hu T hon.worth f (hon.diplomatic.mono hf)).2.nonempty

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
