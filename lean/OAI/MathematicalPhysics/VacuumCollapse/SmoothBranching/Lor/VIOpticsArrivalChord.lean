module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

/-!
# Chords and barriers in flat coordinates
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {M : Mfd 4} {g : Lor M} {A B : Set M} {p q : M}

/-- Restrict a trip if the diamond stays inside. -/
public lemma Causal.restrict_diamond (h : g.Causal A p q)
    (sub : ∀ z, g.Causal A p z → g.Causal A z q → z ∈ B) :
    g.Causal B p q := by
  obtain ⟨γ, c, m, rfl, rfl⟩ := h
  exact ⟨γ, c, fun _ ht => sub _
    (c.causal_of_le m ht.1 (Icc_subset_Icc le_rfl ht.2))
    (c.causal_of_le m ht.2 (Icc_subset_Icc ht.1 le_rfl)), rfl, rfl⟩

/-- Restrict a timelike trip if the open diamond stays inside. -/
public lemma Chron.restrict_diamond [PathCalc] (h : g.Chron A p q) (hp : p ∈ B) (hq : q ∈ B)
    (sub : ∀ z, g.Chron A p z → g.Chron A z q → z ∈ B) :
    g.Chron B p q := by
  obtain ⟨γ, c, m, rfl, rfl⟩ := h
  refine ⟨γ, c, ?_, rfl, rfl⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | l
  · exact hp
  rcases ht.2.eq_or_lt with rfl | r
  · exact hq
  exact sub _ (c.chron_of_lt m l (Icc_subset_Icc le_rfl ht.2))
    (c.chron_of_lt m r (Icc_subset_Icc ht.1 le_rfl))

variable {v : V 4}

public lemma HoldsAlong.mono_dom {R S : M → M → Prop} (h : HoldsAlong R A p v)
    (hp : p ∈ A) (k : ∀ y ∈ A, ∀ z ∈ A, R y z → S y z) :
    HoldsAlong S A p v := by
  obtain ⟨D, nd, r⟩ := h
  refine ⟨D, nd, ?_⟩
  filter_upwards [self_mem_nhdsWithin, r] with y hy i
  exact fun c hc => ⟨fun cp => k p hp y hy ((i c hc).1 cp),
    fun cn => k y hy p hp ((i c hc).2 cn)⟩

variable {G : Lor (flat 4)} {U : Set (V 4)} {x y : V 4} {f : V 4 → ℝ}
  {f' : V 4 →L[ℝ] ℝ}

/-- Strict increase on short chords. -/
public lemma holdsAlong_lt (df : HasFDerivAt f f' x) (pos : 0 < f' v) :
    HoldsAlong (M := flat 4) (fun y z => f y < f z) U x v := by
  let d (z : V 4 × ℝ) := z.1 - x
  let b (z : V 4 × ℝ) := (z.1, z.2 • d z)
  let l := comap b (𝓝 x ×ˢ 𝓝 v)
  have lim : Tendsto b l (𝓝 x ×ˢ 𝓝 v) := tendsto_comap
  have dlim : Tendsto d l (𝓝 0) := by
    rw [← sub_self x]
    exact lim.fst.sub tendsto_const_nhds
  have ds : Tendsto (fun z => z.2 • d z) l (𝓝 v) := lim.snd
  have ev : ∀ᶠ z in l, 0 < z.2 * (f z.1 - f x) := by
    have t := (hasFDerivWithinAt_univ.mpr df).lim dlim (Eventually.of_forall fun _ => trivial) ds
    simp only [d, add_sub_cancel] at t
    exact t (lt_mem_nhds pos)
  obtain ⟨T, tn, sub⟩ := mem_comap.mp ev
  obtain ⟨A, an, D, dn, s⟩ := mem_prod_iff.mp tn
  refine ⟨D, dn, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds an] with y hy
  intro c hc
  have p : 0 < c * (f y - f x) := sub (show b (y,c) ∈ T from s ⟨hy, hc⟩)
  rcases mul_pos_iff.mp p with h | h
  · exact ⟨fun _ => sub_pos.mp h.2, fun n => (h.1.not_gt n).elim⟩
  · exact ⟨fun n => (h.1.not_gt n).elim, fun _ => sub_neg.mp h.2⟩

/-- Local barrier test. -/
lemma barrier_chords (hf : ContinuousOn f U) (hx : x ∈ U)
    (test : f x = 0 → 0 < fderiv ℝ f x v) :
    HoldsAlong (M := flat 4) (fun y z => 0 ≤ f y → 0 < f z) U x v := by
  rcases lt_trichotomy (f x) 0 with l | e | r
  · refine ⟨univ, univ_mem, ?_⟩
    filter_upwards [hf x hx (gt_mem_nhds l)] with y ly
    exact fun _ _ => ⟨fun _ h => (l.not_ge h).elim, fun _ h => (not_lt_of_ge h ly).elim⟩
  · have p := test e
    have d : DifferentiableAt ℝ f x := by
      by_contra n
      rw [fderiv_zero_of_not_differentiableAt n] at p
      exact lt_irrefl _ p
    exact (holdsAlong_lt d.hasFDerivAt p).mono_dom hx (fun _ _ _ _ l s => s.trans_lt l)
  · refine ⟨univ, univ_mem, ?_⟩
    filter_upwards [hf x hx (lt_mem_nhds r)] with y ry
    exact fun _ _ => ⟨fun _ _ => ry, fun _ _ => r⟩

variable [PathTheory]

/-- Barrier for causal paths if the gradient at the zero set is temporal. -/
public lemma Causal.strict_barrier (h : G.Causal U x y) (hg : G.GoodOn U) (ne : x ≠ y)
    (hf : ContinuousOn f U)
    (test : ∀ z ∈ U, f z = 0 → ∀ v, G.causal z v → v ≠ 0 → 0 < fderiv ℝ f z v) :
    0 ≤ f x → 0 < f y :=
  h.of_chords hg ne (fun y z => 0 ≤ f y → 0 < f z) (fun i j k => j (i k).le)
    (fun z hz v c n => barrier_chords hf hz (fun e => test z hz e v c n))

/-- Barrier for chronological paths if timelike vectors cross positively. -/
public lemma Chron.strict_barrier (h : G.Chron U x y) (hf : ContinuousOn f U)
    (test : ∀ z ∈ U, f z = 0 → ∀ v, G.time z v → 0 < fderiv ℝ f z v) :
    0 ≤ f x → 0 < f y :=
  h.of_chords (fun y z => 0 ≤ f y → 0 < f z) (fun i j k => j (i k).le)
    (fun z hz v t => barrier_chords hf hz (fun e => test z hz e v t))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
