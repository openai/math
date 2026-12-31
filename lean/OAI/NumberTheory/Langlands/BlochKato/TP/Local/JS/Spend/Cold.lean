module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone
import Mathlib.Tactic.Linarith

/-!
# Spending finite-place hits

A too-negative x-width relative to y gives no sections of a one-seam slot.
More precisely, detect sections via any family of disjoint x cuts of sufficiently large total width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio

variable {R P S : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]

structure Spend (F : Fabric R (Twist P S)) (t : Bed P S ℝ) (x y : ℕ) (c : Twist P S)
    (C : ℝ) : Prop where
  aligned : F.Aligned t
  ne : x ≠ y
  nonneg : 0 ≤ c
  monic (p : P) (h : 0 ≤ p) : F.Monic {c} (mark x p)
  swap (u : ℝ) (h : 0 ≤ u) : ∃ p q : P,
    F.Relay c (mark y q) (mark x p) ∧ t.pole p ≤ C * (u+1) ∧ u ≤ t.pole q

variable {F : Fabric R (Twist P S)} {t : Bed P S ℝ}
  {x y : ℕ} {c d : Twist P S} {C : ℝ}

namespace Spend

variable (h : Spend F t x y c C)
include h

private lemma base (s : Pair →₀ S) :
    ∃ B, 0 ≤ B ∧ ∀ {d : Twist P S}, d.2 = s →
      t.w d x ≤ -B → t.w d y ≤ -B →
      ∀ z : (F.slot {c} d).cycles 0, z = 0 := by
  let I : Finset ℕ := {x,y}
  have hc : (I.card : ℤ) = 2 := by simp [I,h.ne]
  obtain ⟨σ,m⟩ := h.aligned.ok.pays I s
  obtain ⟨τ,n⟩ := h.aligned.ok.pays I (s-c.2)
  refine ⟨max 0 (max (max (t.due σ x) (t.due σ y)) (max (t.due τ x) (t.due τ y))),
    le_max_left .., ?_⟩
  intro d e hx hy z
  have aux (d : Twist P S) (k : t.Cold I d) : (F.slot ∅ d).AtLeast 2 :=
    (((F.rf ∅ d).quasi_of_bijective (F.rf_empty_bij d)).atLeast_iff.mp <|
      hc ▸ h.aligned.lower I k)
  simp only [neg_sup, le_min_iff] at hx hy
  have v := aux d (by
    refine ⟨σ,by rwa [e], fun i hi => ?_⟩
    simp [I] at hi
    rcases hi with rfl|rfl
    · exact hx.2.1.1
    · exact hy.2.1.2) 0 (by decide)
  have w := aux (d-c) (by
    refine ⟨τ, by simpa [e], fun i hi => ?_⟩
    apply le_trans (h.aligned.ok.w_mono (sub_le_self d h.nonneg) i)
    simp [I] at hi
    rcases hi with rfl|rfl
    · exact hx.2.2.1
    · exact hy.2.2.2) 1 (by decide)
  refine (h.aligned.pos.slot _ _).cycle_zero ?_ z
  rw [show ({c} : Set _) = insert c ∅ by simp]
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  obtain ⟨p,hp⟩ := ((((F.monic_empty h.nonneg).short d).exact_H_δ 0 1 rfl) (a-b)).mp (w.elim ..)
  rw [← hp, v.elim p 0, map_zero]

omit h [Turn S] in
private lemma lift {K : Set (Twist P S)} {p} (hp : F.Monic K p) (z : (F.slot K d).cycles 0)
    (van : (F.cut K p d).f z = 0) :
    ∃ z' : (F.slot K (d-p)).cycles 0, (F.up K (sub_le_self d hp.nonneg)).f z' = z := by
  obtain ⟨a,ha,hz⟩ := (hp.short d).lift z.2.1 van
  exact ⟨⟨a,ha,(hp.short d).cycle ha (by rw [hz]; exact z.2.2)⟩, hz⟩

theorem threshold (s : Pair →₀ S) :
    ∃ b, ∀ {d : Twist P S}, d.2 = s →
      t.w d x + C * max 0 (t.w d y) ≤ b →
      ∀ z : (F.slot {c} d).cycles 0, z = 0 := by
  obtain ⟨B,B₀,base⟩ := h.base s
  refine ⟨-B-C*(B+1), fun {d} e bound z => ?_⟩
  obtain ⟨p,q,k,p₁,q₁⟩ := h.swap (B+max 0 (t.w d y)) (add_nonneg B₀ (le_max_left ..))
  let u := F.up {c} (show d ≤ d+mark x p from le_add_of_nonneg_right k.guard.nonneg)
  obtain ⟨a,ha⟩ := lift k.monic (u.cycles 0 z) (by
    unfold u
    rw [DC.Hom.cycles_val,F.cut_up]
    exact k.guard.zero _ le_rfl _)
  have van := base (by simp [e])
    (by simp [t.w_sub,t.w_add,h.ne.symm]; linarith)
    (by simp [t.w_sub,t.w_add,h.ne]; linarith [le_max_right 0 (t.w d y)]) a
  rw [van,Submodule.coe_zero,map_zero, DC.Hom.cycles_val] at ha
  exact Subtype.ext ((h.monic p (mark_nonneg.mp k.guard.nonneg)).inj_add d
    (ha.symm.trans (map_zero u.f).symm))

theorem detect (s : Pair →₀ S) :
    ∃ b : ℝ, ∀ {ι : Type} (I : Finset ι) (p : ι → P)
      (_ : ∀ i ∈ I, 0 ≤ p i)
      (_ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ⊓ p j = 0)
      {d : Twist P S}, d.2 = s →
      t.w d x + C * max 0 (t.w d y) ≤ b + ∑ i ∈ I, t.pole (p i) →
      ∀ z : (F.slot {c} d).cycles 0,
        (∀ i ∈ I, (F.cut {c} (mark x (p i)) d).f z = 0) → z = 0 := by
  classical
  obtain ⟨b,base⟩ := h.threshold s
  refine ⟨b, ?_⟩
  intro ι I p hp dis d e bound z van
  induction I using Finset.induction_on generalizing d with
  | empty => exact base e (by simpa using bound) z
  | @insert i I hi ih =>
    have ii := Finset.mem_insert_self i I
    have sub : I ⊆ insert i I := Finset.subset_insert ..
    obtain ⟨a,ha⟩ := lift (h.monic _ (hp i ii)) z (van i ii)
    suffices a = 0 by
      rw [this,Submodule.coe_zero,map_zero] at ha
      exact Subtype.ext ha.symm
    refine ih (fun j hj => hp j (sub hj))
      (fun j hj k hk => dis _ (sub hj) _ (sub hk)) (by simp [e]) ?_ a ?_
    · rw [Finset.sum_insert hi] at bound
      simp [t.w_sub,h.ne]
      linarith
    intro j hj
    have ne : i ≠ j := by rintro rfl; contradiction
    have crt := h.aligned.covered x (dis _ ii _ (sub hj) ne)
    apply (crt.waive.cut (Set.singleton_subset_iff.mpr (Set.mem_insert _ ({c} : Set _)))).monic.inj d
    rw [map_zero, ← F.cut_up, ha]
    exact van j (sub hj)

end Spend
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
