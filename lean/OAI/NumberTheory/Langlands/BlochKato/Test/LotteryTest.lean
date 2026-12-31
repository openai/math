module

public import OAI.NumberTheory.Langlands.BlochKato.Lottery
public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lotteries of tests

Convex combinations preserve admissibility of augmentations, and their
stronger properties over cones (`Works`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

namespace Test

lemma nil_law (G : Geo K) : (nil G).Law :=
  ⟨fun i => i.elim, fun i => i.elim⟩

lemma nil_adds (G : Geo K) : (nil G).Adds := fun i => i.elim

set_option backward.isDefEq.respectTransparency.types false in
lemma nil_value (z : (nil G).Refs A) (x) : (nil G).value z x = 0 := by
  simp [value, nil]

lemma single_law {H : Geo K} {J : Interaction G H} (h : J.Law) {w} (hw : 0 ≤ w) :
    (single J w).Law := ⟨fun _ => h, fun _ => hw⟩

lemma single_adds {H : Geo K} {J : Interaction G H} (h : J.Adds) (w) :
    (single J w).Adds := fun _ => h

set_option backward.isDefEq.respectTransparency.types false in
lemma single_value {H : Geo K} (J : Interaction G H) (w) (z : (single J w).Refs A) (x) :
    (single J w).value z x = w * J x (z ()) := by
  simp [value, single]

variable {T U : Test G}

lemma Law.scale (ht : T.Law) {c} (hc : 0 ≤ c) : (T.scale c).Law :=
  ⟨ht.law, fun i => mul_nonneg hc (ht.nonneg i)⟩

lemma Adds.scale (ht : T.Adds) (c) : (T.scale c).Adds := ht

lemma Law.append (ht : T.Law) (hu : U.Law) : (T.append U).Law := by
  constructor
  · rintro (i|i)
    · exact ht.law i
    · exact hu.law i
  · rintro (i|i)
    · exact ht.nonneg i
    · exact hu.nonneg i

lemma Adds.append (ht : T.Adds) (hu : U.Adds) : (T.append U).Adds := by
  rintro (i|i)
  · exact ht i
  · exact hu i

variable (T U)

lemma scale_value (c) (z : T.Refs A) (x) : (T.scale c).value z x = c * T.value z x := by
  unfold value
  rw [Finset.mul_sum]
  change ∑ i, (c * T.w i) * _ = _
  simp_rw [mul_assoc]; rfl

lemma append_value (z : (T.append U).Refs A) (x) :
    (T.append U).value z x =
      T.value (fun i => z (.inl i)) x + U.value (fun i => z (.inr i)) x := by
  unfold value
  change ∑ _ : T.ι ⊕ U.ι, _ = _
  rw [Fintype.sum_sum_type]
  rfl

lemma concat_value (z : T.Refs A) (w : U.Refs A) (x) :
    (T.append U).value (T.concat U z w) x = T.value z x + U.value w x :=
  append_value T U (T.concat U z w) x

end Test

variable {T : Test G} {L : Lottery} {U : L → Test G}
  {read : ∀ {A}, T.Refs A → ∀ k, (U k).Refs A}

/-- Reading one test as a convex combination of tests. -/
structure Test.Sample (T : Test G) (L : Lottery) (U : L → Test G)
    (read : ∀ {A}, T.Refs A → ∀ k, (U k).Refs A) : Prop where
  tens {A B : Lab K} (z : T.Refs A) (w : T.Refs B) (k) :
    read (T.tens z w) k = (U k).tens (read z k) (read w k)
  value {A : Lab K} (z : T.Refs A) (x) :
    T.value z x = L.avg (fun k => (U k).value (read z k) x)

namespace Test.Sample

variable {f : Family G}

private lemma total (h : T.Sample L U read) (z : T.Refs A) (x) :
    f A x + T.value z x = L.avg (fun k => f A x + (U k).value (read z k) x) := by
  simp [h.value]

lemma admits (h : T.Sample L U read) (hu : ∀ k, f.Admits (U k)) : f.Admits T := by
  intro A z
  refine ⟨(f A).concave.1, ?_⟩
  intro x hx y hy t ht ht'
  simp only [h.total, ← L.avg_mul_left, ← L.avg_add]
  exact L.avg_le fun k => (hu k _).2 hx hy ht ht'

private lemma aug_eq (ht : T.Law) (ha : f.Admits T) (z : T.Refs A) (x) :
    f.aug T z x = f A x + T.value z x := by
  have he : Continuous (T.value z) := by
    unfold Test.value
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    apply LipschitzWith.continuous (K := ⟨dist (z i) 0, dist_nonneg⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    have hh := ht.law i
    have h x y := hh.lip x y (z i) 0
    simp only [hh.zero_right, sub_zero] at h
    rw [abs_sub_le_iff]
    exact ⟨h x y, dist_comm x y ▸ h y x⟩
  exact (f A).perturb_apply he (ha z) x

lemma aug (h : T.Sample L U read) (ht : T.Law) (hs : ∀ k, (U k).Law)
    (hu : ∀ k, f.Admits (U k)) (z : T.Refs A) (x) :
    f.aug T z x = L.avg fun k => f.aug (U k) (read z k) x := by
  rw [aug_eq ht (h.admits hu), h.total]
  exact L.avg_congr fun k => (aug_eq (hs k) (hu k) _ _).symm

lemma works (h : T.Sample L U read) (ht : T.Law) (ha : T.Adds)
    (hu : ∀ k, f.Works (U k)) : f.Works T := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty L)
  refine ⟨(hu k₀).law, (hu k₀).adds, ht, ha, h.admits (fun k => (hu k).admits), ?_⟩
  intro A B z w
  dsimp
  intro x hx
  have g (k) := (hu k).projects (read z k) (read w k) x hx
  refine ⟨(g k₀).1, ?_⟩
  have eqn := h.aug ht (fun k => (hu k).testLaw) (fun k => (hu k).admits) (T.tens z w)
  rw [eqn, eqn]
  exact L.avg_le fun k => by rw [h.tens]; exact (g k).2

end Test.Sample
end OAI.NumberTheory.Langlands.BlochKato
