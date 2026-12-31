module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Spun
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Stair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Price.Cross

/-!
# Negative layers on finitely many pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

private theorem other {r q : Pair} (h : r ≠ q) :
    (r.i ≠ q.i ∧ r.j ≠ q.i) ∨ (r.i ≠ q.j ∧ r.j ≠ q.j) := by
  have : ¬ (r.i = q.i ∧ r.j = q.j) := fun e => h (Pair.ext e.1 e.2)
  have := r.lt
  have := q.lt
  omega

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {L : Type} [ConditionallyCompleteLattice L] [OrderBot L]
variable {w t : Weight} {W : Box (Pole K) → L} {B C : Box (Pole K)} {P : Packets K}
  {s u : Thread K}

def flood (W : Box (Pole K) → L) (s : Thread K) (B : Box (Pole K)) :=
  ⨅ r : Pair, soak W r.i r.j (s r) B

private def pair0 : Pair := ⟨0,1,Nat.zero_lt_succ _⟩

theorem le_flood {x : L} :
    x ≤ flood W s B ↔ ∀ r : Pair, x ≤ soak W r.i r.j (s r) B := by
  let : Nonempty Pair := ⟨pair0⟩
  exact ⟨fun h r => h.trans (meet_le _ r), le_ciInf⟩

theorem flood_on (r : Pair) : flood W s B ≤ soak W r.i r.j (s r) B :=
  le_flood.mp le_rfl r

theorem flood_le : flood W s B ≤ W B := (flood_on pair0).trans sieve_le

theorem flood_anti (le : s ≤ u) : flood W u B ≤ flood W s B :=
  le_flood.mpr fun r => (flood_on r).trans (soak_anti (le r))

theorem flood_soak (r : Pair) (p) :
    soak (flood W s) r.i r.j p B ≤ soak (soak W r.i r.j (s r)) r.i r.j p B :=
  le_sieve.mpr ⟨sieve_le.trans (flood_on r),
    fun _ _ h => (sieve_hit h).trans (sup_le_sup (flood_on r) (flood_on r))⟩

variable [Ranked L] [Valley L]

theorem Rect.flood_zero [HaveEdgeGeometry] (h : Rect t W) : flood W 0 = W := by
  funext B
  exact le_antisymm flood_le <| le_flood.mpr fun r => by
    rw [Finsupp.zero_apply,h.soak_zero r.ne]

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} [Fine K] [HaveEdgeGeometry] [Mirror R]

namespace Price
variable (f : P.Feasible R) (h : Price (coin R) t W)
include f h

omit [Fine K] in
private theorem same_next (r : Pair) {p q : Seam K}
    (pm : p ∈ P.null) (pn : 0 ≤ p) (qm : q ∈ P.null) (qn : 0 ≤ q) :
    soak (soak W r.i r.j p) r.i r.j q = soak W r.i r.j (p+q) := by
  have a := h.soaked r.ne ⟨pn,P,f,pm⟩
  have b := a.soaked r.ne ⟨qn,P,f,qm⟩
  have c := h.soaked r.ne ⟨add_nonneg pn qn,P,f,P.null.add_mem pm qm⟩
  funext B
  exact eq_of_le_of_rk_ge (h.toRect.soak_add_le a.toRect r.ne)
    (by rw [b.len,c.len,Weight.drench_more])

theorem flood_step (r : Pair) {p : Seam K} (pm : p ∈ P.null) (pn : 0 ≤ p)
    (m : Plain P s) (n : 0 ≤ s) :
    flood W (Finsupp.single r p + s) = flood (soak W r.i r.j p) s := by
  funext B
  let X := flood W (Finsupp.single r p + s) B
  have one : X ≤ soak W r.i r.j (p + s r) B := by
    simpa [X] using flood_on (W := W) (B := B) (s := Finsupp.single r p + s) r
  have weak : X ≤ soak W r.i r.j p B :=
    one.trans (soak_anti (le_add_of_nonneg_right (n r)))
  have same := same_next f h r pm pn (m r) (n r)
  have cross (q) (ne : r ≠ q) :=
    h.cross (B := B) (q := s q) r.ne ⟨pn,P,f,pm⟩ q.ne (other ne)
  apply le_antisymm
  · refine le_flood.mpr fun q => ?_
    by_cases e : r = q
    · subst q; rw [same]; exact one
    rw [cross q e]
    refine le_inf weak ?_
    simpa [e] using flood_on (W := W) (B := B) (s := Finsupp.single r p + s) q
  refine le_flood.mpr fun q => (flood_on q).trans ?_
  by_cases e : r = q
  · subst q; simp [same]
  rw [cross q e]
  simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm e),zero_add] using inf_le_right

/-- Preservation of sharpness under a whole thread. -/
theorem flooded (m : Plain P s) (n : 0 ≤ s) :
    Price (coin R) (t.lift (-pullout P s)) (flood W s) := by
  revert t W
  refine m.build n (H := fun u => ∀ {t W}, Price (coin R) t W →
    Price (coin R) (t.lift (-pullout P u)) (flood W u)) ?_ ?_
  · intro t W h
    rwa [h.toRect.flood_zero,map_zero,neg_zero,Weight.lift_zero]
  intro r p u pm pn m n ih t W h
  rw [h.flood_step f r pm pn m n, map_add,pullout_single,neg_add,← Weight.lift_lift]
  exact ih (h.soaked r.ne ⟨pn,P,f,pm⟩)

omit [Fine K] in
/-- Inclusion for through-test with arbitrary seam p. -/
theorem after_flood (m : Plain P s) (n : 0 ≤ s) (r : Pair)
    (p : Seam K) (B) :
    soak (flood W s) r.i r.j p B ≤ flood W (s + Finsupp.single r p) B := by
  refine le_flood.mpr fun q => ?_
  by_cases e : r = q
  · subst q
    rw [Finsupp.add_apply,Finsupp.single_eq_same]
    exact (flood_soak r p).trans (h.toRect.soak_add_le
      (h.soaked r.ne ⟨n r,P,f,m r⟩).toRect r.ne)
  rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm e),add_zero]
  exact sieve_le.trans (flood_on q)

theorem flood_after (m : Plain P s) (n : 0 ≤ s)
    (r : Pair) {p : Seam K} (pm : p ∈ P.null) (pn : 0 ≤ p) :
    flood W (s + Finsupp.single r p) = soak (flood W s) r.i r.j p := by
  have a := (h.flooded f m n).soaked r.ne ⟨pn,P,f,pm⟩
  have b := h.flooded f (m.add (.single r pm)) (add_nonneg n (Finsupp.single_nonneg.mpr pn))
  funext B
  symm
  apply eq_of_le_of_rk_ge (h.after_flood f m n r p B)
  rw [b.len,a.len,map_add,pullout_single,neg_add,Weight.drench,Weight.lift_lift]

end Price
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
