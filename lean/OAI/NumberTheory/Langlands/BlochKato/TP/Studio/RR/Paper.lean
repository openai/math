module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Flood

/-!
# A negative layer law suffices

Signed information in a lattice is given by sharp prices at each null
thread and a single-step negative seam rule.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]

structure Paper (P : Packets K) (R : Rates K) (t : Weight)
    (w : Thread K → Box (Pole K) → L) : Prop where
  price {s} : Plain P s → Price (coin R) (t.atThread P s) (w s)
  single {s} (m : Plain P s) (r : Pair) {p} (pm : p ∈ P.null) (pn : 0 ≤ p) :
    w (s - Finsupp.single r p) = soak (w s) r.i r.j p

variable {R : Rates K} [Fine K] [HaveEdgeGeometry] [Mirror R]

namespace Paper

variable {P : Packets K} {t : Weight} {w : Thread K → Box (Pole K) → L}
  (h : Paper P R t w) (f : P.Feasible R) {s u v : Thread K} {B C : Box (Pole K)}
include h f

theorem layer (m : Plain P s) (n : Plain P u) (nn : 0 ≤ u) :
    w (s-u) = flood (w s) u := by
  refine n.build nn (H := fun u => w (s-u) = flood (w s) u)
    (by rw [sub_zero, (h.price m).toRect.flood_zero]) ?_
  intro r p u pm pn n nn ih
  rw [add_comm, ← sub_sub, h.single (m.sub n) r pm pn, ih,
    (h.price m).flood_after f n nn r pm pn]

theorem from_above (m : Plain P s) (n : Plain P u) (le : s ≤ u) :
    w s = flood (w u) (u-s) := by
  simpa using h.layer f n (n.sub m) (sub_nonneg.mpr le)

theorem mono (m : Plain P s) (n : Plain P u) (le : s ≤ u) (bc : B ≤ C) :
    w s B ≤ w u C := by
  rw [h.from_above f m n le]
  exact flood_le.trans ((h.price n).toRect.mono bc)

theorem through (m : Plain P s) (n : Plain P u) (r : Pair) {p}
    (le : s - Finsupp.single r p ≤ u) (bc : B ≤ C) :
    soak (w s) r.i r.j p B ≤ w u C := by
  obtain ⟨v,q,_,ls,lu⟩ := upper_thread P s u
  apply le_trans _ ((h.price n).toRect.mono bc)
  rw [h.from_above f m q ls,h.from_above f n q lu]
  apply ((h.price q).after_flood f (q.sub m) (sub_nonneg.mpr ls) r p B).trans
  apply flood_anti
  exact (sub_le_sub_left le v).trans_eq (by abel)

private theorem view (m : Plain P s) (q : Plain P v) (l : s ≤ v)
    (bc : B ≤ C) (r : Pair) :
    w v B ⊓ w s C ≤ soak (w v) r.i r.j ((v-s) r) B := by
  have n := q.sub m
  have a : 0 ≤ v-s := sub_nonneg.mpr l
  rw [h.from_above f m q l,
    ← (h.price q).soak_pull r.ne ⟨a r, P, f, n r⟩ bc]
  exact inf_le_inf le_rfl (flood_on r)

theorem meet (m : Plain P s) (n : Plain P u) (k : Plain P v)
    (bd : ∀ r z, min (s r z) (u r z) ≤ v r z) :
    w s B ⊓ w u C ≤ w v (B ⊓ C) := by
  obtain ⟨a,_,_,sa,ua⟩ := upper_thread P s u
  obtain ⟨b,q,_,ab,vb⟩ := upper_thread P a v
  have sb := sa.trans ab
  have ub := ua.trans ab
  have ambient : w s B ⊓ w u C ≤ w b (B ⊓ C) := by
    rw [← (h.price q).meet]
    exact inf_le_inf (h.mono f m q sb le_rfl) (h.mono f n q ub le_rfl)
  rw [h.from_above f k q vb]
  refine le_flood.mpr fun r =>
    (le_inf ((le_inf ambient inf_le_left).trans (view h f m q sb inf_le_left r))
      ((le_inf ambient inf_le_right).trans (view h f n q ub inf_le_right r))).trans ?_
  apply (h.price q).toRect.soak_sup r.ne
  intro z
  change b r z - v r z ≤ max (b r z - s r z) (b r z - u r z)
  rcases min_le_iff.mp (bd r z) with l|l
  · exact (sub_le_sub_left l _).trans (le_max_left ..)
  · exact (sub_le_sub_left l _).trans (le_max_right ..)

end Paper
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
