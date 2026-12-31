module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Penny
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Lien.Move

/-!
# Tying the needle to the edge

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Scale

variable {I : ℕ → Type}
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {x y : ℕ} {S : Finset (Place ℚ)} {aux : Place ℚ → Place ℚ}
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {v : Place ℚ} {a b : HB I}

namespace Needle

lemma Fits.up_tail {n : Needle F S aux x} (f : n.Fits)
    (ha : 1 ≤ a) (ab : a ≤ b) :
    (F.up ∅ (neg_le_neg (badge_mono ab))).H 1 (n.tail b) = n.tail a := by
  rw [tail,tail, ← barb_natural F (badge_nonneg (zero_le_one.trans ha))
     (badge_mono ab), f.compat ha ab]

/-- A cochain lift of the jet at depth b, in width zero on the edge.
Has a lien at any desired shallower depth and mirrors each pivot
on the corresponding test. -/
lemma Fits.thread {n : Needle F S aux x} (f : n.Fits)
    (E : Set (HD I K)) (ha : 1 ≤ a) (ab : a ≤ b) :
    ∃ z : F.slot E 0,
      Lien (F.up E (neg_nonpos.mpr (badge_nonneg (zero_le_one.trans ha))))
        z ((F.res (Set.empty_subset E) _).H 1 (n.tail a)) ∧
      ∀ v ∈ S,
        ∀ h : 0 ≤ perch x aux v b,
          (F.cut E (pun x v b) _).f ((F.up E h).f z) =
          (F.cut E (pun x v b) _).f (F.castZ E _ (n.pivot v b)).val := by
  obtain ⟨z,hz⟩ := F.rf_surj _ _ (n.jet b).val
  have hb := ha.trans ab
  have b0 := zero_le_one.trans hb

  have l : Lien (F.up ∅ (neg_nonpos.mpr (badge_nonneg b0)))
      ((F.rf ∅ 0).f z) (n.tail b) :=
    barb_lien F (badge_nonneg b0) (by rw [F.res_rf]; exact hz)
  refine ⟨(F.rf E 0).f z, ?_, ?_⟩
  · rw [← f.up_tail ha ab]
    have k := (l.shorten (neg_le_neg (badge_mono ab))
      (neg_nonpos.mpr (badge_nonneg (zero_le_one.trans ha)))).res (Set.empty_subset E)
    rw [F.res_rf] at k; exact k
  · intro v hv h
    have e := (pin_descent F (pun_nonneg (x:=x) b0) (pun_le b0 hv)).trans
      (F.to_up _ h)
    have t := congrArg Subtype.val (f.match_pivot hb hv e)
    change e.map.f (n.jet b).val = _ at t
    rw [← hz] at t
    rw [e.map_rf,F.castZ_val] at t
    rw [F.up_rf,F.castZ_val,F.cut_rf,F.cut_rf]
    have c := congrArg (F.res
      (Set.singleton_subset_iff.mpr (Set.mem_insert (pun x v b) E)) _).f t
    rw [F.res_rf,F.res_rf] at c
    exact c

end Needle

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
