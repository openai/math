module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fanout
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bids

/-!
# Price and tree tools for stars
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open Fabric

section

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : Panel K} {x y : ℕ} {s : Finset ℕ} {J : Set (HD I K)}

lemma Fanout.tree (h : Fanout p x y s J) : LoomTree (hRoad I K) (insert x s) J := by
  induction h with
  | nil => simpa using LoomTree.nil x
  | leaf _ hx _ hz _ he ih =>
      rw [Finset.insert_comm]
      apply ih.insert_seam (Finset.mem_insert_self _ _)
        (by simp [hx.symm, hz]) he.nonneg he.short he.short.turn

lemma Fanout.planted {E : HS I K} (h : Fanout p x y s J) (hxy : x ≠ y)
    (he : 0 ≤ E) (hs : E.Short) :
    LoomTree (hRoad I K) (insert y (insert x s)) (insert (seam x y E) J) :=
  h.tree.insert_seam (Finset.mem_insert_self _ _)
    (by simp [hxy.symm, h.not_y]) he hs hs.turn

namespace HS.Familiar

variable {P : Packets K} {E : HS I K}

lemma mass_left_nano (he : E.Familiar P) : E.mass ≪ₙ 1 := by
  obtain ⟨_,_,_,ht,hc,hy⟩ := he
  exact ht.left.trans (ht.dab.share_left hc hy)

lemma mass_right_nano (he : E.Familiar P) : (turn E).mass ≪ₙ 1 := by
  obtain ⟨_,_,_,ht,_,hy⟩ := he
  exact ht.right.trans hy

lemma allows_pair (he : E.Familiar P) :
    ∃ a b, P.HAllows E a b ∧ a ≪ₙ 1 ∧ b ≪ₙ 1 := by
  obtain ⟨_,_,_,ht,hc,hy⟩ := he
  obtain ⟨a,b,h,ha,hb⟩ := ht.allows
  exact ⟨a,b,h,ha.trans (ht.dab.share_left hc hy),hb.trans hy⟩

lemma bid_reverse (he : E.Familiar P) : ∃ a b, a ≪ₙ 1 ∧ b ≪ₙ 1 ∧
    ∀ {rug hot U i j}, Bid (P.hbed I rug) hot U i j (polarity hot (-E)) a b := by
  obtain ⟨a,b,h,ha,hb⟩ := he.allows_pair
  refine ⟨_,_,ha.add_left he.mass_left_nano,hb.add_left he.mass_right_nano, ?_⟩
  intro _ _ _ _ _
  exact h.neg.bid (by simp) (by simp)

end HS.Familiar

end

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {p : Panel K} {x y : ℕ} {s : Finset ℕ} {J : Set (HD I K)}

/-- Uniform price for rooting at x, independent of fabric and polarity. -/
lemma Fanout.steer [PaletteAPI K] (h : Fanout p x y s J) :
    ∃ k, k ≪ₙ 1 ∧ ∀ {R : Type} [Ring R] {F : Fabric R (HD I K)} {hot}, p.Use F →
      F.Steer (p.bed I) (hRoad I K) hot x J 0 s k := by
  induction h with
  | nil =>
    exact ⟨0, by simpa using (HB.const_nano_one (I := I) 0), fun use => .nil use.loom.ok⟩
  | leaf _ hx _ hz _ he ih =>
    obtain ⟨k, hk, hu⟩ := ih
    obtain ⟨k', hk', hg⟩ := he.guided hx
    refine ⟨k + k', hk.add_left hk', ?_⟩
    intro _ _ _ hot use
    simpa only [add_zero] using (hu (hot := hot) use).add_leaf (hg.plain use) hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
