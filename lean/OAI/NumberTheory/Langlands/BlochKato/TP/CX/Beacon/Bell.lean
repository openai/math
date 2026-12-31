module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Cable

/-!
# Hitch amplified over a tree

Assume a hitch guarding a unary cost by two seams; also their
regularity as a pair. Then on a whole cut tree containing the
second seam, the first seam is still regular.

-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

variable {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {x y : ℕ} {A B : HS I G} {q : HP I G} {K : Set (HD I G)}
variable {R : Type} [Ring R] {F : Fabric R (HD I G)}

theorem bell {T} (u : p.Use F) (tree : LoomTree (hRoad I G) T K)
    (mem : seam x y B ∈ K)
    (h : Hitch π S p x y A B (mark x q)) (nn : 0 ≤ q)
    (base : F.Monic {seam x y B} (seam x y A)) :
    F.Monic K (seam x y A) := by
  obtain ⟨-,Q,a,r,guard⟩ := h
  have k := base.relay_ok (guard u)
  have m := tree.monic_mark u.loom x (add_nonneg nn (r.1.nonneg.trans r.1.smaller))
  rw [map_add] at m
  exact m.by_relay base.nonneg (k.restrict (F.covers_subset
    (Set.singleton_subset_iff.mpr mem)))

variable {z : ℕ} {c : Cable I G} {H : HS I G}

abbrev Rings (π : I.Blocks) (S : Finset (Place ℚ)) (p : Panel G) (x z : ℕ)
    (c : Cable I G) (H : HS I G) :=
  Hitch π S p z x (turn c.g) (turn H) (coin S z)

open scoped Studio.Slices Studio.RowGrowth

theorem Cable.OK.rings [HitchAPI G] (h : c.OK p) (ne : x ≠ z)
    (trial : Trial p.P H)
    (big : ∀ v, Place.infinite v ∈ S) (long : LongBlocks π) :
    Rings π S p x z c H :=
  h.buzz.hitch trial ne.symm big long (by row_growth [])

theorem Rings.clear {T} (rings : Rings π S p x z c H) (h : c.OK p)
    (u : p.Use F) (tree : LoomTree (hRoad I G) T K)
    (ne : x ≠ z) (trial : Trial p.P H)
    (mem : seam x z H ∈ K) (y : ℕ) :
    (c.fuse S x y z).g.Clear F K := by
  refine ⟨bell u tree (by rw [seam_turn]; exact mem) rings
    (HP.stamp_nonneg _ (pow_nonneg HB.invScale_nonneg _)) ?_, rfl⟩
  exact u.apart ne.symm (turn_nonneg.mpr h.buzz.nonneg) (turn_nonneg.mpr trial.nonneg)
    h.buzz.short.turn trial.short.turn rings.1

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
