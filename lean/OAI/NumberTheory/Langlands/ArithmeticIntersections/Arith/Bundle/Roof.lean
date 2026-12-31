module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Roofs for rational arrows

A roof `A ← D → B` is compatible with a generic arrow f from A to B if
their generic triangle commutes. We relate rationality to existence of a
roof whose first leg is generically epic (no saturation needed).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac

variable {R : Arith} (A B : R.Bundle) {D E : R.C}

theorem mapIn_injective : Function.Injective (A.mapIn (D := D)) := by
  intro u w h
  apply sub_eq_zero.mp
  apply IsBundle.detect
  rw [AF.map_sub, sub_eq_zero]
  exact A.iso.hom_monic.cancel.mp h

theorem mapIn_seq (i : Mor D E) (u : Mor E A.obj) :
    A.mapIn (i ≫ₐ u) = R.η.map i ≫ₐ A.mapIn u := by
  simp [mapIn]

theorem mapIn_seq_map (u : Mor D A.obj) (f : Mor A.obj B.obj) :
    A.mapIn u ≫ₐ A.map B f = B.mapIn (u ≫ₐ f) := by
  simp [mapIn,map]

theorem mapIn_lift (u : Mor D A.obj) (w : Mor D B.obj) :
    (A.bip B).mapIn (bip.lift u w) = bip.lift (A.mapIn u) (B.mapIn w) := by
  apply bip.ext_in
  · rw [← (A.map_fst B), mapIn_seq_map, map_fst, bip.lift_fst, bip.lift_fst]
  · rw [← (A.map_snd B), mapIn_seq_map, map_snd, bip.lift_snd, bip.lift_snd]

theorem mapIn_zero : A.mapIn (D := D) 0 = 0 := by rw [mapIn, AF.map_zero, Mor.zero_seq]

theorem mapIn_add (u w : Mor D A.obj) : A.mapIn (u + w) = A.mapIn u + A.mapIn w := by
  rw [mapIn, AF.map_add, Mor.add_seq]; rfl

theorem mapIn_epic (u : Mor D A.obj) :
    (A.mapIn u).Epic ↔ (R.η.map u).Epic := by
  refine ⟨fun h => ?_, fun h => h.seq A.iso.hom_epic⟩
  simpa [mapIn] using h.seq A.iso.inv_epic

theorem mapIn_range (u : Mor D A.obj) :
    (A.mapIn u).range = A.fiber u.range := by
  rw [mapIn, Mor.range_seq, fiber, R.exact.sub_range]

variable {A B} {f : Mor A.gen B.gen} {u : Mor D A.obj} {w : Mor D B.obj}

theorem fiber_le_graph_iff :
    (A.bip B).fiber (bip.lift u w).range ≤ f.graph ↔ A.Roof B f u w := by
  rw [← mapIn_range, mapIn_lift, Mor.range_le_iff, Roof]
  change (∀ x, (bip.lift (A.mapIn u) (B.mapIn w)).act x ∈ f.graph) ↔ _
  simp only [bip.lift_apply, Mor.mem_graph, bip.fst_pair, bip.snd_pair]
  constructor
  · intro h; exact Mor.ext fun x => by simpa using h x
  · intro h x; rw [← h]; simp

theorem fiber_graph_iff :
    (A.bip B).fiber (bip.lift u w).range = f.graph ↔
      A.Roof B f u w ∧ (R.η.map u).Epic := by
  constructor
  · intro h
    refine ⟨fiber_le_graph_iff.mp h.le,(A.mapIn_epic _).mp ?_⟩
    rw [← mapIn_range, mapIn_lift] at h
    intro x
    obtain ⟨y,hy⟩ : bip.pair x (f x) ∈ (bip.lift (A.mapIn u) (B.mapIn w)).range := by
      rw [h]
      simp
    exact ⟨y, by simpa using congrArg bip.fst.act hy⟩
  · rintro ⟨hr,hu⟩
    unfold Roof at hr
    rw [← mapIn_range, mapIn_lift, ← bip.range_graph]
    have hh : bip.lift (A.mapIn u) (B.mapIn w) =
        A.mapIn u ≫ₐ bip.lift (aid _) f := by
      apply bip.ext_in <;> simp [hr]
    rw [hh, ((A.mapIn_epic _).mpr hu).range_seq]

theorem Roof.rat (h : A.Roof B f u w) (hu : (R.η.map u).Epic) : A.Rat B f :=
  ⟨_, fiber_graph_iff.mpr ⟨h,hu⟩⟩

theorem rat_iff_roof : A.Rat B f ↔
    ∃ (D : R.C) (u : Mor D A.obj) (w : Mor D B.obj),
      A.Roof B f u w ∧ (R.η.map u).Epic := by
  constructor
  · rintro ⟨S,h⟩
    refine ⟨S.obj, S.incl ≫ₐ bip.fst, S.incl ≫ₐ bip.snd, fiber_graph_iff.mp ?_⟩
    simpa using h
  · rintro ⟨_,_,_,hr,hu⟩; exact hr.rat hu

theorem roof_map_iff {g : Mor A.obj B.obj} :
    A.Roof B (A.map B g) u w ↔ u ≫ₐ g = w := by
  rw [Roof, mapIn_seq_map, B.mapIn_injective.eq_iff]

theorem roof_aid_iff {g : Mor A.obj B.obj} :
    A.Roof B f (aid _) g ↔ A.map B g = f := by
  rw [Roof,← A.iso.hom_epic.cancel,iso_seq_map]
  simp only [mapIn,AF.map_aid,Mor.aid_seq]
  exact eq_comm

theorem Integral.rat (h : A.Integral B f) : A.Rat B f := by
  obtain ⟨g,hg⟩ := h
  exact (roof_aid_iff.mpr hg).rat (by rw [AF.map_aid]; exact (IsoA.refl _).hom_epic)

namespace Roof

theorem pre (h : A.Roof B f u w) (i : Mor E D) :
    A.Roof B f (i ≫ₐ u) (i ≫ₐ w) := by
  unfold Roof at *
  rw [mapIn_seq, mapIn_seq, Mor.seq_assoc, h]

theorem seq {C : R.Bundle} {g : Mor B.gen C.gen} {x : Mor D C.obj}
    (h : A.Roof B f u w) (k : B.Roof C g w x) :
    A.Roof C (f ≫ₐ g) u x := by
  unfold Roof at *
  rw [← Mor.seq_assoc, h, k]

theorem add {g : Mor A.gen B.gen} {x : Mor D B.obj}
    (h : A.Roof B f u w) (k : A.Roof B g u x) :
    A.Roof B (f + g) u (w + x) := by
  unfold Roof at *
  rw [mapIn_add, Mor.seq_add, h, k]

theorem unique {x : Mor D B.obj} (h : A.Roof B f u w) (k : A.Roof B f u x) :
    w = x :=
  B.mapIn_injective (Eq.trans (Eq.symm h) k)

theorem inv {e : IsoA A.gen B.gen} (h : A.Roof B e.hom u w) : B.Roof A e.inv w u := by
  unfold Roof at *
  rw [← h, Mor.seq_assoc, e.hom_inv, Mor.seq_aid]

end Roof

theorem mapIn_tensor (u : Mor D A.obj) (w : Mor E B.obj) :
    (R.ηT.mul _ _).hom ≫ₐ (A.tensor B).mapIn (u ⊗ₐ w) = A.mapIn u ⊗ₐ B.mapIn w := by
  simp only [mapIn, tensor, tMap_seq, IsoA.trans_hom, IsoA.symm_hom]
  rw [← Mor.seq_assoc, ← R.ηT.mul_nat, Mor.seq_assoc, IsoA.hom_inv_seq]
  rfl

theorem Roof.tensor {C F : R.Bundle} {g : Mor C.gen F.gen} {x : Mor E C.obj} {y : Mor E F.obj}
    (h : A.Roof B f u w) (k : C.Roof F g x y) :
    (A.tensor C).Roof (B.tensor F) (f ⊗ₐ g) (u ⊗ₐ x) (w ⊗ₐ y) := by
  unfold Roof at *
  apply (R.ηT.mul D E).hom_epic.cancel.mp
  rw [mapIn_tensor, ← Mor.seq_assoc, mapIn_tensor, ← tMap_seq, h, k]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
