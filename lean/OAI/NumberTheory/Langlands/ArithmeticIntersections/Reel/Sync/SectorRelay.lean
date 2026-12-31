module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom

/-!
# Compatibility of sector restriction with relays

If a uniformly integral family of arrows in the L categories at places
`u` passes through a relay, then so do its restrictions to sectors
`v`, provided both place families have place bridges. Equality here is in
the L categories; the proof works on all fixed-width windows at once.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {r : Passage U R S}
  [∀ i, (R i).Grouping] [S.Grouping]
  {u v : ∀ i, (R i).Place} {u' v' : S.Place}
  (hu : PlaceBridge r u u') (hv : PlaceBridge r v v')
  (h : ∀ i, (v i).SectorOf (u i)) (h' : v'.SectorOf u')
  {A B : ∀ i, (R i).Bundle} {A' B' : S.Bundle}
  (a : Bridge r A A') (b : Bridge r B B')

include h h' in
private theorem tailOut_mor (m : GoodModel r) (d : ℝ) :
    (hu.reduceFrame m a (-d) 0).mor (hv.reduceFrame m a (-d) 0)
      (fun i => (u i).tailOut (v i) d (A i).obj) =
    u'.tailOut v' d A'.obj := by
  apply (u'.cutTail_epic d A'.obj).cancel.mp
  rw [h'.cut_tailOut, ← hu.cutTail_mor a m, ← hv.cutTail_mor a m,
    ← GoodBridge.mor_seq]
  simp_rw [fun i => (h i).cut_tailOut]

variable [GoodModelAPI] [∀ i, (u i).Central] [u'.Central]

omit [∀ i, (R i).Grouping] [S.Grouping] in
private theorem onTail_mor (f : ∀ i, Mor ((u i).formal (A i)) ((u i).formal (B i)))
    (d : ℝ) :
    u'.onTail d (hu.formalMor a b f) =
    (hu.reduceFrame r.model a (-d) 0).mor (hu.reduceFrame r.model b (-d) 0)
      (fun i => (u i).onTail d (f i)) :=
  hu.win_formalMor a b f d

variable [∀ i, (v i).Central] [v'.Central]

include h h'

private theorem resF_mor (f : ∀ i, Mor ((u i).formal (A i)) ((u i).formal (B i))) :
    hv.formalMor a b (fun i => (u i).resF (v i) (f i)) =
      u'.resF v' (hu.formalMor a b f) := by
  erw [h'.eq_resF_iff]
  intro d
  erw [onTail_mor, onTail_mor, ← tailOut_mor hu hv h h' a r.model,
    ← tailOut_mor hu hv h h' b r.model, ← GoodBridge.mor_seq, ← GoodBridge.mor_seq]
  exact congrArg _ (funext fun i => (h i).tailOut_resF d _)

theorem resL_relay {f : ∀ i, (u i).Lhom (A i) (B i)} {F : u'.Lhom A' B'}
    (hf : hu.LMaps a b f F) (hb : ∀ i, (u i).HasBound (f i) 0) :
    hv.LMaps a b (fun i => (u i).resL (v i) (f i)) (u'.resL v' F) := by
  choose g hg using fun i => ((u i).hasBound_zero_iff _).mp (hb i)
  obtain rfl : f = _ := (funext hg).symm
  have he : F = u'.toL (hu.formalMor a b g) :=
    hf.unique (hu.LMaps_formal a b g)
  erw [he, h'.resL_toL, ← resF_mor hu hv h h']
  exact (hv.LMaps_formal ..).congr (.of_forall fun i => ((h i).resL_toL _).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
