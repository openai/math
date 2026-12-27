module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireBatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt

/-!
# Batch test on a marked wire

To lift on a quotient by one cut, at a width above the target
zone, batch-cover the uncut source and test the lift on the cut
at the narrow widths in the finer plot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α β I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I]

namespace Station.Pledge

variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D}
variable {ps : List (Cut T)} {d : T} {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}
variable (p : S.Pledge ps d f)

/-- Read from uncut wire, then apply operation. -/
def raw (a c : T) (h : a + d ≤ c) :=
  Scan.natApp (Y := fun s : Sonde R b B => s.sense.X (x s.i)) D
    (fun s => QSlot.π _ (s.cuts D ps)) a ≫ p.arrow.app a c h

abbrev uncut := S.scan p.src.valid

variable {a a' c c' : T}


lemma raw_eq (h : a + d ≤ c) :
    p.raw a c h =
      (p.uncut.rig a).ap (p.src.rig a) ((Γmap (QSlot.π _ ps)).app a) ≫ p.arrow.app a c h := by
  rw [p.uncut.ap_nat p.src.scan (p.uncut.natRel_π p.src.reg p.src.regSense)]
  rfl

lemma raw_pre (le : a' ≤ a) (h : a + d ≤ c) :
    Scan.up D _ le ≫ p.raw a c h = p.raw a' c ((add_le_add_left le d).trans h) := by
  rw [p.raw_eq, p.raw_eq, ← Category.assoc, ← p.uncut.ap_up, ← Rig.ap_comp,
    (Γmap _).naturality, Rig.ap_comp _ (p.src.rig a'), Category.assoc,
    p.src.scan.ap_up, p.arrow.pre]

lemma raw_lifts {h : a + d ≤ c} (l : p.Lifts a c h) :
    (p.uncut.rig a).Lift (p.tgt.rig c) (p.raw a c h) := by
  rw [p.raw_eq]
  exact ((p.uncut.rig a).lift_ap _ _).comp l

lemma of_raw (e : IsSplitEpi ((Γmap (QSlot.π (S.X x) ps)).app a)) {h : a + d ≤ c}
    (l : (p.uncut.rig a).Lift (p.tgt.rig c) (p.raw a c h)) : p.Lifts a c h := by
  rw [p.raw_eq] at l
  exact ((p.uncut.rig a).lse_ap _ _).lift_of_comp l

end Station.Pledge


namespace Catalog

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}
variable {c : Cut (OTb b I)} {d : OTb b I}

private lemma same_one (r : β → α) (hx : (C.station b B).Slot [c] x)
    (hr : (C.station (b.comp r) (B ∘ r)).Slot [(Twist.reindexMap r (.refl _)).cut c] (x ∘ r))
    (D : OTb b I) :
    ((hx.rig D).reindex r).LIso (hr.rig (Short.higherTw r D)) (.refl _) :=
  without_expected_type
    ((C.pulls hx.valid r .rfl).panel (.ofList [c]) hx.regScan hr.regScan).lIso D

variable (p : (C.station b B).Pledge [c] d f)
variable {g : Fringe b} {i : I} {A D : OTb b I} {N : OTb g.top I}
variable (q : (C.station g.top (B ∘ g.drop)).Pledge [(Twist.reindexMap g.drop g.lin).cut c]
  (g.up d) (fun j => f (g.drop j)))
variable (F : g.Fan i A N D)

private lemma raw_inward (h : g.up D + g.up d ≤ g.up (D + d)) :
    F.inward R B x .nil ≫ (Seen.reindex g.drop).map (p.raw D _ le_rfl) =
      q.raw N _ ((add_le_add_left F.ND (g.up d)).trans h) :=
  without_expected_type q.raw_pre F.ND h



include F in
/-- Test the lift on D via that on the narrower N. -/
lemma batch_one
    {c' d'} (q : (C.station g.top (B ∘ g.drop)).Pledge [c'] d' (fun j => f (g.drop j)))
    (cuts : c' = (Twist.reindexMap g.drop g.lin).cut c) (fee : d' = g.up d)
    (wide : A.WideWith p.src.valid.margin)
    (e : IsSplitEpi ((Γmap (QSlot.π (C.X b B x) [c])).app D))
    (hc : Concentrated ((C.station b B).slot y [c]) (D + d))
    (l : q.Lifts N _ le_rfl) :
    p.Lifts D _ le_rfl := by
  subst c' d'
  have h := (map_add g.up D d).ge
  apply p.of_raw e
  apply C.batch_test p.src.valid F wide (p.tgt.scan.repr hc)
  refine Rig.Lift.congr ?_ (raw_inward p q F h).symm
  exact (q.raw_lifts (q.post ((add_le_add_left F.ND _).trans h) le_rfl l)).replace
    (Rig.lIso_refl _) (same_one g.drop p.tgt q.tgt (D + d)).symm

end Catalog
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
