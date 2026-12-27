module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Range
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Literal global obstruction

Comparison principle for global kernel sums: in the literal model,
this sum contains the preimage of its Laurent analogue over all places.
Uses the recovery matrices to split that preimage by two global operators
compatible with Laurent splitting at the input pole.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Subobject SharedCat P2 P3.Jets Count

variable {I : Type} {A : Program Unit} {F : Level}
variable {P : Plate A F () I} {u : Factorial}

def Plate.cut (P : Plate A F () I) (u) (p) (S : Set I) : Subobject (A.obj u F p) :=
  ⨅ i : S, A.jet u F p () (P.pt i) (P.dep i)

namespace Gear
variable {p q : Pole}

abbrev view (X : Subobject (A.obj u F p)) (z : Place F) :=
  (X.fmap (proCat ((A.canvas u F).scale Unit)).i).push ((A.coords u F).eval F p z (p.down F z))

lemma le_cut [(A.P ()).IsArith] (hp : p.Valid F) {X : Subobject (A.obj u F p)} (z : Place F) {S}
    (h : view X z ≤ (P.chart u z).K (p.down F z) S) : X ≤ P.cut u p S := by
  refine le_iInf fun i => ?_
  have e := Canvas.pull_eval_jet (A.canvas u F) A.P A.a z () _ A.pos (P.good i) hp (P.dep i)
  exact (fmap_le_fmap_iff _ _ _).mp (le_trans (push_le_iff_le_pull.mp
    (h.trans ((P.chart u z).K_le i.property))) e.le)

lemma up_z (le : p ≤ q) (z : Place F) : p.down F z ≤ q.down F z := by gcongr

lemma descent [(A.P ()).IsArith] (hp : p.Valid F) (hq : q.Valid F) (le : p ≤ q)
    {X : Subobject (A.obj u F q)} {S}
    (h : ∀ z, view X z ≤ ((P.chart u z).K (p.down F z) S).push
      ((A.run u F z).incl (up_z le z))) :
    X ≤ (P.cut u p S).push (roomIncl (A.coords u F) F p q) := by
  have hx : X ≤ roomCut (A.coords u F) F q p := by
    rw [← iInf_kernel_evalSlot (h := q.down F) (d := fun z => q.down F z - p.down F z)
      Set.univ hq hp le (fun _ _ => le_rfl)
      (fun z _ => by rw [sub_sub_cancel, min_eq_right (up_z le z)])
      (by simp)]
    refine le_iInf₂ fun z _ => ?_
    apply (fmap_le_fmap_iff (proCat _).i _ _).mp
    rw [← Coords.pull_eval_tail _ hq le_rfl, ← push_le_iff_le_pull,
      ← (A.run u F z).image_incl (up_z le z) (by ring), ← push_top]
    exact (h z).trans (push_mono _ le_top)
  let Y := X.pull (roomIncl (A.coords u F) F p q)
  have e : Y.push (roomIncl (A.coords u F) F p q) = X :=
    (push_pull ..).trans (inf_eq_right.mpr hx)
  let z := (Classical.ofNonempty : AbsPlace).res F
  refine e.ge.trans (push_mono _ (le_cut hp z ((push_le_push_iff _).mp (le_trans ?_ (h z)))))
  rw [view, ← push_comp, (A.coords u F).eval_incl hp le_rfl (up_z le z),
    ← (A.coords u F).incl_eval hp hq le le_rfl, push_comp, ← fmap_push, e]

variable [Fintype I] (G : Gear u F A P.toTable)

/-- How the picked operator acts on the sum in Laurent duration. -/
lemma pick_join (z : Place F) (h h' : ℝ) (e : h' = h + G.rough.down F z) (le : h ≤ h') (S) :
    ((P.chart u z).K h S ⊔ (P.chart u z).K h Sᶜ).push
      (laur (A.coords u F) (A.coords u F) F z h h' (Loc z (G.pick S))) =
    ((P.chart u z).K h Sᶜ).push ((A.run u F z).incl le) := by
  subst h'
  change push (G.turn z h S) _ = _
  rw [push_sup, push_eq_bot_iff.mpr (G.turn_kills z h S), bot_sup_eq]
  exact G.push_turn z h S

def Flips (P : Plate A F () I) (S : Set I) (X : Subobject (A.obj u F p)) : Prop :=
  ∀ z, view X z ≤ (P.chart u z).K (p.down F z) S ⊔ (P.chart u z).K (p.down F z) Sᶜ

def pickOp (p) (S : Set I) : A.obj u F p ⟶ A.obj u F (p+G.rough) :=
  roomMap (A.coords u F) (A.coords u F) F _ _ (G.pick S)

lemma opFee (p S) : MatBound ((A.canvas u F).scale Unit) F (p+G.rough-p) (G.pick S) := by
  simpa using G.pick_fee S

lemma opPair (hp : p.Valid F) (S) :
    G.pickOp p S + G.pickOp p Sᶜ = roomIncl (A.coords u F) F p _ := by
  classical
  have hq := hp.add G.valid
  have le : p ≤ p + G.rough := le_add_of_nonneg_right G.nonneg
  let X := G.pick S + G.pick Sᶜ - 1
  have fee : MatBound _ F (p+G.rough-p) X :=
    ((G.opFee p S).add (G.opFee p Sᶜ)).sub (.mono .one (sub_nonneg.mpr le))
  rw [pickOp, pickOp, ← roomMap_add hp hq (G.opFee p S) (G.opFee p Sᶜ),
    show G.pick S + G.pick Sᶜ = X + 1 by simp [X],
    roomMap_add hp hq fee (.mono .one (sub_nonneg.mpr le)),
    (roomMap_eq_zero hp hq fee).mpr (.inr (G.pick_loss S)), zero_add, roomMap_one hp hq le]

lemma split (full : P.Full) (z S) :
    (P.chart u z).Split S (G.rough.down F z) := by
  intro r
  obtain ⟨h,rfl⟩ : ∃ h, r = h + G.rough.down F z := ⟨_,(sub_add_cancel _ _).symm⟩
  rw [← (A.run u F z).image_incl (G.up z h) (by simp), ← G.turn_compl z h S, ← push_top,
    sup_comm]
  refine (push_add_le ..).trans ?_
  rw [push_top, push_top]
  exact sup_le_sup (G.sends z full h S) (by simpa using G.sends z full h Sᶜ)

lemma view_op (hp : p.Valid F) (S) (X : Subobject (A.obj u F p)) (z : Place F) :
    view (X.push (G.pickOp p S)) z = (view X z).push
      (laur (A.coords u F) (A.coords u F) F z _ _ (Loc z (G.pick S))) := by
  rw [pickOp, view, fmap_push, ← push_comp,
    ← eval_laur hp (hp.add G.valid) (G.opFee p S) z, push_comp]

variable [(A.P ()).IsArith]

lemma op_sends (full : P.Full) (hp : p.Valid F) (S) :
    imageSubobject (G.pickOp p S) ≤ P.cut u (p+G.rough) Sᶜ := by
  let z := (Classical.ofNonempty : AbsPlace).res F
  refine le_cut (hp.add G.valid) z ?_
  rw [← push_top, G.view_op hp, Pole.down_add]
  refine (push_mono _ le_top).trans ?_
  rw [push_top]
  exact G.sends z full _ S

lemma op_cover (full : P.Full) (hp : p.Valid F) (S) :
    roomCut (A.coords u F) F p (p-G.rough) ≤ P.cut u p S ⊔ P.cut u p Sᶜ := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q + G.rough := ⟨_,(sub_add_cancel _ _).symm⟩
  have hq : q.Valid F := by simpa using hp.sub G.valid
  rw [add_sub_cancel_right, roomCut, ← push_top, ← G.opPair hq S, sup_comm]
  refine (push_add_le ..).trans ?_
  rw [push_top, push_top]
  exact sup_le_sup (G.op_sends full hq S) (by simpa using G.op_sends full hq Sᶜ)

include G in
lemma global_join (hp : p.Valid F) {S} {X : Subobject (A.obj u F p)} (h : Flips P S X) :
    X ≤ P.cut u p S ⊔ P.cut u p Sᶜ := by
  let q := p+G.rough
  have le : p ≤ q := le_add_of_nonneg_right G.nonneg
  have hq := hp.add G.valid
  let r := roomIncl (A.coords u F) F p q
  have side S (h : Flips P S X) : X.push (G.pickOp p S) ≤ (P.cut u p Sᶜ).push r := by
    refine descent hp hq le fun z => ?_
    rw [G.view_op hp,
      ← G.pick_join z _ _ (p.down_add _ _ z) (up_z le z) S]
    exact push_mono _ (h z)
  have : Mono r := roomIncl_mono hp hq le
  rw [← push_le_push_iff r, push_sup, sup_comm]
  conv_lhs => rw [show r = _ from (G.opPair hp S).symm]
  exact (push_add_le ..).trans (sup_le_sup (side S h)
    (by simpa using side Sᶜ (fun z => by rw [compl_compl, sup_comm]; exact h z)))

include G in
/-- The global split-kernel colength is bounded by the sum of local obstructions. -/
lemma literal (hp : p.Valid F) {S} {ι : Type} [Fintype ι]
    {z : ι → Place F} {d : Place F → ℝ}
    (hs : ∀ v, (P.chart u v).Split S (d v)) (hz : ∀ v, d v ≠ 0 → v ∈ Set.range z) :
    LiteralBound (fun i => P.chart u (z i)) S (p.down F ∘ z) (d ∘ z)
      (P.cut u p S) (P.cut u p Sᶜ) := by
  let f i := evalSlot (A.coords u F) F p (z i) (p.down F (z i)) (d (z i))
  refine literalBound_of_le f (G.global_join hp (fun v => ?_))
  by_cases hd : d v = 0
  · refine le_top.trans (le_trans ?_ (hs v _))
    rw [(A.run u F v).tail_eq_top _ hd.le]
  · obtain ⟨i,rfl⟩ := hz v hd
    rw [← sup_eq_right.mpr (hs (z i) (p.down F (z i))), ← Run.cyl_image,
      ← Run.image_le, view, (A.coords u F).eval_image hp le_rfl]
    exact le_impose.mp le_rfl i

end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
