module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.RestrictionAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitStep

/-!
# Fundamental bead transitions in families

Base restriction on scalars. Also shortening from multiplicity two
to one, and layer inclusion.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory P2 Skip SharedCat

@[expose] public noncomputable section

namespace P2.RepBy

universe h
variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
  [Preadditive P] [Preadditive Q]
variable {X X' : Obj P} {Y Y' : Obj Q} {x x' : P} {y : Q}
variable {F : P ⥤ Q} [F.Additive]
variable {r : RepBy X x} {s : RepBy Y y} {u : Skip X Y}

lemma Along.rel_from {r' : RepBy X' x'} {s' : RepBy Y' (F.obj x')} {u' : Skip X' Y'}
    (h' : r'.Along F s' u') (tu : u.Tight) (e : y ≅ F.obj x)
    (h : u ≫ₛ s.skip = r.skip ≫ₛ repSkip F e.inv)
    {a : x ⟶ x'} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : r.Rel r' f a)
    (sg : here f ≫ₛ u' = u ≫ₛ here g) :
    s.Rel s' g (e.hom ≫ F.map a) := by
  apply (s.rel_iff_skip).mpr
  refine tu.cancel rfl ?_
  conv_rhs => rw [← Skip.assoc, h, Skip.assoc, repSkip_right, Iso.inv_hom_id_assoc]
  rw [← Skip.assoc, ← sg, Skip.assoc, h'.square, ← Skip.assoc, hf.skip, Skip.assoc,
    repSkip_left, Category.comp_id]

end P2.RepBy

namespace P4.WX

open Bead LegTwist

lemma skip_unit_txn {C : Context} {W V : WX C} {g k : Glass C.R}
    {F : W.vpG g ⥤ V.vpG k} [F.Additive] [Vec.Push F] {τ : TMap W.T V.T}
    (t : Txn (Obj.change F) τ (W.XG g (fun _ => 1)) (V.XG k (fun _ => 1)))
    (h : t.pt (W.unitPt g) = V.unitPt k) (e : τ (.base W.ref) = .base V.ref) :
    t.skip e ≫ₛ (V.unitRep k).skip =
      (W.unitRep g).skip ≫ₛ repSkip F (Vec.pushIso F).inv :=
  (RepBy.skip_iff ..).mp (rel_unit_txn t h e.le)

namespace Step
variable {C : Context} {W V : WX C} (s : W.Step V) (g : Glass C.R)

abbrev hopUnit : vunit _ ≅ (s.hopF g).obj (vunit _) :=
  Vec.pushIso (s.pullG g) ≪≫ (s.pullG g).mapIso (Vec.pushIso (g.pushVP W))

abbrev hopUnitX :=
  s.hopX g (W.blank_unit (.clear _)).valid (y := fun _ => 1) rfl

lemma hopUnit_skip :
    (s.hopUnitX g).skip s.tm_base ≫ₛ (V.unitRep g).skip =
      (W.unitRep (.clear _)).skip ≫ₛ repSkip (s.hopF g) (s.hopUnit g).inv := by
  let t : Txn (g.change W) (.id _) (W.XG (.clear _) (fun _ => 1))
      (W.XG g (fun _ => 1)) := W.pushX g _
  let u := s.txnToG g (W.blank_unit g).valid (y := fun _ => 1) rfl
  change (t.trans u).skip _ ≫ₛ _ = _
  have a := skip_unit_txn (F := g.pushVP W) (τ := .id _) (g := .clear _) (k := g) t (unit_more (.clear _) g) rfl
  have b := skip_unit_txn u (s.pt_unit g) s.tm_base
  rw [← Txn.skip_trans t u (x := base W.ref) (y := base W.ref) rfl s.tm_base,
    Skip.assoc, b, ← Skip.assoc, a, Skip.assoc, repSkip_seq]
  rfl

end Step
end P4.WX

namespace P4.Bead

theorem boxRep_restriction (C : Context) (s : Spec) (τ : ℕ) :
    ((hub C).unitRep (.clear _)).Rel (boxRep C s 1 τ)
      (restrictionDesk C s τ) (restrictionVP C s τ) := by
  rw [restriction_access]
  exact RepBy.rel_send ..

end P4.Bead

namespace P4.WX

open Bead LegTwist

lemma Step.hopUnit_hom_raw {C : Context} {W V : WX C}
    (s : W.Step V) (g : Glass C.R) (j) :
    (s.hopUnit g).hom.raw j = (Vec.pushIso g.push).hom :=
  Category.id_comp _

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec)

abbrev beadRestrictVP (g : Glass C.R) (τ : ℕ := 1) :
    vunit _ ⟶ W.beadVP h r s 1 g τ :=
  ((W.beadStep h r).hopUnit g).hom ≫ (W.beadFun h r g).map (restrictionVP C s τ)

theorem beadRestrictVP_raw (g : Glass C.R) (τ i) :
    (W.beadRestrictVP h r s g τ).raw i =
      (Vec.pushIso g.push).hom ≫ g.push.map ((W.beadAt r s i).restriction τ) :=
  congrArg (· ≫ g.push.map ((W.beadAt r s i).restriction τ))
    ((W.beadStep h r).hopUnit_hom_raw g i)

variable {g : Glass C.R} (hg : W.Loose g)

theorem beadBoxRep_restriction (τ) :
    (W.unitRep g).Rel (W.beadBoxRep h r s 1 τ hg)
      ((Γmap ((W.beadTray h r s 1 τ).πG g)).app (base W.ref))
      (W.beadRestrictVP h r s g τ) := by
  let t := W.beadStep h r
  apply (W.beadBox_along h r s 1 τ hg).rel_from
    ((t.hopUnitX g).tight_skip t.tm_base) (t.hopUnit g) (t.hopUnit_skip g)
    (boxRep_restriction C s τ)
  rw [Step.hop_eq]
  exact (t.hopπ (hub_blank ..) (W.beadTray_blankG h r s 1 τ hg)
    (W.match_beadTray h r s 1 τ)).square_skip t.tm_base

end P4.WX

namespace P2.Txn

/-! The two leg restriction squares, tested after ambient projection. -/

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {F : C ⥤ D} {τ : TMap T U}
variable {X : Sh I T C} {Y : Sh J U D}
variable {r : RayData I A T} {s : RayData J B U}

lemma Rel.square_asNat {X' : Sh I T C} {Y' : Sh J U D} {d : T} {e : U}
    {S : Txn F τ X Y} {R : Txn F τ X' Y'} {f : Sat X X' d} {g : Sat Y Y' e}
    (h : S.Rel R f g) {x y} (a : τ (x - d) = y - e) (b : τ x = y) :
    here ((Γmap f.asNat').app x) ≫ₛ R.skip b =
      S.skip a ≫ₛ here ((Γmap g.asNat').app y) :=
  h.square_skip a b (sub_add_cancel ..).le (sub_add_cancel ..).le

variable {p q : Cut T} {p' q' : Cut U}
variable {Z : Txn F τ X Y}
variable {P : Txn F τ (QSlot X [p]) (QSlot Y [p'])}
variable {Q : Txn F τ (QSlot X [q]) (QSlot Y [q'])}

open QSlot Filter

omit [Finite I] [LinearOrder I] in
private lemma shrink_prepend (h : q ≤ p) :
    (Sat.ofNat (shrink X h)).prepend (π X [p]) = Sat.ofNat (π X [q]) := by
  conv_rhs => rw [← show π X [p] ≫ shrink X h = π X [q] from π_res ..]
  ext
  simp

omit [Finite I] [LinearOrder I] in
private lemma tail_prepend (l : Cut T) (h : q ≤ p + l) :
    (tailTo X p l q h).prepend (π X [p]) =
      ((Sat.id X).relax l.prop).append (π X [q]) :=
  Sat.ext fun _ _ _ => π_tailTo ..

variable (hP : Z.NatRel P (π _ _) (π _ _))
  (hQ : Z.NatRel Q (π _ _) (π _ _)) (rays : τ.Rays r s)
  (weak : s.IsWeak (QSlot Y [q']))
  (epi : ∀ᶠ d in r.high, Epi (F.map ((Γmap (π X [p])).app d)))

include hP hQ rays weak epi

lemma shrink_after_π (h : q ≤ p) (h' : q' ≤ p') :
    P.NatRel Q (shrink X h) (shrink Y h') := by
  apply rel_ofNat.mp
  apply Rel.of_prepend rays weak hP epi
  rw [shrink_prepend,shrink_prepend]
  exact hQ.ofNat

lemma tailTo_after_π (l : Cut T) (l' : Cut U)
    (e : τ.cut l = l') (h : q ≤ p + l) (h' : q' ≤ p' + l') :
    P.Rel Q (tailTo X p l q h) (tailTo Y p' l' q' h') := by
  apply Rel.of_prepend rays weak hP epi
  rw [tail_prepend,tail_prepend]
  apply Rel.append _ hQ
  refine (Rel.id _).relax _ _ (fee_iff.mpr ?_)
  subst l'
  exact le_rfl

end P2.Txn

namespace P2.Txn

universe h

lemma Rel.carry_asNat
    {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {P Q : Type*} [Category.{h} P] [Category.{h} Q] [Preadditive P] [Preadditive Q]
    {F : Obj P ⥤ Obj Q} (G : P ⥤ Q) [G.Additive] {τ : TMap T U}
    {X X' : Sh I T (Obj P)} {Y Y' : Sh J U (Obj Q)}
    {d : T} {e : U}
    {S : Txn F τ X Y} {R : Txn F τ X' Y'}
    {f : Sat X X' d} {g : Sat Y Y' e}
    (h : S.Rel R f g) (x : T) (y : U) (a : τ (x - d) = y - e) (b : τ x = y)
    {u v : P}
    (L : RepBy ((Γ X).obj (x - d)) u)
    (M : RepBy ((Γ X').obj x) v)
    (L' : RepBy ((Γ Y).obj (y - e)) (G.obj u))
    (M' : RepBy ((Γ Y').obj y) (G.obj v))
    (l : L.Along G L' (S.skip a)) (m : M.Along G M' (R.skip b))
    {k : u ⟶ v} (hk : L.Rel M ((Γmap f.asNat').app x) k) :
    L'.Rel M' ((Γmap g.asNat').app y) (G.map k) :=
  l.rel m hk (h.square_asNat a b)

end P2.Txn

namespace P4.WX
open Bead LegTwist

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec)
  (w : Wrd Unit)

theorem beadCut_two :
    W.beadCut h r s 2 = W.beadCut h r s + W.beadCut h r s := by
  apply Subtype.ext
  change (W.beadCut h r s 2).val = (W.beadCut h r s).val + (W.beadCut h r s).val
  rw [coe_beadCut, coe_beadCut_one, two_nsmul, map_add, map_add]

theorem beadCut_le_two : W.beadCut h r s ≤ W.beadCut h r s 2 := by
  rw [beadCut_two]
  exact le_add_of_nonneg_right (W.beadCut h r s).prop

abbrev beadShortG (g : Glass C.R) :
    (W.beadTray h r s w 2).slotG g ⟶ (W.beadTray h r s w).slotG g :=
  QSlot.shrink _ (W.beadCut_le_two ..)

abbrev beadIncG (g : Glass C.R) :
    Sat ((W.beadTray h r s w).slotG g) ((W.beadTray h r s w 2).slotG g)
      (W.beadCut h r s).val :=
  QSlot.tailTo _ _ _ _ (W.beadCut_two ..).le

variable {g : Glass C.R} (hg : W.Loose g)

abbrev beadHop (hg : W.Loose g) (τ : ℕ := 1) :=
  (W.beadStep h r).hopSlot (hub_blank ..) (W.beadTray_blankG h r s w τ hg)
    (W.match_beadTray h r s w τ)

lemma beadHop_short :
    (W.beadHop h r s w hg 2).NatRel (W.beadHop h r s w hg)
      (shortSheaf C s w) (W.beadShortG h r s w g) :=
  Txn.shrink_after_π
    ((W.beadStep h r).hopπ (hub_blank ..) (W.beadTray_blankG h r s w 2 hg)
      (W.match_beadTray ..))
    ((W.beadStep h r).hopπ (hub_blank ..) (W.beadTray_blankG h r s w 1 hg)
      (W.match_beadTray ..))
    (W.beadStep h r).rays (W.beadTray_blankG h r s w 1 hg).pm.toIsWeak
    ((W.beadStep h r).hop_epi_π (hub_blank ..) g) _ _

lemma beadHop_inc :
    (W.beadHop h r s w hg).Rel (W.beadHop h r s w hg 2)
      (incSat C s w) (W.beadIncG h r s w g) :=
  Txn.tailTo_after_π
    ((W.beadStep h r).hopπ (hub_blank ..) (W.beadTray_blankG h r s w 1 hg)
      (W.match_beadTray ..))
    ((W.beadStep h r).hopπ (hub_blank ..) (W.beadTray_blankG h r s w 2 hg)
      (W.match_beadTray ..))
    (W.beadStep h r).rays (W.beadTray_blankG h r s w 2 hg).pm.toIsWeak
    ((W.beadStep h r).hop_epi_π (hub_blank ..) g) _ _
    (W.beadStep_hubCut h r s 1) _ _

lemma beadHop_along {τ L d e} (hd : d = W.beadBase h r L) (he : e = hubBase C L)
    (m : (W.beadStep h r).tm e = d) :
    (hubRep C s w τ L he).Along (W.beadFun h r g)
      (W.beadRep h r s w τ L hg hd) ((W.beadHop h r s w hg τ).skip m) := by
  have k := W.bead_along h r s w τ L hg hd he
  rw [Step.hop_eq] at k
  exact k

lemma beadBoxHop_along (τ) :
    (boxRep C s w τ).Along (W.beadFun h r g) (W.beadBoxRep h r s w τ hg)
      ((W.beadHop h r s w hg τ).skip (W.beadStep h r).tm_base) :=
  W.beadHop_along h r s w hg _ _ (W.beadStep h r).tm_base

theorem beadBoxRep_short :
    (W.beadBoxRep h r s w 2 hg).Rel (W.beadBoxRep h r s w 1 hg)
      ((Γmap (W.beadShortG h r s w g)).app (base W.ref))
      ((W.beadFun h r g).map ((family C s).short w)) :=
  (W.beadBoxHop_along h r s w hg 2).rel
    (W.beadBoxHop_along h r s w hg 1) (hub_short C s w)
    ((W.beadHop_short h r s w hg).square_skip (W.beadStep h r).tm_base)

theorem beadBoxRep_inc :
    (W.beadLayerRep h r s w hg).Rel (W.beadBoxRep h r s w 2 hg)
      ((Γmap (W.beadIncG h r s w g).asNat').app (base W.ref))
      ((W.beadFun h r g).map ((family C s).inc w)) :=
  let m := W.match_bead h r s w 1 (-s.leg) (W.beadBase_neg ..).symm
    ((hub C).beadBase_neg ..).symm
  (W.beadHop_inc h r s w hg).carry_asNat (W.beadFun h r g)
    (base (hub C).ref) (base W.ref) m.d (W.beadStep h r).tm_base
    (layerRep C s w) (boxRep C s w 2)
    (W.beadLayerRep h r s w hg) (W.beadBoxRep h r s w 2 hg)
    (W.beadHop_along h r s w hg (W.beadBase_neg ..).symm
      ((hub C).beadBase_neg ..).symm m.d)
    (W.beadBoxHop_along h r s w hg 2) (hub_inc C s w)

end P4.WX
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
