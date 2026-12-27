module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Tie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Blade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortalAccessor

/-!
# The branch-removal half of the cycle at the étale end

The portal commutes with branch removal. Like the portal comparison
for a change in coefficient object, this can be checked at arch.
* At the drawing, removal pushes through beta.
* On the raw side, removal commutes with the label on the
  (common) root; see P3/Raw/Blade for the retained-label result.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P3.Raw.Sheet
open P4

variable {C : Context}

/-- Removal with insertion. -/
public abbrev deckCast (D : Sheet C) (a c : Spokes) (b : Branch) (A : Primary) (q : ℝ) (p n) :
    D.deck a A q p n ⟶ D.deck c A q p n :=
  Ribbon.freezeMap p n (Ribbon.remove C (D.insert a A q) (D.insert c A q) b)

section
open Pin

variable (D : Sheet C) (a c : Wheel C (.laur arch))

abbrev deckCast₀ (b : Branch) (p n) :=
  Ribbon.freezeMap p n (Ribbon.remove C (D.ribbon a.val) (D.ribbon c.val) b)

@[reassoc] lemma socket_cast (b : Branch) (p n) :
    D.castL a c b (flake p n) ≫ (D.pageSocket c p n).hom =
      (D.pageSocket a p n).hom ≫ (torch C arch).map (D.deckCast₀ a c b p n) := by
  have e : D.cast a.val c.val b (flake p n) ≫ (D.socket c.val p n).hom =
      (D.socket a.val p n).hom ≫ D.deckCast₀ a c b p n :=
    match_replay _ _
  have l := (torch C arch).congr_map e
  rw [Functor.map_comp,Functor.map_comp] at l
  exact l

variable {b : Branch} (h : b.Fits (D.ribbon a.val) (D.ribbon c.val))
include h

@[reassoc] lemma row_cast (A q p n i) :
    (torch C arch).map (D.deckCast a.val c.val b A q p n) ≫ D.pageRow c A q p n i =
      D.pageRow a A q p n i ≫ (torch C arch).map (D.deckCast₀ a c b p n) := by
  let X := D.ribbon a.val
  let Y := D.ribbon c.val
  change blaze p n ((Ribbon.remove C (X.prim A q) (Y.prim A q) b).localMap arch) ≫
      blaze p n (Ribbon.betaRow C Y A q i) =
    blaze p n (Ribbon.betaRow C X A q i) ≫
      blaze p n ((Ribbon.remove C (X.tag 1) (Y.tag 1) b).localMap arch)
  rw [blaze_blaze,blaze_blaze]
  exact congrArg _ ((h.run (D.valid a.valid) (D.valid c.valid)).betaRow A q i)

lemma drawing_cast (A q p n) :
    (torch C arch).map (D.deckCast a.val c.val b A q p n) ≫ (D.drawing c A q p n).hom =
      (D.drawing a A q p n).hom ≫ D.castL a c b (A.obj.floe p n) := by
  refine (D.pageFrames c p n A.obj).π_ext (fun i => ?_)
  change _ ≫ (D.V c).map (Frost.row A.obj p n i) = _ ≫ (D.V c).map (Frost.row A.obj p n i)
  rw [← cancel_mono (D.pageSocket c p n).hom]
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,drawing_row_assoc,
    Iso.inv_hom_id,Category.comp_id,castL_coeff_assoc,socket_cast,drawing_row_assoc,
    Iso.inv_hom_id_assoc]
  exact row_cast D a c h A q p n i

lemma aurora_cast (X : Coeff) (p n) :
    D.aurora a X p n ≫ D.castL a c b (X.floe p n) =
      D.castL a c b (X.floe p n) ≫ D.aurora c X p n := by
  have e : a.tinge = c.tinge := by
    funext x
    rw [Wheel.tinge,Wheel.tinge,show a.val.root = c.val.root from h.root]
  rw [aurora,aurora,tint,tint,e,castL_act a c h (c.label_tinge (lc_alpha X p n))]

end

variable {D : Sheet C} {a c : Spokes} {b : Branch}

open Pin in
public lemma portal_cast (ha : Valid C a) (hc : Valid C c)
    (h : b.Fits (D.ribbon a) (D.ribbon c)) (A q p n) :
    D.portal a A q p n ≫ D.deckCast a c b A q p n =
      D.cast a c b (A.obj.floe p n) ≫ D.portal c A q p n := by
  let x : Wheel C (.laur arch) := ⟨a,ha.ok arch⟩
  let y : Wheel C (.laur arch) := ⟨c,hc.ok arch⟩
  apply (torch C arch).map_injective
  rw [portal_eq_gate,portal_eq_gate,Functor.map_comp,Functor.map_comp,
    ← cancel_mono (D.drawing y A q p n).hom,Category.assoc,Category.assoc,
    drawing_cast D x y h,← Category.assoc,gate_glass D x,gate_glass D y]
  exact aurora_cast D x y h _ p n

@[reassoc] lemma enter_cast {N} (x y : Wheel C N)
    (h : b.Fits (D.ribbon x.val) (D.ribbon y.val)) (A : Primary) (q p n)
    (r : N.panel.Ready (D.cast x.val y.val b (A.obj.floe p n)))
    (r' : N.panel.Ready (D.deckCast x.val y.val b A q p n)) :
    D.enter x A q p n ≫ N.panel.map _ r' = N.panel.map _ r ≫ D.enter y A q p n := by
  rw [enter,enter,Panel.map_map,Panel.map_map,Panel.congr_map (portal_cast x.valid y.valid h A q p n)]

end BSD.P3.Raw.Sheet

namespace BSD.P4.Spiral.Slip
open P3.Raw Shore

variable {C : Context} {D : Sheet C} {S : Finset Nat.Primes}
  (s : Slip S) (a c : P3.Raw.Wheel C s.node)

public lemma cast_tie {b : Branch} (h : b.Fits (D.ribbon a.val) (D.ribbon c.val))
    (A p n) (g : s.post D a A ⟶ s.post D c A)
    (q : ℝ)
    {w : Wet (X := marina D a.valid A) (Y := marina D c.valid A) (q := q) (r := q)
      (Ribbon.remove C _ _ b)}
    (e : g.under.Rep (smooth _ w))
    (r : s.node.panel.Ready (D.cast a.val c.val b (A.obj.floe p n))) :
    s.node.panel.map _ r ≫ s.tie D c A p n =
      s.tie D a A p n ≫ ((s.berth C.R p).map g).app (op n) := by
  symm
  rw [← s.enter_leg D a A p q, ← s.enter_leg D c A p q, Category.assoc, s.leg_berth p e]
  exact Sheet.enter_cast_assoc a c h A q p n r (s.smooth_ready p e (op n)) _

end BSD.P4.Spiral.Slip

end OAI.NumberTheory.BirchSwinnertonDyer
