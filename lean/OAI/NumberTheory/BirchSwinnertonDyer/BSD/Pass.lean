module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StudioFilm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Target
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Formula

/-!
# Branch zigzag from canonical dressed bands to cabin plots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat P2 Ribbon

variable {C : Context} {W : WX C} {X Y : Dress C}

variable {x y : W.Box} {i : W.α}

attribute [local irreducible] Γ

/-- Window witness to the zigzag condition for an arrow. -/
def PlayFive (hx : x.Sees i X) (hy : y.Sees i Y)
    (u g l : W.Box) (f : X.raw ⟶ Y.raw) : Prop :=
  ∃ (p : x.Sends g) (q : y.Sends l) (r : u.Sends g) (s : u.Sends l)
    (F : x.sec ⟶ y.sec) (G : x.sec ⟶ u.sec),
    hx.send hy F = f ∧ G ≫ r.hom = p.hom ∧ G ≫ s.hom = F ≫ q.hom

def Enact (W : WX C) (i : W.α) (U G L : TCell) (f : X.raw ⟶ Y.raw) : Prop :=
  ∃ (x y u g l : W.Box) (hx : x.Sees i X) (hy : y.Sees i Y),
    u.addr i = U ∧ g.addr i = G ∧ l.addr i = L ∧ PlayFive hx hy u g l f

lemma slot_refines [Subsingleton W.α] (e : x.addr i = y.addr i) : x.Refines y :=
  .of_addr (i:=i) inferInstance (by rw [e]; exact .refl _)

lemma Enact.play {u g l : W.Box} {f : X.raw ⟶ Y.raw}
    (e : W.Enact i (u.addr i) (g.addr i) (l.addr i) f)
    [Subsingleton W.α]
    (hx : x.Sees i X) (hy : y.Sees i Y) : PlayFive hx hy u g l f := by
  obtain ⟨x',y',u',g',l',hx',hy',eu,eg,el,p,q,r,s,F,H,hF,gate,lock⟩ := e
  have a := slot_refines (hx.addr.trans hx'.addr.symm)
  have b := slot_refines (hy'.addr.trans hy.addr.symm)
  have c := slot_refines (hy.addr.trans hy'.addr.symm)
  have d := slot_refines eu
  have t := slot_refines eu.symm
  have k := (slot_refines eg).sends
  have m := (slot_refines el).sends
  refine ⟨a.sends.trans (p.trans k), c.sends.trans (q.trans m),
      t.sends.trans (r.trans k), t.sends.trans (s.trans m),
      a.sends.hom ≫ F ≫ b.sends.hom, a.sends.hom ≫ H ≫ d.sends.hom,?_,?_,?_⟩
  · rw [hx.send_comp hx', hx'.send_comp hy', hx.send_res hx' a, hy'.send_res hy b,
      hF, ← hx.send_res hx (.refl _), ← hy.send_res hy (.refl _),
      Box.Refines.hom_id,Box.Refines.hom_id,hx.send_id,hy.send_id,
      Category.id_comp, Category.comp_id]
  · rw [Category.assoc,Category.assoc, Box.SendsG.hom_comp, ← r.hom_comp k,
      ← Category.assoc H,gate,p.hom_comp,Box.SendsG.hom_comp]
  · simp only [Category.assoc, Box.SendsG.hom_comp]
    rw [← s.hom_comp m, ← Category.assoc H,lock,Category.assoc,q.hom_comp]

lemma Needle.Pass.play {n : W.Needle} {y' : W.Box} (r : n.Pass x y')
    (hx : x.Sees i X) (hy : y.Sees i Y) (j : y.Sends y')
    {f : X.raw ⟶ Y.raw} {p} (sf : hx.send hy p = f)
    (lift : r.zig.Through (p ≫ j.hom)) :
    PlayFive hx hy (n.mid x y') (n.gate x y') (n.lock y') f := by
  obtain ⟨H,g,l⟩ := lift
  refine ⟨r.toGate.sends, j.trans r.toLock.sends,
      r.midGate.sends,r.midLock.sends,p,H,sf,g,?_⟩
  rw [← j.hom_comp, ← Category.assoc]
  exact l

variable {X Y : Ribbon} {b : Branch} {z : Zone}

abbrev reel (C : Context) (z : Zone) (X : Ribbon) :=
  (X.wire C).dressB z.v z.k z.l

def paidReel (C : Context) (z : Zone) (b : Branch) (X Y : Ribbon) :=
  (reel C z Y).cell.shift (LegTwist.unary Y.star.root
    (b.cost X Y • Pole.atBase b.place))

lemma enact_remove (r : b.Run C X Y) (a : z.v ≠ b.place) (c : W.Covers (X.axes C) i) :
    W.Enact (X := reel C z X) (Y := reel C z Y) i
      (b.midCell X (reel C z X).cell (paidReel C z b X Y))
      (b.gateCell X (reel C z X).cell (paidReel C z b X Y))
      (b.lockCell X Y (paidReel C z b X Y))
      ((Clear.remove r a).run z) := by
  have : Nonempty W.α := ⟨i⟩
  obtain ⟨_,_,hx,hy,⟨e⟩⟩ := c.branchPose r.src r.tgt r.toFits
  let v : W.Plc := .const _ z.v
  let k : W.Depth := .const _ z.k
  let l : W.Depth := .const _ z.l
  let o := v.single (-k)
  let t := o + e.cost
  have ko := v.get_single (-k)
  have kt : v.get t = -k := by
    have h : v.get e.cost = 0 := by
      ext u; exact Finsupp.single_eq_of_ne a
    simp [t,o,h]
  have d : o ≤ t := le_add_of_nonneg_right e.cost_nonneg
  obtain ⟨f,H,R⟩ := e.through_onR v le_rfl ko kt (rfl : l-k=l-k)
  have cx : (hx.wireBox.boxB v k l).Sees i (reel C z X) := (hx.records.capturesB v k l).sees i
  have cy : (hy.wireBox.boxB v k l).Sees i (reel C z Y) := (hy.records.capturesB v k l).sees i
  have addr : (hy.wireBox.boxR v t (l-k)).addr i = paidReel C z b X Y := by
    rw [paidReel,← cy.addr]
    have eq : hy.wireBox.boxR v t (l-k) =
        (hy.wireBox.boxB v k l).shift (hy.wireBox.pole e.cost) := by
      refine Box.ext rfl rfl ?_
      rw [WireBox.boxR_d,Box.shift_d,WireBox.boxB_d]
      simp [t,o,add_assoc]
    rw [eq,Box.shift_addr,hy.records.toShows.pole,e.cost_apply]
    rw [← Pole.uniform_single]
    rfl

  refine ⟨_,_,_,_,_,cx,cy,?_,?_,?_, (e.passR v le_rfl
    (rfl : l-k=l-k)).play cx cy (hy.wireBox.refinesR v _ d).sends (R.onB.lifts i) ?_⟩
  · rw [e.addr_mid,cx.addr,addr]
  · rw [e.addr_gate,cx.addr,addr]
  · rw [e.addr_lock,addr]
  -- Canonical-band map read then raised gives f.
  suffices ((hx.records.valid.toBand v o k l ko).inv ≫ f ≫
     (hy.records.valid.toBand v t k l kt).hom) ≫
     (hy.wireBox.refinesR v _ d).hom = f by
    exact this.symm ▸ H
  have hi : (hx.records.valid.toBand v o k l ko).inv = 𝟙 _ := by
    rw [← cancel_mono ((hx.records.valid.toBand v o k l ko).hom),Iso.inv_hom_id,
      Category.id_comp,hx.records.valid.toBand_single]
  rw [hi,Category.id_comp,Category.assoc,
    hy.records.valid.toBand_common v l kt le_rfl d,Box.Refines.hom_id,Category.comp_id]
end BSD.P4.WX

namespace BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4

variable {C : Context} {b : Cabin C} (M : ModuleCat.{0} ℤ)
variable {x y : Folio b.T} {X Y : Dress C}

lemma print_Walk {f : X.raw ⟶ Y.raw} {u g l : Folio b.T}
    (hx : b.Caption x X) (hy : b.Caption y Y)
    (p : x ≤ g) (q : y ≤ l) (r : u ≤ g) (s : u ≤ l)
    (walk : b.W.Enact () (b.title u) (b.title g) (b.title l) f) :
    ∃ m, m ≫ Folio.restrict (b.studio M) r = (hx.printIso M).inv ≫ Folio.restrict (b.studio M) p ∧
      m ≫ Folio.restrict (b.studio M) s =
        (C.R.eval.obj M).map f ≫ (hy.printIso M).inv ≫ Folio.restrict (b.studio M) q := by
  rw [← addr_frameOf, ← addr_frameOf, ← addr_frameOf] at walk
  have : Subsingleton b.W.α := inferInstanceAs (Subsingleton Unit)
  obtain ⟨pa,qa,ra,sa,F,G,hF,h,k⟩ := walk.play hx.sees hy.sees
  refine ⟨(hx.printIso M).inv ≫ b.play M G,?_,?_⟩
  · change _ ≫ (sends M ra).res = _ ≫ (sends M pa).res
    rw [← play_res M ra,Category.assoc,play_comp,h,play_res]
  · change _ ≫ (sends M sa).res = _ ≫ _ ≫ (sends M qa).res
    rw [← play_res M sa,Category.assoc,play_comp,k,← play_comp,play_res,
      Iso.inv_comp_eq,← Category.assoc (hx.printIso M).hom, ← hx.print_play M hy F f hF]
    simp

lemma print_link (hx : b.Caption x X) (hy : b.Caption y Y)
    (p : x ≤ y) :
    (C.R.eval.obj M).map (X.res Y) ≫ (hy.printIso M).inv =
    (hx.printIso M).inv ≫ Folio.restrict (b.studio M) p := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hx.print_res M hy p]
  simp

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
