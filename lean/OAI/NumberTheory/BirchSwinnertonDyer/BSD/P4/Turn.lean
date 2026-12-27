module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchGlide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Ride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula

/-!
# Comparing Sat formulas through removal

Work in a layout. Motions on full stars and corresponding motions
on retained stars, with nominal payload square compatible with
slot restrictions to full. To compare across removal at caps, use
the retained-stars motion at **both** pairs of caps (those before
and after removal). Gain matches by leaf cancellation; thus the
same nominal payload advances on retained slots at these two gains,
always agreeing on overlaps. This gives a glide (square of zigzags).

Applied here to all our global motions.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat P2

variable {C : Context} {W : WX C}

namespace Tray

variable {x y z s : W.Tray} {d e : W.T}

/-- Square of Sat arrows between restrictions. -/
structure Flap (l : y.Feeds x) (r : s.Feeds z)
    (f : Sat x.slot z.slot d) (g : Sat y.slot s.slot e) : Prop where
  degree : d = e
  comm (i j h₁ h₂) :
    l.π.app i ≫ f.app i j h₁ = g.app i j h₂ ≫ r.π.app j

namespace Flap

variable {l : y.Feeds x} {r : s.Feeds z}

lemma square {f : Sat x.slot z.slot d} {g : Sat y.slot s.slot d}
    (h : Flap l r f g) :
    g.append r.π = f.prepend l.π := by
  ext : 1
  exact (h.comm ..).symm

lemma advance_square {f : Sat x.slot z.slot d} {g : Sat y.slot s.slot e}
    (h : Flap l r f g)
    {a} (c : Sat.Credit z.slot (a-d)) (k : Sat.Credit s.slot (a-e)) :
    (g.advance a).append r.π = (f.advance a).prepend l.π := by
  cases h.degree
  rw [← c.advance_prepend, ← h.square]
  exact c.eq_of_agrees ((k.agrees g).append _)

lemma prepend {f : Sat x.slot z.slot d} {g : Sat y.slot s.slot e}
    (h : Flap l r f g)
    {x' y'} (l' : Feeds y' x') (a : x'.Feeds x) (b : y'.Feeds y) :
    Flap l' r (f.prepend a.π) (g.prepend b.π) := by
  refine ⟨h.degree,fun i j h₁ h₂ => ?_⟩
  rw [Sat.prepend_app,Sat.prepend_app,Category.assoc,← h.comm _ _ h₁,
    ← Category.assoc,← NatTrans.comp_app,l'.π_comp,
    ← Category.assoc,← NatTrans.comp_app,b.π_comp]

lemma bare (l : y.Feeds x) (r : s.Feeds z)
    (a : x.Feeds z) (b : y.Feeds s) :
    Flap l r (Sat.ofNat a.π) (Sat.ofNat b.π) := by
  refine ⟨rfl, fun i j _ _ => ?_⟩
  rw [Sat.ofNat_app,Sat.ofNat_app]
  rw [Category.assoc,r.π.naturality,
    ← Category.assoc,← NatTrans.comp_app,l.π_comp,
    ← Category.assoc,← NatTrans.comp_app,b.π_comp]

lemma realize {u v w t : W.α → Wrd W.I}
    {ps qs} {f : ∀ i, WOp (u i) (v i)} {g : ∀ i, WOp (w i) (t i)}
    (l : Feeds ⟨w,qs⟩ ⟨u,ps⟩) (r : Feeds ⟨t,qs⟩ ⟨v,ps⟩)
    (hf : W.station.Has ps d f)
    (hg : W.station.Has qs e g)
    (de : d = e) (sub : qs ⊆ ps) (sq : ∀ i, (f i).box = (g i).box) :
    Flap l r (W.realize ps d f) (W.realize qs e g) := by
  subst e
  cases show w = u from l.w
  cases show t = v from r.w
  cases show f = g from funext fun i => WOp.box_injective (sq i)
  exact ⟨rfl,fun i j a _ => W.res_realize hg hf.src hf.tgt sub i j a⟩

end Flap
end Tray

namespace BranchPose

attribute [local irreducible] Γ Γmap

variable {p q r s : W.Pose}
variable {X Y Z S : W.α → Ribbon} {b : W.α → Branch}
variable {x : p.Lays X} {y : q.Lays Y} {z : r.Lays Z} {u : s.Lays S}
variable (l : W.BranchPose x y b) (m : W.BranchPose z u b)
variable (same : ∀ i, (b i).MatchLeaf (X i) (Y i) (Z i) (S i))

open Pose.Lays

variable [Nonempty W.α]

include l m same in
/-- Equality of gains: bases match at the leaf, and vertical
removal does not affect any other base coordinates nor the root. -/
lemma gains (a c) : x.gain z a c = y.gain u a c := by
  have h : z.base - x.base = u.base - y.base := by
    refine funext fun j => Ctrl.ext (funext fun i => ?_)
    simp
    by_cases e : W.k i j = (b i).leaf
    · rw [e,(same i).x,(same i).y, sub_self, sub_self]
    · rw [(l.fits i).base_away _ e,(m.fits i).base_away _ e]
  unfold gain top Sample.twist
  rw [l.root,m.root,add_sub_add_comm,add_sub_add_comm _ _ _ (W.pole q.root a),
    ← map_sub,← map_sub,h]

include l in
lemma feed : y.box.Feeds x.box.toTray := .of_subset l.w.symm l.box_subset

omit [Nonempty W.α] in
private lemma high (v : W.Plc) (x : W.WireBox) (a : W.Cap) :
    ∃ t, a ≤ t ∧ x.High t :=
  ⟨_,v.le_bump a x.ceil,v.high_bump _ _⟩

include same in
lemma turn {d e ra rb F G} {f : Sat x.sys z.sys d} {g : Sat y.sys u.sys e}
    (hf : x.Sail z ra F f) (hg : y.Sail u rb G g)
    (sq : Tray.Flap l.feed m.feed f g) (i) :
    Ribbon.remove C (X i) (Y i) (b i) ≫ G i =
      F i ≫ Ribbon.remove C (Z i) (S i) (b i) := by
  apply Wide.Hom.ext_E
  intro t

  obtain ⟨a,ta,ha⟩ := high l.place x.wireBox (Ctrl.const _ t)
  obtain ⟨a',la,ha'⟩ := high l.place y.wireBox (a + l.cost)
  obtain ⟨c₁,pc₁⟩ := hf.funded a
  obtain ⟨c₂,pc₂⟩ := hg.funded a'
  obtain ⟨c,lc,hc⟩ := high l.place z.wireBox (c₁ ⊔ c₂)
  obtain ⟨c',lc',hc'⟩ := high l.place u.wireBox (c + m.cost)
  have top := pc₁.weaken le_rfl (sup_le_iff.mp lc).1
  have bot := pc₂.weaken le_rfl ((sup_le_iff.mp lc).2.trans (m.pay_le lc'))

  have path := (l.onE la).comp (hg.onE bot) ha'
  have path' := (hf.onE top).comp (m.onE lc') hc
  refine ⟨a i,c' i,ta i,(x.records.high _).mp ha i,(u.records.high _).mp hc' i,
    path.allows i, path'.allows i,?_⟩

  -- The retained motion also at the top caps a,c.
  have extra : Sat.Credit u.sys (x.gain z a c - e) := by
    rw [l.gains m same]
    exact hg.paid (pc₂.weaken (l.pay_le la) (sup_le_iff.mp lc).2)
  have left := l.fired la
  have right := m.fired lc'
  have glide := left.toPass.glide right.toPass (l.needle_eq m same)
    (f.advance _) (g.advance _) (g.advance _)
    (x.gain_exact z a c) (y.gain_exact u a' c')
    (sq.advance_square (hf.paid top) extra)
    (extra.agrees₂ (hg.paid bot) g)

  have turn := path.congr (fun _ => rfl)
    (glide.comm left.through right.through right.monic right.mono)
  exact (turn.sees i ..).symm.trans (path'.sees i ..)

include same in
lemma flap_go (top : ∀ i, (X i).Switch (Z i)) (bot : ∀ i, (Y i).Switch (S i)) :
    Tray.Flap l.feed m.feed
      (x.goSat z (fun i => (top i).star))
      (y.goSat u (fun i => (bot i).star)) := by
  have ride (i) : (b i).Ride C (X i) (Y i) (Z i) (S i) :=
    ⟨⟨l.fits i,x.valid i,y.valid i⟩,⟨m.fits i,z.valid i,u.valid i⟩,same i⟩
  have de : x.charge z = y.charge u := by
    have ticket : x.ticket z = y.ticket u := by
      refine Ctrl.ext (funext fun i => ?_)
      rw [x.ticket_eq_charge _ _ (top i).star,y.ticket_eq_charge _ _ (bot i).star]
      exact (ride i).charge (bot i).star
    rw [charge,charge,m.root,ticket]
  have eq (i) : (p.go r X Z i).box = (q.go s Y S i).box := by
    -- Boxed WOp identical
    unfold Pose.go Pose.word
    rw [x.edge_eq_connector i (top i).star,y.edge_eq_connector i (bot i).star,
      (ride i).connector (bot i).star,(l.fits i).coeff,(m.fits i).coeff,l.root,m.root]

  have left : Tray.Feeds (W := W) ⟨y.box.w,u.box.ps⟩ ⟨x.box.w,z.box.ps⟩ :=
    .of_subset l.w.symm m.box_subset
  have h : Tray.Flap left m.feed (x.goSlot z) (y.goSlot u) :=
    Tray.Flap.realize left m.feed (x.go_has z top) (y.go_has u bot) de m.box_subset eq
  exact h.prepend l.feed ⟨rfl,x.spokes_restr z (fun i => (top i).star) x.valid_word⟩
    ⟨rfl,y.spokes_restr u (fun i => (bot i).star) y.valid_word⟩

lemma flap_reset (v : W.Plc)
    (top : ∀ i, (X i).Reset (Z i) (v i)) (bot : ∀ i, (Y i).Reset (S i) (v i)) :
    Tray.Flap l.feed m.feed (x.resetSat z v top) (y.resetSat u v bot) :=
  .bare l.feed m.feed
    ⟨x.w_eq z (fun i => (top i).word),x.spokes_restr z (fun i => (top i).star.le) x.valid_word⟩
    ⟨y.w_eq u (fun i => (bot i).word),y.spokes_restr u (fun i => (bot i).star.le) y.valid_word⟩

section Unary

variable {a d : W.α → Wrd Unit}
variable {x : p.Lays (fun i => (X i).tag (a i))} {y : q.Lays (fun i => (Y i).tag (a i))}
variable {z : p.Lays (fun i => (X i).tag (d i))} {u : q.Lays (fun i => (Y i).tag (d i))}

lemma flap_unary (l : W.BranchPose x y b) (m : W.BranchPose z u b)
    (light : W.b.Light) {f} (hf : Wrd.UnaryCtrl W.b.u a d f) :
    Tray.Flap l.feed m.feed (x.unarySat z f) (y.unarySat u f) := by
  have eq (i) : (p.unary (x := a) (y := d) f i).box = (q.unary (x := a) (y := d) f i).box := by
    unfold Pose.unary
    rw [l.root]
  exact Tray.Flap.realize l.feed m.feed (x.unary_has light hf) (y.unary_has light hf) rfl
    l.box_subset eq

end Unary

omit [Nonempty W.α] in
private lemma fills {a b : W.Box} (p : a.Fills b) (k) :
    (Sat.ofNat p.feeds.π).Γ.app a.d b.d k = p.hom := by
  rw [Sat.Γ_ofNat,Sat.ofNat_app]
  exact (p.feeds.hom_eq p.sends).symm

private lemma onE_fills {a c : W.Cap} (g : ∀ i, (Y i).Restrict (X i)) (le : a ≤ c)
    (p : (y.wireBox.boxE a).Fills (x.wireBox.boxE c)) :
    y.OnE x a c (fun i => Ribbon.res C (Y i) (X i)) p.hom :=
  (y.onE_restrict x g le).congr (fun _ => rfl)
    (fills p (by rw [add_zero]; exact p.le))

include l in
lemma turn_back (g : ∀ i, (Y i).Restrict (X i)) (i) :
    Ribbon.res C (Y i) (X i) ≫ Ribbon.remove C (X i) (Y i) (b i) = 𝟙 _ := by
  rw [← Ribbon.res_self (y.valid i)]
  apply Wide.Hom.ext_E
  intro t
  obtain ⟨a,ta,ha⟩ := high l.place y.wireBox (Ctrl.const _ t)
  obtain ⟨c,ac,hc⟩ := high l.place x.wireBox a
  obtain ⟨d,cd,hd⟩ := high l.place y.wireBox (c + l.cost)
  have ad := ac.trans (l.pay_le cd)
  have p : (y.wireBox.boxE a).Fills (x.wireBox.boxE c) :=
    ⟨l.feed,sub_nonneg.mp (y.restrict_gain x g ac)⟩

  have q : (y.wireBox.boxE a).Fills (y.wireBox.boxE d) :=
    ⟨.refl _,y.top_mono ad⟩
  have left := ((onE_fills g ac p).comp (l.onE cd) hc).congr
    (fun _ => rfl) ((l.fired cd).project_hom p q)
  have right := onE_fills (fun _ => .refl _) ad q
  exact ⟨a i,d i,ta i,(y.records.high _).mp ha i,(y.records.high _).mp hd i,
    left.allows i,right.allows i,(left.sees i ..).symm.trans (right.sees i ..)⟩

end BranchPose
end BSD.P4.WX

namespace BSD.P4.Branch

open _root_.CategoryTheory CategoryTheory Ribbon P2

variable {C : Context} {b : Branch} {X Y Z S : Ribbon}

lemma Applies.turn_back (h : b.Applies X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    res C Y X ≫ remove C X Y b = 𝟙 _ := by
  obtain ⟨W,i,g⟩ := hx.block.exists_cover
  obtain ⟨_,_,x,y,⟨l⟩⟩ := g.branchPose hx hy h.fits
  have : Nonempty W.α := ⟨i⟩
  exact l.turn_back (fun _ => h.restrict) i

lemma Run.position (h : b.Run C X Y) {W : WX C} {i} (g : W.Covers (X.axes C) i) :
    ∃ p q, ∃ (x : WX.Pose.Lays p (fun _ => X)) (y : WX.Pose.Lays q (fun _ => Y)),
      Nonempty (W.BranchPose x y (fun _ => b)) :=
  g.branchPose h.src h.tgt h.toFits

lemma Ride.turn_switch (h : b.Ride C X Y Z S) (top : Switch X Z) (bot : Switch Y S) :
    remove C X Y b ≫ res C Y S =
      res C X Z ≫ remove C Z S b := by
  obtain ⟨W,i,g⟩ := (h.first.src.block.union h.last.src.block).exists_cover
  obtain ⟨_,_,x,y,⟨l⟩⟩ := h.first.position (g.mono Set.subset_union_left)
  obtain ⟨_,_,z,s,⟨m⟩⟩ := h.last.position (g.mono Set.subset_union_right)
  have : Nonempty W.α := ⟨i⟩
  exact l.turn m (fun _ => h.align)
    (x.sail_go z (fun _ => top)) (y.sail_go s (fun _ => bot))
    (l.flap_go m (fun _ => h.align) (fun _ => top) (fun _ => bot)) i

lemma Ride.turn_reset (h : b.Ride C X Y Z S) {v}
    (top : Reset X Z v) (bot : Reset Y S v) :
    remove C X Y b ≫ res C Y S =
      res C X Z ≫ remove C Z S b := by
  obtain ⟨W,i,g⟩ := (h.first.src.block.union h.last.src.block).exists_cover
  obtain ⟨_,_,x,y,⟨l⟩⟩ := h.first.position (g.mono Set.subset_union_left)
  obtain ⟨_,_,z,s,⟨m⟩⟩ := h.last.position (g.mono Set.subset_union_right)
  have : Nonempty W.α := ⟨i⟩
  exact l.turn m (fun _ => h.align)
    (x.sail_reset z (.const _ v) (fun _ => top)) (y.sail_reset s (.const _ v) (fun _ => bot))
    (l.flap_reset m (.const _ v) (fun _ => top) (fun _ => bot)) i

lemma Run.turn_unary (h : b.Run C X Y) {a d f} (u : Wrd.Unary a d f) :
    remove C (X.tag a) (Y.tag a) b ≫ paint C (Y.tag a) (Y.tag d) f =
      paint C (X.tag a) (X.tag d) f ≫ remove C (X.tag d) (Y.tag d) b := by
  obtain ⟨W,i,g⟩ := h.src.block.exists_cover
  obtain ⟨_,_,x,y,_⟩ := h.position g
  have : Nonempty W.α := ⟨i⟩
  have := g.one
  have light := W.b.light_finite
  have xa := x.tag (.const _ a) (.inl light)
  have xd := x.tag (.const _ d) (.inl light)
  have ya := y.tag (.const _ a) (.inl light)
  have yd := y.tag (.const _ d) (.inl light)
  obtain ⟨l⟩ := xa.branchPose ya (fun _ => (h.tag a).toFits) i
  obtain ⟨m⟩ := xd.branchPose yd (fun _ => (h.tag d).toFits) i
  exact l.turn m (fun _ => (h.ride.tag a d).align)
    (xa.sail_unary xd light (u.ctrl _)) (ya.sail_unary yd light (u.ctrl _))
    (l.flap_unary m light (u.ctrl _)) i

end BSD.P4.Branch

end OAI.NumberTheory.BirchSwinnertonDyer
