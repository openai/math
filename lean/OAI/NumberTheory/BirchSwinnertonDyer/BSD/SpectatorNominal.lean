module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpMatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinWind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Exterior identities for switches, nominal and advanced

The regular-denominator advances ([Carry](P2/Txn/Rel/Carry.lean)
in the one-variable case) are compatible with exterior comparisons.
Use high cancellation
in the Stack. Secondly, match switching payloads directly by the
Step compatibility criterion, thus obtaining exteriority for nominal
switch arrows in any scalar peeling.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Stack

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Abelian C]
  [Category* D] [Abelian D] [Category* E] [Abelian E]
variable {X X' : Sh I T C}
variable {Y Y' : Sh J U D}
variable {Z Z' : Sh K V E}

variable {μ : BiAdd C D E} {τ σ : TMap₂ T U V}
variable {S : Stack μ τ X Y Z} {R : Stack μ σ X' Y' Z'}
variable {d d' : T} {e e' : U} {c c' : V}
variable {f : Sat X X' d} {g : Sat Y Y' e} {k : Sat Z Z' c}

omit [LinearOrder I] in
private lemma mono_Γ {p : Cut T} (hp : QSlot.Reg X p) (x : T) :
    Mono ((Γ X).map (homOfLE (le_add_of_nonneg_right p.2 : x ≤ x+p.val))) := by
  have i : x ≤ x+p.val := le_add_of_nonneg_right p.2
  have := hp.mono_map (homOfLE i) le_rfl
  change Mono ((sections I C).map (X.map (homOfLE i)))
  unfold sections
  infer_instance

private lemma mono_right_left (R : Stack μ σ X Y Z)
    {x x' : T} {y y' : U} (i : x ≤ x') (j : y ≤ y')
    (hi : Mono ((Γ X).map (homOfLE i))) (hj : Mono ((Γ Y).map (homOfLE j)))
    (hx : (μ.left ((Γ X).obj x)).PreservesMonomorphisms)
    (hy : (μ.right ((Γ Y).obj y')).PreservesMonomorphisms) :
    Mono ((Γ Z).map (homOfLE (σ.monotone i j))) := by
  have h := congrArg (fun f => (R.app x y).inv ≫ f) (R.naturality i j)
  simp only [Iso.inv_hom_id_assoc] at h
  rw [← h]
  have m := μ.comp_map (𝟙 _) ((Γ Y).map (homOfLE j)) ((Γ X).map (homOfLE i)) (𝟙 _)
  rw [Category.id_comp,Category.comp_id] at m
  have hx' : Mono (μ.map (𝟙 ((Γ X).obj x)) ((Γ Y).map (homOfLE j))) :=
    (μ.left _).map_mono ((Γ Y).map _)
  have hy' : Mono (μ.map ((Γ X).map (homOfLE i)) (𝟙 ((Γ Y).obj y'))) :=
    (μ.right _).map_mono ((Γ X).map _)
  rw [← m]
  infer_instance

variable {A : Type} [AddCommGroup A] [PartialOrder A] [IsDirectedOrder A]
  {r : RayData I A T}
variable {B : Type} [AddCommGroup B] [PartialOrder B] [IsDirectedOrder B]
  {s : RayData J B U}
variable {H : Type} [AddCommGroup H] [PartialOrder H]
  {t : RayData K H V}

lemma Rel.advance
    (rl : ∀ x, (σ.left x).Rays s t)
    (rr : ∀ y, (σ.right y).Rays r t)
    (hx : ∀ᶠ x in r.high, (μ.left ((Γ X').obj x)).PreservesMonomorphisms)
    (hy : ∀ᶠ y in s.high, (μ.right ((Γ Y').obj y)).PreservesMonomorphisms)
    (hz : t.IsWeak Z')
    (h : S.Rel R f g k)
    (cx : Sat.Credit X' (d'-d)) (cy : Sat.Credit Y' (e'-e)) (cz : Sat.Credit Z' (c'-c))
    (fee : Fee τ σ d' e' c') :
    S.Rel R (f.advance d') (g.advance e') (k.advance c') := by
  apply rel_high rl rr hz fee
  obtain ⟨p,hp,pay⟩ := cx.exists_regular
  obtain ⟨q,hq,qay⟩ := cy.exists_regular
  filter_upwards [(r.high_shift d').eventually hx] with x mx
  filter_upwards [(s.high_shift e').eventually ((s.high_shift q.val).eventually hy)] with y my
  have i : x+d' ≤ x+d'+p.val := le_add_of_nonneg_right p.2
  have j : y+e' ≤ y+e'+q.val := le_add_of_nonneg_right q.2
  have a : x+d ≤ x+d'+p.val := by rw [add_assoc]; exact add_le_add_right pay _
  have b : y+e ≤ y+e'+q.val := by rw [add_assoc]; exact add_le_add_right qay _
  have ax : (f.advance d').Γ.Agrees f.Γ := (cx.agrees f).map _
  have ay : (g.advance e').Γ.Agrees g.Γ := (cy.agrees g).map _
  have az : (k.advance c').Γ.Agrees k.Γ := (cz.agrees k).map _
  have := mono_right_left R i j (mono_Γ hp _) (mono_Γ hq _) mx my
  rw [← cancel_mono ((Γ Z').map (homOfLE (σ.monotone i j))),Category.assoc,Category.assoc,
    ← R.naturality i j,μ.comp_map_assoc,Sat.post,Sat.post,Sat.post,ax _ _ _ a,ay _ _ _ b,
    az _ _ _ (h.fee a b), h.comm]

end BSD.P2.Stack

namespace BSD.P4.WX.Limb.QWeft

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Filter

variable {C : Context} {W : WX C} {L M : W.Limb} {G : Glass C.R}
variable {x x' : L.wx.Tray} {y y' : M.wx.Tray} {z z' : W.Tray}
variable (w : QWeft L M G x y z) (w' : QWeft L M G x' y' z')
variable {d d' : L.wx.T} {e e' : M.wx.T} {c c' : W.T}
variable {f : Sat (x.slotG G) (x'.slotG G) d} {g : Sat (y.slotG G) (y'.slotG G) e}
variable {k : Sat (z.slotG G) (z'.slotG G) c}

lemma rel_advance (h : w.stack.Rel w'.stack f g k)
    (cx : Sat.Credit (x'.slotG G) (d'-d)) (cy : Sat.Credit (y'.slotG G) (e'-e))
    (cz : Sat.Credit (z'.slotG G) (c'-c))
    (fee : Stack.Fee (L.joinMap M) (L.joinMap M) d' e' c') :
    w.stack.Rel w'.stack (f.advance d') (g.advance e') (k.advance c') := by
  refine h.advance (L.raysLeft M) (L.raysRight M) ?_ ?_
    w'.final_blank.pm.toIsWeak cx cy cz fee
  · filter_upwards [w'.left_blank.pm.repr_high] with x hx
    have := (day_left_exact (w.apart.tensorG G) hx).1
    infer_instance
  · exact .of_forall (fun _ => inferInstance)

lemma rel_advance_first (h : w.stack.Rel w'.stack f g k)
    (cx : Sat.Credit (x'.slotG G) (d'-d))
    (cz : Sat.Credit (z'.slotG G) (c'-c))
    (fee : Stack.Fee (L.joinMap M) (L.joinMap M) d' e c') :
    w.stack.Rel w'.stack (f.advance d') g (k.advance c') := by
  simpa using w.rel_advance w' h cx (.nonneg _ (sub_nonneg.mpr le_rfl)) cz fee

end BSD.P4.WX.Limb.QWeft

namespace BSD.P4.WX.Step

open P2 SharedCat

variable {C : Context} {W V : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable {p' q' : V.Pose} {X' Y' : V.α → Ribbon}

/-- Compatibility of switch payloads. -/
structure GoMatch (s : W.Step V)
    (_hx : p.Lays X) (_hy : q.Lays Y) (_hx' : p'.Lays X') (_hy' : q'.Lays Y') : Prop where
  root : s.e p.root = p'.root
  root' : s.e q.root = q'.root
  coeff i : (X (s.r i)).coeff = (X' i).coeff
  coeff' i : (Y (s.r i)).coeff = (Y' i).coeff
  edge i : p.edge Y (s.r i) = p'.edge Y' i

namespace GoMatch

lemma step (s : W.Step V) (hx : p.Lays X) (hy : q.Lays Y) :
    s.GoMatch hx hy (hx.step s) (hy.step s) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun i => by simp [Pose.edge]⟩

variable {s : W.Step V} {hx : p.Lays X} {hy : q.Lays Y}
variable {hx' : p'.Lays X'} {hy' : q'.Lays Y'}
variable (m : s.GoMatch hx hy hx' hy')
include m

lemma box (i) :
    ((p.go q X Y (s.r i)).reaxis s.e).box = (p'.go q' X' Y' i).box := by
  unfold Pose.go
  rw [Spoke.reaxis_go _ _ _ _ _ s.e.injective,m.root,m.root',m.coeff,m.coeff',m.edge]

lemma key (i) :
    ((hy.gate p).key (s.r i)).reaxis s.e = (hy'.gate p').key i := by
  unfold Pose.Lays.gate
  by_cases e : p.root = q.root
  · rw [← m.root,← m.root',e,Spoke.Ctrl.gate_same,Spoke.Ctrl.gate_same]; rfl
  rw [Spoke.Ctrl.gate_move _ e,Spoke.Ctrl.gate_move _ (by simpa [← m.root,← m.root'] using e)]
  simp [m.root,m.root',m.edge]

lemma ticket : s.ctrl (hx.ticket hy) = hx'.ticket hy' :=
  Ctrl.ext (funext fun _ => by simp [Pose.Lays.ticket_apply,m.coeff,m.edge])

lemma charge : s.tm.lin (hx.charge hy) = hx'.charge hy' := by
  simp [Pose.Lays.charge,m.root',m.ticket]

lemma matches_gate :
    s.Matches ((hy.gate p).cuts W.dial) ((hy'.gate p').cuts V.dial)
      (p.go q X Y) (p'.go q' X' Y') := by
  refine .of_gate (hy.wf_gate p) (hy'.wf_gate p')
    (fun i => hy.go_single p i) (fun i => hy'.go_single p' i)
    (by intro; simp [m.key]) (fun i n g _ => ?_)
  rw [← WOp.mat_reaxis]
  exact (show ∀ f f' : WArrow V.I, f = f' → f'.op.mat n g ≍ f.op.mat n g by
    rintro _ _ rfl; rfl) _ _ (m.box i)

lemma matches_spokes [Nonempty V.α]
    (le : ∀ i, (X i).star ≤ (Y i).star)
    (le' : ∀ i, (X' i).star ≤ (Y' i).star) :
    s.Matches hy.box.ps hy'.box.ps (p.go q X Y) (p'.go q' X' Y') := by
  let i : V.α := Classical.ofNonempty
  exact m.matches_gate.restrict
    (W.station.restr (hx.gate_cuts_sub _ hy (le (s.r i))))
    (V.station.restr (hx'.gate_cuts_sub _ hy' (le' i)))

end GoMatch
end BSD.P4.WX.Step

namespace BSD.P4.WX.Limb
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {L M : W.Limb}

private lemma trayπ {G : Glass C.R} (x : W.Tray) {ps}
    (i : QSlot.Restr (W.XG G x.w) x.ps ps) :
    (Sat.ofNat (QSlot.res _ _ _ i)).prepend (x.πG G) =
      Sat.ofNat (QSlot.π _ _) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.prepend_app,Sat.ofNat_app,Sat.ofNat_app,Tray.πG,QSlot.π_res_app_assoc]

/-- Cancellation-scoped compatibility for changing lists. -/
lemma QWeft.natRel_res {G : Glass C.R}
    {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray} {ps qs rs}
    (w : QWeft L M G x y z)
    (w' : QWeft L M G ⟨x.w,ps⟩ ⟨y.w,qs⟩ ⟨z.w,rs⟩)
    (e : w.toWeft = w'.toWeft)
    (i : QSlot.Restr (L.wx.XG G x.w) x.ps ps)
    (j : QSlot.Restr (M.wx.XG G y.w) y.ps qs)
    (k : QSlot.Restr (W.XG G z.w) z.ps rs) :
    w.stack.NatRel w'.stack
      (QSlot.res _ _ _ i) (QSlot.res _ _ _ j) (QSlot.res _ _ _ k) := by
  rw [← Stack.rel_ofNat]
  apply w.rel_of_π
  rw [trayπ,trayπ,trayπ,e]
  exact w'.natRel_π.ofNat

namespace PeelTray

variable {p q : L.wx.Pose} {X Y : W.α → Ribbon}
variable {p' q' : W.Pose} {X' Y' : W.α → Ribbon}
variable {hx : p.Lays X} {hy : q.Lays Y}
variable {hx' : p'.Lays X'} {hy' : q'.Lays Y'}
variable {z : M.wx.Tray}

lemma rel_go [Nonempty W.α]
    (wx : PeelTray L M hx.box.toTray z hx'.box.toTray)
    (wy : PeelTray L M hy.box.toTray z hy'.box.toTray)
    (m : L.step.GoMatch hx hy hx' hy')
    (hz : z.Solid)
    (sx : ∀ i, (X i).Switch (Y i)) (sx' : ∀ i, (X' i).Switch (Y' i)) :
    (wx.stack hx.solid.blank hz.blank hx'.solid.blank).Rel
      (wy.stack hy.solid.blank hz.blank hy'.solid.blank)
      (hx.goSat hy (fun i => (sx i).star)) (Sat.id _)
      (hx'.goSat hy' (fun i => (sx' i).star)) := by
  let le i := (sx i).star
  let le' i := (sx' i).star
  let xm : L.wx.Tray := ⟨hx.box.w,hy.box.ps⟩
  let xm' : W.Tray := ⟨hx'.box.w,hy'.box.ps⟩
  have hm : xm.Solid := hy.spokes hx.valid_word
  have hm' : xm'.Solid := hy'.spokes hx'.valid_word
  have wm : PeelTray L M xm z xm' := ⟨wx.toTwo, wy.ps⟩
  let a := wx.qWeft hx.solid.blank hz.blank hx'.solid.blank
  let b := wm.qWeft hm.blank hz.blank hm'.blank
  let c := wy.qWeft hy.solid.blank hz.blank hy'.solid.blank
  have r : b.stack.Rel c.stack (hx.goSlot hy) (Sat.id _) (hx'.goSlot hy') :=
    QWeft.rel b c (wm.of_step_matches wy.toTwo (m.matches_spokes le le'))
      (hx.go_has hy sx) (hx'.go_has hy' sx') hz m.charge.ge
  have j : a.stack.NatRel b.stack (hx.first hy le) (𝟙 _) (hx'.first hy' le') := by
    have := a.natRel_res b rfl (hx.spokes_restr hy le hx.valid_word)
      (QSlot.killed_of_subset _ (List.Subset.refl _)) (hx'.spokes_restr hy' le' hx'.valid_word)
    rw [QSlot.res_self] at this
    exact this
  have e : (Sat.id z.slot).prepend (𝟙 _) = Sat.id z.slot := by
    refine Sat.ext (fun _ _ _ => ?_)
    rw [Sat.prepend_app,NatTrans.id_app,Category.id_comp]
  rw [← e]
  exact r.prepend j

end PeelTray
end BSD.P4.WX.Limb

end OAI.NumberTheory.BirchSwinnertonDyer
