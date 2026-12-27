module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Audio

/-!
# Passive relay of sheet coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Skip

open Log


private lemma sends_raw {A : Type} [Ring A] {S T : Subring A} {h : S ≤ T}
    {X X' : Obj (RawOver S)} {Y Y' : Obj (RawOver T)}
    {x x' : RawOver S} {y y' : RawOver T}
    {r : RepBy X x} {r' : RepBy X' x'} {s : RepBy Y y} {s' : RepBy Y' y'}
    {u : Skip X Y} {u' : Skip X' Y'}
    (l : Path r s u (RawOver.enlarge h)) (k : Path r' s' u' (RawOver.enlarge h))
    {a : X ⟶ X'} {b : Y ⟶ Y'} (e : here a ≫ₛ u' = u ≫ₛ here b) :
    HEq ((RawOver.forget _).map (r.send r' a)) ((RawOver.forget _).map (s.send s' b)) :=
  l.sends k (RawOver.forget _) e



variable {C : Context} {W V : WX C} (s : W.Step V)
  {p : Sheet W} {q : Sheet V} {x : Wrd W.I} {y : Wrd V.I}
  (e : s.MatchTray (p.tray x) (q.tray y)) (w : V.Probe)

abbrev pulled := s.pullG (.clear _)

abbrev steps :=
  s.slotTxnG (p.hard x).blank (q.hard y).blank e

abbrev footsteps :=
  s.probeSlotTxn (p.hard x) (q.hard y) e w

def Addr.relay {t : W.T} (a : Addr (p.rig t x)) : Addr (q.rig (s.tm t) y) where
  vp := (pulled s).obj a.vp
  rep := (a.rep.change _).pre ((steps s e).app t).symm

attribute [local instance] Vec.pushComp Vec.spanPush_comp

-- Same auxiliary argument as for Fi in WX.FiTransfer; abstract parameters aid defeq.
private lemma test_aux
    {R Q : Type} [Ring R] [Ring Q] {I J : Type} {L : Plot R}
    {A : I → Subring R} {B : J → Subring R}
    {a : Budget I} {b : Budget J}
    {S T : Subring Q} {φ : R →+* Q}
    (r : J → I) (le : (a.comp r).Le b)
    (h : ∀ j, A (r j) ≤ B j) (j)
    (u : ∀ x ∈ A (r j), φ x ∈ S) (v : ∀ x ∈ B j, φ x ∈ T)
    (g : S ≤ T) :
    Vec.SamePush (VP.pull (L := L) r le h ⋙ VP.evalOver j ⋙ RawOver.baseChange φ v)
      ((VP.evalOver (r j) ⋙ RawOver.baseChange φ u) ⋙ RawOver.enlarge g) :=
  .of_unit rfl .rfl

private lemma passive_same :
    Vec.SamePush (pulled s ⋙ w.change) ((s.probe w).change ⋙ s.probePull w) :=
  test_aux s.r _ _ w.i _ _ _


private lemma steps_same :
    ((steps s e).trans ((q.hard y).test w)).Same
      (((p.hard x).test (s.probe w)).trans (footsteps s e w)) := by
  have h := s.push_slotTxn (p.hard x) (q.hard y) e w
  refine Txn.Same.of_pt (h.rays.trans (w.rays_tw V.dial))
    (p.scan x).pm.spannedHigh ((q.scan y).pmSense w).toIsWeak ?_ ?_
  · exact (Vec.SamePush.change_comp ..).symm.trans
      ((passive_same s w).change.trans (Vec.SamePush.change_comp ..))
  intro z
  rw [Txn.pt_trans,Txn.pt_trans]
  exact h.pt z

variable (t : W.T)

abbrev echo := (footsteps s e w).skip (s.tw_tm w t).symm

lemma relay_pulse :
    Skip.mk _ ((steps s e).app t).hom ≫ₛ pulse (q.rig (s.tm t) y) w =
      pulse (p.rig t x) (s.probe w) ≫ₛ echo s e w t := by
  let h := congrArg₂ Skip.seq ((steps s e).skip_rfl (x := t)).symm
    (((q.hard y).test w).skip_rfl (x := s.tm t)).symm
  refine h.trans (((steps s e).skip_trans ..).trans (((steps_same s e w).skip _
    (s.tw_tm w t).symm).trans ?_))
  refine ((((p.hard x).test (s.probe w)).skip_trans _ rfl (s.tw_tm w t).symm).symm.trans ?_)
  exact congrArg₂ Skip.seq (Txn.skip_rfl _) rfl


variable {t}


lemma relay_path (a : Addr (p.rig t x)) :
    Path (a.pt (s.probe w)) ((a.relay s e).pt w)
      (echo s e w t) (s.probePull w) := by
  have l : Path a.rep (a.relay s e).rep (Skip.mk _ ((steps s e).app t).hom) (pulled s) :=
    ⟨rfl,Pass.next _ _ ((steps s e).app t)⟩
  exact (a.path (s.probe w)).drop (pulse_tight ..)
    (l.seq ((a.relay s e).path w))
    (relay_pulse s e w t).symm (passive_same s w).eq.symm rfl

lemma signal_relay {p' : Sheet W} {q' : Sheet V} {x' y'}
    (e' : s.MatchTray (p'.tray x') (q'.tray y'))
    (a : Addr (p.rig t x)) (b : Addr (p'.rig t x'))
    (f : p.sec t x ⟶ p'.sec t x')
    (g : q.sec (s.tm t) y ⟶ q'.sec (s.tm t) y')
    (h : ∀ w, here (f (s.probe w)) ≫ₛ echo s e' w t = echo s e w t ≫ₛ here (g w))
    (j : V.α) :
    a.signal b (s.r j) f = (a.relay s e).signal (b.relay s e') j g := by
  funext ℓ n
  let w : V.Probe := .mk j ℓ n
  have z := sends_raw (relay_path s e w a) (relay_path s e' w b) (h w)
  exact eq_of_heq z


open SharedCat
/-- Evaluate at a specified target twist. -/
private lemma playback {I J : Type} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
    {T U : Type} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
    [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
    {P Q : Type*} [Category* P] [Category* Q] [Abelian P] [Abelian Q]
    {X X' : Sh I T P} {Y Y' : Sh J U Q} {F : P ⥤ Q} {τ : TMap T U}
    {a : Txn F τ X Y} {b : Txn F τ X' Y'} {f g} (h : a.NatRel b f g)
    {t u} (e : τ t = u) :
    here ((Γmap f).app t) ≫ₛ b.skip e = a.skip e ≫ₛ here ((Γmap g).app u) := by
  subst u
  rw [Txn.skip_rfl,Txn.skip_rfl]
  exact square_iff.mpr (h.comm t)

namespace Msg
variable [Airy W] [Airy V]
variable (m : Msg) (i : W.I) (l : Cut ℝ) (c : ℝ)

lemma wire_step :
    s.MatchTray ((wire W).tray 1) ((wire V).tray 1) := ⟨rfl,.nil⟩

lemma line_step (x : Wrd W.I) :
    s.MatchTray ((m.line i l).tray x) ((m.line (s.e i) l).tray (x.reaxis s.e)) :=
  ⟨rfl,List.perm_singleton.mpr (congrArg (fun a => [a]) (s.tm_pinCut ..))⟩

lemma address_step :
    s.MatchTray ((m.line i l).tray (m.word i c))
      ((m.line (s.e i) l).tray (m.word (s.e i) c)) :=
  m.line_step s i l _


variable {m l c} {d : ℕ}

lemma aired_step (k : m.Loaded l c d) :
    (footsteps s (wire_step s) w).NatRel (footsteps s (m.address_step s i l c) w)
      (m.aired i l c d (s.probe w)) (m.aired (s.e i) l c d w) :=
  cast_rel ((s.probe w).sense.grow s.e (s.probe_sub w) 1)
    (s.descends_probe ((m.line i l).hard 1) ((m.line (s.e i) l).hard _)
      (m.line_step s i l 1) w)
    (send_grow k (s.probe w).sense s.e (s.probe_sub w)
      (m.dials_line i l (s.probe w)) (m.dials_line (s.e i) l w)
      (fun x => ((m.line i l).hard x).regSense (s.probe w))
      (fun y => ((m.line (s.e i) l).hard y).regSense w) _ _)

lemma signal_step (k : m.Loaded l c d)
    (r : Addr ((wire W).rig t 1)) (a : Addr ((m.line i l).rig t (m.word i c)))
    (j : V.α) :
    r.signal a (s.r j) (m.fax i l t c d) =
      (r.relay s (wire_step s)).signal (a.relay s (m.address_step s i l c))
        j (m.fax (s.e i) l (s.tm t) c d) := by
  refine signal_relay s _ _ _ _ _ _ (fun w => ?_) j
  rw [listen_fax,listen_fax]
  exact playback (aired_step s w i k) _

end Msg


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
