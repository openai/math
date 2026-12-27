module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Fidelity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ViewerBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NilSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TintsAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# The sensor columns through reduction and spectator extension
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSD.P4.Fax.Msg
open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {ℓ : Nat.Primes}
  {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {B : AxBlock (Refinement.Axis 0) J}
  {m : Msg} {i : I} {c : ℝ} {s : Cut ℝ} {d : ℕ}
  (k : m.Loaded s c d)

omit [Finite I] [LinearOrder I] in
private lemma zone (e : ℓ ≠ m.p) : (m.key i s).zone.WFAt ℓ :=
  (WKey.wfAt_zone ..).mpr ((WKey.wfAt_pin ..).mpr (by simpa using e.symm))

omit [Finite I] [LinearOrder I] in
private lemma covers (m : Msg) (i : I) (s : Cut ℝ) (c : ℝ) (d : ℕ) :
    ∀ a ∈ (m.op i 0 c d).keys, (m.key i s).zone.Fits a := by
  simp only [op_keys,List.mem_singleton,forall_eq]
  exact ⟨s,le_rfl⟩


include k

lemma send_red (S : Sense R ℓ I) {n} (h : n ≤ S.n) {ps qs}
    (l : m.Dials S ps i s) (l' : m.Dials (S.withN n) qs i s)
    (rx : ∀ x, QSlot.Regular (S.X x) ps)
    (rx' : ∀ x, QSlot.Regular ((S.withN n).X x) qs)
    (dx : (S.red h 1).Descends ps qs) (dy : (S.red h (m.word i c)).Descends ps qs) :
    ((S.red h 1).qslot dx).NatRel ((S.red h (m.word i c)).qslot dy)
      (m.send S ps i c d) (m.send (S.withN n) qs i c d) := by
  by_cases e : ℓ = m.p
  · subst ℓ
    obtain ⟨u,a⟩ := k.clear
    rw [send_here l.flood a, send_here l'.flood a]
    exact S.tints_red h (rx _) dx dy (rx' _) (rx _) (rx' _)
      l.flood.moored l'.flood.moored (S.tints_puff ..) ((S.withN n).tints_puff ..)
  rw [send_away e, send_away e]
  apply Txn.Rel.nat
  refine Txn.rel_pt (.id _)
    (((S.withN n).isPMat _).qslot (rx' _)).toIsWeak
    ((S.isPMat _).qslot (rx _)).spannedHigh
    ((S.isPMat _).qslot (rx _)).spannedHigh
    (fun v => (Pt.eq_of_le ?_ (by simp)).ge)
  exact S.pt_eval_red_le h (rx _) dx dy (zone (i := i) (s := s) e)
    (by rwa [WKey.scuts_zone]) (by rwa [WKey.scuts_zone])
    (m.op_ready _ _ _ _ _ k.paid e) (m.op_ready _ _ _ _ _ k.paid e)
    (covers m i s c d) (covers m i s c d) (fun _ _ => rfl) _ _ le_rfl v

lemma send_grow (S : Sense R ℓ I) (j : I ↪ J) (h : S.B.Sub j B) {ps qs}
    (l : m.Dials S ps i s) (l' : m.Dials (S.withB B) qs (j i) s)
    (rx : ∀ x, QSlot.Regular (S.X x) ps)
    (rx' : ∀ x, QSlot.Regular ((S.withB B).X x) qs)
    (dx : (S.grow j h 1).Descends ps qs) (dy : (S.grow j h (m.word i c)).Descends ps qs) :
    ((S.grow j h 1).qslot dx).NatRel ((S.grow j h (m.word i c)).qslot dy)
      (m.send S ps i c d) (m.send (S.withB B) qs (j i) c d) := by
  by_cases e : ℓ = m.p
  · subst ℓ
    obtain ⟨u,a⟩ := k.clear
    rw [send_here l.flood a, send_here l'.flood a]
    exact S.tints_grow j h (rx _) dx dy (rx' _) (rx _) (rx' _)
      l.flood.moored l'.flood.moored (S.tints_puff ..) ((S.withB B).tints_puff ..)
  rw [send_away e, send_away e]
  apply Txn.Rel.nat
  refine Txn.rel_pt (LegTwist.inflateTMap_rays _ _ _)
    (((S.withB B).isPMat _).qslot (rx' _)).toIsWeak
    ((S.isPMat _).qslot (rx _)).spannedHigh
    ((S.isPMat _).qslot (rx _)).spannedHigh
    (fun v => (Pt.eq_of_le ?_ (by simp)).ge)

  exact S.pt_eval_grow_le j h (rx _) dx dy (zone e)
    (by rwa [WKey.scuts_zone]) (by rw [WKey.reaxis_zone,WKey.scuts_zone]; exact l')
    (m.op_ready _ _ _ _ _ k.paid e) (m.op_ready _ _ _ _ _ k.paid e)
    (covers m i s c d) (by rw [WKey.reaxis_zone]; exact covers m (j i) s c d)
    (fun _ _ => rfl) _ _ (by simp) v
end BSD.P4.Fax.Msg
end

/-!
# Reduction stability of the transmissions
-/

@[expose] public noncomputable section

namespace BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

namespace Msg
variable {R : Realization} [R.World]
  {I : Type} [Finite I] [LinearOrder I]
  (m : Msg) {ℓ : Nat.Primes}

/-- Operator sensed by fax, on sensor sheaves, before reading sections. -/
abbrev castOn (S : Sense R ℓ I) (ps) (i : I) (c : ℝ) (d : ℕ) :
    S.slot 1 [] ⟶ S.slot (m.word i c) ps :=
  QSlot.π (S.X 1) _ ≫ m.send S ps i c d

end Msg

variable {C : Context} {W : WX C}

namespace Sheet

variable (p : Sheet W) (x : Wrd W.I)

lemma hard : (p.tray x).Solid := p.solid x

def redTone (t : W.T) (s : W.Probe) {n} (h : n ≤ s.n) :
    Tone (p.rig t x) s h where
  lower := (((p.hard x).redSlot s h).app (s.tw W.dial t)).hom
  eqn := ((p.hard x).same_red s h).stamp_seq t
end Sheet


/-- Precompose both operators by slot projection. -/
lemma cast_rel {I J : Type} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
    {T U : Type} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
    [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
    {P Q : Type*} [Category* P] [Category* Q] [Abelian P] [Abelian Q]
    {X X' : Sh I T P} {Y Y' : Sh J U Q} {F : P ⥤ Q} {τ : TMap T U}
    (a : Txn F τ X Y) {ps qs} (d : a.Descends ps qs)
    {b : Txn F τ X' Y'} {f g} (h : (a.qslot d).NatRel b f g) :
    (a.qslot a.nil_descends).NatRel b (QSlot.π X ps ≫ f) (QSlot.π Y qs ≫ g) := by
  rw [Txn.nil_qslot]
  intro t
  erw [Γmap_comp,Γmap_comp,NatTrans.comp_app,NatTrans.comp_app,Functor.map_comp,
    Category.assoc,h.comm,← Category.assoc,(a.natRel_π d).comm,Category.assoc]


namespace Msg

variable [Airy W] (m : Msg) (i : W.I) (s : Cut ℝ) (t : W.T) (c : ℝ) (d : ℕ)

abbrev aired (w : W.Probe) := m.castOn w.sense ((m.line i s).page w).ps i c d

lemma listen_fax (w : W.Probe) : m.fax i s t c d w =
    (Γmap (m.aired i s c d w)).app (w.tw W.dial t) := by
  rw [aired,castOn,Γmap_comp,NatTrans.comp_app]
  have r := ((base (m.line i s)).sense w)
  refine congrArg (· ≫ _) (show (r.turn ((w.tw W.dial) t)).hom 1 = _ from ?_)
  rw [Page.Turn.hom,QSlot.Step.hom_eq_res]
  change (Γmap (w.sense.res _ r)).app _ = _
  exact congrArg (fun f => (Γmap f).app _) (w.sense.res_nil (ps := ((m.line i s).page w).ps) _ r)

variable {m s c d}

lemma aired_red (k : m.Loaded s c d) (w : W.Probe) {n} (h : n ≤ w.n) :
    (((wire W).hard 1).redSlot w h).NatRel
      ((((m.line i s).hard (m.word i c)).redSlot w h))
      (m.aired i s c d w) (m.aired i s c d (w.power n)) :=
  cast_rel (w.sense.red h 1) (((m.line i s).hard 1).red_descends w h)
    (send_red k w.sense h (m.dials_line i s w) (m.dials_line i s (w.power n))
      (fun x => ((m.line i s).hard x).regSense w)
      (fun x => ((m.line i s).hard x).regSense (w.power n)) _ _)


lemma coherent_fax (k : m.Loaded s c d) (r : Addr ((wire W).rig t 1))
    (a : Addr ((m.line i s).rig t (m.word i c))) (j : W.α) :
    Coherent (r.signal a j (m.fax i s t c d)) := by
  refine faithful _ _ _ (fun w n h => ⟨(wire W).redTone 1 t w h,
    (m.line i s).redTone (m.word i c) t w h, ?_⟩) _
  rw [listen_fax,listen_fax]
  exact (aired_red i k w h).comm _

end Msg

end BSD.P4.Fax

end
end OAI.NumberTheory.BirchSwinnertonDyer
