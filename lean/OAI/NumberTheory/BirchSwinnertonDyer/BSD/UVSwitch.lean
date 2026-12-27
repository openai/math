module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ViewerMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula

/-!
# Viewer formula for a paid switch

The sensor slot formula when starting cap and ending depths are paid,
the actual twists pay the ticket outright, and the old pin is killed
on the target marked slot. The last condition holds when the signed
mark length pays via `Buys` for the negative lengths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat

open QSlot _root_.CategoryTheory CategoryTheory Limits

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] [HasCokernels C]
variable {F G : T ⥤ C} {d : T} {ps qs : List (Cut T)} {p q : Cut T}

attribute [local instance_reducible] QSlot

@[reassoc] lemma restrict_mark
    (h : Restr F ps qs) (h' : Restr F (p :: ps) (q :: qs)) (x) :
    (π (QSlot F ps) [p]).app x ≫ (res F _ _ h').app x =
      (res F _ _ h).app x ≫ (π (QSlot F qs) [q]).app x := by
  rw [← cancel_epi ((π F ps).app x), ← Category.assoc, ← π_head_app,
    π_res_app, π_res_app_assoc, ← π_head_app]

lemma snip_prepend_res (h : Restr F ps qs) (h' : Restr F (p :: ps) (q :: qs))
    (f : Sat (QSlot F qs) G d) :
    (f.prepend (res F _ _ h)).Snips p q ∧
    (f.prepend (res F _ _ h)).snip p q =
      (f.snip q q).prepend (res F _ _ h') := by
  have e (x y w) :
      (π (QSlot F ps) [p]).app x ≫
        ((f.snip q q).prepend (res F _ _ h')).app x y w =
      (f.prepend (res F _ _ h)).app x y w ≫ (π G [q]).app y := by
    rw [prepend_app,prepend_app,Category.assoc,restrict_mark_assoc h,(Snips.same f q).comm]
  exact ⟨⟨_,e⟩,Snips.eq _ e⟩

end BSD.SharedCat.Sat

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}
    (hx : p.Lays X) (hy : q.Lays Y)
    (s : W.Probe)

attribute [local irreducible] Γ Γmap

variable (v : W.Plc)

abbrev slate (t) := W.pin p.root v t :: hx.box.ps

lemma slate_slot (t) : W.station.Slot (hx.slate v t) (p.word X) :=
  hx.spokes_mark hx.valid_word ..

lemma slate_restr [Nonempty W.α] {t u}
    (le : ∀ i, (X i).star ≤ (Y i).star)
    (pin : ∀ i, (X i).star.Buys (Y i).star (v i) (-(t : W.Depth) i) (-(u : W.Depth) i)) :
    W.station.Restr (hx.slate v t) (hy.slate v u) := by
  refine Station.restr_cons.mpr ⟨hy.kills_old_pin hx le pin,?_⟩
  exact Station.Restr.trans (hx.spokes_restr_probe hy le)
    (W.station.restr (fun _ => List.mem_cons_of_mem _))

section Snip

variable [Nonempty W.α]
variable (hs : ∀ i, (X i).Switch (Y i))
include hs

lemma go_has_mark (u) :
    W.station.Has (hy.slate v u) (hx.charge hy) (p.go q X Y) :=
  (hx.go_has hy hs).res (hy.spokes_mark hx.valid_word ..) (hy.slate_slot ..)
    (W.station.restr (fun _ => List.mem_cons_of_mem _))

variable {t u : W.Depth} (ht : W.station.Restr (hx.slate v t) (hy.slate v u))

lemma goSlot_mark :
    (hx.goSlot hy).snip (W.pin q.root v u) (W.pin q.root v u) =
      W.station.eval (hy.slate v u) (hx.charge hy) (p.go q X Y) :=
  W.snip_realize (hx.go_has hy hs) _ (hy.spokes_mark hx.valid_word ..) (hy.slate_slot ..)

lemma goSat_mark :
    (hx.goSat hy (fun i => (hs i).star)).Snips (W.pin p.root v t) (W.pin q.root v u) ∧
    (hx.goSat hy (fun i => (hs i).star)).snip (W.pin p.root v t) (W.pin q.root v u) =
      (W.station.eval (hy.slate v u) (hx.charge hy) (p.go q X Y)).prepend
        ((hy.spokes_mark hx.valid_word v u).res ht) := by
  rw [← goSlot_mark hx hy v hs]
  exact Sat.snip_prepend_res (hx.spokes_restr hy (fun i => (hs i).star) hx.valid_word)
    ((hy.spokes_mark hx.valid_word ..).restr ht) _

lemma rel_goSat_mark :
    ((hx.slate_slot v t).test s).Rel ((hy.slate_slot v u).test s)
      ((hx.goSat hy (fun i => (hs i).star)).snip (W.pin p.root v t) (W.pin q.root v u))
      (((p.go q X Y s.i).eval s.sense (hy.sMark s v u)).prepend
        (s.sense.res (p.word X s.i) (ht s))) := by
  rw [(hx.goSat_mark hy v hs ht).2]
  exact ((hx.go_has_mark hy v hs u).rel s).prepend
    ((hx.slate_slot ..).natRel_res (hy.spokes_mark hx.valid_word ..) ht s)

end Snip

variable {a b : W.Cap} {k k' : W.Depth} (l l' : W.Depth)
    (ha : v.get a = -k) (hb : v.get b = -k')

/-- Full-cap band arrow acts by a restriction and a payload. -/
structure Ferry
    (m : ((X s.i).wide C).band (v s.i) ⟶ ((Y s.i).wide C).band (v s.i))
    (f : WOp (p.word X s.i) (q.word Y s.i)) : Prop where
  start : m.Allows (k s.i) (k' s.i)
  stop : m.Allows (l s.i) (l' s.i)
  restr : s.sense.Restr (hx.bCuts s v k l) (hy.bCuts s v k' l')
  admits : f.Admits s.sense (hy.bCuts s v k' l')
  fee : hx.sTop s a + STw.ofTT s.p f.cost ≤ hy.sTop s b
  peer : (hx.markChart s v l ha).peer (hy.markChart s v l' hb)
    ((Γmap (s.sense.res (p.word X s.i) restr)).app (hx.sTop s a) ≫
      (f.eval s.sense (hy.bCuts s v k' l')).Γ.app _ _ fee) =
    s.raw.map (m.app start stop)

variable [Nonempty W.α]
    (hs : ∀ i, (X i).Switch (Y i))
    (pin : ∀ i, (X i).star.Buys (Y i).star (v i) (-(l i - k i)) (-(l' i - k' i)))
    (pay : W.Pays (fun i => Ration.switch (X i) (Y i)) a b)
    (stop : W.DepthPay (fun i => Ration.switch (X i) (Y i)) v l l')
    (le : hx.top a + hx.charge hy ≤ hy.top b)
include hs pin pay stop le

theorem ferry_switch :
    hx.Ferry hy s v l l' ha hb
      ((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)) (p.go q X Y s.i) := by
  have ht : W.station.Restr (hx.slate v (l-k)) (hy.slate v (l'-k')) :=
    hx.slate_restr hy v (fun i => (hs i).star) pin
  have r := hx.rel_goSat_mark hy s v hs ht
  have o := (hx.sail_go hy hs).onR_of_le pay ha hb stop le
    (hx.goSat_mark hy v hs ht).1
  refine ⟨o.start _,o.stop _,ht s,(hx.go_has_mark hy v hs _).admits s,r.fee le,?_⟩
  rw [← Sat.prepend_app, ← Sat.Γ_prepend]
  exact peer_onR s o (r.comm _ _ le)

omit pay stop le

/-- Common case: starting cap at most zero, ending cap
covering the charge, and old pin length buys the new.
Here the second payment is automatic. -/
theorem ferry_low (low : a ≤ 0)
    (high : ∀ i, (X i).charge (Y i) ≤ b i) :
    hx.Ferry hy s v l l' ha hb
      ((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)) (p.go q X Y s.i) := by
  apply hx.ferry_switch hy s v l l' ha hb hs pin
  · intro i w
    exact (P3.Stars.Aster.buys_zero _ _ w).mono (low i w)
      (sub_nonneg.mpr (high i w))
  · have ea : 0 ≤ k := neg_nonpos.mp ((le_of_eq ha.symm).trans
      ((v.get_mono low).trans (by simp)))
    intro i
    have c : (X i).charge (Y i) (v i) ≤ -k' i :=
      (high i _).trans_eq (congrArg (fun t : W.Depth => t i) hb)
    refine (pin i).mono (show -l i ≤ _ from ?_)
      (show _ ≤ -l' i - (X i).charge (Y i) (v i) from ?_)
    · linarith only [show 0 ≤ k i from ea i]
    · linarith only [c]
  · have d : hx.twist ≤ hy.twist := (hx.twist_le_iff hy.toSample).mpr fun i => (hs i).base
    have da : hx.top a ≤ hy.twist :=
      (hx.wireBox.level_mono low).trans (show hx.top 0 ≤ _ by simpa [top])
    have db : hx.ticket hy ≤ b := fun i =>
      (le_of_eq (hx.ticket_eq_charge i hy (hs i).star)).trans (high i)
    exact add_le_add da (OrderHomClass.monotone (W.pole q.root) db)


end BSD.P4.WX.Pose.Lays

namespace BSD.P4.WX.Pose

open P2

variable {C : Context} {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}
    {A : Primary} {c d : W.α → ℝ}

lemma go_primary_same (i : W.α) (e : p.root = q.root) :
    p.go q (fun j => (X j).prim A (c j)) (fun j => (Y j).prim A (d j)) i =
      (WAtom.coeff (.ins (.plus A) p.root (c i)) (.ins (.plus A) q.root (d i)) 1).op := by
  unfold go Spoke.go
  rw [ite_eq_left e]
  change (WAtom.coeff (.ins (.plus A) p.root (c i)) (.ins (.plus A) q.root (d i))
     (Ribbon.align A.obj.ι A.obj.ι)).op = _
  rw [Ribbon.align_self]

lemma Lays.go_primary_move
    (tx : p.Lays (fun j => (X j).prim A (c j)))
    (i : W.α) (e : p.root ≠ q.root)
    (le : (X i).star ≤ (Y i).star) :
    p.go q (fun j => (X j).prim A (c j)) (fun j => (Y j).prim A (d j)) i =
      (WAtom.tran A q.root p.root (d i) (c i)
        (revCut ((X i).star.connector (Y i).star).seamCut) true
        (Pole.uniform ((X i).star.cost (Y i).star A))).op := by
  unfold go
  rw [tx.edge_eq_connector i (Y := fun j => (Y j).prim A (d j)) le, Spoke.go_move _ _ _ e]
  exact congrArg WAtom.op (Spoke.transport_plus _ _ _ A _ _)

end BSD.P4.WX.Pose

end OAI.NumberTheory.BirchSwinnertonDyer
