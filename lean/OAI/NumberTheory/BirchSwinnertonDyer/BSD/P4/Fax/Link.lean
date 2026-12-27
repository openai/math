module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Cable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Services

/-!
# Horizontal equation on sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C} {i j : W.I}

namespace Route
variable {E : Cut Seam} (r : Route i j E)
include r

abbrev gate (i j : W.I) (E : Cut Seam) : Gate W.b W.I :=
  .edge i j (seamCut W E)

lemma wf : (gate i j E).WF := by
  exact ⟨r.ne,Seam.Short.const _ r.compact⟩

omit r in
lemma cuts : (gate i j E).cuts W.dial = [edge i j E] := rfl

lemma has [Subsingleton W.α] (m : Msg) (s) {A : Primary} {fee : Cut Pole} {c d : ℝ}
    (f : Forward E c d) (p : Pays A E true fee) :
    (r.joint m s).Has (monoCut i fee) (WAtom.tran A i j c d E true fee).op :=
  (Station.Transport.tranSign (.plus A) i j (fun _ => c) (fun _ => d) _
    true (Ctrl.const _ fee.val) r.wf (fun _ => f) (fun _ => p)
    ((r.joint m s).solid _).valid ((r.joint m s).solid _).valid).has.res
      ((r.joint m s).solid _) ((r.joint m s).solid _)
      (W.station.restr (by intro x hx; cases List.mem_singleton.mp hx; exact List.mem_cons_self))

end Route

namespace Cable

variable {m : Msg} {h s : Cut ℝ} {c : ℝ} (a : Cable m h s c) (ne : i ≠ j)

lemma route (ne : i ≠ j) : Route i j a.E := ⟨ne,a.compact⟩

abbrev fare : Cut Pole := ⟨a.fee,a.pay.nonneg⟩
abbrev extra : Cut Pole := ⟨a.B,a.spec.pos⟩
abbrev charge (i : W.I) := monoCut i a.fare

lemma extra_away (u) : apart (m.depthCut u).val a.extra.val :=
  Pole.apart_def.mpr fun x => by
    rcases (Pole.atBase_nonneg (.finite m.p) x).eq_or_lt with e|e
    · left
      exact mul_eq_zero_of_right u.val e.symm
    exact .inr (a.spec.off x e)

lemma charge_eq (i : W.I) :
    (a.charge i).val = (m.q W i a.r).val + (monoCut i a.extra).val := by
  simp only [Msg.q, charge, monoCut, LegTwist.coe_pinCut, ← map_add]
  rfl

variable [Subsingleton W.α]

/-- Short window and long window. -/
abbrev berth := (a.route ne).joint m s
abbrev exit := (a.route ne).joint m a.wide

abbrev due (i : W.I) (t : W.T) := t + (a.charge i).val

lemma shorten : (a.exit ne).Edge (a.berth ne) :=
  (a.route ne).shorten m (show s.val ≤ _ from le_add_of_nonneg_right a.r.2)


lemma via : (m.line j h).Edge (a.exit ne) :=
  (a.route ne).bridge m a.spec.guard

lemma via_short : (m.line j h).Edge (a.berth ne) :=
  Station.Restr.trans (a.via ne) (a.shorten ne)

variable (t : W.T)

private lemma prolongs :
    ∃ h : (a.berth ne).Turn t (a.exit ne) (a.due i t), ∀ x, Mono (h.ink x) := by
  have e := (a.route ne).stripe m t s a.r
  let u := t + (m.q W i a.r).val
  have g : (a.berth ne).Turn t (a.exit ne) u := .of_stamp e.fst
  have l : u + (monoCut i a.extra).val = a.due i t := by
    rw [due, charge_eq, ← add_assoc]
  have k : (a.exit ne).Turn u (a.exit ne) (a.due i t) := .up _ (by
    rw [← l]
    exact le_add_of_nonneg_right (monoCut ..).2)
  refine ⟨g.trans k,fun x => ?_⟩
  have := g.stripe_mono ((a.route ne).joint m _) e x
  have := (a.route ne).fresh m u a.wide (a.extra_away _) x l k
  rw [← g.ink_trans k]
  infer_instance

lemma prolong : (a.berth ne).Turn t (a.exit ne) (a.due i t) :=
  (a.prolongs ne t).choose

lemma prolong_mono (x) : Mono ((a.prolong ne t).ink x) :=
  (a.prolongs ne t).choose_spec x

lemma paid : (m.line i s).Turn t (a.exit ne) (a.due i t) :=
  (((a.route ne).reach m s).turn t).trans (a.prolong ne t)

lemma has : (a.exit ne).Has (a.charge i) (a.op i j) :=
  (a.route ne).has m _ a.spec.forward a.pay

def span :
    (a.exit ne).sec t (m.word j 0) ⟶
      (a.exit ne).sec (a.due i t) (m.word i a.z) :=
  fun w => ((a.exit ne).page w).sendUp _ _ ((a.op i j).eval w.sense _)
    (((a.has ne).rel w).fee le_rfl)

def left :=
  ((a.via ne).turn t).hom _ ≫ a.span ne t

def right :=
  m.cut (m.line i s) i t c a.z ≫ (a.paid ne t).hom _

abbrev outRig := (a.exit ne).rig (a.due i t) (m.word i a.z)

lemma lift_span : ((a.exit ne).rig t (m.word j 0)).Lift (a.outRig ne t) (a.span ne t) :=
  Sheet.lift_sendUp (t := t) (u := a.due i t) (a.has ne) le_rfl

lemma lift_left : ((m.line j h).rig t (m.word j 0)).Lift (a.outRig ne t) (a.left ne t) :=
  (((a.via ne).turn t).lift _).comp (a.lift_span ne t)

lemma lift_right : ((m.line i s).rig t (m.word i c)).Lift (a.outRig ne t) (a.right ne t) :=
  (m.lift_cut _ i t c a.rise).comp ((a.paid ne t).lift _)

lemma up : (a.exit ne).Turn t (a.exit ne) (a.due i t) :=
  .up _ (le_add_of_nonneg_right (a.charge i).2)

lemma tx_span {d} (p : a.Armed d) :
    m.tx (a.exit ne) j t 0 d ≫ a.span ne t =
      m.tx (a.exit ne) i t a.z d ≫ (a.up ne t).hom _ := by
  funext w
  refine (Page.read_sendUp ..).trans ?_
  rw [a.transport ne p ((a.route ne).dials m _ w)
    ((a.route ne).dials_bridge m a.spec.guard w) ((a.route ne).killed m _ w)]
  exact Page.sendUp_relax_ofNat ..

/-- Horizontal equation. From departure fax at height h, and
arrival fax at height s, we reach the same column after the fee. -/
lemma balance {d} (p : a.Armed d) :
    m.fax j h t 0 d ≫ a.left ne t = m.fax i s t c d ≫ a.right ne t := by
  have k := (a.route ne).dials m a.wide
  have l : m.DialsAll (m.line i s) i a.wide :=
    (m.dialsAll_iff ..).mpr (m.shorten i (show s.val ≤ _ from le_add_of_nonneg_right a.r.2))
  rw [Msg.fax,Msg.fax,left,right,Category.assoc,Category.assoc,
    Msg.tx_edge_assoc _ (m.dials_line j h) p.out (a.via ne),a.tx_span ne t p,
    Msg.tx_cut_assoc _ (m.dials_line i s) p.arrived a.rise,
    Msg.tx_turn k k p.high, Msg.tx_turn l k p.high,
    Sheet.Turn.hom_trans_assoc,Sheet.Turn.hom_trans_assoc,Sheet.Turn.hom_trans_assoc]

end Cable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
