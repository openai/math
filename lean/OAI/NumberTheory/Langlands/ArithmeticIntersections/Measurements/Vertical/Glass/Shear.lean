module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.TurnShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.SupplyEstimate

/-!
Upper bound and shear from endpoint supplies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

theorem transStamp_fixed {M : Osc p L} (h : M.Valid) {o} (ho : o ∉ M.dom)
    (k : End) (D : Signal p L) {T : Stamp s p N L} (ht : T.Legal M) :
    k.transStamp o D T = T :=
  k.fixed o D T (fun l t i ↦ free_of_uses ho ((ht.2 l t).dom h i))
    fun j _ _ _ _ => free_of_uses ho (((ht.1 j).here _ _ _ _).dom h)

theorem insert_port_good {M : Osc p L} {o r Z} (ho : o ∉ M.dom)
    (h : (M.insert o r Z).Valid) : r.Good := by
  have := h.good o (by simp)
  rwa [Osc.insert_port ho] at this

private theorem transStamp_pair (k : End) (o : Var) (D : Signal p L)
    (T U : Stamp s p N L) :
    k.transStamp o D (T.pair U) = (k.transStamp o D T).pair (k.transStamp o D U) := by
  cases k
  · exact congrArg₂ (Stamp.mk (T.pair U).tag)
      (funext fun l ↦ funext fun t ↦ funext fun i ↦ map_mul (shearPoly o (D l)) _ _)
      (Rack.map_join ..)
  · rfl

private theorem trans_roll {K : Kit s p N L} (h : K.Good) {o} (ho : o ∉ K.osc.dom)
    (k : End) (D : Signal p L) {w} (hw : UsesStock K.stock w) (T : Stamp s p N L) :
    k.transStamp o D (roll w T) = roll w (k.transStamp o D T) := by
  induction w generalizing T with
  | nil => rfl
  | cons a w ih =>
    have ht := (a.token_legal K.osc).mpr (h.legal _ (hw a (List.mem_cons_self ..)))
    rw [roll,roll,ih (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)),transStamp_pair,
      transStamp_fixed h.toValid ho k D ht]

theorem Rotation.reverse {K : Kit s p N L} {k o r Z Z' D}
    (h : Rotation k K o r Z Z' D) (good : (K.insert o r Z).Good) :
    Rotation k K o r Z' Z (-D) :=
  ⟨h.good,h.fresh,good,h.live.neg,by rw [h.delta,add_assoc,add_neg_cancel,add_zero]⟩

variable [Process] [Helpers] [Nontrivial N] [Finite L]
  {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L} {T : Stamp c.s p N L}
  {k : End} {o : Var} {r : Port} {Z Z' D : Signal p L}

theorem Rotation.upper (h : Rotation k K o r Z Z' D)
    (hs : Supply c P K (0,k.time r) D (k.b r))
    (ht : T.Legal (K.insert o r Z').osc) (q : Caps) :
    Safe c (K.insert o r Z).osc noPenalty q (k.transStamp o D T) ∧
    P * c.frame.cap c.reader (K.insert o r Z).osc noPenalty q (k.transStamp o D T)
      ≤ total c P (K.insert o r Z') T := by
  obtain ⟨safe,G,Q,e,fed,paid,le⟩ := h.turn (d := noPenalty) rfl q ht
  exact ⟨safe,(mul_le_mul_right le P).trans (supply_estimate h.ready ht fed paid
    (fun _ ↦ by rw [e]; exact hs.extend Kit.sub_insert h.ready))⟩

theorem Rotation.le (h : Rotation k K o r Z Z' D)
    (hs : Supply c P K (0,k.time r) D (k.b r))
    (ht : T.Legal (K.insert o r Z').osc) :
    total c P (K.insert o r Z) (k.transStamp o D T) ≤ total c P (K.insert o r Z') T := by
  refine total_le_iff.mpr fun w hw ↦ ?_
  rw [←trans_roll h.good h.fresh k D hw, Frame.quote, Frame.damp, Probe.mul_iSup]
  exact iSup_le fun q ↦ (h.upper hs (hw.roll_legal h.ready.legal ht) q).2.trans
    (total_roll_le hw)

theorem Rotation.eq (h : Rotation k K o r Z Z' D)
    (good : (K.insert o r Z).Good)
    (hs : Supply c P K (0,k.time r) D (k.b r))
    (ht : T.Legal (K.insert o r Z').osc)
    (ht' : (k.transStamp o D T).Legal (K.insert o r Z).osc) :
    total c P (K.insert o r Z) (k.transStamp o D T) = total c P (K.insert o r Z') T := by
  have e : k.transStamp o (-D) (k.transStamp o D T) = T := by
    cases k
    · have f (l) := shear_inv (free_of_uses h.fresh ((h.live.here l).dom h.good.toValid))
      refine congrArg₂ (Stamp.mk T.tag) (funext fun l ↦ funext fun t ↦ funext fun i ↦ f l _) ?_
      refine congrArg (Rack.mk T.rack.board) (funext fun j => ?_)
      exact congrArg (fun v => { T.rack.cell j with val := v }) (funext fun l => funext fun i =>
        funext fun y => funext fun x => f l _)
    · rfl
  exact le_antisymm (h.le hs ht) (by simpa only [e] using (h.reverse good).le hs.neg ht')

theorem shear (h : K.Good) (ho : o ∉ K.osc.dom) (good : (K.insert o r Z).Good)
    (row : K.Live r.row Z) (power : K.Live r.power Z)
    (sr : Supply c P K (0,r.row) Z r.bRow) (sp : Supply c P K (0,r.power) Z r.bPower)
    (legal : T.Legal (K.insert o r 0).osc)
    (legal' : (shearStamp o Z T).Legal (K.insert o r 0).osc)
    (mid : (shearStamp o Z T).Legal (K.insert o r Z).osc) :
    total c P (K.insert o r 0) (shearStamp o Z T) = total c P (K.insert o r 0) T := by
  have g := h.insert ho (Kit.ready_zero (insert_port_good ho good.toValid))
  have rr : Rotation .row K o r Z 0 Z := ⟨h,ho,g,row,(zero_add _).symm⟩
  have rp : Rotation .power K o r Z 0 Z := ⟨h,ho,g,power,(zero_add _).symm⟩
  have e1 := rp.eq good sp legal' mid
  have e2 := rr.eq good sr legal mid
  rw [show End.power.transStamp o Z (shearStamp o Z T) = shearStamp o Z T from rfl] at e1
  rw [show End.row.transStamp o Z T = shearStamp o Z T from rfl] at e2
  exact e1.symm.trans e2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
