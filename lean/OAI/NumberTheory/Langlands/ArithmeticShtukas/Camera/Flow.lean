module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Celluloid
public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw

/-! # Fresh paired batches -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications Emission PIT Supply Galley
open Cuisine Tide _root_.Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U}
    {T : Theme I} {p : Port x T} {m : T.Records} {F : Face}
    {τ : Stereo.Twin} {σ : Strait τ}

private def Fresh (p : Port x T) (m : T.Records) (F : Face) (w : Qty) (A : Batch (p.bow m).M.N) :=
  ∃ y b, Swell (p.bow m).M (m.station U F) w A y (m.mark F) b ∧ A.Stays U F.slots

private lemma fresh {w A} (h : Woven p m F w A) (white : F.White w)
    (age : ∀ L, L.Valid → p.Ripe m F L) : Fresh p m F w A := by
  obtain ⟨L,v,q,valid,rfl,rfl⟩ := h
  have staffed : Hold.Staffed (p.years L) U m F := age L valid
  have wave := staffed.stack_wave staffed.canon v.1.2
    (show Hold.ParcelTest (p.years L) U m F q.val from
      (show ((p.bow m).edict F L).loom.OK _ from q.ok).toParcel) white
  exact ⟨_,_,wave,wave.stays⟩

private lemma Fresh.brazen {w A} : Fresh p m F w A → Brazen p m F w A
  | ⟨_,_,v,_⟩ => ⟨_,_,_,v⟩

public theorem buoyant (solo : (p.bow m).M.SoloSlot U)
    (ok : σ.Sound)
    (left : ∀ L, L.Valid → p.Ripe m τ.fx L)
    (right : ∀ L, L.Valid → p.Ripe m τ.fy L) :
    Buoyant p m σ := by
  refine ⟨fun _ _ h wide => (fresh h wide.1 left).brazen,
    fun _ _ h wide => (fresh h wide.1 right).brazen,
    fun _ _ _ _ a hw b gw => ?_⟩
  have graft : τ.fx.Graft τ.fy τ.face :=
    ⟨by rw [ok.good.left,ok.good.right]; simpa using ok.good.ne,rfl⟩
  obtain ⟨_,_,ax,u⟩ := fresh a hw.1 left
  obtain ⟨_,_,by',v⟩ := fresh b gw.1 right
  refine ⟨?_,_,_,_,(graft.sync m U).swell ax by'⟩
  filter_upwards [solo,u,v] with i s l r
  exact (p.bow m).M.mult_isIso_of_knot _ _ _ fun j k =>
    ((p.bow m).M.R i).knot_isIso _ _ (s graft.slots (l j) (r k) _)
