module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Unfreeze
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineAct
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API

/-!
# Unfreezing by an internal ultralimit

Build an arbitrarily long finite coherent tower with literal steps,
simply by backtracking. Apply the machine at each level; since
the steps were literal (eventually), neutral-factor compatibility
gives steps in the output up to isomorphism.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter

section

variable {X : Type*}

private def back (f : ℕ → X → X) (x : ℕ → X) : ℕ → ℕ → X
  | n, 0 => x n
  | n, d+1 => f n (back f x (n+1) d)

private theorem back_ok {S : ℕ → X → Prop} {f : ℕ → X → X} {x : ℕ → X}
    (step : ∀ n y, S (n+1) y → S n (f n y)) (hx : ∀ n, S n (x n)) (n d) :
    S n (back f x n d) := by
  induction d generalizing n with
  | zero => rw [back]; exact hx n
  | succ d ih => rw [back]; exact step _ _ (ih _)

private theorem back_sequences (U : Ultrafilter ℕ) [FreeUl U]
    (S : ℕ → X → Prop) (f : ℕ → X → X)
    (step : ∀ n y, S (n+1) y → S n (f n y))
    (init : ∀ n, ∃ x, S n x) :
    ∃ x : ℕ → ℕ → X, (∀ n i, S n (x n i)) ∧
      ∀ n, ∀ᶠ i in U, x n i = f n (x (n+1) i) := by
  choose y hy using init
  refine ⟨fun n i => back f y n (i-n), fun _ _ => back_ok step hy _ _, ?_⟩
  intro n
  refine ((eventually_gt_atTop n).filter_mono (FreeUl.le_atTop U)).mono ?_
  intro i hi
  dsimp only
  rw [show i-n = i-(n+1) + 1 by omega, back]

end

public theorem unfreeze [UPTheory] [MachineTheory] [PacketRF.Transport] : Unfreeze where
  tower := by
    intro T _ W _ _ _ _ _ _ P _ E K s B Y good step pad init
    let U := hyperfilter ℕ
    let S (n : ℕ) (x : PacketRF W P E × MarkMap T (W.R P)) :=
      x.1.Full (s n) 1 K ∧ x.1.Marked (s n) x.2
    let f (n : ℕ) (x : PacketRF W P E × MarkMap T (W.R P)) :=
      ((x.1.shift (B n)).right (Y n), (x.2.shift (B n)).right (Y n))
    have start (n) : ∃ x, S n x := by
      obtain ⟨q,m,h⟩ := init n
      exact ⟨(q,m),h⟩
    have step' (n x) (hx : S (n+1) x) : S n (f n x) := by
      obtain ⟨h1,h2,h3,h4⟩ := pad n
      have h := hx.1.pad (step n) h1 h2 h3
      have h' := h.right (Y n)
      rw [one_mul, h4] at h'
      exact ⟨h', (hx.2.pad (step n) h1).right (rat_mark_closed _) h.typed _⟩
    obtain ⟨x,hx,e⟩ := back_sequences U S f step' start

    obtain ⟨C,H⟩ := MachineTheory.facility W P E good
    obtain ⟨M,hM⟩ := H U (Set.range (fun n => (Y n).id))
    let q (n i) := (x n i).1
    let m (n i) := (x n i).2
    let frozen (n i) := (q (n+1) i).shift (B n)
    let frozenM (n i) := (m (n+1) i).shift (B n)
    refine ⟨fun n => M.run (q n), fun n => M.mark (m n),
      fun n => M.unroll (Y n) (frozen n), ?_⟩
    intro n
    have hf : ∀ᶠ i in U, (q n i).Full (s n) 1 K :=
      .of_forall fun i => (hx n i).1
    have hc := full_controlled C hf
    refine ⟨hM.full hf, hM.marked hc (.of_forall fun i => (hx n i).2), ?_⟩
    obtain ⟨h1,h2,h3,_⟩ := pad n
    have hc' := full_controlled (U := U) (q := frozen n) C
      (.of_forall fun i => (hx (n+1) i).1.pad (step n) h1 h2 h3)
    have hm : ∀ᶠ i in U, (frozen n i).Marked (s n) (frozenM n i) :=
      .of_forall fun i => (hx (n+1) i).2.pad (step n) h1
    have pin : (Y n).id ∈ Set.range (fun k => (Y k).id) := ⟨n,rfl⟩
    exact ⟨hM.iso_unroll pin hc' hc ((e n).mono fun _ hi => congrArg Prod.fst hi),
      hM.intertwine_unroll (m' := m n) pin hc' hm
        ((e n).mono fun _ hi => congrArg Prod.snd hi)⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
