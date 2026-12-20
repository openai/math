module
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Basic
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Wings
public import OAI.NumberTheory.EllipticRank.Gate.Move.Virgin

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}
open Apex.Drum

def fan (t : Theater) (r : Shard) (a : t.stock.Table) :
    (t.Bis → (t.S r).Label) ≃ X (t.fire a) r.label t.Bis t.k where
  toFun f l h x := t.see _ (f h) (t.activeWires r a (l,x))
  invFun g h := (t.see _).symm (fun z =>
    g ((t.activeWires r a).symm z).1 h ((t.activeWires r a).symm z).2)
  left_inv _ := by
    funext
    simp
  right_inv _ := by
    funext
    simp
    rfl

variable {L : ℝ}

lemma fan_output (H : Housing.Ready t.toEnv t.stock L a)
    (f : t.Bis → t.Note r) :
    output (t.fire a) (fun u => t.fan r a (fun b => f b u)) w.sym =
      fun u => t.fan r a (fun b => t.wave w a (f b) u) := by
  funext u l b z
  rcases z with ⟨z,k,i⟩
  change _ = t.ear _ ((l,i),z,k) (t.wave w a (f b)) u
  rw [wave_note]
  unfold output Problem.slot
  refine congrFun ?_ u
  rw [FSum.comm]
  refine finsum_congr fun y => ?_
  erw [FSum.prod (I := t.stock.slot) (J := t.Shift)]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_single _ (k,i)]
  · by_cases h : a z x y = 0
    · rw [ite_eq_right (fun g => g.2 h),h,zero_smul]
    have nn := H.nonneg z x y
    have tr := (le_abs_self _).trans (H.gate.trit z x y)
    rw [ite_eq_left ⟨rfl,h⟩,show a z x y = 1 by omega,one_smul]
    rfl
  · intro d ne; exact ite_eq_right fun g => ne g.1

variable {τ : (t.lab r).Trace} {A : Exact (t.Ω r)} {rank : ℝ}

abbrev Spring (t : Theater) (r : Shard) := (t.lab r).Seat (t.spring (t.S r))

/-- Charge the shared mic defect across many activations. -/
lemma festival (s : Spirit (t.space r))
    (H : Housing.Ready t.toEnv t.stock L a) (nn : 0 ≤ L)
    (h : τ.Good A) (l : τ.Live A w.sym)
    (mic : (t.lab r).rate (t.pump r) ≤ τ.H A w.sym + t.I.H * t.leak)
    (cap : ∀ x : t.Spring r, x.root ∉ τ.roots →
      Hw τ A {x.root} (t.wave w a x.sym) ≤ rank) :
    (t.S r).vol ≤ rank + (L*(t.S r).vol + t.s) := by
  obtain ⟨b,d⟩ := Batch.exists_fresh (fun _ : t.Bis => t.spring (t.S r)) τ.roots
  let F := t.fan r a ∘ b.sym
  have f : L₀ b.roots F := (L₀_batch b).map _
  have good := good_wings h d
  have full : xCap (t.space r) (t.fire a) r.label t.Bis t.k ≤ H₀ b.roots F := by
    have e := (good_roots ..).H_mono f
      (h := b.sym) (fun _ _ h => (t.fan r a).injective h)
    rw [t.xCapGate]
    refine le_trans ?_ e
    change _ ≤ H₀ _ _
    rw [H₀_batch_rate]
    simp [(t.spring_open (t.S r)).rate, Nat.card_eq_fintype_card]
  have mic_eq : (t.lab r).rate (t.pump r) = yCap (t.space r) (t.fire a) r.label :=
    (fuel_open (t.space r) (t.fire a) _).rate
  apply t.billGate
  rw [← t.xCapGate r a]
  have typed : XTyped F := fun l i x => t.spring_tune _ (b.seat i) (t.activeWires r a (l,x))
  refine ((t.warmGate H nn).bound s t.bis_few good (right_Lw f) (left_Lw l)
    typed (fuel_typed w) (L := t.I.H*t.leak) ?_).trans (add_le_add ?_ le_rfl)
  · erw [H_symm good (right_Lw f) (left_Lw l)]
    change _ - Hw _ _ _ _ ≤ _
    rw [H₀_splice h d l f,← mic_eq,sub_le_iff_le_add',add_comm (τ.H ..),add_assoc]
    exact add_le_add full mic
  · let out i := t.wave w a (b.seat i).sym
    rw [show output (t.fire a) F w.sym = fun u => t.fan r a (fun i => out i u) from
      fan_output w H (fun i => (b.seat i).sym)]
    have live (s) (i) (m : (b.seat i).root ∈ s) : Lw τ A s (out i) :=
      wave_live _ (t.spring_tune _ (b.seat i)) (right_Lw (L₀_mem (b.seat i) m)) (left_Lw l)
    have live' (i) := live _ i (b.mem i)
    refine (good.H_mono (Live.pi live') (fun _ _ => congrArg (t.fan r a))).trans ?_
    refine (good.H_pi live').trans ?_
    rw [← finsum_eq_sum_of_fintype]
    refine FSum.upper _ fun i => ?_
    exact (Hw_subset h d (Finset.singleton_subset_iff.mpr (b.mem i))
      (live _ i (Finset.mem_singleton_self _))).trans_le
        (cap (b.seat i) (Finset.disjoint_right.mp d (b.mem i)))
