module
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Sounding
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Doppler

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open Flow (Test Deck)

namespace Scenery
variable {z : Scenery} {T I : Type}

open Earshot
variable [Fintype T] [Fintype I] [Laws z.theater.P]
variable {p : Nat.Primes} {A : z.Port p} {X : A.Land I}
  {v : FinEmb z.K p} {c : z.StageDoor}

lemma quayside {s : z.Stops T} {x : c.Ω → T → z.Tape I}
    (h : A.sea I ≤ X)
    (box : ∀ j, Baffled c v z.chart (s j) (fun a => x a j)) :
    z.alarmFee A X v c x ≤ z.stopMass s * z.charge A X (A.earth I) v ∧
    z.alarmFee A (A.sea I) v c x ≤ z.alarmFee A X v c x +
      z.stopMass s * z.charge A (A.sea I) (X ⊓ A.earth I) v := by
  let M := z.horn A v
  have fit : M.Fits z.scanTime := A.fits v _
  simp only [alarmFee,stopMass, finsum_eq_sum_of_fintype, Finset.sum_mul,klaxon_eq]
  constructor
  · have pay (j) :
        Pays c v 0 (M.scan z.scanTime (fun a => x a j) (z.quay A X v))
          ((s j).mass * z.charge A X (A.earth I) v) := by
      let y := fun a => x a j
      obtain ⟨w,att⟩ := attest c v 0
      apply ((M.checks fit y ⊤).free att (M.reads_top fit w y)).after_free
      refine (tune M rfl (box j) fit (z.quay_floor A h v) le_top).relax (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [quay, Pi.top_apply, colength_flat,WPrism.len,(A.P v).rix_trace]
      rfl
    simpa only [add_zero,zero_add,rate,Flow.Ctx.Q_zero] using Pays.sum pay Finset.univ 0
  · have le : z.quay A (A.sea I) v ≤ z.quay A X v :=
      fun _ => (flat_le _).mpr (fun _ m => h _ m)
    let r := fun j => M.scan z.scanTime (fun a => x a j) (z.quay A X v)
    have pay (j) :
        Pays c v (∑ j, r j) (M.scan z.scanTime (fun a => x a j) (z.quay A (A.sea I) v))
          ((s j).mass * z.charge A (A.sea I) (X ⊓ A.earth I) v) := by
      refine Pays.enlarge ?_ (Test.le_total r j)
      refine (tune M rfl (box j) fit (z.quay_floor A le_rfl v) le).relax (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [quay,quay,len_flat,WPrism.len,WPrism.trace,WPrism.trace,rix_comap,
        Submodule.map_comap_eq,WPrism.push_range,inf_comm]
      rfl
    have t := Pays.sum pay Finset.univ 0
    rw [add_zero] at t
    exact (c.Q_mono _ _ Test.snd_le).trans t

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
