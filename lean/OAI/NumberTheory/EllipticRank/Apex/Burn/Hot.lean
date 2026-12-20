module
public import OAI.NumberTheory.EllipticRank.Apex.Burn.Vent
public import OAI.NumberTheory.EllipticRank.Apex.Loss
public import OAI.NumberTheory.RankCircuits.Aero.Chipped

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

open Aero Bose Device Spool
namespace Cage
variable (c : Cage D)
variable (d : Aero.Inner K L) (r : d.Rep S) (n : ℕ) (i : d.State S)

/-- Eventual earnings (baseline target plus credit, less arbitrarily
small error), from `yield_est` in hot and steep limits. Baseline
and shifts from Vent, multinomial losses vanishing. -/
lemma gross_lower [CharZero L] {R : F.Slot → ℝ} {q : ℝ}
    (wet : F.Wet R q) (rate : ∀ s, R s < C.mass (D s))
    {a : ℝ} (ha : 1 ≤ a) {h : F.I → ℝ} (hn : ∀ j, 0 ≤ h j)
    (e : ℝ) (he : -(target D (fun _ => a) + F.payoff R q h) < e) :
    ∀ᶠ x in turn d r, ↑(c.fee d x.1 x.2 - e) ≤ c.gross d x.1 x.2 a h := by
  let b := target D (fun _ => a)
  obtain ⟨δ,pos,slack,gap⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ < (e + b + F.payoff R q h)/2 ∧
      ∀ s, δ < (C.mass (D s)-R s)/3 := by
    refine Eventually.exists (f := 𝓝[>] (0:ℝ))
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        ((gt_mem_nhds (by unfold b; cash)).and
          (eventually_all.mpr fun s => gt_mem_nhds (by cash [rate s])))))
  let M s := C.mass (D s) + 2*δ
  have lo : ∀ᶠ x in turn d r, ∀ s, 1/q ≤ x.2.t*R s :=
    eventually_all.mpr fun s =>
      ((heat d r).atTop_mul_const (show 0 < R s from (wet s.1).rate s.2)).eventually
        (eventually_ge_atTop _)
  have an : 0 ≤ a := zero_le_one.trans ha
  filter_upwards [lo,c.bounds d r (fun _ => a) (fun _ => an) pos,
    eventually_all.mpr (fun s => c.upper_shift d r a s 1 an (by positivity) pos),
    eventually_all.mpr (fun s => c.upper_shift d r a s (-1) an (by cash) pos),
    (heat d r).eventually (eventually_ge_atTop (1/δ)),
    (heat d r).eventually (Reg.eventually_loss d.v d.ultra d.k d.k_nn M pos)]
      with x high bnd plus minus huge loss
  have tp := d.tpos x.2
  refine le_trans (EReal.coe_le_coe ?_) ((c.gas d x.1 x.2).yield_est
    (d.price x.2) R q wet _ tp high _ (fun j => div_nonneg (hn j) tp.le) _ _
    bnd.1 (fun s => M s * x.2.t) (1/x.2.t) (by positivity) ?_ ?_ δ
    (fun _ _ _ => loss _ (d.log_w x.2)))
  · rw [show (x.2.t : ℝ) * F.payoff R q (fun j => h j / x.2.t) =
        F.payoff R q h by
      simp [Fleet.payoff,Finset.mul_sum,←mul_assoc,mul_div_cancel₀ _ tp.ne']]
    unfold b at slack
    linarith only [slack]
  · intro s
    refine (plus s).trans (EReal.coe_le_coe ?_)
    rw [mul_comm (M s), ←mul_assoc,div_mul_cancel₀ _ tp.ne']
    unfold M; linarith only
  · intro s
    rw [←neg_div]
    refine (minus s).trans (EReal.coe_le_coe ?_)
    rw [mul_add,←mul_assoc (_ / _),div_mul_cancel₀ _ tp.ne']
    rw [neg_div]
    have bound : 1/(x.2.t:ℝ) ≤ δ := by cash
    linarith only [gap s,bound]

end Cage

/-- Literal return from slot installation and flash, by splicing in gas
(`board_est`) and passing through Aero spin. -/
theorem hydro [CharZero L] (d : Aero.Inner K L) (r : d.Rep S) (hd : d.Nominal) :
    Hydro (d.engine r hd (Row S L)) := by
  constructor
  · intro α _ _ x t _ fresh s
    refine d.fare_eq r (.of_forall fun n i => ?_)
    rw [d.board_fresh i n x fresh (by simp [vars]),map_zero,Inner.fold,
      same (mask_zero ..),model_coin _ _ (d.rentUp_eq i (s n).strict),
      ←map_add,add_neg_cancel,map_zero,add_zero]
  · intro F C D R q wet rate a ha h hn α _ _ x t c f inj fresh
    let p := Cage.target D (fun _ => a) + F.payoff R q h
    suffices d.fare r x t ≤ d.fare r x (t + c.ignite f + Cage.flash f a h) + ↑(-p) by
      exact (add_le_add_left this (p:EReal)).trans_eq (by
        rw [add_assoc,←EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero]
        rfl)
    refine d.fare_charge r fun e he => ?_
    filter_upwards [eventually_curry_iff.mp (c.gross_lower d r wet rate ha hn e he)]
      with n hn'
    filter_upwards [hn'] with i hi
    exact c.board_est d n i f _ _ x t inj fresh hi

end OAI.NumberTheory.EllipticRank.Apex
