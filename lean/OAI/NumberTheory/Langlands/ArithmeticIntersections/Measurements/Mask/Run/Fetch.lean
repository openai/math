module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.PortIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Extract

/-!
Oscillator coefficient extraction equals tape coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

open MvPolynomial

def mount (g : Wire I J → ℕ) : Ix :=
  (Finsupp.equivFunOnFinite.symm g).embDomain x.wire

lemma mount_eq {g} {i} (hi : On i x.air.dom) (h : ∀ w, i (x.wire w) = g w) :
    i = x.mount g := by
  ext o
  by_cases e : o ∈ x.air.dom
  · obtain ⟨w,rfl⟩ := (x.station_dom ..).mp e
    rw [h,mount,Finsupp.embDomain_apply_self]; rfl
  · rw [hi.zero e,mount,Finsupp.embDomain_of_notMem_range]
    exact mt (x.station_dom ..).mpr e

lemma endpoint (l w) : x.air.power (x.wire w) l = rename x.wire (t.power l w) := by
  rw [Osc.power_eq]
  rcases w with ⟨i,s,_|j⟩
  · rw [air,(x.flew 0 i s).delta,Tape.power,map_add,rename_X,rename_C]
    rfl
  · have h : x.air.delta (x.wire (i,s,some j)) = 0 := x.peg_delta 0 (i,s,j)
    rw [h,Tape.power,rename_X]
    change (X _ + 0) = _
    rw [add_zero]

variable (l : L) (z : Powers I J W)

lemma endpoint_powers :
    x.air.powers l (x.mount z.pow) = rename x.wire (∏ w, t.power l w ^ z.pow w) := by
  rw [Osc.powers,mount,Finsupp.prod_embDomain,map_prod,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_pow,endpoint]
  rfl
lemma fetched :
    x.air.ex l (x.mount z.row) (x.mount z.pow)
        (∏ h, x.tone h l ^ z.ask h) =
      t.coeff l z := by
  have k : (∏ h, x.tone h l ^ z.ask h) =
      rename x.wire (∏ h, t.signal l h ^ z.ask h) := by simp [tone_poly]
  rw [Osc.ex_apply,k,endpoint_powers,← map_mul,mount,coeff_rename_embDomain]
  rfl

variable (b : Caps) (k : c.s.ι)
variable (y : c.frame.Indices x.air.dom b.2 k) (v : c.frame.Indices x.air.dom b.1 k)

lemma kernel_fetch
    (hr : ∀ w, z.row w = if w.2.1 then (v (x.socket w)).val else (y (x.socket w)).val)
    (hp : ∀ w, z.pow w = if w.2.1 then (y (x.socket w)).val else (v (x.socket w)).val) :
    c.frame.kernel x.air b l k y v (∏ h, x.tone h l ^ z.ask h) = t.coeff l z := by
  rw [Frame.kernel,Osc.extract_apply,← fetched x]
  congr 2
  · refine x.mount_eq (x.air.rowIx_on (Frame.foot_on ..) (Frame.foot_on ..)) fun w => ?_
    rw [hr,Osc.rowIx_apply,(x.switch w).2.2, show x.wire w = (x.socket w).val from rfl,
      Frame.foot_slot,Frame.foot_slot]
  · refine x.mount_eq (x.air.powerIx_on (Frame.foot_on ..) (Frame.foot_on ..)) fun w => ?_
    rw [hp,Osc.powerIx_apply,(x.switch w).2.2, show x.wire w = (x.socket w).val from rfl,
      Frame.foot_slot,Frame.foot_slot]

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
