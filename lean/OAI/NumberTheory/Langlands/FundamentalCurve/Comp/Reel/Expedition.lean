module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Weather

/-! Construct high-site experiments in good weather. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Filter ArithmeticIntersections
open Arith (Excess Coherent Complete)

namespace Reel
open Shutter Audit Toric

variable {B : Base} (A : B.R.Bundle) {b : BaseGeo A.gen}
  (r : Reel b Station) (F : LField)

variable [B.Regular] [Excess B.R] [∀ v : B.R.Place, v.canSpec.Good]
variable [Coherent B.R] [Complete B.R] [Arith.IsDense B.R] [NeedleAPI]

namespace Weather

variable {A r F} (w : Weather A r F)
variable {P : Station} (f : Fork F w.ok P)

/-- Instantiate the ledger using arithmetic pressure and fees. -/
def ledger : r.Ledger P where
  nonneg := r.range_nn
  mono := r.weight_mono P
  p := (plate A F f.p r.range_nn (r.flag_anti P false)).pressure
  q := (plate A F f.q r.range_nn (r.flag_anti P true)).pressure
  Fin := Audit.Fin A
  fee := fee A
  inf := Audit.Fin.inf
  sup := Audit.Fin.sup
  fee_nn := Audit.Fin.nn
  cell _ _ _ := ⟨fin_steady A (w.pixel f.over ..),fee_steady ..⟩
  submod {X Y} h k := by
    have g := submod_pair A F f.p r.range_nn (r.flag_anti P false) f.q (r.flag_anti P true)
      f.ne h k
    simp only [Taper.gain,sub_sub_eq_add_sub]
    linear_combination g + r.range * bulk_split X Y


private lemma see {Q : ℕ → Station}
    (o : P.Over F) (m : ∀ n, (Q n).Over F)
    {i u} (hi : i ≤ b.freq) (hu : 0 ≤ u)
    (p : Nat.Primes) (c) (h : ∀ v : FinPlace F, v.p = p → w.ok v ∧
      ∀ n, rise n ≤ Site.contact v (Q n).s (aim P c)) :
    Ledger.See (r:=r) (plate A F p r.range_nn (r.flag_anti P c)).pressure
      (r.patch Q u i) i (r.cap i c) := by
  constructor
  · intro y z hy hz
    have ct : r.cap i c ≤ r.range := by
      have a0 := r.v.lo.ge.trans r.v.span.ok
      cases c with
      | false => exact sub_le_self _ (mul_nonneg i.width_nn a0)
      | true => exact add_le_add (mul_le_mul_of_nonneg_right (i.ok.trans hi.2) a0) le_rfl
    have lo : r.cap i c - i.lo*y - z ≤ r.range :=
      le_trans (sub_le_self _ hz.1) ((sub_le_self _
        (mul_nonneg (b.positive.le.trans hi.1) hy.1)).trans ct)
    exact ⟨lo,fun t a k => (plate_paid A F p _ _ _ a (k.le.trans lo) (fun v e =>
      w.deposit o m (h v e).1 (h v e).2 hi hu hy.1 a (k.le.trans lo) k)).ge⟩
  · intro t gt le y z y' z'
    exact plate_super A F p _ _ gt le _ _ fun n v e =>
      w.no_loss (h v e).1 (m n) hi hu (mul_nonneg (rise_pos n).le r.range_nn) ..

lemma burns {Q} (k : f.High Q) {i u} (hi : i ≤ b.freq) (hu : 0 ≤ u) :
    (w.ledger f).Burns Q u i := by
  have bd (y z) (hy : y ∈ r.vdom) (hz : z ∈ r.hdom) :
      let d := i.hi*(r.v.span.hi-y)+(r.h.span.hi-z)
      let X := r.patch Q u i y z
      Audit.Fin A X ∧ fee A X ≤ d * bulk X := by
    intro d X
    obtain ⟨c,g⟩ := w.quote hi hu hy hz
    obtain ⟨c',k'⟩ := k.height
    have speed : Rate (fun n => c + (rise n + c') * (d * rk (X n))) (d*bulk X) := by
      have t : Rate rise 1 := by simpa using Rate.scaled (tendsto_const_nhds (x:=(1:ℝ)))
      simpa only [add_zero,one_mul,zero_add] using (Rate.const c).add
        ((t.add (Rate.const c')).mul ((bulk_lim X).const_mul d))
    have est n : charge A (X n) ≤ c + (rise n + c') * (d * rk (X n)) := by
      have nn : 0 ≤ d := add_nonneg (mul_nonneg
        (b.positive.le.trans (hi.1.trans i.ok)) (sub_nonneg.mpr hy.2)) (sub_nonneg.mpr hz.2)
      exact (g _ (k.over n)).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (k' n) (mul_nonneg nn (rk_nonneg (X n)))))
    have t : Audit.Fin A X :=
      finite (fun n => w.known (k.over n) hi hu y z) speed est
    exact ⟨t,t.2.le speed est⟩
  refine ⟨fun hy hz => (bd _ _ hy hz).1, ?_, fun hy hz => (bd _ _ hy hz).2, ?_, ?_⟩
  · obtain ⟨d,hd,h⟩ := w.mass hi hu
    refine ⟨d,hd,fun y hy z hz => tendsto_nhds_unique_of_eventuallyEq (bulk_lim _)
      tendsto_const_nhds (.of_forall fun n => h _ _ hy _ hz)⟩
  · exact w.see f.over k.over hi hu f.p false
      (fun v e => ⟨(f.spec v (.inl e)).1,k.left v e⟩)
  · exact w.see f.over k.over hi hu f.q true
      (fun v e => ⟨(f.spec v (.inr e)).1,k.right v e⟩)

lemma experiment {ι : Type} [Fintype ι] {T : ι → Station} (inj : Function.Injective T)
    (o : P.Over F) (m : ∀ j, (T j).Over F)
    (w : Weather A r F) :
    Nonempty (r.Experiment P T) := by
  obtain ⟨f,Q,k,hv,dist⟩ := flights w.good o m inj
  refine ⟨⟨w.ledger f,Q,dist,?_,fun j _ hu i hi => w.burns f (k j) hi hu,?_,?_⟩⟩
  · intro j u y z hu
    exact fin_steady A (by simpa [spot] using w.known (m j) le_rfl hu y z)
  · intro V u y z i e s fin hu hi hs low cov R
    rw [show (Fintype.card ι : ℝ)*s/b.L*i.lo = Fintype.card ι*(s/b.L*i.lo) by ring]
    refine Audit.bill A (hv 0)
      ((w.ledger f).patch_free' (fun _ h => w.burns f (k 0) h hu) hi y z).1 fin
      (mul_nonneg (div_nonneg hs.le b.pos.le) (b.positive.le.trans hi.1))
      (fun n j v g _ => ?_)
    exact fun c => w.coarse g ((k 0).over n) (m j) c hi hu hs low (cov j)
  · intro V u y' y z' z i fin hu hi yy zz _ small
    exact w.relay (k 0) hi hu yy zz (fin.1 0) small

end Weather

lemma thorough_of_weather
    (h : ∀ (s : Set Station), s.Finite →
      ∃ F : LField, Nonempty (Weather A r F) ∧ ∀ P ∈ s, Station.Over P F) :
    r.Thorough := by
  intro n T inj P
  obtain ⟨_,⟨w⟩,k⟩ := h _ ((Set.finite_range T).insert P)
  exact w.experiment inj (k _ (Set.mem_insert ..)) (fun i =>
    k _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel
