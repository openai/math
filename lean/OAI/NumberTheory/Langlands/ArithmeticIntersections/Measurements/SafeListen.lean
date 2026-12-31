module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Safe probes from sensors, by record-relative costs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


open MeasureTheory
open scoped ENNReal

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State.val_iSup_fintype {D : ProbeData}
    {L I : Type} [Finite L] [Fintype I] (s : I → State D L) :
    (⨆ i, s i).val = ∏ i, (s i).val := by
  classical
  suffices ∀ t : Finset I, (⨆ i ∈ t, s i).val = ∏ i ∈ t, (s i).val by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.iSup_insert, Finset.prod_insert hi, State.val_sup, ih]

variable {N I J W L : Type} [Finite L] {B : Samples N}

lemma Regulator.Safe.prod {R : Regulator B} [R.Law]
    (s : Finset I) (x : I → B.Pack L) (h : ∀ i ∈ s, R.Safe (x i)) :
    R.Safe (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.safe_one (L := L)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (by simp)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

namespace Wide

variable [VerticalSystem] [Nontrivial N]
variable {m : Model I J W}

lemma listen_mul_record (hm : m.Valid)
    (B : Samples N) (a : Apt N) (y : I → L → AlgClosure ℚ) (t v) :
    listen B a y m t v * B.record 0 id = listen B a y m t v := by
  funext p i
  refine (State.val_sup _ ((B.loc p i).D.record 0 id)).symm.trans ?_
  apply congrArg State.val
  apply sup_eq_left.mpr
  apply le_sup_of_le_left
  obtain ⟨k, hk⟩ := hm.zero_mem
  exact le_iSup_of_le k (by simp [hk])

lemma sense_zero {p : ℕ} [Fact p.Prime] (c : LocalScene p N) (a : Apt N)
    (y : I → L → QpBar p) {u : W → Plane} (hu : 0 ∈ Set.range u) :
    sense c a y u 0 = ⨆ j, c.D.record (a.site (u j)) id := by
  apply sup_eq_left.mpr
  apply iSup_le
  intro i
  rw [Pi.zero_apply, c.test_zero]
  obtain ⟨k,hk⟩ := hu
  exact le_iSup_of_le k (by rw [hk,Apt.site_zero]; exact le_rfl)

lemma listen_zero [Nonempty W] (m : Model I J W)
    (B : Samples N) (a : Apt N) (y : I → L → AlgClosure ℚ) :
    listen B a y m 0 0 = B.record 0 id := by
  funext p i
  have hu : 0 ∈ Set.range (fun _ : W => (0 : Plane)) := by simp
  simp only [listen,zero_mul,Pi.zero_apply,zero_add,zero_smul]
  rw [show (fun _ : I => fun _ : Plane => (0 : ℝ)) = 0 from rfl, sense_zero _ _ _ hu,
    Apt.site_zero,iSup_const]
  rfl

variable [Fintype I] [Finite J] [Nonempty J] [Fintype W] [Nonempty W]

lemma listen_safe [TestAPI] (R : Regulator B) [R.Law] (hm : m.Valid)
    (a : Apt N) (y : I → L → AlgClosure ℚ) {t} (ht : 0 ≤ t) :
    R.Safe (listen B a y m t 0) := by
  have hs : R.Safe (∏ j, B.record (a.site (t • m.w j)) (id : L → L)) :=
    Regulator.Safe.prod _ _ fun _ _ => R.safe_score ..
  let c := ∑ i, ENNReal.ofReal t * ∫⁻ q, ENNReal.ofReal (m.f i q - m.g q) ∂Λ Plane
  have hc : c < ⊤ := ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm.excess_lt i)
  have hu : 0 ∈ Set.range (fun j => t • m.w j) := by
    obtain ⟨k,hk⟩ := hm.zero_mem
    exact ⟨k, by simp [hk]⟩
  apply (hs.shift c.toReal).mono
  intro p k
  let z i l := B.emb p k (y i l)
  have e : (sense (B.loc p k) a z (fun j => t • m.w j) 0).val =
      (∏ j, B.record (a.site (t • m.w j)) id) p k := by
    rw [sense_zero _ _ _ hu, State.val_iSup_fintype, Finset.prod_apply, Finset.prod_apply]
    rfl
  simp only [Samples.shift, ← e]
  rw [← Probe.gap_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne]
  refine (sense_gap hm (B.loc p k) a z ht (f := 0) (fun _ => IsDepth.zero)
    (fun i => m.isDepth t ((0 : I → ℝ) i) i)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  simp only [Pi.zero_apply,add_zero,max_eq_right (mul_nonneg ht (hm.g_nonneg q)),
    ← mul_sub,ENNReal.ofReal_mul ht,le_rfl]

end Wide
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
