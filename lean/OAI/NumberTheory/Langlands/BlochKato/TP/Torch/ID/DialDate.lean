module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ReadAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Estimates
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-! Date on a sector -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Level _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Ac _root_.Topology

variable {p : Pin} {i : Option Nat.Primes}

abbrev chip (i : Option Nat.Primes) (p : Pin) : Pin := Pin.cut {compactRat i} p

def hue (E : LField) (v : Place E) := Place.ratEquiv (v.restrict (algebraMap ℚ E))

lemma chip_nn (hp : 0 ≤ p) : 0 ≤ chip i p := by
  intro x; rw [chip,Pin.cut_apply]; split
  · exact hp _
  · exact le_rfl

lemma chip_le (hp : 0 ≤ p) : chip i p ≤ p := by
  intro x; rw [chip,Pin.cut_apply]; split
  · exact le_rfl
  · exact hp _

lemma hue_iff {E : LField} {v : Place E} :
    hue E v = i ↔ v.restrict (algebraMap ℚ E) = compactRat i :=
  (Equiv.eq_symm_apply _).symm

lemma chip_down (E : LField) (v : Place E) :
    (chip i p).down E v = if hue E v = i then p.down E v else 0 := by
  rw [Pin.down_apply,chip,Pin.cut_apply,Pin.down_apply]
  have e : (Pin.over E v).rational ∈ ({compactRat i} : Set _) ↔ hue E v = i := by
    rw [Set.mem_singleton_iff,hue_iff,←PinPoint.rational_place _ E,Pin.place_over]
  split
  · rename_i k; rw [ite_eq_left (e.mp k)]
  · rename_i k; rw [ite_eq_right (mt e.mpr k)]


lemma dot_chip (E : LField) (v : Place E) (d : ℝ) :
    chip (hue E v) (dot E v d) = dot E v d := by
  refine Voice.ext fun x => ?_
  rw [chip, Pin.cut_apply]
  split
  · rfl
  · rename_i k
    have e : x.place E ≠ v := by
      rintro rfl; apply k; simp [compactRat,hue]
    simp [dot,e]

open Classical in
lemma dot_down (E : LField) (v u : Place E) (d : ℝ) :
    (dot E v d).down E u = if u = v then d else 0 := by
  simp [Pin.down_apply,dot,Pin.place_over]

variable [HaveSpectrum] [HaveStabCompat]
  {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {L : T.Level} {F : GField} (h : artin T F ≤ L)

def dial (p : Pin) (x : L.CompactPt) : ℝ :=
  p.down F (x.sector h)

lemma dial_nn (hp : 0 ≤ p) : 0 ≤ dial h p := fun _ => hp _

lemma dial_bound (p : Pin) : ∃ b, ∀ x, dial h p x ≤ b := by
  obtain ⟨b,k⟩ := p.bdd
  exact ⟨b,fun _ => (le_abs_self _).trans (k _)⟩

lemma dial_cont (p : Pin) : Continuous (dial h p) :=
  ((CompactPt.isLocallyConstant_sector h).comp _).continuous

lemma hue_sector (x : L.CompactPt) : hue F (x.sector h) = x.label :=
  hue_iff.mpr (x.sector_label h)


lemma dial_area (hf : p.Through F) (i : Option Nat.Primes) :
    ∫ x, dial h p x ∂L.compactLaw i = Pin.width (chip i p) := by
  classical
  let a := (chip i p).down F
  let S (v : Place F) := {x : L.CompactPt | x.sector h = v}
  let f (v : Place F) := (S v).indicator (fun _ => a v)
  have eq : dial h p =ᵐ[L.compactLaw i] fun x => ∑ v ∈ a.support, f v x := by
    filter_upwards [L.ae_compactLaw i] with x hx
    rw [Finset.sum_eq_single (x.sector h)]
    · simp [dial,f,S,a,chip_down,hue_sector,hx]
    · intro v _ hv
      simp [f,S,Ne.symm hv]
    · intro not
      simp [f,S, Finsupp.notMem_support_iff.mp not]
  have m v : MeasurableSet (S v) := (CompactPt.isOpen_sector h v).measurableSet
  rw [integral_congr_ae eq,integral_finsetSum,Pin.width_sum (hf.cut _)]
  · refine Finset.sum_congr rfl fun v k => ?_
    have hv : hue F v = i := by
      by_contra ne
      apply Finsupp.mem_support_iff.mp k
      exact chip_down F v |>.trans (ite_eq_right ne)
    change ∫ x, (S v).indicator _ x ∂_ = _ * a v
    rw [integral_indicator (m v),setIntegral_const,smul_eq_mul,compactLaw_sector h v (hue_iff.mp hv)]
  · exact fun v _ => (integrable_const _).indicator (m v)

lemma end_dial (hp : 0 ≤ p) (hf : p.Through F) {w : NNReal}
    (cap : Pin.width (chip i p) ≤ w) :
    Arc.EndDate (L.compactLaw i) w (dial h p) := by
  have m := (dial_cont h p).measurable
  refine ⟨dial_nn h hp,m,?_,(dial_area h hf i).trans_le cap⟩
  obtain ⟨b,k⟩ := p.bdd
  exact Integrable.of_bound m.aestronglyMeasurable b (.of_forall fun _ => k _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
