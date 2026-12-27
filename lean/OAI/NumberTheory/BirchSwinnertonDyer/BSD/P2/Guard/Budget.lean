module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set MeasureTheory
open scoped ENNReal

namespace Guard

variable {F : Level} {P Q P' Q' : Rx} {a b c : ℝ≥0∞} {r s : ℝ}

section Common

variable (v : Place F) (S : Set F.Time)

/-- Active points, including pin if applicable. -/
def active (P : Rx) := {x ∈ points S | 0 < depth v P x}

lemma active_mono (h : P ≤ Q) : active v S P ⊆ active v S Q :=
  fun _ hx => ⟨hx.1, hx.2.trans_le (depth_mono v h _)⟩

lemma active_smul (hr : 0 ≤ r) : active v S (r • P) ⊆ active v S P :=
  fun _ hx => ⟨hx.1, pos_of_mul_pos_right (depth_smul v _ ▸ hx.2) hr⟩

end Common

section Finite

variable (w : FPlace F) (b : F.Time)

abbrev finPts (P : Rx) := active (b.g • Place.finite w) (orbit w b) P

/-- Highest similarity to active blue points. -/
def peak (Q : Rx) (x : Point F) := ⨆ y ∈ finPts w b Q, M w x y

/-- Red charge, on one orbit. -/
def finCharge (P Q : Rx) : ℝ≥0∞ :=
  ∑' x : points (orbit w b), weight w (b.g • Place.finite w) P x * peak w b Q x

lemma le_peak {y} (hy : y ∈ finPts w b Q) (x) : M w x y ≤ peak w b Q x := le_iSup₂_of_le y hy le_rfl

lemma peak_mono (h : finPts w b Q ⊆ finPts w b Q') (x) : peak w b Q x ≤ peak w b Q' x :=
  iSup₂_le fun _ hy => le_peak w b (h hy) x

lemma finCharge_mono (hp : P ≤ P') (hq : Q ≤ Q') :
    finCharge w b P Q ≤ finCharge w b P' Q' :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul' (weight_mono _ _ hp _)
    (peak_mono _ _ (active_mono _ _ hq) _)

lemma finCharge_smul (hr : 0 ≤ r) (hs : 0 ≤ s) :
    finCharge w b (r • P) (s • Q) ≤ ENNReal.ofReal r * finCharge w b P Q := by
  unfold finCharge
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [weight_smul _ _ hr, ← mul_assoc]
  exact mul_le_mul' le_rfl (peak_mono _ _ (active_smul _ _ hs) _)

lemma sum_le_finCharge {y} (hy : y ∈ finPts w b Q) (x) :
    finiteSum w (b.g • Place.finite w) (orbit w b) P x y ≤ finCharge w b P Q := by
  rw [finiteSum_comm]
  refine ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl (le_trans (min_le_right ..) ?_)
  rw [M_comm]
  exact le_peak w b hy z

lemma finCharge_pos : 0 < finCharge w b P Q ↔
    (finPts w b P).Nonempty ∧ (finPts w b Q).Nonempty := by
  rw [finCharge, pos_iff_ne_zero, Ne, ENNReal.tsum_eq_zero, not_forall]
  simp only [← Ne.eq_def, ← pos_iff_ne_zero, ENNReal.mul_pos_iff, peak, lt_iSup_iff, weight_pos]
  exact ⟨fun ⟨⟨x,hx⟩,px,y,hy,_⟩ => ⟨⟨x,hx,px⟩,y,hy⟩,
    fun ⟨⟨x,hx,px⟩,y,hy⟩ => ⟨⟨x,hx⟩,px,y,hy,M_pos ..⟩⟩

end Finite

section Arch

variable (w : IPlace F) (g : F.G)

abbrev archPts (P : Rx) := active (g • Place.infinite w) (chart w g) P

/-- Signed radius on the chart: positive on red, negative on blue, with
absolute values summing to at most the distance for each mixed pair. Require
a single 1-Lipschitz function on the line, no loss since such can always be
chosen to enlarge the absolute values (upper envelope from red side). -/
structure Splits (P Q : Rx) (f : ℝ → ℝ) : Prop where
  lip : LipschitzWith 1 f
  left ⦃x⦄ : x ∈ archPts w g P → 0 < f (coord g x)
  right ⦃y⦄ : y ∈ archPts w g Q → f (coord g y) < 0

def meter (f : ℝ → ℝ) (P : Rx) (k : F.G) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (P.seam.down F ⟨t,k⟩) / ENNReal.ofReal |f (coord g (some ⟨t,k⟩))|

def archCharge (f : ℝ → ℝ) (P : Rx) : ℝ≥0∞ :=
  ENNReal.ofReal (P.x.down F (g • Place.infinite w)) / ENNReal.ofReal |f 0| +
    ((∫⁻ t, meter g f P g t) + (∫⁻ t, meter g f P (g * w.conjOver ℚ) t)) / 2

variable {f : ℝ → ℝ}

lemma measurable_meter (hf : Continuous f) (k : F.G) : Measurable (meter g f P k) := by
  have a : Measurable (fun t => P.seam.down F ⟨t,k⟩) :=
    (P.seam.measurable_down F).comp (by fun_prop : Measurable (fun t => (⟨t,k⟩ : F.Time)))
  have b : Continuous (fun t => coord g (some (⟨t,k⟩ : F.Time))) := by
    by_cases e : k = g <;> simp only [coord, e, ↓reduceIte] <;> fun_prop
  exact a.ennreal_ofReal.div (hf.comp b).abs.measurable.ennreal_ofReal

lemma archCharge_neg : archCharge w g (-f) P = archCharge w g f P := by
  simp [archCharge, meter]

lemma archCharge_mono (h : P ≤ Q) : archCharge w g f P ≤ archCharge w g f Q :=
  add_le_add
    (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
      (depth_mono _ h none)) _)
    (ENNReal.div_le_div_right (add_le_add
      (lintegral_mono fun _ => ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
        (Profile.down_mono F (show P.seam ≤ Q.seam from h.1) _)) _)
      (lintegral_mono fun _ => ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
        (Profile.down_mono F (show P.seam ≤ Q.seam from h.1) _)) _)) _)

lemma meter_smul (hr : 0 ≤ r) (k t) :
    meter g f (r • P) k t = ENNReal.ofReal r * meter g f P k t := by
  simp [meter, ENNReal.ofReal_mul hr, div_eq_mul_inv, mul_assoc]

lemma archCharge_smul (hf : Continuous f) (hr : 0 ≤ r) :
    archCharge w g f (r • P) = ENNReal.ofReal r * archCharge w g f P := by
  simp only [archCharge, meter_smul _ hr, Rx.x_smul, Pole.down_smul,
    ENNReal.ofReal_mul hr, lintegral_const_mul _ (measurable_meter _ hf _), div_eq_mul_inv]
  ring

lemma meter_add (hp : 0 ≤ P) (hq : 0 ≤ Q) (k t) :
    meter g f (P + Q) k t = meter g f P k t + meter g f Q k t := by
  rw [meter, meter, meter, Rx.seam_add, Profile.down_add,
    ENNReal.ofReal_add, ENNReal.add_div]
  · exact Profile.down_mono F (show 0 ≤ P.seam from hp.1) _
  · exact Profile.down_mono F (show 0 ≤ Q.seam from hq.1) _

lemma archCharge_add (hf : Continuous f) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    archCharge w g f (P + Q) = archCharge w g f P + archCharge w g f Q := by
  unfold archCharge
  rw [Rx.x_add, Pole.down_add, ENNReal.ofReal_add]
  · simp only [meter_add _ hp hq, lintegral_add_left (measurable_meter _ hf _), ENNReal.add_div]
    ac_rfl
  · exact depth_nonneg _ hp none
  · exact depth_nonneg _ hq none

lemma archCharge_eval (z) : archCharge w g (fun u => z - u) P = archEval w g P z := by
  simp only [archCharge, archEval, meter, ray, coord_some_mk, coord_some_conj,
    sub_zero, abs_sub_comm z (Real.exp _), sub_neg_eq_add, add_comm z]

lemma archCharge_anti {f' : ℝ → ℝ} (h : ∀ t, |f t| ≤ |f' t|) :
    archCharge w g f' P ≤ archCharge w g f P := by
  unfold archCharge
  have m (k) : meter g f' P k ≤ meter g f P k :=
    fun _ => ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal (h _))
  exact add_le_add (ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal (h _)))
    (ENNReal.div_le_div_right (add_le_add (lintegral_mono (m _)) (lintegral_mono (m _))) _)

lemma archCharge_pos (hl : LowerSemicontinuous (P.seam.down F)) (hf : Continuous f)
    (hp : (archPts w g P).Nonempty) : 0 < archCharge w g f P := by
  have m (k : F.G) (t) (ht : 0 < P.seam.down F ⟨t,k⟩) :
      0 < ∫⁻ t, meter g f P k t := by
    rw [lintegral_pos_iff_support (measurable_meter _ hf _)]
    have ho : IsOpen {s | 0 < P.seam.down F ⟨s,k⟩} :=
      (hl.isOpen_preimage _).preimage (by fun_prop : Continuous fun t => (⟨t,k⟩ : F.Time))
    refine (ho.measure_pos volume ⟨t,ht⟩).trans_le (measure_mono fun s hs => ?_)
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).ne'
  obtain ⟨(_ | ⟨t,k⟩), hx, ht⟩ := hp
  · exact lt_of_lt_of_le
      (ENNReal.div_pos (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top) le_self_add
  · unfold archCharge
    refine lt_of_lt_of_le (ENNReal.div_pos ?_ (by simp)) le_add_self
    rcases show k = g ∨ k = g * w.conjOver ℚ from some_mem_points.mp hx with e|e <;> subst k
    · exact (lt_of_lt_of_le (m _ t ht) le_self_add).ne'
    · exact (lt_of_lt_of_le (m _ t ht) le_add_self).ne'

variable {w g}

lemma Splits.symm (h : Splits w g P Q f) : Splits w g Q P (-f) :=
  ⟨h.lip.neg, fun _ hx => neg_pos.mpr (h.right hx), fun _ hy => neg_neg_of_pos (h.left hy)⟩

lemma Splits.mono (h : Splits w g P Q f)
    (hl : archPts w g P' ⊆ archPts w g P) (hr : archPts w g Q' ⊆ archPts w g Q) :
    Splits w g P' Q' f := ⟨h.lip, fun _ hx => h.left (hl hx), fun _ hy => h.right (hr hy)⟩

lemma Splits.test (h : Splits w g P Q f)
    {x y} (hx : x ∈ archPts w g P) (hy : y ∈ archPts w g Q) (A : Rx) :
    archTest w g A x y ≤ archCharge w g f A := by
  have xp := h.left hx
  have yn := h.right hy
  obtain ⟨z,hz,h0⟩ := intermediate_value_uIcc h.lip.continuous.continuousOn
    (mem_uIcc_of_ge yn.le xp.le)
  refine archTest_le _ _ (z := z) ?_ ?_
  · rw [uIcc,mem_Icc] at hz
    rw [uIoo,mem_Ioo]
    grind
  rw [← archCharge_eval]
  refine archCharge_anti _ _ fun t => ?_
  simpa [Real.dist_eq, h0] using h.lip.dist_le_mul z t

end Arch

section Combined

def Budget {F : Level} (w : Place F) (P Q : Rx) (c : ℝ≥0∞) : Prop :=
  match w with
  | .finite w => ∀ z, finCharge w z P Q + finCharge w z Q P ≤ c
  | .infinite w => ∀ g, (archPts w g P).Nonempty → (archPts w g Q).Nonempty →
      ∃ f, Splits w g P Q f ∧ archCharge w g f P + archCharge w g f Q ≤ c

def Charges {F : Level} (w : Place F) (P Q : Rx) (a b : ℝ≥0∞) : Prop :=
  match w with
  | .finite w => ∀ z, finCharge w z P Q ≤ a ∧ finCharge w z Q P ≤ b
  | .infinite w => ∀ g, (archPts w g P).Nonempty → (archPts w g Q).Nonempty →
      ∃ f, Splits w g P Q f ∧ archCharge w g f P ≤ a ∧ archCharge w g f Q ≤ b

/-- No mixed orbit/chart. -/
def Unmixed {F : Level} (w : Place F) (P Q : Rx) : Prop :=
  match w with
  | .finite w => ∀ z, (finPts w z P).Nonempty → ¬ (finPts w z Q).Nonempty
  | .infinite w => ∀ g, (archPts w g P).Nonempty → ¬ (archPts w g Q).Nonempty

variable {w : Place F}

lemma Budget.symm (h : Budget w P Q c) : Budget w Q P c := by
  cases w with
  | finite => exact fun z => (add_comm _ _).trans_le (h z)
  | infinite w =>
    intro g hq hp
    obtain ⟨f,hf,hc⟩ := h g hp hq
    exact ⟨-f,hf.symm, by rwa [archCharge_neg, archCharge_neg, add_comm]⟩

lemma Budget.mono (h : Budget w P Q c) (hl : P' ≤ P) (hr : Q' ≤ Q) :
    Budget w P' Q' c := by
  cases w with
  | finite =>
    exact fun z => le_trans (add_le_add (finCharge_mono _ z hl hr)
      (finCharge_mono _ z hr hl)) (h z)
  | infinite w =>
    intro g hp hq
    obtain ⟨f,hf,hc⟩ := h g (hp.mono (active_mono _ _ hl)) (hq.mono (active_mono _ _ hr))
    exact ⟨f,hf.mono (active_mono _ _ hl) (active_mono _ _ hr), le_trans
      (add_le_add (archCharge_mono _ _ hl) (archCharge_mono _ _ hr)) hc⟩

lemma Budget.cost_le (h : Budget w P Q c) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    cost F w P Q ≤ c := by
  cases w with
  | finite w =>
    refine (cost_fin_le w).mpr fun z x hx y hy px py => ?_
    rw [finiteSum_add _ _ _ hp hq]
    refine le_trans (add_le_add (sum_le_finCharge _ _ ⟨hy,py⟩ _) ?_) (h z)
    rw [finiteSum_comm]
    exact sum_le_finCharge _ _ ⟨hx,px⟩ _
  | infinite w =>
    refine (cost_arch_le w).mpr fun g x hx y hy px py => ?_
    obtain ⟨f,hf,hc⟩ := h g ⟨x,hx,px⟩ ⟨y,hy,py⟩
    exact (hf.test ⟨hx,px⟩ ⟨hy,py⟩ _).trans (by rwa [archCharge_add _ _ hf.lip.continuous hp hq])

lemma Charges.budget (h : Charges w P Q a b) (hc : a+b ≤ c) : Budget w P Q c := by
  cases w with
  | finite => exact fun z => le_trans (add_le_add (h z).1 (h z).2) hc
  | infinite =>
    intro g hp hq
    obtain ⟨f,hf,hl,hr⟩ := h g hp hq
    exact ⟨f,hf,le_trans (add_le_add hl hr) hc⟩

lemma Charges.symm (h : Charges w P Q a b) : Charges w Q P b a := by
  cases w with
  | finite => exact fun z => (h z).symm
  | infinite =>
    intro g hq hp
    obtain ⟨f,hf,hl,hr⟩ := h g hp hq
    exact ⟨-f,hf.symm, by rwa [archCharge_neg], by rwa [archCharge_neg]⟩

lemma Charges.mono (h : Charges w P Q a b) (hl : P' ≤ P) (hr : Q' ≤ Q) :
    Charges w P' Q' a b := by
  cases w with
  | finite =>
    exact fun z => ⟨(finCharge_mono _ _ hl hr).trans (h z).1, (finCharge_mono _ _ hr hl).trans (h z).2⟩
  | infinite w =>
    intro g hp hq
    obtain ⟨f,hf,hp',hq'⟩ := h g (hp.mono (active_mono _ _ hl)) (hq.mono (active_mono _ _ hr))
    exact ⟨f,hf.mono (active_mono _ _ hl) (active_mono _ _ hr),
      (archCharge_mono _ _ hl).trans hp', (archCharge_mono _ _ hr).trans hq'⟩

lemma Charges.smul (h : Charges w P Q a b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Charges w (r • P) (s • Q) (ENNReal.ofReal r * a) (ENNReal.ofReal s * b) := by
  cases w with
  | finite =>
    exact fun z => ⟨(finCharge_smul _ _ hr hs).trans (mul_le_mul' le_rfl (h z).1),
      (finCharge_smul _ _ hs hr).trans (mul_le_mul' le_rfl (h z).2)⟩
  | infinite =>
    intro g hp hq
    obtain ⟨f,hf,hl,hq⟩ := h g (hp.mono (active_smul _ _ hr)) (hq.mono (active_smul _ _ hs))
    exact ⟨f,hf.mono (active_smul _ _ hr) (active_smul _ _ hs),
      by rw [archCharge_smul _ _ hf.lip.continuous hr]; exact mul_le_mul' le_rfl hl,
      by rw [archCharge_smul _ _ hf.lip.continuous hs]; exact mul_le_mul' le_rfl hq⟩

lemma Unmixed.symm (h : Unmixed w P Q) : Unmixed w Q P := by
  cases w <;> exact fun z hq hp => h z hp hq

lemma Unmixed.charges (h : Unmixed w P Q) : Charges w P Q 0 0 := by
  cases w with
  | finite =>
    exact fun z => ⟨not_lt.mp (fun a => ((finCharge_pos _ _).mp a).elim (h z)),
      not_lt.mp (fun a => ((finCharge_pos _ _).mp a).symm.elim (h z))⟩
  | infinite => exact fun g hp hq => (h g hp hq).elim

lemma Charges.pos (h : Charges w P Q a b) (hl : LowerSemicontinuous (P.seam.down F))
    (hm : ¬ Unmixed w P Q) : 0 < a := by
  by_contra hn
  apply hm
  cases w with
  | finite =>
    exact fun z hp hq => hn (((finCharge_pos _ _).mpr ⟨hp,hq⟩).trans_le (h z).1)
  | infinite =>
    intro g hp hq
    obtain ⟨f,hf,hp',_⟩ := h g hp hq
    exact hn ((archCharge_pos _ _ hl hf.lip.continuous hp).trans_le hp')

end Combined

end Guard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
