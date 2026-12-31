module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.FinPlace.Prime
public import OAI.NumberTheory.Langlands.ArtinContact
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Contact cost over an Artin compactum
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Filter _root_.MeasureTheory

variable {L : GField} {U : Set (TimeGroup L.G)}

/-- Integer spacing. -/
lemma pitch_unique {p : ℝ} (i j : ℤ) (h : |i*p - j*p| < p) : i = j := by
  have hp : 0 < p := lt_of_le_of_lt (abs_nonneg _) h
  rw [← sub_mul, abs_mul, abs_of_pos hp] at h
  have h' : |(i:ℝ)-j| < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    simpa using h
  have : |i-j| < 1 := by exact_mod_cast h'
  rw [abs_lt] at this
  omega

lemma pitch_color (v : FinPlace L) (he : v.ramIdx ℚ = 1)
    {σ : L.G} {j : ℤ} (hs : v.IsFrobPow σ j) :
    σ = v.arFrob ℚ ^ j := by
  have h0 : v.inertia ℚ = ⊥ := Subgroup.card_eq_one.mp ((v.card_inertia ℚ).trans he)
  rw [v.isFrobPow_iff, h0, Subgroup.mem_bot, zpow_neg, mul_inv_eq_one] at hs
  exact hs

lemma pulse_ev (hU : IsCompact U) :
    ∀ᶠ v : FinPlace L in cofinite, v.primeLambda U = 0 := by
  obtain ⟨C,hC⟩ := (hU.image (show Continuous (fun z : TimeGroup L.G =>
    |z.1.toAdd|) from continuous_fst.abs)).bddAbove
  have hp : Tendsto (fun v : FinPlace L => v.p) cofinite cofinite :=
    Tendsto.cofinite_of_finite_preimage_singleton (fun q => FinPlace.finite_over L q)
  have hp' : Tendsto (fun v : FinPlace L => v.p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite.comp hp
  have hl : Tendsto (fun v : FinPlace L => logPrime v.p) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp')
  filter_upwards [hl.eventually (eventually_gt_atTop C), FinPlace.eventually_ramIdx ℚ L]
    with v hv he
  by_contra h
  obtain ⟨j,σ,hj,hs,hne⟩ := (v.primeLambda_pos U).mp (pos_iff_ne_zero.mpr h)
  have ha : |j * logPrime v.p| ≤ C := hC ⟨_,hj,rfl⟩
  obtain rfl := pitch_unique j 0 (p := logPrime v.p) (by simpa using ha.trans_lt hv)
  apply hne; rw [pitch_color v he hs, zpow_zero, v.pitchPoint_one]

private def count (U : Set (TimeGroup L.G)) : Place L → ℝ
  | .finite v => (v.primeLambda U).toReal
  | .infinite _ => ∑ c : L.G, (TimeGroup.archLambda c U).toReal

private lemma counted (hU : IsCompact U) : (Function.support (count U)).Finite := by
  change Set.Finite {v | ¬ count U v = 0}
  apply eventually_cofinite.mp
  rw [Place.eventually_iff_finite]
  filter_upwards [pulse_ev hU] with v hv
  change (v.primeLambda U).toReal = 0
  rw [hv, ENNReal.toReal_zero]

def pulse (hU : IsCompact U) : Pin :=
  Pin.up L.toLField (.ofSupportFinite _ (counted hU))

private lemma pulse_eq (hU : IsCompact U) (w : PinPoint) :
    pulse hU w = count U (w.place L.toLField) := by simp [pulse]

lemma pulse_prime (hU : IsCompact U) {w : PinPoint} {v : FinPlace L}
    (hv : w.place L.toLField = v.toPlace) :
    pulse hU w = (v.primeLambda U).toReal := by rw [pulse_eq,hv]; rfl

lemma pulse_nonneg (hU : IsCompact U) : 0 ≤ pulse hU := by
  intro w
  change 0 ≤ pulse hU w
  rw [pulse_eq]
  unfold count
  split
  · exact ENNReal.toReal_nonneg
  · exact Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [ArtinContact K]

lemma pulse_pays (hU : IsCompact U) (hne : 1 ∉ U)
    (x : PlacePt K) (w : PinPoint) (hw : w.place L.toLField = x.place L.base) :
    x.contact (TimeGroup.map (GalCompact.artin K L) ⁻¹' U) ≤ ENNReal.ofReal (pulse hU w) := by
  let f := GalCompact.artin K L
  rw [← mapOffOne_apply (f := TimeGroup.map f) (TimeGroup.map f).continuous.measurable hU.measurableSet hne,
    pulse_eq,hw]
  change x.contactOn f U ≤ _
  have hlt := (x.good_contactOn f).finite.lt_top hU hne
  apply (ENNReal.ofReal_toReal hlt.ne).ge.trans
  apply ENNReal.ofReal_le_ofReal
  cases hv : x.place L.base with
  | finite v => rw [ArtinContact.prime x L v hv]; exact le_rfl
  | infinite v =>
    obtain ⟨c,_,he⟩ := ArtinContact.arch x L v hv
    rw [he]
    exact Finset.single_le_sum (f := fun c => (TimeGroup.archLambda c U).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ c)
