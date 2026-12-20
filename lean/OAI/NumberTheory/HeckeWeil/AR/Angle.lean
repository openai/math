module

public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
public import OAI.NumberTheory.HeckeWeil.AR.Ind
public import OAI.NumberTheory.HeckeWeil.AR.Arithmetic

/-!
# Specialization, cap loss formula, angle inequality

For the indicator charge, we use increasing differences and supermodularity
from sorting instead of call integration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

section

variable {X Y : Type*} [BTCone X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
include hR

namespace OrderedSolar

lemma charge_mono_left {z : Y} (hz : 0 ≤ z) : Monotone (fun x => charge R x z) := by
  intro x y hx
  simpa [hR.charge_zero_right] using hR.charge_mono_diff hx hz

lemma charge_mono_right {x : X} (hx : 0 ≤ x) : Monotone (charge R x) := by
  intro z w hz
  simpa [hR.charge_zero_left] using hR.charge_mono_diff hx hz

lemma charge_anchor_left (t : ℝ) (z : Y) :
    charge R (AR.anchor t) z = t * AR.len z := by
  rw [AR.anchor, hR.charge_shift_left, hR.charge_zero_left, zero_add]

lemma charge_anchor_right (x : X) (t : ℝ) :
    charge R x (AR.anchor t) = t * AR.len x := by
  rw [AR.anchor, hR.charge_shift_right, hR.charge_zero_right, zero_add]

/-- Charge against an indicator: in the window, charge equals length below the
specialization (length minus charge is monotone and vanishes at both ends of
that interval); and meeting with the specialization preserves charge (by
supermodularity, as the specialization maximizes charge on the window). -/
lemma charge_len_of_square {x : X} (hx : 0 ≤ x) (hx' : x ≤ AR.anchor 1)
    (hx2 : AR.size x ^ 2 = AR.len x)
    {t : ℝ} (ht : 0 ≤ t) {z : Y} (hz : InCap 0 t z) :
    charge R x z = AR.len (z ⊓ R (dil t x)) := by
  let u := R (dil t x)
  have hu : InCap 0 t u := hR.inCap (by
    simpa using (show InCap 0 1 x from ⟨by simpa, hx'⟩).dil ht)
  have h₁ : charge R x u = t * AR.len x := by
    have h := rayPair_self (hR.dir x) ht
    rwa [hR.rayPair_dir, hR.speed, hx2, hR.dir_apply] at h
  have h₂ : AR.len u = t * AR.len x := by dsimp [u]; rw [hR.len, len_dil ht]
  have h₃ := hR.charge_mono_left (show 0 ≤ z ⊓ u by simpa using (hz.inf hu).1) hx'
  have h₄ := hR.charge_mono_diff hx' (show z ⊓ u ≤ u from inf_le_right)
  dsimp only at h₃
  rw [hR.charge_anchor_left] at h₃
  rw [hR.charge_anchor_left, hR.charge_anchor_left] at h₄
  have h₅ := hR.charge_mono_right hx (hz.sup hu).2
  rw [hR.charge_anchor_right] at h₅
  change charge R x z = AR.len (z ⊓ u)
  linarith [hR.charge_supermod x z u, hR.charge_mono_right hx (show z ⊓ u ≤ z from inf_le_left)]

end OrderedSolar
end

section
variable {X Y : Type*} [Flags X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
include hR

lemma OrderedSolar.charge_ind (U : Obj X) {t : ℝ} (ht : 0 ≤ t) {z : Y}
    (hz : InCap 0 t z) :
    charge R (ind U) z = AR.len (z ⊓ specialize R U t) :=
  hR.charge_len_of_square (ind_nonneg _) (ind_le_one _)
    (by rw [ind_size_sq, ind_len]) ht hz

lemma OrderedSolar.isSpec : IsSpec (specialize R) where
  rate := hR.rate.trans obj_total.symm
  nonpos U t ht := by rw [specialize, dil_nonpos ht, hR.zero]
  mono h t := hR.mono (dil_mono _ (ind_mono h))
  bot t := by rw [specialize, ind_bot, dil_zero, hR.zero]
  top ht := by rw [specialize, ind_top, dil_anchor ht, mul_one, hR.anchor]
  len U t ht := by rw [specialize, hR.len, len_dil ht, ind_len]
  inf_anchor U s t hs hst := by
    rw [specialize, specialize, ← hR.inf_anchor, dil_ind_inf U hs hst]
  sup_anchor U s t hs hst := by
    rw [specialize, specialize, ← hR.sup_anchor, dil_ind_sup U hs hst, hR.shift]

/-- Using the meet of specializations as reference, the charge loss gives the defect. -/
lemma OrderedSolar.defect_eq_charge (U V : Obj X) {t : ℝ} (ht : 0 ≤ t) :
    let z := specialize R U t ⊓ specialize R V t
    defect (specialize R) U V t =
      charge R (ind U) z + charge R (ind V) z -
        charge R (ind (U ⊓ V)) z - charge R (ind (U ⊔ V)) z := by
  let S := specialize R
  let z := S U t ⊓ S V t
  have h := hR.isSpec
  have hz : InCap 0 t z := (h.cap _ ht).inf (h.cap _ ht)
  change defect _ _ _ _ = charge _ _ z + charge _ _ z - charge _ _ z - charge _ _ z
  simp only [hR.charge_ind _ ht hz]
  have hu : z ≤ specialize R U t := inf_le_left
  have hv : z ≤ specialize R V t := inf_le_right
  have hi : specialize R (U ⊓ V) t ≤ z := le_inf (h.mono inf_le_left _)
    (h.mono inf_le_right _)
  have hs : z ≤ specialize R (U ⊔ V) t := hu.trans (h.mono le_sup_left _)
  rw [inf_eq_left.mpr hu, inf_eq_left.mpr hv, inf_eq_right.mpr hi,
    inf_eq_left.mpr hs, h.len _ ht, defect]
  change AR.len z - _ = _
  ring

end

lemma Arithmetic.angle {ι : Type*} {ν : ι → ℝ}
    {X : Type*} [Flags X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    {R : ∀ i, X → Y i} {h : X → WithTop ℝ} (H : Arithmetic ν R h)
    (U V : Obj X) (s : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) :
    h (ind (U ⊓ V)) + h (ind (U ⊔ V)) +
      ↑(∑ i ∈ s, ν i * defect (specialize (R i)) U V (t i) : ℝ) ≤
        h (ind U) + h (ind V) := by
  let z (i) := specialize (R i) U (t i) ⊓ specialize (R i) V (t i)
  have g := H.sort_bound s z (ind U) (ind V)
  rw [← ind_meet, ← ind_join] at g
  apply le_trans _ g
  refine add_le_add le_rfl (WithTop.coe_le_coe.mpr (Finset.sum_le_sum fun i hi => ?_))
  rw [(H.ordered i).defect_eq_charge U V (ht i hi)]

instance : AngleAPI where
  isSpec A i := (A.arith.ordered i).isSpec
  ht_bot A := by rw [Arith.ht, ind_bot, A.arith.toGoodHeight.zero]
  ht_top A := by rw [Arith.ht, ind_top, A.arith.anchor]
  angle A := A.arith.angle

end OAI.NumberTheory.HeckeWeil.AR
