module

public import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
public import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.BoundsOnDiscs

/-!
# A second Fare price, for variation on the arc

Used e.g. to control denominators in the strong-stroke and tilt
geometry (Paper III §§RO, RP, RQ). Like `Fare`, supported by `jets`.
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

variable [Scale]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Price with discount. The difference from the center costs `|ε|`
times as much. We typically use `ε` in [0, 1]; the absolute value simplifies the
general rules. -/
structure TwinFare (ε : ℝ) (f : 𝓡 → Y) (A : ℝ) : Prop where
  fare : Fare f A
  change : Fare (fun z => f z - f 0) (|ε| * A)

attribute [jet_pred f] TwinFare

/-- Strictest possible price. -/
abbrev TwinExact (ε : ℝ) (f : 𝓡 → Y) := TwinFare ε f ‖f 0‖

variable {ε δ A B : ℝ} {f g : 𝓡 → Y}

namespace TwinFare

theorem nonneg (hf : TwinFare ε f A) : 0 ≤ A := hf.fare.nonneg

@[jet_mono]
theorem mono (hf : TwinFare ε f A) (h : A ≤ B) : TwinFare ε f B :=
  ⟨hf.fare.mono h, hf.change.mono (mul_le_mul_of_nonneg_left h (abs_nonneg _))⟩

@[jet_rule 1100]
theorem const (ε : ℝ) (y : Y) : TwinFare ε (fun _ => y) ‖y‖ := by
  refine ⟨.const _ _, ?_⟩
  simp only [sub_self]
  exact (LineExtensionBound.zero _).mono (by positivity)

theorem congr (hf : TwinFare ε f A) (h : EqOn g f slit) : TwinFare ε g A :=
  ⟨hf.fare.congr h,
    hf.change.congr (fun _ hx => congrArg₂ _ (h hx) (h zero_mem_slit))⟩

theorem center (hf : TwinFare ε f A) : ‖f 0‖ ≤ A :=
  hf.fare.bound zero_mem_slit

theorem center_fare (hf : TwinFare ε f A) : Fare (fun _ => f 0) A :=
  (LineExtensionBound.const ..).mono hf.center

theorem of_pos (he : 0 ≤ ε) (hf : Fare f A)
    (hd : Fare (fun z => f z - f 0) (ε * A)) : TwinFare ε f A :=
  ⟨hf, by rwa [abs_of_nonneg he]⟩

theorem diff (hf : TwinFare ε f A) (he : 0 ≤ ε) : Fare (fun z => f z - f 0) (ε * A) := by
  simpa only [abs_of_nonneg he] using hf.change

theorem loosen (h : TwinFare ε f A) (he : 0 ≤ ε) (hδ : ε ≤ δ) : TwinFare δ f A :=
  of_pos (he.trans hδ) h.fare ((h.diff he).mono (mul_le_mul_of_nonneg_right hδ h.nonneg))

variable [ModelVectorSpace Y Y₀]

theorem of_offset (hb : ‖f 0‖ ≤ A) (h : Fare (fun z => f z - f 0) (ε * A))
    (he : 0 ≤ ε) (h1 : ε ≤ 1) : TwinFare ε f A :=
  have x := h.mono (mul_le_of_le_one_left ((norm_nonneg _).trans hb) h1)
  of_pos he
    ((x.add_same ((LineExtensionBound.const _ _).mono hb)).congr
      (fun _ _ => (sub_add_cancel ..).symm)) h

theorem exact_at (h : TwinFare ε f A) (he : 0 ≤ ε) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hk : ε * A ≤ δ * ‖f 0‖) : TwinExact δ f :=
  of_offset le_rfl ((h.diff he).mono hk) hδ h1

theorem of_fare (hf : Fare f A) : TwinFare 1 f A := by
  have hc : Fare (fun _ => f 0) A := (LineExtensionBound.const ..).mono (hf.bound zero_mem_slit)
  exact ⟨hf, by simpa using hf.sub hc⟩

@[jet_rule]
theorem add (hf : TwinFare ε f A) (hg : TwinFare ε g B) :
    TwinFare ε (fun z => f z + g z) (max A B) := by
  refine ⟨hf.fare.add hg.fare, ?_⟩
  rw [mul_max_of_nonneg _ _ (abs_nonneg ε)]
  exact (hf.change.add hg.change).congr (fun _ _ => add_sub_add_comm ..)

@[jet_rule]
theorem neg (hf : TwinFare ε f A) : TwinFare ε (fun z => -f z) A :=
  ⟨hf.fare.neg, hf.change.neg.congr fun _ _ => (neg_sub' ..).symm⟩

@[jet_rule]
theorem sub (hf : TwinFare ε f A) (hg : TwinFare ε g B) :
    TwinFare ε (fun z => f z - g z) (max A B) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → 𝓡 → Y} (ha : 0 ≤ A)
    (hf : ∀ i ∈ s, TwinFare ε (f i) A) :
    TwinFare ε (fun z => ∑ i ∈ s, f i z) A := by
  refine ⟨LineExtensionBound.sum ha (fun i hi => (hf i hi).fare), ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact LineExtensionBound.sum (mul_nonneg (abs_nonneg _) ha) (fun i hi => (hf i hi).change)

/-! ## Bilinear operations -/

omit [ModelVectorSpace Y Y₀] in
theorem bi
    {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
      [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
    {op : X → Y → Z} {f : 𝓡 → X}
    (hf : TwinFare ε f A) (hg : TwinFare ε g B)
    (law : ∀ {f g A B}, Fare f A → Fare g B → Fare (fun z => op (f z) (g z)) (A * B))
    (left : ∀ x x' y, op (x - x') y = op x y - op x' y)
    (right : ∀ x y y', op x (y - y') = op x y - op x y') :
    TwinFare ε (fun z => op (f z) (g z)) (A * B) := by
  refine ⟨law hf.fare hg.fare, ?_⟩
  have h := (law hf.change hg.fare).add (law hf.center_fare hg.change)
  rw [mul_assoc, mul_left_comm A, max_self] at h
  apply h.congr
  intro z _
  simp only [left, right, sub_add_sub_cancel]

@[jet_rule]
theorem smul {f : 𝓡 → 𝓡} (hf : TwinFare ε f A) (hg : TwinFare ε g B) :
    TwinFare ε (fun z => f z • g z) (A * B) :=
  hf.bi hg LineExtensionBound.smul sub_smul smul_sub

@[jet_rule]
theorem mul {f g : 𝓡 → 𝓡} (hf : TwinFare ε f A) (hg : TwinFare ε g B) :
    TwinFare ε (fun z => f z * g z) (A * B) :=
  hf.smul hg

variable {F G : 𝓡 → AsymptoticMatrix3} {v w : 𝓡 → AsymptoticVector3}

@[jet_rule]
theorem matMul (hf : TwinFare ε F A) (hg : TwinFare ε G B) :
    TwinFare ε (fun z => F z * G z) (A * B) :=
  hf.bi hg LineExtensionBound.matMul sub_mul mul_sub

@[jet_rule]
theorem mulVec (hf : TwinFare ε F A) (hg : TwinFare ε v B) :
    TwinFare ε (fun z => F z *ᵥ v z) (A * B) :=
  hf.bi hg LineExtensionBound.mulVec sub_mulVec mulVec_sub

@[jet_rule]
theorem dot (hf : TwinFare ε v A) (hg : TwinFare ε w B) :
    TwinFare ε (fun z => v z ⬝ᵥ w z) (A * B) :=
  hf.bi hg LineExtensionBound.dot sub_dotProduct dotProduct_sub

@[jet_rule]
theorem outer (hf : TwinFare ε v A) (hg : TwinFare ε w B) :
    TwinFare ε (fun z => vecMulVec (v z) (w z)) (A * B) :=
  hf.bi hg LineExtensionBound.vecMulVec sub_vecMulVec vecMulVec_sub

@[jet_rule]
theorem transpose (hf : TwinFare ε F A) :
    TwinFare ε (fun z => (F z)ᵀ) A :=
  ⟨hf.fare.transpose, hf.change.transpose⟩

@[jet_rule]
theorem cross (hv : TwinFare ε v A) (hw : TwinFare ε w B) :
    TwinFare ε (fun z => v z ⨯₃ w z) (A * B) :=
  bi (op := fun (x y : AsymptoticVector3) => x ⨯₃ y) hv hw LineExtensionBound.cross
    (by intros; simp) (by intros; simp)

theorem apply {f : 𝓡 → AsymptoticVector3} (hf : TwinFare ε f A)
    (i : Fin 3) : TwinFare ε (fun z => f z i) A :=
  ⟨hf.fare.apply i, hf.change.apply i⟩

@[jet_rule]
theorem adjugate (h : TwinFare ε F A) :
    TwinFare ε (fun z => (F z).adjugate) (A ^ 2) := by
  have col (i) : TwinFare ε (fun z => (F z).col i) A :=
    ⟨h.fare.col i, h.change.col i⟩
  have row (i) : TwinFare ε (fun z => (F z).adjugate i) (A ^ 2) := by
    simp only [CrossMatrix.adjugate_eq_cross, sq]
    exact (col _).cross (col _)
  exact ⟨.pi (sq_nonneg _) (fun i => (row i).fare),
    .pi (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun i => (row i).change)⟩

end TwinFare

/-! ## Discount from narrowing the arc -/

section

variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

theorem LineExtensionBound.fare_prim_gap {t w : 𝓡} (hf : Fare (fun z => f (t + z * w)) A)
    {S : Set 𝓡} (hn : NearlyInternalOn g S) (hd : ∀ s ∈ S, HasDerivAt g (f s) s)
    (hm : ∀ z ∈ slit, t + z * w ∈ S) :
    Fare (fun z => g (t + z * w) - g t) (‖w‖ * A) :=
  (hf.fare_prim_width (hn.sub (.const _)) (fun s hs => (hd s hs).sub_const _) hm).mono
    (max_le (by rw [sub_self, norm_zero]; exact mul_nonneg (norm_nonneg _) hf.nonneg) le_rfl)

theorem TwinFare.shrink (hf : Fare f A) {c : 𝓡} (hc : ‖c‖ < 1) (he : ‖c‖ ≤ ε) :
    TwinFare ε (fun z => f (z * c)) A := by
  refine loosen (of_offset ?_ ?_ (norm_nonneg c) hc.le) (norm_nonneg c) he
  · simpa using hf.bound zero_mem_slit
  · exact (BDisc.fare_sub hf.bdisc hc).congr (fun z _ => by dsimp only; rw [zero_mul, mul_comm c])

/-! ## Integrals -/

/-- Discount through the integrand. -/
theorem TwinFare.integrate {f : 𝓡 → 𝓡 → Y} {a b : 𝓡}
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (slit ×ˢ uIcc a b))
    (hf : ∀ t ∈ uIcc a b, TwinFare ε (fun z => f z t) A) :
    TwinFare ε (fun z => intervalIntegral a b (f z)) (‖b - a‖ * A) := by
  refine ⟨LineExtensionBound.ci hn (fun t ht => (hf t ht).fare), ?_⟩
  rw [mul_left_comm]
  have ni (z) (hz : z ∈ slit) : NearlyInternalOn (f z) (uIcc a b) :=
    hn.holdLeft hz
  have nd : NearlyInternalOn (fun p => f p.1 p.2 - f 0 p.2) (slit ×ˢ uIcc a b) :=
    hn.sub (ni 0 zero_mem_slit).liftRight
  exact (LineExtensionBound.ci (f := fun z t => f z t - f 0 t) nd
    (fun t ht => (hf t ht).change)).congr
    (fun z hz => (intervalIntegral_sub (ni z hz) (ni 0 zero_mem_slit)).symm)

theorem turn_intervalIntegral {U : Set 𝓡} {a t h : 𝓡}
    (hf : NearlyInternalOn f U) (ho : OrdConnected U)
    (ha : a ∈ U) (ht : t ∈ U) (stays : ∀ z ∈ slit, t + z * h ∈ U)
    (fare : Fare (fun z => f (t + z * h)) A) :
    Fare (fun z => intervalIntegral a (t + z * h) f - intervalIntegral a t f) (‖h‖ * A) :=
  ((LineExtensionBound.const _ h).smul fare.fare_primitive).congr fun z hz => by
    dsimp only
    rw [intervalIntegral_affine_split hf ho ha ht (stays z hz), add_sub_cancel_left]

/-- Discount through the endpoint. -/
theorem TwinFare.primitive {D : Set 𝓡} {a t w : 𝓡}
    (hi : D.OrdConnected) (ha : a ∈ D) (hn : NearlyInternalOn f D)
    (hf : Fare (fun z => f (t + z * w)) A)
    (hm : ∀ z ∈ slit, t + z * w ∈ D)
    (hb : ∀ s ∈ uIcc a t, ‖f s‖ ≤ A)
    (hs : ‖t - a‖ ≤ 1) (he : ‖w‖ ≤ ε) (hw : ‖w‖ ≤ 1) :
    TwinFare ε (fun z => intervalIntegral a (t + z * w) f) A := by
  have ht : t ∈ D := by simpa using hm 0 zero_mem_slit
  have u := hn.mono (hi.uIcc_subset ha ht)
  refine loosen (of_offset ?_ ?_ (norm_nonneg w) hw) (norm_nonneg _) he
  · rw [zero_mul, add_zero]
    exact (norm_intervalIntegral_le u hb).trans (mul_le_of_le_one_left hf.nonneg hs)
  · simpa only [zero_mul, add_zero] using turn_intervalIntegral hn hi ha ht hm hf

end

/-! ## Sharp price operations -/

theorem LineExtensionBound.fare_inv_sub {f : 𝓡 → 𝓡} {x : 𝓡}
    (h : Fare (fun z => (f z)⁻¹) A)
    (hn : ∀ z ∈ slit, f z ≠ 0) (hx : x ≠ 0)
    (hd : Fare (fun z => f z - x) B) :
    Fare (fun z => (f z)⁻¹ - x⁻¹) (A * B * ‖x‖⁻¹) := by
  rw [← norm_inv]
  exact ((h.mul hd.neg).mul (LineExtensionBound.const ..)).congr (fun z hz => by
    dsimp only
    rw [neg_sub]
    exact inv_sub_inv' (hn z hz) hx)

/-- Length differences cost only the price of vector differences.
Integrate their derivative; use the exact vector and reciprocal prices
from the keel property. -/
theorem Keel.clen_sub {f : 𝓡 → AsymptoticVector3} {x}
    (h : Keel f) (hn : f 0 ≠ 0)
    (hd : Fare (fun z => f z - x) A) :
    Fare (fun z => clen (f z) - clen x) A := by
  have df : Fare (dirDerivWithin univ 1 f) A := hd.fare_deriv.congr fun _ _ => by
    simp only [dirDerivWithin, fderivWithin_univ, fderiv_sub_const]
  have d := (h.fare.dot df).mul h.clen_inv
  rw [mul_comm ‖f 0‖, mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hn)] at d
  refine (d.fare_of_deriv (h.fare.ni.clen.sub (.const _)) ?_).mono (max_le ?_ le_rfl)
  · intro z hz
    have nz : f z ≠ 0 :=
      norm_ne_zero_iff.mp ((h.norm_eq hz).trans_ne (norm_ne_zero_iff.mpr hn))
    rw [← div_eq_mul_inv, ← dirDerivWithin_clen nz]
    have r := h.fare.reg_slit.regAt (isOpen_slit.mem_nhds hz)
    exact (((regularAt_clen nz).cdat _).comp (r.cdat _)).hasDerivAt.sub_const _
  · exact (norm_clen_sub_le ..).trans (hd.bound zero_mem_slit)

/-- Reciprocals preserve the same relative price, provided they're
already controlled at the sharp price (without discount). -/
theorem TwinFare.inv {f : 𝓡 → 𝓡}
    (hf : TwinFare ε f (A * ‖f 0‖))
    (hi : Fare (fun z => (f z)⁻¹) ‖f 0‖⁻¹)
    (hn : ∀ z ∈ slit, f z ≠ 0) (ha : 1 ≤ A) :
    TwinFare ε (fun z => (f z)⁻¹) (A * ‖f 0‖⁻¹) := by
  refine ⟨hi.mono (le_mul_of_one_le_left hi.nonneg ha), ?_⟩
  have h0 := hn 0 zero_mem_slit
  have h := hi.fare_inv_sub hn h0 hf.change
  rw [mul_left_comm, mul_left_comm _ A, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0),
    mul_one, mul_assoc] at h
  exact h

namespace TwinExact

theorem mk [ModelVectorSpace Y Y₀] (h : Fare (fun z => f z - f 0) (ε * ‖f 0‖))
    (he : 0 ≤ ε) (h1 : ε ≤ 1) : TwinExact ε f :=
  TwinFare.of_offset le_rfl h he h1

theorem const (ε : ℝ) (x : Y) : TwinExact ε (fun _ => x) :=
  TwinFare.const ε x

theorem congr (h : TwinExact ε f) (e : EqOn g f slit) : TwinExact ε g := by
  rw [TwinExact, e zero_mem_slit]
  exact TwinFare.congr h e

theorem mul {f g : 𝓡 → 𝓡} (hf : TwinExact ε f) (hg : TwinExact ε g) :
    TwinExact ε (fun z => f z * g z) := by
  change TwinFare ε _ ‖f 0 * g 0‖
  rw [norm_mul]
  exact TwinFare.mul hf hg

theorem smul [ModelVectorSpace Y Y₀] {f : 𝓡 → 𝓡} (hf : TwinExact ε f) (hg : TwinExact ε g) :
    TwinExact ε (fun z => f z • g z) := by
  change TwinFare ε _ ‖f 0 • g 0‖
  rw [norm_smul]
  exact TwinFare.smul hf hg

variable (hε : 0 ≤ ε) (he : ε < 1)
include hε he

theorem norm_eq [ModelVectorSpace Y Y₀] (h : TwinExact ε f) (hn : f 0 ≠ 0) {z} (hz : z ∈ slit) :
    ‖f z‖ = ‖f 0‖ :=
  haveI : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  um_eq_of_near (((h.diff hε).bound hz).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) he))

variable {v : 𝓡 → AsymptoticVector3}

theorem keel (h : TwinExact ε v) : Keel v :=
  (Keel.const _).perturb_rel (h.diff hε) he

theorem length (h : TwinExact ε v) (hn : v 0 ≠ 0) : TwinExact ε (fun z => clen (v z)) := by
  apply mk _ hε he.le
  rw [norm_clen]
  exact (h.keel hε he).clen_sub hn (h.diff hε)

theorem inv {v : 𝓡 → 𝓡} (h : TwinExact ε v) (hn : v 0 ≠ 0) :
    TwinExact ε (fun z => (v z)⁻¹) := by
  have i := (h.diff hε).fare_inv_const (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) he)
  have nz (z) (hz : z ∈ slit) : v z ≠ 0 :=
    norm_ne_zero_iff.mp ((h.norm_eq hε he hn hz).trans_ne (norm_ne_zero_iff.mpr hn))
  simpa [TwinExact] using TwinFare.inv (by rw [one_mul]; exact h) i nz le_rfl

end TwinExact

end AsymptoticField.MovingDomain

end

end OAI.Analysis
