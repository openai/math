module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DFormation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.LP

/-!
# Vertex production costs (V.D)

We postpone the angular savings. Here we account for *raw* charges:
two derivatives for any vertex, and one for the linear cutoff
commutator. This includes the cylinder, the localized torus equations,
and transfer on a chart film.

All prices are available as dotted lemmas for:
* `Stamp`, `Slip`, `Tariff.Bill` (and their `C` versions on the cylinder).
  Inputs: same kind for the first, stamps for the remaining.
* `Tariff.Pairs` for paired random inputs.

Names `.formLhs`, `.formQuadOp`; `.lhs`, `.quadOp`, `.cubicOp`
on cylinder; `.lhs_pull` and `.lhs_push` for film commutators. Exact
transfer identities in `Formation`.

The proofs are designed to be uniform: the same short arguments are
specialized here to each kind of price. The underlying operations
are few and identical: one tensor-product and one payoff contraction
(`.tensorPair`, `.pack₁`); ingredients: jet cost, coefficient cost.

We also derive first-order LP commutator costs in the last section
(`.lhs_tLP`, `.lhs_cLP`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

noncomputable section

section

open Ultra Micro Render EAlg D Cyl
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {K : Type} [RCLike K] [Freq]
variable {p q r s s' A B C : Hy ℝ} {α β γ δ δ' : Prop}
variable {F : Hy Form} {d : Hy Core} {I : Hy Type} [Testable I]

/-! ## The jet reader -/

omit [Freq] in
private theorem ev_index {E : Type} {f g : Family (I → E)}
    (h : ∀ i : Family I, Ev (f i = g i)) : Ev (f = g) :=
  (show Ev (∀ i, f i = g i) from Testable.ev_all h).mono fun h => funext h

private theorem scaleSlot (h : p ≲ₛ q) (d : DiffSlot) :
    q⁻¹ ^ d.order * (p ^ d.order * A) ≲ₛ A := by
  have he : q⁻¹ * p ≲ₛ 1 := by fgrow [h]
  have he := he.pow d.order
  simp only [mul_pow, one_pow] at he
  fgrow [he]

private theorem p_le_max (hp : Scale p) : p ≲ₛ max p q :=
  .of_le (hp.pos.mono le_of_lt) (.of_forall (le_max_left ..))

private theorem q_le_max (hq : Scale q) : q ≲ₛ max p q :=
  .of_le (hq.pos.mono le_of_lt) (.of_forall (le_max_right ..))

private theorem max_scale (hp : Scale p) (hq : Scale q) : Scale (max p q) :=
  ⟨hp.pos.mono fun h => h.trans_le (le_max_left ..), hp.lower.trans (p_le_max hp),
    hp.upper.max hq.upper⟩

variable [PacketAPI]

private theorem dirCost (i : Ix) :
    CStamp False 1 (fun x => dir x i) 1 :=
  (cnice_dir.stamp .one .one).apply i

namespace Stamp

variable {u : Hy (V 4 → Ten K)}

theorem jham_part (hu : Stamp α p u A) (d : DiffSlot) :
    Stamp α p (fun x => (jham 1 u x).part d) (p ^ d.order * A) := by
  refine (hu.pds d.list).congr ?_
  refine (hu.low.reg.cd 2).mono fun h => funext fun x => ?_
  have h' : ContDiffAt ℝ 2 u x := h.contDiffAt
  rw [jham_eq _ h', one_pow, one_smul]

theorem scaled_jham (hu : Stamp α p u A) (hq : Scale q) (hp : p ≲ₛ q) :
    Stamp α p (fun x => (jham 1 u x).scale q⁻¹) A := by
  refine .pi hu.scale hu.tame fun ⟨d,i⟩ => ?_
  exact (((hu.jham_part d).rsmul (.refl (q⁻¹ ^ d.order))
    (hq.tame.inv.pow _)).trans (scaleSlot hp d) hu.tame).apply i

end Stamp

namespace CStamp

variable {u : Hy (V 4 → Ten K)}

variable [Later] [BridgeAPI]

protected theorem physSlot (hu : CStamp α p u A) (d : DiffSlot) :
    CStamp α p (D.physSlot u d) (p ^ d.order * A) := by
  cases d with
  | val =>
      change CStamp α p u (p ^ 0 * A)
      simp only [pow_zero, one_mul]
      exact hu
  | grad i =>
      change CStamp α p (rpd i u) (p ^ 1 * A)
      simp only [pow_one]
      exact hu.rpd i
  | hess k l =>
      change CStamp α p _ (p ^ 2 * A)
      simp only [sq, mul_assoc]
      have hu₁ := hu.rpd l
      have hu₂ := hu₁.rpd k
      exact hu₂.sub ((hu₁.times₁ (dirCost k)).trans
        (by fgrow [hu.scale.lower]) hu₂.tame)

theorem jPhys_part (hu : CStamp α p u A) (d : DiffSlot) :
    CStamp α p (fun x => (jPhys u x).part d) (p ^ d.order * A) := by
  refine (hu.physSlot d).congr ?_
  refine (hu.low.reg.cd (.of_forall one_ne_zero) 2).mono fun h => funext fun x => ?_
  exact physSlot_eq h _ _

theorem scaled_jPhys (hu : CStamp α p u A) (hq : Scale q) (hp : p ≲ₛ q) :
    CStamp α p (fun x => (jPhys u x).scale q⁻¹) A := by
  refine .pi hu.scale hu.tame fun ⟨d,i⟩ => ?_
  exact (((hu.jPhys_part d).rsmul (.refl (q⁻¹ ^ d.order))
    (hq.tame.inv.pow _)).trans (scaleSlot hp d) hu.tame).apply i

end CStamp

namespace Slip

variable {u : Hy (V 4 → Ten K)}

variable [SliceFeeAPI]

theorem jham_part (hu : Slip α p u A) (d : DiffSlot) :
    Slip α p (fun x => (jham 1 u x).part d) (p ^ d.order * A) := by
  refine (hu.pds d.list).congr ?_
  refine (hu.low.reg.cd 2).mono fun h => funext fun x => ?_
  have h' : ContDiffAt ℝ 2 u x := h.contDiffAt
  rw [jham_eq _ h', one_pow, one_smul]

theorem scaled_jham (hu : Slip α p u A) (hq : Scale q) (hp : p ≲ₛ q) :
    Slip α p (fun x => (jham 1 u x).scale q⁻¹) A := by
  refine .pi hu.scale hu.tame fun ⟨d,i⟩ => ?_
  exact (((hu.jham_part d).rsmul (.refl (q⁻¹ ^ d.order))
    (hq.tame.inv.pow _)).trans (scaleSlot hp d) hu.tame).apply i

end Slip

namespace CSlip

variable {u : Hy (V 4 → Ten K)}

variable [Later] [BridgeAPI]

variable [SliceFeeAPI]

protected theorem physSlot (hu : CSlip α p u A) (d : DiffSlot) :
    CSlip α p (D.physSlot u d) (p ^ d.order * A) := by
  cases d with
  | val =>
      change CSlip α p u (p ^ 0 * A)
      simp only [pow_zero, one_mul]
      exact hu
  | grad i =>
      change CSlip α p (rpd i u) (p ^ 1 * A)
      simp only [pow_one]
      exact hu.rpd i
  | hess k l =>
      change CSlip α p _ (p ^ 2 * A)
      simp only [sq, mul_assoc]
      have hu₁ := hu.rpd l
      have hu₂ := hu₁.rpd k
      exact hu₂.sub ((hu₁.times₁ (dirCost k)).trans
        (by fgrow [hu.scale.lower]) hu₂.tame)

theorem jPhys_part (hu : CSlip α p u A) (d : DiffSlot) :
    CSlip α p (fun x => (jPhys u x).part d) (p ^ d.order * A) := by
  refine (hu.physSlot d).congr ?_
  refine (hu.low.reg.cd (.of_forall one_ne_zero) 2).mono fun h => funext fun x => ?_
  exact physSlot_eq h _ _

theorem scaled_jPhys (hu : CSlip α p u A) (hq : Scale q) (hp : p ≲ₛ q) :
    CSlip α p (fun x => (jPhys u x).scale q⁻¹) A := by
  refine .pi hu.scale hu.tame fun ⟨d,i⟩ => ?_
  exact (((hu.jPhys_part d).rsmul (.refl (q⁻¹ ^ d.order))
    (hq.tame.inv.pow _)).trans (scaleSlot hp d) hu.tame).apply i

end CSlip

namespace Tariff.Bill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}

variable [SliceFeeAPI]

theorem jham_part (hu : t.Bill α p u A) (d : DiffSlot) :
    t.Bill α p (fun i x => (jham 1 (u i) x).part d) (p ^ d.order * A) := by
  refine (hu.pds d.list).congr ?_
  refine ev_index fun i => ?_
  refine ((hu.low i).reg.cd 2).mono fun h => funext fun x => ?_
  have h' : ContDiffAt ℝ 2 (u i) x := h.contDiffAt
  rw [jham_eq _ h', one_pow, one_smul]

theorem scaled_jham (hu : t.Bill α p u A) (hq : Scale q) (hp : p ≲ₛ q) :
    t.Bill α p (fun i x => (jham 1 (u i) x).scale q⁻¹) A := by
  refine .pi hu.scale hu.tame fun ⟨d,i⟩ => ?_
  exact (((hu.jham_part d).rsmul (.refl (q⁻¹ ^ d.order))
    (hq.tame.inv.pow _)).trans (scaleSlot hp d) hu.tame).apply i

end Tariff.Bill

namespace Tariff.CBill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}

variable [Later] [BridgeAPI]

variable [SliceFeeAPI]

protected theorem physSlot (hu : t.CBill α p u A) (d : DiffSlot) :
    t.CBill α p (fun i => D.physSlot (u i) d) (p ^ d.order * A) := by
  cases d with
  | val =>
      change t.CBill α p u (p ^ 0 * A)
      simp only [pow_zero, one_mul]
      exact hu
  | grad i =>
      change t.CBill α p (fun k => rpd i (u k)) (p ^ 1 * A)
      simp only [pow_one]
      exact hu.rpd i
  | hess k l =>
      change t.CBill α p _ (p ^ 2 * A)
      simp only [sq, mul_assoc]
      have hu₁ := hu.rpd l
      have hu₂ := hu₁.rpd k
      exact hu₂.sub ((hu₁.times₁ (dirCost k)).trans
        (by fgrow [hu.scale.lower]) hu₂.tame)

theorem jPhys_part (hu : t.CBill α p u A) (d : DiffSlot) :
    t.CBill α p (fun i x => (jPhys (u i) x).part d) (p ^ d.order * A) := by
  refine (hu.physSlot d).congr ?_
  refine ev_index fun i => ?_
  refine ((hu.low i).reg.cd (.of_forall one_ne_zero) 2).mono fun h => funext fun x => ?_
  exact physSlot_eq h _ _

theorem scaled_jPhys (hu : t.CBill α p u A) (hq : Scale q) (hp : p ≲ₛ q) :
    t.CBill α p (fun i x => (jPhys (u i) x).scale q⁻¹) A := by
  refine .pi hu.scale hu.tame fun ⟨d,i⟩ => ?_
  exact (((hu.jPhys_part d).rsmul (.refl (q⁻¹ ^ d.order))
    (hq.tame.inv.pow _)).trans (scaleSlot hp d) hu.tame).apply i

end Tariff.CBill

/-! ## Coefficients -/

omit [PacketAPI] in
private theorem inv_small (hp : Scale p) : p⁻¹ ≲ₛ 1 := by
  fgrow [hp.lower]

namespace D.Background

variable [Later]

theorem weight_lin (h : Background d) (hp : Scale p) :
    CStamp False 1 (fun x => weight₁ p⁻¹ (d.linField x)) 1 :=
  ((h.linField.mono_budget sharp_le).weight₁ (inv_small hp)).stamp .one .one
theorem weight_quad (h : Background d) (hp : Scale p) :
    CStamp False 1 (fun x => weight₂ p⁻¹ (d.quadField x)) 1 :=
  ((h.quadField.mono_budget sharp_le).weight₂ (inv_small hp)).stamp .one .one
theorem weight_cubic (h : Background d) (hp : Scale p) :
    CStamp False 1 (fun x => weight₃ p⁻¹ (d.cubicField x)) 1 :=
  ((h.cubicField.mono_budget sharp_le).weight₃ (inv_small hp)).stamp .one .one

end D.Background
namespace D.Form.Good

variable [Later]

theorem stamp_L (h : Good F) : Stamp False 1 F.coeffL 1 :=
  h.coeffL.stamp .one .one (.of_forall F.per_coeffL)

theorem stamp_Q (h : Good F) : Stamp False 1 F.coeffQ 1 :=
  h.coeffQ.stamp .one .one (.of_forall F.per_coeffQ)
theorem weight_L (h : Good F) (hp : Scale p) :
    Stamp False 1 (fun x => weight₁ p⁻¹ (F.coeffL x)) 1 :=
  (h.coeffL.weight₁ (inv_small hp)).stamp .one .one
    (.of_forall fun x k => congrArg _ (F.per_coeffL x k))
theorem weight_Q (h : Good F) (hp : Scale p) :
    Stamp False 1 (fun x => weight₂ p⁻¹ (F.coeffQ x)) 1 :=
  (h.coeffQ.weight₂ (inv_small hp)).stamp .one .one
    (.of_forall fun x k => congrArg _ (F.per_coeffQ x k))

end D.Form.Good

/-! ## Deployment on elementary tensors -/

section
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Stamp

variable {u : Hy (V 4 → ι → K)}

private theorem pack (hu : Stamp α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : Stamp β q g B)
    (w : BandMix α p β q γ r) :
    Stamp γ r (fun x => L (g x) (u x)) (B * A) :=
  hu.clm (hg.map ((restrictScalarsL K _ _ ℝ ℝ).comp L)) w.symm

theorem pack₁ (hu : Stamp α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : Stamp β 1 g 1) :
    Stamp α p (fun x => L (g x) (u x)) A := by
  simpa only [one_mul] using hu.pack L hg (.mul_right hu.scale .rfl)

theorem tensorPair (hu : Stamp α p u A)
    {v : Hy (V 4 → κ → K)} (hv : Stamp β q v B)
    (w : BandMix α p β q γ r) :
    Stamp γ r (fun x => pairFields K (u x) (v x)) (A * B) := by
  rw [show (fun [UIdx] => A * B) = (fun [UIdx] => B * A) from funext fun _ => mul_comm ..]
  exact hu.pack ((pairFields (I := ι) (J := κ) K).flip.restrictScalars ℝ) hv w

end Stamp

namespace CStamp

variable [Later] [BridgeAPI]

variable {u : Hy (V 4 → ι → K)}

private theorem pack (hu : CStamp α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : CStamp β q g B)
    (w : BandMix α p β q γ r) :
    CStamp γ r (fun x => L (g x) (u x)) (B * A) :=
  hu.clm (hg.map ((restrictScalarsL K _ _ ℝ ℝ).comp L)) w.symm

theorem pack₁ (hu : CStamp α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : CStamp β 1 g 1) :
    CStamp α p (fun x => L (g x) (u x)) A := by
  simpa only [one_mul] using hu.pack L hg (.mul_right hu.scale .rfl)

theorem tensorPair (hu : CStamp α p u A)
    {v : Hy (V 4 → κ → K)} (hv : CStamp β q v B)
    (w : BandMix α p β q γ r) :
    CStamp γ r (fun x => pairFields K (u x) (v x)) (A * B) := by
  rw [show (fun [UIdx] => A * B) = (fun [UIdx] => B * A) from funext fun _ => mul_comm ..]
  exact hu.pack ((pairFields (I := ι) (J := κ) K).flip.restrictScalars ℝ) hv w

end CStamp

namespace Slip

variable {u : Hy (V 4 → ι → K)}

private theorem pack (hu : Slip α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : Stamp β q g B)
    (w : BandMix α p β q γ r) :
    Slip γ r (fun x => L (g x) (u x)) (B * A) :=
  hu.clm (hg.map ((restrictScalarsL K _ _ ℝ ℝ).comp L)) w.symm

theorem pack₁ (hu : Slip α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : Stamp β 1 g 1) :
    Slip α p (fun x => L (g x) (u x)) A := by
  simpa only [one_mul] using hu.pack L hg (.mul_right hu.scale .rfl)

theorem tensorPair (hu : Slip α p u A)
    {v : Hy (V 4 → κ → K)} (hv : Stamp β q v B)
    (w : BandMix α p β q γ r) :
    Slip γ r (fun x => pairFields K (u x) (v x)) (A * B) := by
  rw [show (fun [UIdx] => A * B) = (fun [UIdx] => B * A) from funext fun _ => mul_comm ..]
  exact hu.pack ((pairFields (I := ι) (J := κ) K).flip.restrictScalars ℝ) hv w

end Slip

namespace CSlip

variable [Later] [BridgeAPI]

variable {u : Hy (V 4 → ι → K)}

private theorem pack (hu : CSlip α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : CStamp β q g B)
    (w : BandMix α p β q γ r) :
    CSlip γ r (fun x => L (g x) (u x)) (B * A) :=
  hu.clm (hg.map ((restrictScalarsL K _ _ ℝ ℝ).comp L)) w.symm

theorem pack₁ (hu : CSlip α p u A)
    (L : E →L[ℝ] (ι → K) →L[K] κ → K)
    {g : Hy (V 4 → E)} (hg : CStamp β 1 g 1) :
    CSlip α p (fun x => L (g x) (u x)) A := by
  simpa only [one_mul] using hu.pack L hg (.mul_right hu.scale .rfl)

theorem tensorPair (hu : CSlip α p u A)
    {v : Hy (V 4 → κ → K)} (hv : CStamp β q v B)
    (w : BandMix α p β q γ r) :
    CSlip γ r (fun x => pairFields K (u x) (v x)) (A * B) := by
  rw [show (fun [UIdx] => A * B) = (fun [UIdx] => B * A) from funext fun _ => mul_comm ..]
  exact hu.pack ((pairFields (I := ι) (J := κ) K).flip.restrictScalars ℝ) hv w

end CSlip

namespace Tariff.Bill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → ι → ℂ)}

private theorem pack (hu : t.Bill α p u A)
    (L : E →L[ℝ] (ι → ℂ) →L[ℂ] κ → ℂ)
    {g : Hy (V 4 → E)} (hg : Stamp β q g B)
    (w : BandMix α p β q γ r) :
    t.Bill γ r (fun i x => L (g x) (u i x)) (B * A) :=
  hu.clm (hg.map L) w.symm

theorem pack₁ (hu : t.Bill α p u A)
    (L : E →L[ℝ] (ι → ℂ) →L[ℂ] κ → ℂ)
    {g : Hy (V 4 → E)} (hg : Stamp β 1 g 1) :
    t.Bill α p (fun i x => L (g x) (u i x)) A := by
  simpa only [one_mul] using hu.pack L hg (.mul_right hu.scale .rfl)

theorem tensorPair (hu : t.Bill α p u A)
    {v : Hy (V 4 → κ → ℂ)} (hv : Stamp β q v B)
    (w : BandMix α p β q γ r) :
    t.Bill γ r (fun i x => pairFields ℂ (u i x) (v x)) (A * B) := by
  rw [show (fun [UIdx] => A * B) = (fun [UIdx] => B * A) from funext fun _ => mul_comm ..]
  exact hu.pack ((pairFields (I := ι) (J := κ) ℂ).flip.restrictScalars ℝ) hv w

end Tariff.Bill

namespace Tariff.CBill

variable {t : Tariff subpow I}

variable [Later] [BridgeAPI]

variable {u : Family (I → V 4 → ι → ℂ)}

private theorem pack (hu : t.CBill α p u A)
    (L : E →L[ℝ] (ι → ℂ) →L[ℂ] κ → ℂ)
    {g : Hy (V 4 → E)} (hg : CStamp β q g B)
    (w : BandMix α p β q γ r) :
    t.CBill γ r (fun i x => L (g x) (u i x)) (B * A) :=
  hu.clm (hg.map L) w.symm

theorem pack₁ (hu : t.CBill α p u A)
    (L : E →L[ℝ] (ι → ℂ) →L[ℂ] κ → ℂ)
    {g : Hy (V 4 → E)} (hg : CStamp β 1 g 1) :
    t.CBill α p (fun i x => L (g x) (u i x)) A := by
  simpa only [one_mul] using hu.pack L hg (.mul_right hu.scale .rfl)

theorem tensorPair (hu : t.CBill α p u A)
    {v : Hy (V 4 → κ → ℂ)} (hv : CStamp β q v B)
    (w : BandMix α p β q γ r) :
    t.CBill γ r (fun i x => pairFields ℂ (u i x) (v x)) (A * B) := by
  rw [show (fun [UIdx] => A * B) = (fun [UIdx] => B * A) from funext fun _ => mul_comm ..]
  exact hu.pack ((pairFields (I := ι) (J := κ) ℂ).flip.restrictScalars ℝ) hv w

end Tariff.CBill

end
omit [PacketAPI] in
private theorem Stamp.squareCost
    {u v : Hy (V 4 → Ten K)}
    (hu : Stamp α p u A) (hq : Scale q)
    (he : Ev (∀ x, q ^ 2 • u x = v x)) :
    Stamp α p v (A * q ^ 2) := by
  rw [show (fun [UIdx] => A * q ^ 2) = (fun [UIdx] => q ^ 2 * A) from funext fun _ => mul_comm ..]
  exact (hu.rsmul .rfl (hq.tame.pow 2)).congr
    (he.mono fun h => funext h)
omit [PacketAPI] in
private theorem CStamp.squareCost
    {u v : Hy (V 4 → Ten K)}
    (hu : CStamp α p u A) (hq : Scale q)
    (he : Ev (∀ x, q ^ 2 • u x = v x)) :
    CStamp α p v (A * q ^ 2) := by
  rw [show (fun [UIdx] => A * q ^ 2) = (fun [UIdx] => q ^ 2 * A) from funext fun _ => mul_comm ..]
  exact (hu.rsmul .rfl (hq.tame.pow 2)).congr
    (he.mono fun h => funext h)
omit [PacketAPI] in
private theorem Slip.squareCost
    {u v : Hy (V 4 → Ten K)}
    (hu : Slip α p u A) (hq : Scale q)
    (he : Ev (∀ x, q ^ 2 • u x = v x)) :
    Slip α p v (A * q ^ 2) := by
  rw [show (fun [UIdx] => A * q ^ 2) = (fun [UIdx] => q ^ 2 * A) from funext fun _ => mul_comm ..]
  exact (hu.rsmul .rfl (hq.tame.pow 2)).congr
    (he.mono fun h => funext h)
omit [PacketAPI] in
private theorem CSlip.squareCost
    {u v : Hy (V 4 → Ten K)}
    (hu : CSlip α p u A) (hq : Scale q)
    (he : Ev (∀ x, q ^ 2 • u x = v x)) :
    CSlip α p v (A * q ^ 2) := by
  rw [show (fun [UIdx] => A * q ^ 2) = (fun [UIdx] => q ^ 2 * A) from funext fun _ => mul_comm ..]
  exact (hu.rsmul .rfl (hq.tame.pow 2)).congr
    (he.mono fun h => funext h)
omit [Testable I] in
omit [PacketAPI] in
private theorem Tariff.Bill.squareCost
    {t : Tariff subpow I} {u v : Family (I → V 4 → Ten ℂ)}
    (hu : t.Bill α p u A) (hq : Scale q)
    (he : Ev (∀ i x, q ^ 2 • u i x = v i x)) :
    t.Bill α p v (A * q ^ 2) := by
  rw [show (fun [UIdx] => A * q ^ 2) = (fun [UIdx] => q ^ 2 * A) from funext fun _ => mul_comm ..]
  exact (hu.rsmul .rfl (hq.tame.pow 2)).congr
    (he.mono fun h => funext fun i => funext (h i))
omit [Testable I] in
omit [PacketAPI] in
private theorem Tariff.CBill.squareCost
    {t : Tariff subpow I} {u v : Family (I → V 4 → Ten ℂ)}
    (hu : t.CBill α p u A) (hq : Scale q)
    (he : Ev (∀ i x, q ^ 2 • u i x = v i x)) :
    t.CBill α p v (A * q ^ 2) := by
  rw [show (fun [UIdx] => A * q ^ 2) = (fun [UIdx] => q ^ 2 * A) from funext fun _ => mul_comm ..]
  exact (hu.rsmul .rfl (hq.tame.pow 2)).congr
    (he.mono fun h => funext fun i => funext (h i))

/-! ## Deterministic and single-random-input raw vertex prices -/

variable [Later]

namespace Stamp

variable {u : Hy (V 4 → Ten K)}

variable {v : Hy (V 4 → Ten K)}

theorem formLhs (hu : Stamp α p u A) (hf : Form.Good F) :
    Stamp α p (F.lhs u) (A * p ^ 2) := by
  have hx := (hu.scaled_jham hu.scale .rfl).pack₁ (tensor₁ K) (hf.weight_L hu.scale)
  refine hx.squareCost hu.scale (hu.scale.tame.nz.mono fun hp x => ?_)
  rw [Form.lhs_apply]
  exact tensor₁_weight hp _ _

theorem formQuadOp (hu : Stamp α p u A) (hv : Stamp β q v B)
    (hf : Form.Good F) (hm : BandMix α p β q γ r) :
    Stamp γ r (F.quadOp u v) (A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := (hu.scaled_jham hp (p_le_max hu.scale)).tensorPair
    (hv.scaled_jham hp (q_le_max hv.scale)) hm
  refine (hx.pack₁ (tensor₂ K) (hf.weight_Q hp)).squareCost hp
    (hp.tame.nz.mono fun hp x => ?_)
  rw [Form.quadOp_apply]
  exact tensor₂_weight hp (F.coeffQ_graded x) _ _

end Stamp

namespace CStamp

variable {u : Hy (V 4 → Ten K)}

variable [BridgeAPI] {v w : Hy (V 4 → Ten K)}

protected theorem lhs (hu : CStamp α p u A) (hd : Background d) :
    CStamp α p (lhs d u) (A * p ^ 2) := by
  have hx := (hu.scaled_jPhys hu.scale .rfl).pack₁ (tensor₁ K) (hd.weight_lin hu.scale)
  refine hx.squareCost hu.scale (hu.scale.tame.nz.mono fun hp x => ?_)
  rw [lhs_field]
  exact tensor₁_weight hp _ _

protected theorem quadOp (hu : CStamp α p u A) (hv : CStamp β q v B)
    (hd : Background d) (hm : BandMix α p β q γ r) :
    CStamp γ r (quadOp d u v) (A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := (hu.scaled_jPhys hp (p_le_max hu.scale)).tensorPair
    (hv.scaled_jPhys hp (q_le_max hv.scale)) hm
  refine (hx.pack₁ (tensor₂ K) (hd.weight_quad hp)).squareCost hp
    (hp.tame.nz.mono fun hp x => ?_)
  rw [quadOp_field]
  exact tensor₂_weight hp (d.quadField_graded x) _ _

protected theorem cubicOp (hu : CStamp α p u A) (hv : CStamp β q v B)
    (hw : CStamp γ r w C) (hd : Background d)
    (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s') :
    CStamp δ' s' (cubicOp d u v w) (A * B * C * (max (max p q) r) ^ 2) := by
  have h := max_scale hu.scale hv.scale
  have hp := max_scale h hw.scale
  have hx := ((hu.scaled_jPhys hp ((p_le_max hu.scale).trans (p_le_max h))).tensorPair
    (hv.scaled_jPhys hp ((q_le_max hv.scale).trans (p_le_max h))) hm).tensorPair
      (hw.scaled_jPhys hp (q_le_max hw.scale)) hm'
  refine (hx.pack₁ (tensor₃ K) (hd.weight_cubic hp)).squareCost hp
    (hp.tame.nz.mono fun hp x => ?_)
  rw [cubicOp_field]
  exact tensor₃_weight hp (d.cubicField_graded x) _ _ _

end CStamp

namespace Slip

variable {u : Hy (V 4 → Ten K)}

variable [SliceFeeAPI] {v : Hy (V 4 → Ten K)}

theorem formLhs (hu : Slip α p u A) (hf : Form.Good F) :
    Slip α p (F.lhs u) (A * p ^ 2) := by
  have hx := (hu.scaled_jham hu.scale .rfl).pack₁ (tensor₁ K) (hf.weight_L hu.scale)
  refine hx.squareCost hu.scale (hu.scale.tame.nz.mono fun hp x => ?_)
  rw [Form.lhs_apply]
  exact tensor₁_weight hp _ _

theorem formQuadOp (hu : Slip α p u A) (hv : Stamp β q v B)
    (hf : Form.Good F) (hm : BandMix α p β q γ r) :
    Slip γ r (F.quadOp u v) (A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := (hu.scaled_jham hp (p_le_max hu.scale)).tensorPair
    (hv.scaled_jham hp (q_le_max hv.scale)) hm
  refine (hx.pack₁ (tensor₂ K) (hf.weight_Q hp)).squareCost hp
    (hp.tame.nz.mono fun hp x => ?_)
  rw [Form.quadOp_apply]
  exact tensor₂_weight hp (F.coeffQ_graded x) _ _

end Slip

namespace CSlip

variable {u : Hy (V 4 → Ten K)}

variable [BridgeAPI] [SliceFeeAPI] {v w : Hy (V 4 → Ten K)}

protected theorem lhs (hu : CSlip α p u A) (hd : Background d) :
    CSlip α p (lhs d u) (A * p ^ 2) := by
  have hx := (hu.scaled_jPhys hu.scale .rfl).pack₁ (tensor₁ K) (hd.weight_lin hu.scale)
  refine hx.squareCost hu.scale (hu.scale.tame.nz.mono fun hp x => ?_)
  rw [lhs_field]
  exact tensor₁_weight hp _ _

protected theorem quadOp (hu : CSlip α p u A) (hv : CStamp β q v B)
    (hd : Background d) (hm : BandMix α p β q γ r) :
    CSlip γ r (quadOp d u v) (A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := (hu.scaled_jPhys hp (p_le_max hu.scale)).tensorPair
    (hv.scaled_jPhys hp (q_le_max hv.scale)) hm
  refine (hx.pack₁ (tensor₂ K) (hd.weight_quad hp)).squareCost hp
    (hp.tame.nz.mono fun hp x => ?_)
  rw [quadOp_field]
  exact tensor₂_weight hp (d.quadField_graded x) _ _

protected theorem cubicOp (hu : CSlip α p u A) (hv : CStamp β q v B)
    (hw : CStamp γ r w C) (hd : Background d)
    (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s') :
    CSlip δ' s' (cubicOp d u v w) (A * B * C * (max (max p q) r) ^ 2) := by
  have h := max_scale hu.scale hv.scale
  have hp := max_scale h hw.scale
  have hx := ((hu.scaled_jPhys hp ((p_le_max hu.scale).trans (p_le_max h))).tensorPair
    (hv.scaled_jPhys hp ((q_le_max hv.scale).trans (p_le_max h))) hm).tensorPair
      (hw.scaled_jPhys hp (q_le_max hw.scale)) hm'
  refine (hx.pack₁ (tensor₃ K) (hd.weight_cubic hp)).squareCost hp
    (hp.tame.nz.mono fun hp x => ?_)
  rw [cubicOp_field]
  exact tensor₃_weight hp (d.cubicField_graded x) _ _ _

end CSlip

namespace Tariff.Bill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}

variable [SliceFeeAPI] {v : Hy (V 4 → Ten ℂ)}

theorem formLhs (hu : t.Bill α p u A) (hf : Form.Good F) :
    t.Bill α p (fun i => F.lhs (u i)) (A * p ^ 2) := by
  have hx := (hu.scaled_jham hu.scale .rfl).pack₁ (tensor₁ ℂ) (hf.weight_L hu.scale)
  refine hx.squareCost hu.scale (hu.scale.tame.nz.mono fun hp i x => ?_)
  rw [Form.lhs_apply]
  exact tensor₁_weight hp _ _

theorem formQuadOp (hu : t.Bill α p u A) (hv : Stamp β q v B)
    (hf : Form.Good F) (hm : BandMix α p β q γ r) :
    t.Bill γ r (fun i => F.quadOp (u i) v) (A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := (hu.scaled_jham hp (p_le_max hu.scale)).tensorPair
    (hv.scaled_jham hp (q_le_max hv.scale)) hm
  refine (hx.pack₁ (tensor₂ ℂ) (hf.weight_Q hp)).squareCost hp
    (hp.tame.nz.mono fun hp i x => ?_)
  rw [Form.quadOp_apply]
  exact tensor₂_weight hp (F.coeffQ_graded x) _ _

end Tariff.Bill

namespace Tariff.CBill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}

variable [BridgeAPI] [SliceFeeAPI] {v w : Hy (V 4 → Ten ℂ)}

protected theorem lhs (hu : t.CBill α p u A) (hd : Background d) :
    t.CBill α p (fun i => lhs d (u i)) (A * p ^ 2) := by
  have hx := (hu.scaled_jPhys hu.scale .rfl).pack₁ (tensor₁ ℂ) (hd.weight_lin hu.scale)
  refine hx.squareCost hu.scale (hu.scale.tame.nz.mono fun hp i x => ?_)
  rw [lhs_field]
  exact tensor₁_weight hp _ _

protected theorem quadOp (hu : t.CBill α p u A) (hv : CStamp β q v B)
    (hd : Background d) (hm : BandMix α p β q γ r) :
    t.CBill γ r (fun i => quadOp d (u i) v) (A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := (hu.scaled_jPhys hp (p_le_max hu.scale)).tensorPair
    (hv.scaled_jPhys hp (q_le_max hv.scale)) hm
  refine (hx.pack₁ (tensor₂ ℂ) (hd.weight_quad hp)).squareCost hp
    (hp.tame.nz.mono fun hp i x => ?_)
  rw [quadOp_field]
  exact tensor₂_weight hp (d.quadField_graded x) _ _

protected theorem cubicOp (hu : t.CBill α p u A) (hv : CStamp β q v B)
    (hw : CStamp γ r w C) (hd : Background d)
    (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s') :
    t.CBill δ' s' (fun i => cubicOp d (u i) v w) (A * B * C * (max (max p q) r) ^ 2) := by
  have h := max_scale hu.scale hv.scale
  have hp := max_scale h hw.scale
  have hx := ((hu.scaled_jPhys hp ((p_le_max hu.scale).trans (p_le_max h))).tensorPair
    (hv.scaled_jPhys hp ((q_le_max hv.scale).trans (p_le_max h))) hm).tensorPair
      (hw.scaled_jPhys hp (q_le_max hw.scale)) hm'
  refine (hx.pack₁ (tensor₃ ℂ) (hd.weight_cubic hp)).squareCost hp
    (hp.tame.nz.mono fun hp i x => ?_)
  rw [cubicOp_field]
  exact tensor₃_weight hp (d.cubicField_graded x) _ _ _

end Tariff.CBill

/-! ## Linear equation cutoff commutator -/

section

variable {η : Hy (V 4 → ℝ)}

omit [Later] in
private theorem pdOne (h : Stamp β 1 η 1) (i : Ix) : Stamp β 1 (pd i η) 1 := by
  simpa only [one_mul] using h.pd i

namespace Stamp

variable {u : Hy (V 4 → Ten K)}

omit [Later] in
protected theorem crossSlot (hu : Stamp α p u A) (hc : Stamp β 1 η 1) (i : DiffSlot) :
    Stamp α p (fun x => (jham 1 (fun y => η y • u y) x -
      η x • jham 1 u x).part i) (p * A) := by
  have h : Stamp α p (crossSlot η u i) (p * A) := by
    have hv := hu.trans (show A ≲ₛ p * A by fgrow [hu.scale.lower]) (hu.scale.tame.mul hu.tame)
    cases i with
    | val => exact Stamp.zero hv.scale hv.tame
    | grad i => exact hv.times₁ (pdOne hc i)
    | hess i j =>
        exact ((hv.times₁ (pdOne (pdOne hc j) i)).add ((hu.pd i).times₁ (pdOne hc j))).add
          ((hu.pd j).times₁ (pdOne hc i))
  refine h.congr ?_
  exact ((hc.low.reg.cd 2).and (hu.low.reg.cd 2)).mono fun h =>
    funext fun _ => crossSlot_eq h.1 h.2 _ _

theorem formLhs_times (hu : Stamp α p u A) (hf : Form.Good F) (hc : Stamp β 1 η 1) :
    Stamp α p (fun x => F.lhs (fun y => η y • u y) x -
      η x • F.lhs u x) (p * A) := by
  simp only [Form.lhs_smul_sub]
  refine pack₁ ?_ (tensor₁ K) hf.stamp_L
  exact .pi hu.scale (hu.scale.tame.mul hu.tame) fun ⟨d,i⟩ => (hu.crossSlot hc d).apply i

end Stamp

namespace Slip

variable {u : Hy (V 4 → Ten K)}

variable [SliceFeeAPI]

omit [Later] in
protected theorem crossSlot (hu : Slip α p u A) (hc : Stamp β 1 η 1) (i : DiffSlot) :
    Slip α p (fun x => (jham 1 (fun y => η y • u y) x -
      η x • jham 1 u x).part i) (p * A) := by
  have h : Slip α p (crossSlot η u i) (p * A) := by
    have hv := hu.trans (show A ≲ₛ p * A by fgrow [hu.scale.lower]) (hu.scale.tame.mul hu.tame)
    cases i with
    | val => exact Slip.zero hv.scale hv.tame
    | grad i => exact hv.times₁ (pdOne hc i)
    | hess i j =>
        exact ((hv.times₁ (pdOne (pdOne hc j) i)).add ((hu.pd i).times₁ (pdOne hc j))).add
          ((hu.pd j).times₁ (pdOne hc i))
  refine h.congr ?_
  exact ((hc.low.reg.cd 2).and (hu.low.reg.cd 2)).mono fun h =>
    funext fun _ => crossSlot_eq h.1 h.2 _ _

theorem formLhs_times (hu : Slip α p u A) (hf : Form.Good F) (hc : Stamp β 1 η 1) :
    Slip α p (fun x => F.lhs (fun y => η y • u y) x -
      η x • F.lhs u x) (p * A) := by
  simp only [Form.lhs_smul_sub]
  refine pack₁ ?_ (tensor₁ K) hf.stamp_L
  exact .pi hu.scale (hu.scale.tame.mul hu.tame) fun ⟨d,i⟩ => (hu.crossSlot hc d).apply i

end Slip

namespace Tariff.Bill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}

variable [SliceFeeAPI]

omit [Later] in
protected theorem crossSlot (hu : t.Bill α p u A) (hc : Stamp β 1 η 1) (s : DiffSlot) :
    t.Bill α p (fun i x => (jham 1 (fun y => η y • u i y) x -
      η x • jham 1 (u i) x).part s) (p * A) := by
  have h : t.Bill α p (fun i => crossSlot η (u i) s) (p * A) := by
    have hv := hu.trans (show A ≲ₛ p * A by fgrow [hu.scale.lower]) (hu.scale.tame.mul hu.tame)
    cases s with
    | val => exact Tariff.Bill.zero hv.scale hv.tame
    | grad i => exact hv.times₁ (pdOne hc i)
    | hess i j =>
        exact ((hv.times₁ (pdOne (pdOne hc j) i)).add ((hu.pd i).times₁ (pdOne hc j))).add
          ((hu.pd j).times₁ (pdOne hc i))
  refine h.congr (ev_index fun i => ?_)
  exact ((hc.low.reg.cd 2).and ((hu.low i).reg.cd 2)).mono fun h =>
    funext fun _ => crossSlot_eq h.1 h.2 _ _

theorem formLhs_times (hu : t.Bill α p u A) (hf : Form.Good F) (hc : Stamp β 1 η 1) :
    t.Bill α p (fun i x => F.lhs (fun y => η y • u i y) x -
      η x • F.lhs (u i) x) (p * A) := by
  simp only [Form.lhs_smul_sub]
  refine pack₁ ?_ (tensor₁ ℂ) hf.stamp_L
  exact .pi hu.scale (hu.scale.tame.mul hu.tame) fun ⟨d,i⟩ => (hu.crossSlot hc d).apply i

end Tariff.Bill

end

/-! ## Pull/push commutators -/

namespace Film.Regular
omit [Freq] [Later] [PacketAPI]

variable {a : Film} (b : Core) {η : V 4 → ℝ} {u : V 4 → Ten K}

theorem lhs_pull_sub (h : a.Regular) (hn : Nest η a.cut) (hu : IsCd 2 u) :
    (a.form b).lhs ((a.withCut η).pull u) - (a.withCut η).pull (lhs b u) =
      fun x => (a.form b).lhs (fun y => wrapFun η y • a.pull u y) x -
        wrapFun η x • (a.form b).lhs (a.pull u) x := by
  rw [pull_withCut hn u, ← h.lhs_pull_inner b hn hu]; rfl

theorem lhs_push_sub (h : a.Regular) (hn : Nest η a.cut) (hc : ContDiff ℝ 2 η)
    (hp : TPer u) (hu : ContDiff ℝ 2 u) :
    lhs b ((a.withCut η).push u) - (a.withCut η).push ((a.form b).lhs u) =
      a.push (fun x => (a.form b).lhs (fun y => wrapFun η y • u y) x -
        wrapFun η x • (a.form b).lhs u x) := by
  rw [h.lhs_push_inner b hn hc hp hu, push_withCut hn h.short, ← map_sub]; rfl

end Film.Regular

variable {a : Hy Film} {η : Hy (V 4 → ℝ)}

theorem Screen.stamp {ν : Hy ℝ} (hc : Screen ν η) :
    Stamp False 1 (wrapFun η) 1 :=
  (hc.nice.wrap hc.short).stamp .one .one (.of_forall (tPer_wrapFun _))

variable [BridgeAPI]

namespace Stamp

variable {u : Hy (V 4 → Ten K)}

theorem lhs_push (hu : Stamp α p u A) (ha : Film.Good a)
    (hf : Form.Good (a.form d)) (hc : Screen a.rate η)
    (hn : Ev (Nest η a.cut)) :
    CStamp α p (lhs d ((a.withCut η).push u) -
      (a.withCut η).push ((a.form d).lhs u)) (p * A) := by
  refine (ha.push_stamp (hu.formLhs_times hf hc.stamp)).congr ?_
  filter_upwards [ha.regular, hn, hc.cd 2, hu.low.reg.per, hu.low.reg.cd 2] with _ h hn hc hp hu
  exact (h.lhs_push_sub d hn hc hp hu).symm

end Stamp

namespace CStamp

variable {u : Hy (V 4 → Ten K)}

theorem lhs_pull (hu : CStamp α p u A) (ha : Film.Good a)
    (hf : Form.Good (a.form d)) (hc : Screen a.rate η)
    (hn : Ev (Nest η a.cut)) :
    Stamp α p ((a.form d).lhs ((a.withCut η).pull u) -
      (a.withCut η).pull (lhs d u)) (p * A) := by
  refine ((ha.pull_stamp hu).formLhs_times hf hc.stamp).congr ?_
  filter_upwards [ha.regular, hn, hu.low.reg.cd (.of_forall one_ne_zero) 2] with _ h hn hu
  exact (h.lhs_pull_sub d hn hu).symm

end CStamp

namespace Slip

variable {u : Hy (V 4 → Ten K)}

theorem lhs_push [SliceFeeAPI] (hu : Slip α p u A) (ha : Film.Good a)
    (hl : Ev a.Level) (hf : Form.Good (a.form d)) (hc : Screen a.rate η)
    (hn : Ev (Nest η a.cut)) :
    CSlip α p (lhs d ((a.withCut η).push u) -
      (a.withCut η).push ((a.form d).lhs u)) (p * A) := by
  refine (ha.push_slip hl (hu.formLhs_times hf hc.stamp)).congr ?_
  filter_upwards [ha.regular, hn, hc.cd 2, hu.low.reg.per, hu.low.reg.cd 2] with _ h hn hc hp hu
  exact (h.lhs_push_sub d hn hc hp hu).symm

end Slip

namespace CSlip

variable {u : Hy (V 4 → Ten K)}

theorem lhs_pull [SliceFeeAPI] (hu : CSlip α p u A) (ha : Film.Good a)
    (hl : Ev a.Level) (hf : Form.Good (a.form d)) (hc : Screen a.rate η)
    (hn : Ev (Nest η a.cut)) :
    Slip α p ((a.form d).lhs ((a.withCut η).pull u) -
      (a.withCut η).pull (lhs d u)) (p * A) := by
  refine ((ha.pull_slip hl hu).formLhs_times hf hc.stamp).congr ?_
  filter_upwards [ha.regular, hn, hu.low.reg.cd (.of_forall one_ne_zero) 2] with _ h hn hu
  exact (h.lhs_pull_sub d hn hu).symm

end CSlip

namespace Tariff.Bill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}

theorem lhs_push [SliceFeeAPI] (hu : t.Bill α p u A) (ha : Film.Good a)
    (hl : Ev a.Level) (hf : Form.Good (a.form d)) (hc : Screen a.rate η)
    (hn : Ev (Nest η a.cut)) :
    t.CBill α p (fun i => lhs d ((a.withCut η).push (u i)) -
      (a.withCut η).push ((a.form d).lhs (u i))) (p * A) := by
  refine (ha.push_bill hl (hu.formLhs_times hf hc.stamp)).congr (ev_index fun i => ?_)
  filter_upwards [ha.regular, hn, hc.cd 2, (hu.low i).reg.per, (hu.low i).reg.cd 2] with _ h hn hc hp hu
  exact (h.lhs_push_sub d hn hc hp hu).symm

end Tariff.Bill

namespace Tariff.CBill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}

theorem lhs_pull [SliceFeeAPI] (hu : t.CBill α p u A) (ha : Film.Good a)
    (hl : Ev a.Level) (hf : Form.Good (a.form d)) (hc : Screen a.rate η)
    (hn : Ev (Nest η a.cut)) :
    t.Bill α p (fun i => (a.form d).lhs ((a.withCut η).pull (u i)) -
      (a.withCut η).pull (lhs d (u i))) (p * A) := by
  refine ((ha.pull_bill hl hu).formLhs_times hf hc.stamp).congr (ev_index fun i => ?_)
  filter_upwards [ha.regular, hn, (hu.low i).reg.cd (.of_forall one_ne_zero) 2] with _ h hn hu
  exact (h.lhs_pull_sub d hn hu).symm

end Tariff.CBill

/-! ## Paired-random-input prices -/

namespace Tariff.Pairs

variable [ExchangeAPI] {J S : Hy Type} [Testable J] [Testable S]
variable {t : Tariff subpow I} {t₂ : Tariff subpow J} {t₃ : Tariff subpow S}
variable {ℓ : Family (S → I)} {r' : Family (S → J)} {L : Hy ℝ}
variable {u : Family (I → V 4 → Ten ℂ)} {v : Family (J → V 4 → Ten ℂ)}

private def tensorLM (ι κ : Type) [Fintype ι] [Fintype κ] :
    (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] ι × κ → ℂ :=
  LinearMap.toContinuousLinearMap.symm.toLinearMap.comp (pairFields ℂ).toLinearMap

omit [BridgeAPI] in
theorem formQuadOp [SliceFeeAPI]
    (h : Pairs p q r t t₂ t₃ ℓ r' L) (w : BandMix α p β q γ r)
    (hf : Form.Good F) (hu : t.Bill α p u A) (hv : t₂.Bill β q v B) :
    t₃.Bill γ r (fun k => F.quadOp (u (ℓ k)) (v (r' k)))
      (L * A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := h.bill w (hu.scaled_jham hp (p_le_max hu.scale))
    (hv.scaled_jham hp (q_le_max hv.scale)) (tensorLM _ _)
  refine (hx.pack₁ (tensor₂ ℂ) (hf.weight_Q hp)).squareCost hp
    (hp.tame.nz.mono fun hp k x => ?_)
  rw [Form.quadOp_apply]
  exact tensor₂_weight hp (F.coeffQ_graded x) _ _

protected theorem quadOp [SliceFeeAPI]
    (h : Pairs p q r t t₂ t₃ ℓ r' L) (w : BandMix α p β q γ r)
    (hd : Background d) (hu : t.CBill α p u A) (hv : t₂.CBill β q v B) :
    t₃.CBill γ r (fun k => quadOp d (u (ℓ k)) (v (r' k)))
      (L * A * B * (max p q) ^ 2) := by
  have hp := max_scale hu.scale hv.scale
  have hx := h.cbill w (hu.scaled_jPhys hp (p_le_max hu.scale))
    (hv.scaled_jPhys hp (q_le_max hv.scale)) (tensorLM _ _)
  refine (hx.pack₁ (tensor₂ ℂ) (hd.weight_quad hp)).squareCost hp
    (hp.tame.nz.mono fun hp k x => ?_)
  rw [quadOp_field]
  exact tensor₂_weight hp (d.quadField_graded x) _ _

variable {J' S' : Hy Type} [Testable J'] [Testable S']
variable {t₄ : Tariff subpow J'} {t₅ : Tariff subpow S'}
variable {a' : Family (S' → S)} {b : Family (S' → J')} {M : Hy ℝ}

protected theorem cubicOp [SliceFeeAPI]
    {w : Family (J' → V 4 → Ten ℂ)}
    (h : Pairs p q s t t₂ t₃ ℓ r' L) (k : Pairs s r s' t₃ t₄ t₅ a' b M)
    (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s')
    (hd : Background d) (hu : t.CBill α p u A)
    (hv : t₂.CBill β q v B) (hw : t₄.CBill γ r w C) :
    t₅.CBill δ' s' (fun i => cubicOp d (u (ℓ (a' i))) (v (r' (a' i))) (w (b i)))
      (M * (L * A * B) * C * (max (max p q) r) ^ 2) := by
  have hs := max_scale hu.scale hv.scale
  have hp := max_scale hs hw.scale
  have hx := h.cbill hm (hu.scaled_jPhys hp ((p_le_max hu.scale).trans (p_le_max hs)))
    (hv.scaled_jPhys hp ((q_le_max hv.scale).trans (p_le_max hs))) (tensorLM _ _)
  have hy := k.cbill hm' hx (hw.scaled_jPhys hp (q_le_max hw.scale)) (tensorLM _ _)
  refine (hy.pack₁ (tensor₃ ℂ) (hd.weight_cubic hp)).squareCost hp
    (hp.tame.nz.mono fun hp i x => ?_)
  rw [cubicOp_field]
  exact tensor₃_weight hp (d.cubicField_graded x) _ _ _

end Tariff.Pairs
end

/-!
# LP prices for vertices

First-order loss for commuting the physical second-order equation
across LP. Price measured at the **output** frequency—even though
the input can have much higher frequencies. The proof slides all
derivatives to the outside (or onto low-frequency coefficients);
it does not require an extra frequency cutoff.

We work first on tori with a good `Form`. There are two steps:

* commute L through bare LP, cost via slot expansion and
  `lpComm_pds` (differentiating [multiplier,LP] on undifferentiated
  input).
* commute through `ζ LP θ` (two masks), via
  `ζ [θ L, LP] + [L, ζθ] LP - L ζ [θ, LP]`.
  This avoids having any differentiated input in the mask terms.

Then we use the identity with the marked commutator on each spot.
We supply also exact identities for classical inputs.
-/

open Ultra Micro Render EAlg D Cyl Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {K : Type} [RCLike K]

/-! ## Slot expansion -/

namespace D

private def slotK (K : Type) [RCLike K] (a : DiffSlot) :
    C1 →ₗ[ℝ] Ten K →L[K] Ten K where
  toFun c := ((c.slot a).map RCLike.ofReal).mulVecLin.toContinuousLinearMap
  map_add' := by
    intro c d
    rw [show (c+d).slot a = c.slot a + d.slot a from rfl, Matrix.map_add _ RCLike.ofReal_add]
    exact ContinuousLinearMap.ext fun v =>
      add_mulVec ((c.slot a).map RCLike.ofReal) ((d.slot a).map RCLike.ofReal) v
  map_smul' r c := by
    have eq : ((r • c).slot a).map RCLike.ofReal =
        r • (c.slot a).map (RCLike.ofReal (K := K)) := by
      ext i j
      change (RCLike.ofReal (r * _) : K) = r • RCLike.ofReal _
      rw [RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul]
      rfl
    rw [eq]
    exact ContinuousLinearMap.ext fun v => smul_mulVec r ((c.slot a).map RCLike.ofReal) v

def slotCoeff (K : Type) [RCLike K] (a : DiffSlot) :
    C1 →L[ℝ] Ten K →L[K] Ten K :=
  (slotK K a).toContinuousLinearMap

theorem slotCoeff_apply (a : DiffSlot) (c : C1) (v : Ten K) :
    slotCoeff K a c v = (c.slot a).map RCLike.ofReal *ᵥ v := by
  change (slotK K a) c v = _
  rfl

namespace Form

variable (F : Form) {p : ℝ} {u : V 4 → Ten K}

theorem lhs_slots (hu : ContDiff ℝ 2 u) :
    F.lhs u =
      ∑ a : DiffSlot, fun x => slotCoeff K a (F.coeffL x) (pds a.list u x) := by
  funext x
  rw [lhs_apply, act₁_slots, Finset.sum_apply]
  simp only [jham_eq _ hu.contDiffAt, one_pow, one_smul, slotCoeff_apply]

theorem lhs_tLP (hp : 0 < p) (hp' : TPer u) (hu : ContDiff ℝ 2 u) :
    F.lhs (tLP p u) - tLP p (F.lhs u) =
      ∑ a : DiffSlot, lpComm p (fun x => slotCoeff K a (F.coeffL x)) (pds a.list u) := by
  rw [lhs_slots _ ((contDiff_tLP hp u).of_le (by decide)), lhs_slots _ hu, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pds_tLP hp hp' _ (hu.of_le (by exact_mod_cast a.order_le))]
  exact Eq.refl _

end Form
end D

/-! ## Marked commutator -/

section
variable {X U : Type} [AddCommGroup U] [Module ℝ U]

@[expose] def tint (a : X → ℝ) (u : X → U) : X → U := fun x => a x • u x

theorem tint_sub (a : X → ℝ) (u v : X → U) :
    tint a (u - v) = tint a u - tint a v := funext fun x => smul_sub _ (u x) (v x)

theorem tint_tint (a b : X → ℝ) (u : X → U) :
    tint a (tint b u) = tint (a * b) u := funext fun x => (mul_smul (a x) (b x) (u x)).symm

end

namespace D.Form

variable {F : Form} {η : V 4 → ℝ}

theorem lhs_sub (F : Form) (u v : V 4 → Ten K) : F.lhs (u - v) = F.lhs u - F.lhs v :=
  map_sub (F.lhsL ℝ) u v

/-- `[L, ζ LP θ]`. -/
@[expose] def marks (F : Form) (p : ℝ) (ζ θ : V 4 → ℝ) (u : V 4 → Ten K) : V 4 → Ten K :=
  F.lhs (tint ζ (tLP p (tint θ u))) - tint ζ (tLP p (tint θ (F.lhs u)))

theorem marks_split (hn : Nest η F.cut) (p : ℝ) (ζ : V 4 → ℝ) (u : V 4 → Ten K) :
    let θ := wrapFun η
    let H := F.withCut η
    let v := tLP p u
    F.marks p ζ θ u =
      tint ζ (H.lhs v - tLP p (H.lhs u)) +
      (F.lhs (tint (ζ * θ) v) - tint (ζ * θ) (F.lhs v)) -
      F.lhs (tint ζ (tint θ v - tLP p (tint θ u))) := by
  have he : ∀ w : V 4 → Ten K, (F.withCut η).lhs w = tint (wrapFun η) (F.lhs w) :=
    fun w => funext (lhs_withCut hn w)
  simp only [marks, he, tint_sub, tint_tint, lhs_sub]
  abel

end D.Form

/-! ## Transfer -/

namespace Film.Regular

variable {a : Film} {ζ θ : V 4 → ℝ}

theorem marked_comm (ha : Regular a) (d : Core)
    (hz : Nest ζ a.cut) (ht : Nest θ a.cut) (hc : ContDiff ℝ 2 ζ)
    {p : ℝ} (hp : 0 < p) {f : V 4 → Ten K} (hf : IsCd 2 f) :
    lhs d ((a.withCut ζ).push (tLP p ((a.withCut θ).pull f))) -
      (a.withCut ζ).push (tLP p ((a.withCut θ).pull (lhs d f))) =
    a.push ((a.form d).marks p (wrapFun ζ) (wrapFun θ) (a.pull f)) := by
  rw [ha.lhs_push_inner d hz hc (per_tLP _ _) ((contDiff_tLP hp _).of_le (by decide)),
    push_withCut hz ha.short, ← ha.lhs_pull_inner d ht hf, pull_withCut ht,
    Form.marks, map_sub]
  exact Eq.refl _

end Film.Regular

namespace D

open Filter Topology

variable {d : Core}

theorem lhs_germ {f g : V 4 → Ten K} {x : V 4}
    (h : f =ᶠ[𝓝 x] g) : lhs d f x = lhs d g x := by
  rw [lhs_apply, lhs_apply, jPhys_congr h]

theorem lhs_patchSum_sub {η μ : V 4 → ℝ} (ha : Annular η) (hb : Annular μ)
    {u v w : ℤ → V 4 → Ten K}
    (hw : ∀ j, lhs d (patch j η (u j)) - patch j η (v j) = patch j μ (w j)) :
    lhs d (patchSum η u) - patchSum η v = patchSum μ w := by
  funext x
  rw [Pi.sub_apply]
  by_cases hx : x = 0
  · rw [hx, lhs_origin, patchSum_at_zero ha, patchSum_at_zero hb, sub_zero]
  obtain ⟨c,hn,hc,hz⟩ := tile_nhds hx
  obtain ⟨s,hs⟩ := ha.overlaps hc hz
  obtain ⟨t,ht⟩ := hb.overlaps hc hz
  have he (z : ℤ → V 4 → Ten K) :
      patchSum η z =ᶠ[𝓝 x] ∑ j ∈ s ∪ t, patch j η (z j) :=
    (eventually_mem_set.mpr hn).mono fun y hy => by
      rw [Finset.sum_apply]
      exact patchSum_eq ha _ fun j h => Finset.mem_union_left _ (hs j y hy h)
  rw [lhs_germ (he u), (he v).eq_of_nhds]
  change lhsL ℝ d _ x - _ = _
  rw [map_sum, ← Pi.sub_apply, ← Finset.sum_sub_distrib]
  have hg (f : V 4 → Ten K) : lhsL ℝ d f = lhs d f := rfl
  simp only [hg, hw, Finset.sum_apply]
  exact (patchSum_eq hb _ (fun j h => Finset.mem_union_right _ (ht j x (mem_of_mem_nhds hn) h))).symm

end D

theorem Film.shell_regular (j : ℤ) {η : V 4 → ℝ} (h : Mask η) : Regular (shell j η) where
  nz := one_ne_zero
  short := h.short
  left := dy_neg_dy _
  right := dy_dy_neg _
  cd := contDiff_dy _
  inv := contDiff_dy _
  away {y} hy := by
    intro he
    apply (h.region hy).1
    change dy j y = 0 at he
    rw [← dy_neg_dy j y, he, dy_of_zero]

theorem nest_spots {n : ℕ} :
    ∃ μ : V n → ℝ, Mask μ ∧ Nest spotOut μ ∧ Nest spotIn μ := by
  obtain ⟨μ,hμ,he,-⟩ := exists_mask (n := n) isCompact_spotBand spotBand_region
  refine ⟨μ,hμ, fun x hx => nhds_le_nhdsSet ?_ he, fun x hx => nhds_le_nhdsSet ?_ he⟩
  · exact closure_minimal support_spotOut isCompact_spotBand.isClosed hx
  · exact closure_minimal support_spotIn isCompact_spotBand.isClosed hx

theorem D.lhs_cLP (d : Core)
    {μ : V 4 → ℝ} (hμ : Mask μ) (hz : Nest spotOut μ) (ht : Nest spotIn μ)
    {p : ℝ} (hp : 0 < p) {u : V 4 → Ten K} (hu : IsCd 2 u) :
    lhs d (cLP p u) - cLP p (lhs d u) =
      patchSum μ fun j => ((Film.shell j μ).form d).marks p
        (wrapFun spotOut) (wrapFun spotIn) (look j μ u) := by
  simp only [cLP_def]
  refine lhs_patchSum_sub mask_spotOut.annular hμ.annular fun j => ?_
  have h := (Film.shell_regular j hμ).marked_comm d hz ht
    (mask_spotOut.smooth.of_le (by decide)) hp hu
  have e (ζ : V 4 → ℝ) : (Film.shell j μ).withCut ζ = Film.shell j ζ := rfl
  simp only [e, Film.shell_pull, Film.shell_push] at h
  exact h

/-! ## Prices -/

open ContinuousLinearMap
variable [Freq] {α β : Prop} {p q A : Hy ℝ} {I : Hy Type} [Testable I]
variable {F : Hy Form} {d : Hy Core} {ζ θ : Hy (V 4 → ℝ)}

private theorem advance (hq : Scale q) (a : DiffSlot) :
    q ^ a.list.length * (q⁻¹ * A) ≲ₛ q * A := by
  have he : q ^ a.order ≲ₛ q ^ 2 := by
    have := a.order_le
    interval_cases a.order <;> fgrow [hq.lower]
  change q ^ a.order * _ ≲ₛ _
  fgrow [he, hq.tame]

variable [PacketAPI] [LPAPI] [Later]

namespace Stamp

variable {u : Hy (V 4 → Ten K)}

theorem lhs_tLP (hu : Stamp α p u A) (hf : Form.Good F) (hq : Scale q) :
    Stamp True q (F.lhs (tLP q u) - tLP q (F.lhs u)) (q * A) := by
  have ha := hq.tame.mul hu.tame
  have fee : Stamp True q (∑ a : DiffSlot, lpComm q
      (fun x => slotCoeff K a (F.coeffL x)) (pds a.list u)) (q * A) := by
    refine .sum hq ha fun a _ => ?_
    have hm := hf.stamp_L.map (F := Ten K →L[ℝ] Ten K) ((restrictScalarsL K _ _ ℝ ℝ).comp (slotCoeff K a))
    exact (hu.lpComm_pds hq hm a.list).trans (advance hq a) ha
  refine fee.congr ?_
  filter_upwards [hq.pos, hu.low.reg.per, hu.low.reg.cd 2] with _ hp hp' hu
  exact (F.lhs_tLP hp hp' hu).symm

theorem marks (hu : Stamp α p u A) (hf : Form.Good F) (hq : Scale q)
    (hz : Stamp β 1 ζ 1) (ht : Screen F.rate θ) (hn : Ev (Nest θ F.cut)) :
    Stamp True q (F.marks q ζ (wrapFun θ) u) (q * A) := by
  have handle : Stamp True q (tint (wrapFun θ) (tLP q u) -
      tLP q (tint (wrapFun θ) u)) (q⁻¹ * A) :=
    hu.lpComm hq (ht.stamp.map
      (toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (Ten K))))
  have cut := hf.withCut ht (hn.mono Nest.subset)
  have e₁ := (hu.lhs_tLP cut hq).times₁ hz
  have e₂ := (hu.tLP hq).formLhs_times hf (ht.stamp.times₁ hz)
  have e₃ := ((handle.times₁ hz).formLhs hf).trans
    (by fgrow [hq.tame]) (hq.tame.mul hu.tame)
  refine ((e₁.add e₂).sub e₃).congr ?_
  exact hn.mono fun h => (Form.marks_split h q ζ u).symm

end Stamp

namespace Slip

variable {u : Hy (V 4 → Ten K)}
variable [SliceFeeAPI]

theorem lhs_tLP (hu : Slip α p u A) (hf : Form.Good F) (hq : Scale q) :
    Slip True q (F.lhs (tLP q u) - tLP q (F.lhs u)) (q * A) := by
  have ha := hq.tame.mul hu.tame
  have fee : Slip True q (∑ a : DiffSlot, lpComm q
      (fun x => slotCoeff K a (F.coeffL x)) (pds a.list u)) (q * A) := by
    refine .sum hq ha fun a _ => ?_
    have hm := hf.stamp_L.map (F := Ten K →L[ℝ] Ten K) ((restrictScalarsL K _ _ ℝ ℝ).comp (slotCoeff K a))
    exact (hu.lpComm_pds hq hm a.list).trans (advance hq a) ha
  refine fee.congr ?_
  filter_upwards [hq.pos, hu.low.reg.per, hu.low.reg.cd 2] with _ hp hp' hu
  exact (F.lhs_tLP hp hp' hu).symm

theorem marks (hu : Slip α p u A) (hf : Form.Good F) (hq : Scale q)
    (hz : Stamp β 1 ζ 1) (ht : Screen F.rate θ) (hn : Ev (Nest θ F.cut)) :
    Slip True q (F.marks q ζ (wrapFun θ) u) (q * A) := by
  have handle : Slip True q (tint (wrapFun θ) (tLP q u) -
      tLP q (tint (wrapFun θ) u)) (q⁻¹ * A) :=
    hu.lpComm hq (ht.stamp.map
      (toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (Ten K))))
  have cut := hf.withCut ht (hn.mono Nest.subset)
  have e₁ := (hu.lhs_tLP cut hq).times₁ hz
  have e₂ := (hu.tLP hq).formLhs_times hf (ht.stamp.times₁ hz)
  have e₃ := ((handle.times₁ hz).formLhs hf).trans
    (by fgrow [hq.tame]) (hq.tame.mul hu.tame)
  refine ((e₁.add e₂).sub e₃).congr ?_
  exact hn.mono fun h => (Form.marks_split h q ζ u).symm

end Slip

namespace Tariff.Bill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}
variable [SliceFeeAPI]

theorem lhs_tLP (hu : t.Bill α p u A) (hf : Form.Good F) (hq : Scale q) :
    t.Bill True q (fun i => F.lhs (tLP q (u i)) - tLP q (F.lhs (u i))) (q * A) := by
  have ha := hq.tame.mul hu.tame
  have fee : t.Bill True q (∑ a : DiffSlot, fun i => lpComm q
      (fun x => slotCoeff ℂ a (F.coeffL x)) (pds a.list (u i))) (q * A) := by
    refine .sum hq ha fun a _ => ?_
    have hm := hf.stamp_L.map (slotCoeff ℂ a)
    exact (hu.lpComm_pds hq hm a.list).trans (advance hq a) ha
  refine fee.congr ?_
  refine Pay.family_ext fun i => ?_
  simp only [Finset.sum_apply]
  filter_upwards [hq.pos, (hu.low i).reg.per, (hu.low i).reg.cd 2] with _ hp hp' hu
  exact (F.lhs_tLP hp hp' hu).symm

theorem marks (hu : t.Bill α p u A) (hf : Form.Good F) (hq : Scale q)
    (hz : Stamp β 1 ζ 1) (ht : Screen F.rate θ) (hn : Ev (Nest θ F.cut)) :
    t.Bill True q (fun i => F.marks q ζ (wrapFun θ) (u i)) (q * A) := by
  have handle : t.Bill True q (fun i => tint (wrapFun θ) (tLP q (u i)) -
      tLP q (tint (wrapFun θ) (u i))) (q⁻¹ * A) :=
    hu.lpComm hq (ht.stamp.map
      (toSpanSingleton ℝ (ContinuousLinearMap.id ℂ (Ten ℂ))))
  have cut := hf.withCut ht (hn.mono Nest.subset)
  have e₁ := (hu.lhs_tLP cut hq).times₁ hz
  have e₂ := (hu.tLP hq).formLhs_times hf (ht.stamp.times₁ hz)
  have e₃ := ((handle.times₁ hz).formLhs hf).trans
    (by fgrow [hq.tame]) (hq.tame.mul hu.tame)
  refine ((e₁.add e₂).sub e₃).congr ?_
  exact hn.mono fun h => funext fun i => (Form.marks_split h q ζ (u i)).symm

end Tariff.Bill
variable [BridgeAPI]

namespace CStamp

variable {u : Hy (V 4 → Ten K)}

theorem lhs_cLP (hu : CStamp α p u A) (hd : Background d) (hq : Scale q) :
    CStamp True q (lhs d (cLP q u) - cLP q (lhs d u)) (q * A) := by
  obtain ⟨μ,hμ,hz,ht⟩ := nest_spots (n := 4)
  have hspot (j : Hy ℤ) := (hu.look hμ j).marks (Film.shell_form_good j hμ hd) hq
    (Screen.mask mask_spotOut).stamp (Screen.mask mask_spotIn) (.of_forall ht)
  refine (CStamp.patchSum (f := fun j => ((Film.shell j μ).form d).marks q
    (wrapFun spotOut) (wrapFun spotIn) (Cyl.look j μ u)) hμ hspot).congr ?_
  filter_upwards [hq.pos, hu.low.reg.cd (.of_forall one_ne_zero) 2] with _ hp hu
  exact (D.lhs_cLP d hμ hz ht hp hu).symm

end CStamp

namespace CSlip

variable {u : Hy (V 4 → Ten K)}
variable [SliceFeeAPI]

theorem lhs_cLP (hu : CSlip α p u A) (hd : Background d) (hq : Scale q) :
    CSlip True q (lhs d (cLP q u) - cLP q (lhs d u)) (q * A) := by
  obtain ⟨μ,hμ,hz,ht⟩ := nest_spots (n := 4)
  have hspot (j : Hy ℤ) := (hu.look hμ j).marks (Film.shell_form_good j hμ hd) hq
    (Screen.mask mask_spotOut).stamp (Screen.mask mask_spotIn) (.of_forall ht)
  refine (CSlip.patchSum (f := fun j => ((Film.shell j μ).form d).marks q
    (wrapFun spotOut) (wrapFun spotIn) (Cyl.look j μ u)) hμ hspot).congr ?_
  filter_upwards [hq.pos, hu.low.reg.cd (.of_forall one_ne_zero) 2] with _ hp hu
  exact (D.lhs_cLP d hμ hz ht hp hu).symm

end CSlip

namespace Tariff.CBill

variable {t : Tariff subpow I}

variable {u : Family (I → V 4 → Ten ℂ)}
variable [SliceFeeAPI]

theorem lhs_cLP (hu : t.CBill α p u A) (hd : Background d) (hq : Scale q) :
    t.CBill True q (fun i => lhs d (cLP q (u i)) - cLP q (lhs d (u i))) (q * A) := by
  obtain ⟨μ,hμ,hz,ht⟩ := nest_spots (n := 4)
  have hspot (j : Hy ℤ) := (hu.look hμ j).marks (Film.shell_form_good j hμ hd) hq
    (Screen.mask mask_spotOut).stamp (Screen.mask mask_spotIn) (.of_forall ht)
  refine (Tariff.CBill.patchSum (f := fun j i => ((Film.shell j μ).form d).marks q
    (wrapFun spotOut) (wrapFun spotIn) (Cyl.look j μ (u i))) hμ hspot).congr ?_
  refine Pay.family_ext fun i => ?_
  filter_upwards [hq.pos, (hu.low i).reg.cd (.of_forall one_ne_zero) 2] with _ hp hu
  exact (D.lhs_cLP d hμ hz ht hp hu).symm

end Tariff.CBill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
