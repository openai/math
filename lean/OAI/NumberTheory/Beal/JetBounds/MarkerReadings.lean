module

public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.SectorTap.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {s : Slot K} {t : ℝ}

namespace ScaledModel.Feeds

variable {c : Cut} {x y : W.Val (fun _ => 𝓞 K)}

@[simp] theorem zero : L.Feeds W c s t 0 :=
  .exact World.hasTapMod_zero

theorem neg (hx : L.Feeds W c s t x) : L.Feeds W c s t (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1)

theorem sub (hx : L.Feeds W c s t x) (hy : L.Feeds W c s t y) :
    L.Feeds W c s t (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem congr (hx : L.Feeds W c s t x) (h : ∀ᶠ i in L.U, x i = y i) :
    L.Feeds W c s t y := by
  rw [← add_sub_cancel x y]
  refine hx.add (.exact (World.hasTapMod_zero.congr ?_))
  filter_upwards [h] with i hi
  simp [hi]

variable {α : Type*} {z : α → W.Val (fun _ => 𝓞 K)} {d : Finset α}

theorem sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (∑ i ∈ d, z i) := by
  classical
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem pointwise_sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (fun j w => ∑ i ∈ d, z i j w) := by
  simpa only [← Finset.sum_apply] using sum h

theorem mono (hx : L.Feeds W c s t x) {u : ℝ} (h : u ≤ t) :
    L.Feeds W c s u x := by
  induction hx with
  | exact hx => exact .exact (hx.mono h)
  | add _ _ ih jh => exact (ih h).add (jh h)
  | smul _ a ih => exact (ih h).smul a
  | mul le hx hy => exact .mul (by linarith) hx hy

theorem typed (hx : L.Feeds W c s t x) : W.Typed c.I x := by
  induction hx with
  | exact hx => exact hx.typed
  | add _ _ ih jh => exact ih.add jh
  | smul _ a ih => exact ih.map fun _ z => a * z
  | @mul a s _ _ x y _ hx hy =>
    rw [← smul_inv_smul s.σ x, ← smul_inv_smul s.σ y]
    exact ((hx.typed.map fun _ z => s.σ • z).mono a.left_le).mul
          ((hy.typed.map fun _ z => s.σ • z).mono a.right_le)

theorem floor (hx : L.Feeds W c s t x) : W.At 0 x := by
  induction hx with
  | exact hx => exact hx.floor
  | add _ _ ih jh => exact ih.add jh
  | smul _ a ih => exact ih.map fun _ z => a * z
  | @mul a s _ _ x y _ hx hy =>
    rw [← smul_inv_smul s.σ x, ← smul_inv_smul s.σ y]
    exact (hx.floor.map fun _ z => s.σ • z).mul (hy.floor.map fun _ z => s.σ • z)

end ScaledModel.Feeds

namespace Packet
open scoped Matrix

/-- Packet output supplied from markers on both leaves. -/
theorem feeds_out {q : ℕ} {A : Type} (P : Packet K q A)
    (x : W.Val (fun _ => P.Assign)) (a : A) {h : ℝ} (le : 4*t ≤ h)
    (hx : ∀ b (k : Fin q), L.RealizesProfile W (.full (P.angle.side b))
        ((P.angle.leaf s.band).up 0 h)
        (fun i w => s.σ⁻¹ • P.sig a b k (x i w)))
    (k : Fin q) :
    L.Feeds W P.angle.cut s t (fun i w => P.out a k (x i w)) := by
  let y (b i w) := (P.leaf a).sig (x i w a b)
  let z (b i w) := P.stage.M *ᵥ y b i w
  have hy (j l) : L.Feeds W P.angle.cut s t
      ((fun i w => y false i w j) * (fun i w => y true i w l)) :=
    .mul le (hx false j) (hx true l)
  have hz (j l) : L.Feeds W P.angle.cut s t
      (fun i w => z false i w j * z true i w l) := by
    simp only [z, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply ScaledModel.Feeds.pointwise_sum
    intro j' _
    apply ScaledModel.Feeds.pointwise_sum
    intro l' _
    simp_rw [mul_mul_mul_comm (P.stage.M j j') _ (P.stage.M l l') _]
    exact (hy j' l').smul (P.stage.M j j' * P.stage.M l l')
  unfold out Stage.gate Stage.mul
  apply ScaledModel.Feeds.pointwise_sum
  intro j _
  apply ScaledModel.Feeds.pointwise_sum
  intro l _
  split_ifs
  · exact hz j l
  · exact (hz j l).smul P.stage.δ
  · exact ScaledModel.Feeds.zero

end Packet
end OAI.NumberTheory.Beal
