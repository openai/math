module

public import OAI.NumberTheory.BSD.C11.E.Init.API
public import OAI.NumberTheory.BSD.C11.E.Site.Spec
public import OAI.NumberTheory.BSD.AG.Rel.Deck
public import OAI.NumberTheory.BSD.AG.Curve.Theta
import OAI.NumberTheory.BSD.C11.E.Init.Pad
import OAI.NumberTheory.BSD.C11.E.Init.Lens
import OAI.NumberTheory.BSD.C11.D.Random.Interval
import OAI.NumberTheory.BSD.C11.E.Grid.Paint
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Initial families from the two-plane letter

Finite-stage construction and estimate. Uniform error is one
degree at the enlarged scale; no diagonalization needed.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C11.E

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Filter D Gardening HeckeWeil.AR
open scoped Topology Matrix

namespace Extension

variable {C : Stage} [C.Tensor] [C.Full]
  {ℓ : Type} {P : Pick C ℓ} (E : Extension P)

def paddedGrid := (E.grid.group P.twice).rebase (Fin 2)

def probe (m : ℕ) (w : Fin 2 → ℤ) := m • (E.Y *ᵥ w)

variable [C.TensorVol] {E} {σ : C.KLin Kalg}

lemma Good.coherent_pad (h : E.Good σ) : E.paddedGrid.Coherent :=
  (h.coherent.group _).rebase _

variable [C.TensorFlat]

lemma Good.integral_pad (h : E.Good σ) : E.paddedGrid.Integral P.pad.initial := by
  refine h.coherent_pad.integral _ fun w => ?_
  let v := w.rebase P.twice.axis
  have hk : ((E.grid.group P.twice).word v).Integral ((P.S.toScript.group P.twice).col v) :=
    (h.integral.word (P.twice.bind v)).reshape _ _
  exact hk.mono (fun _ hi => hi.rebase _)

def Good.twins (h : E.Good σ) : Twins E.grid.one E.paddedGrid.one where
  j := ⟨Prod.mk (Sum.inl ()), Prod.mk_right_injective _⟩
  e f := f (Sum.inl ())
  k := ⟨Prod.mk (Sum.inr ()), Prod.mk_right_injective _⟩
  f f := f (Sum.inr ())
  left := by
    have h' := h.coherent.single P.twice (Sum.inl ())
    rw [Word.add_slot_inl, Word.one_slot, Slot.comp_id] at h'
    exact h'
  right := by
    have h' := h.coherent.single P.twice (Sum.inr ())
    rw [Word.add_slot_inr, Word.one_slot, Slot.comp_id] at h'
    exact h'

/-- At each stage and each positive multiplier. -/
lemma Good.exists_bounded [AtlasGap] [AuxGeom.Deck] [AG.Curve.CubeAPI] [SiteEval.Construction]
    (h : E.Good σ) (m : ℕ) [NeZero m] :
    ∃ G : Gauge P.pad.X (Fin 2), G.Extendible σ.toScalars P.pad.initial ∧
      Gardening.Bounded E.grid.one E.lines (E.probe m) (m * E.B) G := by
  have : NeZero E.B := ⟨h.pos.ne'⟩
  obtain ⟨r, hr⟩ := exists_rotor E.lines (m • E.Y) h.lines (fun s => by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      h.zero, smul_zero, smul_zero]) (m * E.B)
  simp only [Matrix.smul_mulVec] at hr
  have he : E.paddedGrid.one.scal = σ.toScalars :=
    (h.coherent.scal P.twice).trans h.scal
  rw [← he]
  exact h.twins.bounded h.coherent_pad h.integral_pad hr

variable [AtlasGap] {m : ℕ} [NeZero m]
  (h : E.Good σ) (hv : P.X.vol = 1)
  {G : Gauge P.pad.X (Fin 2)}
  (hG : Gardening.Bounded E.grid.one E.lines (E.probe m) (m * E.B) G)

include h hv hG

lemma cell (t) {w} (hw : Prim w) {H d} (hH : AuxGeom.Deg H d) (hd : 0 < d)
    (i : P.L) (D : Finset Tors) (z : ℤ) (hz : d + z ≤ D.card) :
    ((m : ℝ) * E.B) ^ 2 * (G.strikeRow t w H).strike (P.pad.net.lo i) (P.pad.net.hi i) D ≤
      (m : ℝ) ^ 2 * (E.d w).callBetween (P.net.lo i) (P.net.hi i) ((E.B : ℝ) ^ 2 * z) + P.p i := by
  have hab := P.net.lo_le_hi i
  obtain ⟨Q, hQ, ν, hb⟩ := hG.strike t hw hH hd hab D
  rw [hv, mul_one, Nat.cast_mul] at hb
  refine hb.trans ?_
  have ha := h.lo w i
  rw [Extension.d, E.grid.one.degree_eq h.lines] at ha ⊢
  rw [Row.strike_eq _ hab]
  refine (E.grid.one.atlas h.lines).interval_gap_nsmul _ ha hab
    ⟨m, NeZero.pos _⟩ _ Q _ ?_ _ inf_le_left inf_le_right
  rw [hQ]
  push_cast
  rw [← mul_assoc, ← mul_pow, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr (by exact_mod_cast hz)) (sq_nonneg _)

/-- Summing cell losses; for the chosen label, we test on B only. -/
lemma estimate (O : Offset (Fin 2) ℓ) (w) (hw : Prim w) (d)
    (hd : O.Positive w d) (t H) (hH : AuxGeom.Deg H d)
    (A) (hA : O.Large w d A) (l B) (hB : B ⊆ A)
    (hb : (B.card : ℤ) = d + O.slope l w) :
    gapLoss P.pad.net (G.code t w H A)
        (fun i => {r : A | P.pad.color i = l → r.val ∈ B}) ≤
      E.charge w (fun s => O.slope s w) + 1 / (m : ℝ) ^ 2 := by
  classical
  let D (i : P.L) := if P.color i = l then B else A
  have hD (i) : D i ⊆ A := by unfold D; split; exact hB; exact le_rfl
  have hz (i) : d + O.slope (P.color i) w ≤ (D i).card := by
    unfold D
    split
    · rename_i he; rw [he, hb]
    · exact (hA.2 _).le
  refine (gapLoss_anti _ _ ?_).trans
    (((G.strikeRow t w H).gapLoss_le_strike _ _ D hD).trans ?_)
  · intro i r hr he
    change r.val ∈ D i at hr
    unfold D at hr
    change P.color i = l at he
    rwa [ite_eq_left he] at hr
  have hB1 : 1 ≤ (E.B : ℝ) := by exact_mod_cast h.pos
  have hb2 : 0 < (E.B : ℝ) ^ 2 := pow_pos (zero_lt_one.trans_le hB1) _
  have hm : 0 < (m : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos m)) _
  apply (mul_le_mul_iff_of_pos_left (mul_pos hm hb2)).mp
  rw [Finset.mul_sum, ← mul_pow]
  refine (Finset.sum_le_sum fun i _ => cell h hv hG t hw hH hd.1 i _ _ (hz i)).trans ?_
  rw [Finset.sum_add_distrib, P.sum_p, hv, ← Finset.mul_sum,
    mul_pow, mul_add, charge, mul_assoc, mul_div_cancel₀ _ hb2.ne',
    mul_comm ((m : ℝ) ^ 2) ((E.B : ℝ) ^ 2), mul_assoc, mul_div_cancel₀ _ hm.ne', mul_one]
  exact add_le_add le_rfl (one_le_pow₀ hB1)

end Extension

namespace PreAmp

public theorem gardenAPI [AtlasGap] [AuxGeom.Deck] [AG.Curve.CubeAPI] [SiteEval.Construction] :
    GardenAPI where
  exists_garden {C _ _ _ _ R A σ} h hv := by
    choose G hgood hG using fun n => (h.stage n).exists_bounded n.succ
    refine ⟨⟨G, fun J _ _ _ n => ((hgood n).word J).choose⟩, fun n => (hgood n).good,
      fun n => (hgood n).badged,
      fun J _ _ _ n => ((hgood n).word J).choose_spec.1,
      fun J _ _ _ n => ((hgood n).word J).choose_spec.2.1,
      fun J _ _ _ n => ((hgood n).word J).choose_spec.2.2,
      fun n => (hgood n).scalars, ?_⟩
    intro w hw d hd t H hH D hD l B hB hb
    refine squeeze_zero (fun n => gapLoss_nonneg ..)
      (fun n => Extension.estimate (h.stage n) (hv n) (hG n) _ _ hw _ hd _ _ hH _ hD l _ hB hb)
      (Tendsto.mono_left ?_ wFilter_le)
    have hm : Tendsto (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [← add_zero (0 : ℝ)]
    exact (h.small w).add hm

end PreAmp
end OAI.NumberTheory.BSD.C11.E
