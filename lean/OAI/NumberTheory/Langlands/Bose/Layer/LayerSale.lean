module

public import OAI.NumberTheory.Langlands.Bose.Layer.Fill
public import OAI.NumberTheory.Langlands.Bose.Tray.Digit
import OAI.NumberTheory.Langlands.Bose.CutWidth

/-! # Liquidating one fresh slot -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Layer

open Tray Tensor _root_.MeasureTheory

variable {t : Finset Space}

structure FreshBand (q : ℝ) (t : Finset Space) (f : Space → ℝ) : Prop where
  exists_layer : ∃ S : Layer q t, S.In f ∧ f ⊓ S.W = suppFun t

variable {q : ℕ} (S : Layer q t) {b : ℝ}

theorem delta (hb : 0 < b) :
    (∫ z, S.U z - suppFun t z ∂cutNu Space b q) =
      ∫ z, S.U z - S.W z ∂beta b := by
  have a := S.top.int S.bottom b
  rw [cutNu_integral hb q a, div_eq_mul_inv, nu_change (inv_pos_of_pos S.pos) b
    (f := fun z => S.U z - suppFun t z)
    (S.top.pl.continuous.sub S.bottom.pl.continuous).measurable]
  have eq (z : Space) :
      (q:ℝ)⁻¹⁻¹ * (S.U ((q:ℝ)⁻¹ • z) - suppFun t ((q:ℝ)⁻¹ • z)) =
        S.W z - suppFun t z := by
    rw [inv_inv, mul_sub]
    change S.W z - dilation q (suppFun t) z = _
    rw [dilation_supp S.pos]
  simp_rw [eq]
  change (∫ z, S.U z - suppFun t z ∂beta b) -
    (∫ z, S.W z - suppFun t z ∂beta b) = _
  rw [← integral_sub a (S.win.int S.bottom b)]
  congr 1;ext;ring

variable {f : Space → ℝ}

theorem target (hb : 0 < b) (h : S.In f) (band : f ⊓ S.W = suppFun t) :
    Integrable S.U (cutNu Space b q) ∧
    meanWidth t * Real.log q + gain b t f + S.due b f =
      ∫ z, S.U z ∂cutNu Space b q := by
  obtain ⟨i, e⟩ := cutNu_width t (by exact_mod_cast S.pos : 0 < q) hb S.mem
  have j := (S.top.int S.bottom b).mono_measure (cutNu_le hb q)
  have iu : Integrable S.U (cutNu Space b q) := by
    change Integrable (S.U - suppFun t) _ at j
    simpa using j.add i
  refine ⟨iu, ?_⟩
  rw [add_assoc, mul_comm, ← e, ← eq_sub_iff_add_eq', ← integral_sub iu i, S.delta hb,
    gain, due, ← integral_add (h.int S.bottom b) (S.top.int (S.win.join h) b)]
  congr 1;ext z;rw [← band, Pi.inf_apply, Pi.sup_apply];grind

theorem slot_lower [ChordAPI] {K : Type} [Field K] [Fintype K]
    {σ : Stage Space K} (hd : σ.Euclidean)
    (band : FreshBand (Fintype.card K) t f)
    {l : Lens Space} (up : l.Upgrade (suppFun t) f) :
    ↑(meanWidth t * Real.log (Fintype.card K) + gain σ.b t f) ≤
      sale σ (labels t id * l.sheet σ.b (id : K → K)) := by
  obtain ⟨S, h, e⟩ := band.exists_layer
  obtain ⟨i, eq⟩ := S.target σ.pos h e
  have nn (z) : 0 ≤ S.U z := (show 0 ≤ suppFun t z by
    simpa using le_suppFun S.mem z).trans (S.le z)
  have lo := digit_lower σ hd S.mem
    (by simp [S.near.self_of_nhds] : S.U 0 ≤ 0) nn i
  let H := Stage.readLaw hd (back K K)
  have r := H.upgrade_read up (read hd S.nes (y := id) (fun _ => finite_unit _ _))
  have hy : (id : K → K) ^ Fintype.card K = id :=
    funext fun z => by rw [Pi.pow_apply, FiniteField.pow_card]
  have p := S.fill hd cutOK hy h r
  apply (EReal.addLECancellable_coe (S.due σ.b f)).add_le_add_iff_right.mp
  rw [← EReal.coe_add, eq]
  exact lo.trans (((H.upgrade_del up _).del_right _ _).trans p.le)

end OAI.NumberTheory.Langlands.Bose.Layer
