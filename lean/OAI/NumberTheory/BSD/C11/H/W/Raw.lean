module

public import OAI.NumberTheory.BSD.C11.H.W.Pick
public import OAI.NumberTheory.BSD.C11.A.Slate.Blue
public import OAI.NumberTheory.BSD.C11.Script.Mean
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.C11.C.Lift.RawTagLaw
public import OAI.NumberTheory.BSD.Prob.Law.Square
import OAI.NumberTheory.BSD.C11.Mural.Basic

/-!
# Hypotheses for producing W

Degree/calibration part only; interpolation and simultaneous bundle
realizations are treated separately.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage Filter
open scoped Matrix
open scoped ENNReal Topology

namespace Pick

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type} (P : Pick C ℓ)

/-- Centered second moment on one bundle interval (already mass-weighted). -/
def bVar (l : P.L) (x : QCol P.ι) : ℝ≥0∞ :=
  (P.S.bLaw (.one ..) x (P.net.lo l) (P.net.hi l)).eVar

variable [C.TensorFlat] [C.TensorVol]

structure Good (β : Set.Ioc (0:ℝ) 1) : Prop where
  blue : P.S.Blue β
  flat : P.net.QFlat P.D
  bVar (l x) : P.bVar l x ≠ ⊤

namespace Good

variable {P} {β : Set.Ioc (0:ℝ) 1} (h : P.Good β)
include h

lemma vol : P.X.vol = 1 := h.blue.vol

lemma vol_Y : P.Y.vol = 1 := P.mural.vol_eq.symm.trans h.vol

lemma sum_p : ∑ l, P.p l = 1 := P.sum_p.trans h.vol

lemma zero : P.D.d ⊤ = 0 := h.blue.top ..

lemma initial_zero (w : Word P.X (Fin 2)) (s : Sheet w.obj) :
    ((P.initial.col w).d s).d ⊤ = 0 := by
  rw [initial, Script.rebase_col, QColumn.d_rebase, QDegree.d_rebase,
    h.blue.top, QHerm.cong_zero]

lemma sum_g : ∑ l, P.p l • P.g l = 0 := by
  have hz := (h.flat.rebase P.m).sum_qMean_top
  rw [QDegree.d_rebase, h.zero, QHerm.cong_zero] at hz
  apply_fun QHerm.re at hz
  simp only [map_zero, map_sum, map_smul, Net.qMean_rebase] at hz
  exact hz

lemma sum_shift : ∑ l, P.p l • P.shift l = 0 := by
  simp only [shift, ← map_smul, ← map_sum, h.sum_g, map_zero]

variable [Word.Coherence]

lemma initial_base : P.initial.base = P.S.toScript.base.rebase P.m :=
  h.blue.warps.toCovariant.rebase_base P.m

lemma initial_warps : P.initial.Warps := h.blue.warps.rebase P.m

lemma initial_spect (hs : P.S.toScript.Spect) : P.initial.Spect :=
  hs.rebase h.blue.warps.toCovariant P.m

lemma initial_flat : P.net.QFlat P.initial.base.base := by
  rw [h.initial_base, QColumn.base_rebase]
  exact h.flat.rebase P.m

lemma initial_mean (l : P.L) :
    P.net.qMean P.initial.base.base l = (P.mean l).cong P.mᴴ := by
  rw [h.initial_base, QColumn.base_rebase, Net.qMean_rebase]
  rfl

lemma initial_re_mean (l : P.L) :
    QHerm.re (P.net.qMean P.initial.base.base l) = P.g l := by
  rw [h.initial_mean]
  rfl

end Good
end Pick

namespace RawW

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol] (R : RawW C)

/-- Hypotheses on the raw data.
Calibration and decay of bundle variance are needed only in coordinates.
The stronger Euler inequalities and bridge in Blue bootstrap these to
quaternionic centered control. -/
structure Good (a : ℝ) (β : Set.Ioc (0:ℝ) 1) : Prop where
  pos : 0 < a
  beta : β.val = a⁻¹
  stage (n : ℕ) : (R.P n).Good β
  tag : RawTagLaw wFilter a (fun n => (R.P n).p) R.tag
  calib (i j : Fin 2) :
    Tendsto (fun n => (R.P n).calib β i j) wFilter (𝓝 0)
  bVar (i : Fin 2) :
    Tendsto (fun n => ∑ l, (R.P n).bVar l ((R.P n).coord i)) wFilter (𝓝 0)

end RawW
end OAI.NumberTheory.BSD.C11
