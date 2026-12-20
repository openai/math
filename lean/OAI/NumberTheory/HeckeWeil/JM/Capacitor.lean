module

public import OAI.NumberTheory.HeckeWeil.Interp.Cut
public import OAI.NumberTheory.HeckeWeil.JM.Layer
public import OAI.NumberTheory.HeckeWeil.AR.Height

/-!
# Capacity API for JM and I
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR Interp

/-- Uses AR: support, cap, local charge formula. -/
structure Capacity {K : Type} [Field K] [NumberField K] (A : Geo K) : Prop where
  supports (s : Finset (PrimeOne K)) (w : PrimeOne K → ℝ) (hw : 0 ≤ w) (hw' : w ≤ ponWt K)
      (z : ∀ v, A.Y v) (f : A.X) :
    let g := aug w A.R A.h s z f
    Supports (fun x => g (ind x)) (hn g)
  cap (s : Finset (PrimeOne K)) (w : PrimeOne K → ℝ) (hw : 0 ≤ w) (hw' : w ≤ ponWt K)
      (z : ∀ v, A.Y v) (f : A.X)
      (c : PrimeOne K → ℝ) (d : ℝ) (hc : ∀ v ∈ s, 0 ≤ c v ∧ InCap 0 (c v) (z v))
      (hd : 0 ≤ d) (hf : InCap 0 d f) :
    InCap 0 (d + ∑ v ∈ s, w v * c v) (hn (aug w A.R A.h s z f))
  charge_eq (v) (x : A.L) (z : A.Y v) {c : ℝ} (hc : 0 ≤ c) (hz : InCap 0 c z) :
    charge (A.R v) (ind x) z = len (A.spec v x c ⊓ z)

/-- Capacity properties; see `Bank`. -/
class Capacitor : Prop where
  bank {K : Type} [Field K] [NumberField K] (A : Geo K) : Capacity A

export Capacitor (bank)

variable {K : Type} [Field K] [NumberField K]

theorem cut_property [Capacitor] [CutAPI.{1}] [ScoreAPI.{1}] (A : Geo K) :
    CutProperty A := by
  intro s z T hT hz t _ p
  let x := cut p t
  refine ⟨x, ?_⟩
  have eqn := ((bank A).supports s (ponWt K) (fun v => (ponWt_pos K v).le) le_rfl z 0).equal t
  change aug _ _ _ _ _ _ (ind x) = ↑(-value x p : ℝ) at eqn
  rw [aug_zero_ref, Finset.sum_congr rfl (fun v hv =>
    congrArg (ponWt K v * ·) ((bank A).charge_eq v x _ hT (hz v hv)))] at eqn
  apply (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp
  refine eqn.le.trans ?_
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  exact le_of_eq (by linear_combination -pair_at_cut p t)

end OAI.NumberTheory.HeckeWeil.JM
