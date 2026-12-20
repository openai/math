module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Press

/-!
# Uniform menu traces

The jar menu under continuous motion and nonnegative scaling
has a uniform tape trace. Includes the static version.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Corner
open scoped Pointwise

variable {K U α β : Type} [Field K] [Field U] [NumberField K] {D : Deck}
variable {θ : ℝ}

def fees (M : Mesh) : XCfg.Fees K where
  fee := M.fees.fee
  nonneg := M.fees.nonneg
  showFee := Press.levs
  showFee_nonneg := Press.levs_nn

namespace Press

variable (p : Press K U) (M : Mesh) (n : ℕ) {H : Prop}
variable [Finite α] [Nonempty α]

def Tour (θ : ℝ) (H : Prop) (x : Corner → XCfg D.S K α) :=
  Trace θ H (n * (fees M).total (x lo)) (D:=D) (U:=U) (α:=Fin n → α)
    (fun t b d => (p.jar M n t b).menu (scale d.s (x d.k)))

variable {p M n}

lemma tour_zero : p.Tour M n θ H (fun _ => (0 : XCfg D.S K α)) := by
  simp [Tour, XCfg.Fees.total]
  exact Trace.zero

lemma Tour.add {x y : Corner → XCfg D.S K α}
    (hx : p.Tour M n θ H x) (hy : p.Tour M n θ H y) :
    p.Tour M n θ H (fun k => x k + y k) := by
  unfold Tour
  simp only [map_add]
  rw [show (fees M).total _ = (fees M).total (x lo) + (fees M).total (y lo) by
        simp [XCfg.Fees.total]; exact add_add_add_comm .., mul_add]
  exact Trace.add hx hy

lemma tour_record {z : Corner → D.S.Site} (f : α → β) (hz : path θ z) :
    p.Tour M n θ H (fun k => record (z k) f) := by
  simp only [Tour, scale_record, Jar.menu_record]
  rw [show (fees M).total (record (z lo) f : XCfg D.S K α) = 0 by simp [Fees.total]]
  exact ((exact_stamp hz f H).replicate n).trace

variable {c s : Corner → ℝ}

lemma tour_mask (hc : affine θ c) (hs : affine θ s) (b) (f) :
    p.Tour M n θ H (fun k => (mask b f (c k) (s k) : XCfg D.S K α)) := by
  simp only [Tour, scale_mask, Jar.menu_sensor]
  simp [Fees.total]
  exact trace_sensor _ _ _ _ _ hc hs H

variable (hh : H → p.Honest)
include hh

lemma tour_play (q : XCfg.Script K) (f : α → q.A) (hc : affine θ c) (hs : affine θ s) :
    p.Tour M n θ H (fun k => (play q f (c k) (s k) : XCfg D.S K α)) := by
  simp [Tour, Fees.total]
  exact ((p.exact_token q f hc hs hh).replicate n).optional
    (mul_nonneg (Nat.cast_nonneg _) (levs_nn _))

lemma tour_static (x : XCfg D.S K α) : p.Tour M n θ H (fun _ => x) := by
  have a (c : ℝ) : affine θ (fun _ => c) := by simp only [affine]; ring
  induction x using XCfg.induction_on with
  | add _ _ h g => exact h.add g
  | zero => exact tour_zero
  | record => exact tour_record _ (.refl ..)
  | mask => exact tour_mask (a _) (a _) _ _
  | play => exact tour_play hh _ _ (a _) (a _)

omit hh in
lemma Tour.trip {x : Corner → XCfg D.S K α}
    (h : p.Tour M n θ H x) :
    p.Tour M n θ H (triple (x lo) (x hi) (x mid)) :=
  (show triple (x lo) (x hi) (x mid) = x by funext k; cases k <;> rfl).symm ▸ h

lemma tour {x y z : XCfg D.S K α} (h : Mix θ x y z) :
    p.Tour M n θ H (triple x y z) := by
  have a (x y : ℝ) : affine θ (triple x y ((1-θ)*x+θ*y)) := rfl
  induction h with
  | refl x => exact (tour_static hh x).trip
  | add _ _ h g => exact (h.add g).trip
  | @record l r m _ f hz => exact (tour_record (z:=triple l r m) f hz).trip
  | @mask b f c s l r => exact (tour_mask (a c l) (a s r) b f).trip
  | @play q f c s l r => exact (tour_play hh q f (a c l) (a s r)).trip

end Press

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
