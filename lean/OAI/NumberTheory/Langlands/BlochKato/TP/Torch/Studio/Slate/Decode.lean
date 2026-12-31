module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Load
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Fill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Volume
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Peak
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Hit

/-!
# Tape decoder identifies the literal script

The decode of integral representatives hits a full-wave list. This
bypasses choosing denominator-clearings for arbitrary literal lists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Slate

variable (R S : Slate g μ) (F : GField) (V W : (frame g).Width)

include R

lemma tuned {X : Word μ U.ultra} (h : Legal X) : Tuned g X :=
  ⟨h.tame, by simpa only [Fits,R.card] using h.fits⟩

lemma cost_rate (X : Word μ U.ultra) : cost g X = F.d * rate F X := by
  rw [rate, Rate, mul_div_cancel₀ _ (Nat.cast_pos.mpr F.d_pos).ne', R.card]

variable [BookAPI]

lemma tuned_pad : Tuned g (R.pad F W) := R.tuned (legal_book omega_free)

lemma cost_pad : cost g (R.pad F W) = R.m.r F * W.w := by
  rw [R.cost_rate F, rate_book omega_free (sky_through ..),
    sky_width, max_eq_left W.nonneg, ← R.rho]
  change _ = R.m.ρ * F.d * _
  ring

lemma decode_bij : (R.decoder F W).Bij := by
  have hw : Wave g (vec F R.m W) (cost g (R.pad F W)) := by
    rw [cost_pad]
    exact vec_tends ..
  exact Hits.bij
    ⟨runPool _, R.load F W, hw, .of_forall (R.load_inj F W),
      sing g (taut (vec F R.m W)),rfl⟩
    (Shield.of_ceiling hw.ceiling) (R.tuned_pad F W).shield

@[instance_reducible] def tapeChart : Chart g (song g (R.pad F W)) where
  label := vecRep F R.m W
  read := R.decoder F W
  bij := R.decode_bij F W

variable {Λ : PlaceTower} (M : Machine (frame g) Λ)

lemma len_pad : len M.G (M.gen (R.tapeChart F W).node) = cost g (R.pad F W) :=
  (Sb.rk_top _).symm.trans ((M.mass F R.m W).trans (R.cost_pad F W).symm)

/-- Cut in primal machine corresponding to a literal subscript of the
pad. Totalized as for fill. -/
def cut (X : Word μ U.ultra) : (M.Slab F R.m W)ᵒᵈ :=
  fill M (R.tapeChart F W) X

end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
