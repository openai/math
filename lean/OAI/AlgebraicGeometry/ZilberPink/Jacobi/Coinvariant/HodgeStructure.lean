module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.TestVectors
public import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeRealization
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# MHS on representations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

open Pink

variable {J S B : PointedDomain} (d : Score J S B)

namespace Score

def star : J.dom := d.realize.choose

lemma pitch (t) : d.w t = J.h d.star (t,t) := d.realize.choose_spec t

lemma pitched (σ t) :
    J.h d.star (twist σ t,twist σ t) = J.P.gal σ (J.h d.star (t,t)) := by
  rw [← d.pitch,← d.pitch,d.w_gal]

variable [HodgeRealization] {l : Type} [Fintype l] [DecidableEq l] (r : J.P.Rep l)

/-- MHS. -/
def sound : J.dom → MHS l :=
  (HodgeRealization.mhs r d.star d.pitched).choose

lemma sound_action (x t) : (d.sound r x).action t = r.rep (J.h x t⁻¹) :=
  (HodgeRealization.mhs r d.star d.pitched).choose_spec.1 x t

lemma sound_F (x) : (d.sound r x).F = ((J.h x).map r).F :=
  (HodgeRealization.mhs r d.star d.pitched).choose_spec.2.1 x

lemma sound_W (x) : (d.sound r x).W = ((J.h d.star).map r).hue.W :=
  (HodgeRealization.mhs r d.star d.pitched).choose_spec.2.2.1 x

lemma sound_weight (x) : ∃ a, Tendsto (fun t => r.rep (d.w t) * (d.sound r x).action (t,t))
    drip (𝓝 a) := by
  simp_rw [d.pitch]
  exact (HodgeRealization.mhs r d.star d.pitched).choose_spec.2.2.2 x

end Score

variable [HodgeRealization]

lemma Score.turn_low {k : ℕ} {v} (h : ((d.U.f (-1)).val - 1)^k *ᵥ v = 0) (x) :
    v ∈ (d.sound d.diag x).W ((k:ℤ) - 1) := by
  rw [d.sound_W]
  refine (d.low h).weight ((J.h d.star).map d.diag).hue (fun t y => ?_)
  rw [d.pitch]
  rfl

namespace RateQuotient

variable {d} (c : RateQuotient d)

abbrev fiber := d.sound c.T

lemma morph (x) : (d.sound d.diag x).IsHom (c.fiber x) c.β :=
  MHS.isHom_iff.mpr ⟨c.rat,fun t => by rw [fiber,d.sound_action,d.sound_action,c.act]⟩

lemma map_W (x k) :
    ((d.sound d.diag x).W k).map c.β.mulVecLin = (c.fiber x).W k :=
  (c.morph x).triple.strictW_surj (MHS.opposed _) (MHS.opposed _) c.surj k

lemma map_F (x k) :
    ((d.sound d.diag x).F k).map c.β.mulVecLin = (c.fiber x).F k :=
  (c.morph x).triple.strictF_surj (MHS.opposed _) (MHS.opposed _) c.surj k

lemma light {k : ℕ} {v} (h : ((d.U.f (-1)).val - 1)^k *ᵥ v = 0) (x) :
    c.β *ᵥ v ∈ (c.fiber x).W ((k:ℤ) - 1) := by
  rw [← c.map_W]
  exact ⟨_,d.turn_low h x,rfl⟩

end RateQuotient
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
