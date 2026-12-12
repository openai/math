module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAdjointMap
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RestrictedWeights

/-!
# Pure case: silver varnish
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge
variable {G H : QGrp} {h : Hodge G} {k : Hodge H} {U : G.QSub}

/-- A real Hodge map, reductive group, diagonal central,
and adjoint type restrictions. -/
structure PureWeights (h : Hodge G) : Prop where
  conn : G.Conn
  red : G.Red
  bright (s : SDel) : G.gal cc (h s) = h (twist cc s.swap)
  diag (z : ℂˣ) : h (z,z) ∈ Subgroup.center G
  types : h.Types

lemma WeightReality.silver (v : h.WeightReality U) (hr : G.Red) : h.PureWeights := by
  obtain rfl := eq_bot_of_drop hr v.drop
  refine ⟨v.conn,hr,fun s => inv_mul_eq_one.mp ((QSub.mem_bot _).mp (v.real s)),?_,v.shape.types⟩
  intro z
  apply Subgroup.mem_center_iff.mpr
  intro g
  have e := (rq_id hr).2 _ |>.mpr (v.central g z)
  change h (z,z) * g * (h (z,z))⁻¹ * g⁻¹ = 1 at e
  rw [mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at e
  exact e.symm

namespace PureWeights
variable (s : h.PureWeights)
include s

lemma test {i} {X} (hX : X ∈ h.adj.piece i) (hn : X ≠ 0) :
    -1 ≤ i.1 ∧ i.1 ≤ 1 ∧ i.1 + i.2 = 0 := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  have eq := (center_iff s.conn _).mp (s.diag z) X
  rw [h.adj_mem_piece.mp hX _, char, ← zpow_add₀ z.ne_zero] at eq
  have e : -i.1 + -i.2 = 0 :=
    two_zpow_injective (k := ℂ) (smul_left_injective ℂ hn (eq.trans (by simp)))
  have := h.types_iff.mp s.types i X hX hn
  omega

lemma varnish : h.WeightReality ⊥ where
  conn := s.conn
  drop := QSub.drop_bot
  real t := (QSub.mem_bot _).mpr (by rw [s.bright,inv_mul_cancel])
  shape := by
    refine h.shape_of_test QSub.drop_bot.normal (fun i X hX hn => ?_)
    change _ ∧ _ ∧ _ ∧ (X ∈ (⊥ : G.QSub).skin ↔ _) ∧ (X ∈ G.unipRad.skin ↔ _)
    rw [G.red_iff.mp s.red, QSub.skin_bot]
    have hz : X ∉ (⊥ : Submodule ℂ G.lie) := hn
    have := s.test hX hn
    exact ⟨by omega,by omega,by omega,iff_of_false hz (by omega),iff_of_false hz (by omega)⟩

lemma push (f : G.Hom H) (e : ∀ t, k t = f (h t)) (hf : Function.Surjective f) :
    k.PureWeights := (s.varnish.push f e hf).silver (f.red hf s.red)

lemma weight_trivial (hc : G.Centerless) (z) : h (z,z) = 1 :=
  Subgroup.mem_bot.mp (hc.le (s.diag z))
