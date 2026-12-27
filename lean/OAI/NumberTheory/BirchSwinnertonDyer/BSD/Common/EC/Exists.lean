module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast.MastCoords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# Tate curve uniformization: transport and existence

With two short models, the variable change is just scaling.
Its multiplier (more precisely, the coordinate c.u) has Galois-stable
square as follows from the short coefficient formulas. Hence the map from
the torus transports to the given curve, Galois-equivariant up to sign.
The sign character is 1 on Galois elements fixing `c.u` and −1 on those
sending it to its negative.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

set_option autoImplicit false
open CategoryTheory
open scoped LocalNorm

noncomputable section

namespace Mast

open Filter Topology WeierstrassCurve Classical

variable {p : Nat.Primes}

local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => GalAbs ℚ_[p]

private lemma sign (x : Ω) (nx : x ≠ 0) (h : ∀ g : G, g x ^ 2 = x ^ 2) :
    ∃ χ : G →ₜ* ℤ, ∀ g : G, (χ g = 1 ∧ g x = x) ∨ (χ g = -1 ∧ g x = -x) := by
  let f (g : G) : ℤ := if g x = x then 1 else -1
  have e (g) : (f g = 1 ∧ g x = x) ∨ (f g = -1 ∧ g x = -x) := by
    by_cases k : g x = x
    · exact .inl ⟨_root_.ite_eq_left k, k⟩
    · exact .inr ⟨_root_.ite_eq_right k, (sq_eq_sq_iff_eq_or_eq_neg.mp (h g)).resolve_left k⟩
  have t (g : G) : g x = f g * x := by
    rcases e g with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp
  refine ⟨⟨⟨⟨f, _root_.ite_eq_left rfl⟩, ?_⟩, ?_⟩, e⟩
  · intro g k
    suffices ((f (g*k) : ℤ) : Ω) = ↑(f g * f k) by exact_mod_cast this
    apply mul_right_cancel₀ nx
    rw [← t, AlgEquiv.mul_apply, t k, map_mul, map_intCast, t g, Int.cast_mul, mul_comm (f g : Ω)
      (f k : Ω), mul_assoc]
  · change Continuous f
    rw [continuous_iff_continuousAt]
    intro g
    have t : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
      simpa using! (continuous_const.mul continuous_id'
        : Continuous (g⁻¹ * ·)).tendsto g
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [t.eventually (gal_eventually_one x)] with k hk
    have hk' : g x = k x := by simpa using congrArg g hk.symm
    simp only [f, hk']

private lemma short_change {K : Type} [Field K] [CharZero K]
    {W V : WeierstrassCurve K} [W.IsShortNF] [V.IsShortNF]
    (c : VariableChange K) (h : c • W = V) :
    c.s = 0 ∧ c.r = 0 ∧ c.t = 0 ∧
    W.a₄ = (c.u : K)^4 * V.a₄ ∧ W.a₆ = (c.u : K)^6 * V.a₆ := by
  have hs : c.s = 0 := by simpa [variableChange_a₁] using congrArg a₁ h
  have hr : c.r = 0 := by simpa [variableChange_a₂, hs] using congrArg a₂ h
  have ht : c.t = 0 := by simpa [variableChange_a₃, hr] using congrArg a₃ h
  refine ⟨hs, hr, ht, ?_, ?_⟩
  · rw [← h, variableChange_a₄, hs, hr, ht, Units.val_inv_eq_inv_val]
    field_simp
    simp
  · rw [← h, variableChange_a₆, hr, ht, Units.val_inv_eq_inv_val]
    field_simp
    simp

section

local instance {V : WeierstrassCurve ℚ} [V.IsShortNF] {K : Type} [Field K] (i : ℚ →+* K) :
    (V.map i).IsShortNF :=
  ⟨by simp, by simp, by simp⟩

local notation "ι" => algebraMap ℚ Ω

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] [W.IsShortNF] (s : Spar p)
  (c : VariableChange (AlgebraicClosure ℚ_[p]))
  (hc : c • W.map (algebraMap ℚ (AlgebraicClosure ℚ_[p])) = s.W)

omit [W.IsElliptic] in
include hc in
private lemma fixed (g : G) : g (c.u : Ω) ^ 2 = (c.u : Ω)^2 := by
  obtain ⟨_, _, _, a, b⟩ := short_change c hc
  have k4 : g (c.u : Ω) ^ 4 = (c.u : Ω)^4 := by
    apply mul_right_cancel₀ s.ne_A
    conv_lhs => rw [← s.fix_A g]
    rw [← map_pow, ← map_mul, ← a, map_a₄]
    simp
  apply mul_right_cancel₀ (pow_ne_zero 4 c.u.ne_zero)
  conv_lhs => rw [← k4]
  rw [← pow_add, ← pow_add]
  apply mul_right_cancel₀ s.ne_B
  conv_lhs => rw [← s.fix_B g]
  rw [← map_pow, ← map_mul, ← b, map_a₆]
  simp

private def transport (hc : c • W.map ι = s.W) :
    s.W.toAffine.Point →+ (Cubic.grp W).pt ι :=
  ((Cubic.Change.hom c hc).app (RingHom.id Ω)).comp
    (Cubic.ofPt s.W (RingHom.id Ω)).toAddMonoidHom

private lemma transport_eq {u : Ω} (h : s.b.Good u) :
    ∃ e, transport s c hc (s.t u) =
      Cubic.aff W ι ((c.u : Ω)^2 * s.b.X u) ((c.u : Ω)^3 * s.b.Y u) e := by
  obtain ⟨hs, hr, ht, _⟩ := short_change c hc
  have x : Cubic.Change.xNew c (s.b.X u) = (c.u : Ω)^2 * s.b.X u := by
    simp [Cubic.Change.xNew, hr]
  have y : Cubic.Change.yNew c (s.b.X u) (s.b.Y u) = (c.u : Ω)^3 * s.b.Y u := by
    simp [Cubic.Change.yNew, hs, ht]
  rw [← x, ← y, s.t_eq h]
  exact ⟨Cubic.Change.affine c hc (s.nonsingular h).1,
    Cubic.Change.hom_aff c hc (RingHom.id Ω) (s.nonsingular h).1⟩

private lemma aff_eq_neg {K : Type} [Field K] {i : ℚ →+* K}
    {x y x' y' : K} {h h'}
    (e : x = x') (f : y = -y') :
    Cubic.aff W i x y h = -Cubic.aff W i x' y' h' := by
  apply (Cubic.ofPt W i).symm.injective
  rw [map_neg, Cubic.ofPt_symm_aff, Cubic.ofPt_symm_aff]
  unfold Affine.Point.mk
  rw [Affine.Point.neg_some, Affine.Point.some.injEq]
  exact ⟨e, by simp [Affine.negY, f]⟩

private lemma gal (g : G) (u : Ω) (n : ℤ)
    (e : (n = 1 ∧ g (c.u : Ω) = (c.u : Ω)) ∨ (n = -1 ∧ g (c.u : Ω) = -(c.u : Ω))) :
    (Cubic.grp W).map g.toRingHom (Subsingleton.elim ..)
      (transport s c hc (s.t u)) = n • transport s c hc (s.t (g u)) := by
  by_cases h : s.b.Good u
  · obtain ⟨_, p⟩ := transport_eq s c hc h
    obtain ⟨_, q⟩ := transport_eq s c hc ((s.b.good_gal g _).mpr h)
    rw [p, q, Cubic.map_aff]
    rcases e with ⟨rfl, k⟩ | ⟨rfl, k⟩
    · rw [one_smul, Cubic.aff_eq_aff]
      simp [k, h.gal_X, s.b.gal_Y]
    · rw [neg_smul, one_smul]
      apply aff_eq_neg <;> simp [k, h.gal_X, s.b.gal_Y]
      ring
  · rw [s.t_bad h, s.t_bad (by rwa [s.b.good_gal])]
    simp

include hc in
private lemma assemble (E : EC ℚ) (i : E.toGS ≅ Cubic.grp W) :
    ∃ C : E.Capstan p, C.q = s.b.Q ∧ C.Theta := by
  obtain ⟨χ, hχ⟩ := sign _ c.u.ne_zero (fixed s c hc)
  let t (u : Ω) := i.inv.app ι (transport s c hc (s.t u))
  have im u : i.hom.app ι (t u) = transport s c hc (s.t u) := by
    unfold t
    rw [← GS.comp_app, i.inv_hom_id, GS.id_app]
  have ker {u} (hu : u ≠ 0) : t u = 0 ↔ ∃ n : ℤ, u = s.b.Q^n := by
    constructor
    · intro h
      apply (s.b.F_zero hu).mp
      by_contra n
      obtain ⟨_, e⟩ := transport_eq s c hc ⟨hu, n⟩
      rw [← im, h, map_zero] at e
      exact Cubic.aff_ne_zero _ _ _ _ e.symm
    · intro h
      simp [t, (s.ker hu).mpr h]
  let C : E.Capstan p := {
    q := s.b.Q
    small := s.b.small
    q_ne := s.b.ne
    fixed := s.b.fixed
    χ := χ
    t := t
    mul := fun hu hv => by simp [t, s.mul hu hv]
    ker := ker
    gal := by
      intro g u _
      unfold t
      rw [← i.inv.naturality, gal s c hc g u _ (hχ g), map_zsmul] }
  refine ⟨C, rfl, W.map ι, inferInstance, (GS.baseChange ι).mapIso i, ?_⟩
  have good {u : Ω} (hu : u ≠ 0) (nu : C.t u ≠ 0) : s.b.Good u :=
    ⟨hu, fun h => nu ((ker hu).mpr ((s.b.F_zero hu).mp h))⟩
  have read {u : Ω} (h : s.b.Good u) {x y : Ω} {e}
      (k : i.hom.app ι (t u) = Cubic.aff W ι x y e) :
      x = (c.u : Ω)^2 * s.b.X u := by
    obtain ⟨_, g⟩ := transport_eq s c hc h
    rw [im, g, Cubic.aff_eq_aff] at k
    exact k.1.symm
  intro v hv nv
  have gv := good hv nv
  refine ⟨_, mul_ne_zero (pow_ne_zero 2 c.u.ne_zero) gv.c_ne, ?_⟩
  intro u hu nu _ _ _ _ _ _ ku kv
  have gu := good hu nu
  rw [read gu ku, read gv kv, ← mul_sub, gu.diff gv]
  change _ = _ * s.b.F (u*v) * s.b.F (u/v) / s.b.F u ^ 2
  rw [Bridge.D]
  ring

end

private lemma ofShort (E : EC ℚ) (V : WeierstrassCurve ℚ) [V.IsElliptic] [V.IsShortNF]
    (i : E.toGS ≅ Cubic.grp V) (h : 1 < ‖(V.j : ℚ_[p])‖) :
    ∃ C : E.Capstan p, ‖C.q‖ = ‖(V.j : ℚ_[p])‖⁻¹ ∧ C.Theta := by
  obtain ⟨s, hn, hj⟩ := exists_spar h
  have e : (V.map (algebraMap ℚ Ω)).j = s.W.j := by
    rw [hj, map_j, map_ratCast]
    simp
  obtain ⟨c, hc⟩ := exists_variableChange_of_j_eq _ _ e
  obtain ⟨C, k, t⟩ := assemble s c hc E i
  exact ⟨C, k.symm ▸ hn, t⟩

end Mast

end

/-- When j has negative valuation we have Tate parameters. -/
public theorem exists_capstan (E : EC ℚ) (p : Nat.Primes)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (i : E.toGS ≅ Cubic.grp W)
    (h : 1 < ‖(W.j : ℚ_[p])‖) :
    ∃ C : E.Capstan p, ‖C.q‖ = ‖(W.j : ℚ_[p])‖⁻¹ ∧ C.Theta := by
  obtain ⟨c, hc⟩ := W.exists_variableChange_isShortNF
  have e : (c • W).j = W.j := W.variableChange_j c
  rw [← e] at h ⊢
  exact Mast.ofShort E _ (i ≪≫ (Cubic.Change.iso c rfl).symm) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
