module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Reservoir
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Polar
import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.EvalLift
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Integral
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FrameDual
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IterBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.ManySections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval

/-!
# Producing the vacuum supply

Use a two-stage push. The first, of variable scale, produces bounded bundles.
A single further push, fixed scale, gives functional lifts by probing with a
single ample twist before this push and using splitting of its evaluation.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)
open ModSh

private lemma probe [IsAlgClosed k] (L : B.X.Line) :
    ∃ m : ℕ, ∀ᶠ T : ℕ in atTop,
      (L.toMod.fwd (B.Q.pow m).hom).EvalComplete (B.F.H ^ T).toMod B.π := by
  let f n := (B.Q.pow n).hom
  have hh n : IsHomeomorph (f n) :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨(f n).continuous, (f n).isClosedMap, (f n).injective, (f n).surjective⟩
  obtain ⟨m,hm⟩ := (L.vb.eventually_evalSplit B.π _ B.Q_contractive f
    B.Q.pow_zero_hom B.Q.pow_succ_hom hh (fun n => L.vb.fwd (f n))).exists
  refine ⟨m, ?_⟩
  simpa only [zpow_natCast] using
    tendsto_natCast_atTop_atTop.eventually
      (hm.eventually_evalComplete (L.vb.fwd _) B.surface.ample)

private lemma push_probes [IsAlgClosed k] (b : ℤ) :
    ∃ m : ℕ, ∀ᶠ T : ℕ in atTop,
      ∀ {M : B.X.Mod}, M.HasBound B.F.H b → ∀ {r}, M.VBOfRank r →
        (M.fwd (B.Q.pow m).hom).EvalComplete (B.F.H ^ T).toMod B.π := by
  obtain ⟨C,-,gen⟩ := B.polarized_X.regular_generated
  obtain ⟨m,hm⟩ := B.probe (B.F.H ^ (b+C))
  refine ⟨m, ?_⟩
  filter_upwards [hm] with T hT M hM r hr
  let x := genericPoint B.X
  obtain ⟨f,hf⟩ := (gen hM.vb.dual.fp hM.regular_dual _ le_rfl).dual_frame_at hr x
  refine hT.fwd_of_probes f (fun s hs => hM.vb.sections_stalk_injective x (hf.1 ?_))
  funext i
  exact congrArg (fun t => t x ()) ((hs i).trans (map_zero (f i).sections).symm)

private lemma first_pool :
    ∃ b : ℤ, 0 ≤ b ∧ ∀ (n : ℕ) (c : ℕ), c ≤ q^n →
      (B.pool (B.Q.pow n) c).HasBound B.F.H b := by
  obtain ⟨C,hC,push⟩ := B.polarized_X.bound_iter B.Q.hom (q := q)
    (by rw [B.Q.line_H, zpow_natCast]) (by exact_mod_cast B.q_ge)
    (fun n => (B.Q.pow n).hom) B.Q.pow_zero_hom B.Q.pow_succ_hom
  obtain ⟨b,hb,h⟩ := B.X.𝒪.vb_self.exists_bound B.polarized_X
  refine ⟨b+1+C, by omega, fun n c hc => ?_⟩
  have hc' : (c : ℤ) ≤ (q : ℤ)^n := by exact_mod_cast hc
  have t := h.line c
  rw [zpow_natCast, abs_of_nonneg (by positivity : (0:ℤ) ≤ c)] at t
  refine push t n ?_
  rw [mul_add, mul_one]
  refine add_le_add (le_mul_of_one_le_left hb ?_) hc'
  exact one_le_pow₀ (by have := B.q_ge; omega)

private lemma pool_add (n m u c : ℕ) :
    Nonempty ((((B.pool (B.Q.pow n) c).twist (B.F.H ^ u)).fwd (B.Q.pow m).hom).Equiv
      (B.pool (B.Q.pow (n+m)) (q^n*u+c))) := by
  unfold pool
  refine ⟨((fwdTwist _ _ _).fwd _).trans ((fwdComp ..).trans ?_)⟩
  rw [B.Q.pow_add_hom, map_pow, (B.Q.pow n).line_H, pow_add, pow_mul]
  exact (((twistSelf _).symm.twist _).trans <|
    (twistTwist ..).trans (twistSelf _)).fwd _

private lemma seed :
    ∃ u : ℕ, ∃ b : ℤ, 0 ≤ b ∧ ∀ n c : ℕ, c ≤ q^n →
      let M := (B.pool (B.Q.pow n) c).twist (B.F.H ^ u)
      M.HasBound B.F.H b ∧ M.Generated ∧ M.Acyclic ∧ ∃ r, M.VBOfRank r := by
  obtain ⟨b,hb,h⟩ := B.first_pool
  obtain ⟨C,hC,gen⟩ := B.polarized_X.regular_generated
  let u := (b+C).toNat
  refine ⟨u,b+|(u:ℤ)|,by positivity,fun n c hc => ?_⟩
  rw [← zpow_natCast]
  have p := h n c hc
  exact ⟨p.twist _, gen p.vb.fp p.regular _ (by omega), p.regular _ (by omega),
    _, (((B.F.H ^ c).vbOfRank).fwd _ (B.Q.pow n).finrank).twist _⟩

private lemma fill {m T : ℕ} {E M : B.X.Mod} {b : ℤ}
    (e : (M.fwd (B.Q.pow m).hom).Equiv E)
    (gen : M.Generated) (acyc : M.Acyclic) {r : ℕ} (hr : M.VBOfRank r)
    (hb : (M.fwd (B.Q.pow m).hom).HasBound B.F.H b) (hT : b ≤ T)
    (ev : (M.fwd (B.Q.pow m).hom).EvalComplete (B.F.H ^ T).toMod B.π) :
    B.Reservoir b T (((q^m)^2 : ℕ) : ℝ)⁻¹ E := by
  have hd : ((q^m)^2 : ℕ) ≠ 0 := (pow_pos (B.Q.pow m).pos _).ne'
  have bound := hb.of_equiv e
  have heq i : E.h B.π i = M.h B.π i := by
    rw [← e.h_eq, h_fwd B.π hr.vb.qc, Panel.Tilt.Over.pow B.Q_over]
  refine ⟨bound, ?_, ?_, ev.equiv_source e, _, (hr.fwd _ (B.Q.pow m).finrank).of_equiv e, ?_⟩
  · rw [← bound.vb.fp.h_eq_zero_iff B.π, heq]
    exact h_eq_zero _ (acyc _ (by decide))
  · rw [← zpow_natCast]
    exact bound.regular _ (by omega) _ (by decide)
  · rw [heq, Nat.cast_mul, inv_mul_cancel_left₀ (by exact_mod_cast hd)]
    exact_mod_cast gen.rank_le_h hr B.π

/-- Supply of outer vacuum reservoirs. Here the outer exponent is n+m,
wc = q^n*u and the allowed extra twist is c ≤ q^n. -/
public lemma supply [IsAlgClosed k] :
    ∃ u m : ℕ, ∃ b : ℤ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ T : ℕ in atTop, ∀ n c : ℕ, c ≤ q^n →
      B.Reservoir b T ρ (B.pool (B.Q.pow (n+m)) (q^n*u+c)) := by
  obtain ⟨u,b,hb,h⟩ := B.seed
  obtain ⟨m,ev⟩ := B.push_probes b
  have hm : 0 < (q^m : ℕ) := (B.Q.pow m).pos
  obtain ⟨C,-,push⟩ := B.polarized_X.bound_push (B.Q.pow m).hom B.polarized_X
    (q := ((q^m : ℕ) : ℤ)) (by rw [(B.Q.pow m).line_H, zpow_natCast]) (by omega)
  refine ⟨u,m,b+C,(((q^m)^2 : ℕ) : ℝ)⁻¹,?_,?_⟩
  · exact inv_pos.mpr (Nat.cast_pos.mpr (pow_pos hm 2))
  · filter_upwards [ev, eventually_ge_atTop (b+C).toNat] with T ev' hT n c hc
    obtain ⟨bound,gen,acyc,r,hr⟩ := h n c hc
    obtain ⟨e⟩ := B.pool_add n m u c
    exact B.fill e gen acyc hr (push bound (le_mul_of_one_le_left hb (by omega)))
      (by omega) (ev' bound hr)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
