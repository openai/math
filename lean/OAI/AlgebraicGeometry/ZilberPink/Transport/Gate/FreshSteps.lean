module

import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Algebra.AlgebraicCard
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.Continuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariation
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariationProof

/-!
Clarity generalization to fresh steps; adapts *Arithmetic estimates* Jet.ClarityProof.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights Jet VolumeComparison Puiseux Grid
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Filter Real
open scoped Matrix.Norms.L2Operator _root_.Topology Alphabet
open Port FourierGates

namespace Pool
variable (p : Pool) (o : Extras) (σ : qbar →+* ℂ) (S : Bool → ℝ)

abbrev tint := Puiseux.tint (mesh p.e) S

/-- PuiseuxDomain condition through boundary. -/
def Aired := ∀ j, p.w.s (arch σ) < S j

variable {p σ S}

lemma Aired.lake (h : p.Aired σ S) (θ : Spin) :
    p.PuiseuxDomain σ (p.tint S θ) where
  s := by
    unfold tint
    rw [norm_tint]
    simp [rad,mesh,fuse]
    exact h _
  nz := norm_pos_iff.mp (by unfold tint; rw [norm_tint]; exact rad_pos ..)
  z := by
    have t := Jet.norm_tint_pow (mesh p.e) S θ false
    exact t.trans_lt (exp_strictMono (neg_lt_neg (h _)))

lemma pit_tint (θ : Spin) : p.pit (p.tint S θ) = S false := by
  have t : ‖p.tint S θ false‖ ^ p.e.val = _ := Jet.norm_tint_pow (mesh p.e) S θ false
  rw [pit,t,log_exp,neg_neg]

open Clear

-- as EtalePackets/LossProof
private lemma dense : Dense {x : Place | Transcendental ℚ (x true)} :=
  ((Algebraic.countable ℚ ℂ).dense_compl ℝ).preimage (isOpenMap_eval true)

lemma continuous_tint : Continuous (p.tint S) :=
  (tint_cont _).comp (continuous_const.prodMk continuous_id)

private lemma tube (h : p.Aired σ S) :
    ∃ r > 0, ∀ θ u, dist u (p.tint S θ) ≤ r →
        p.PuiseuxDomain σ u ∧ p.pit u ≤ S false + 1 := by
  have m : ∀ᶠ u in 𝓝ˢ (Set.range (p.tint S)),
      p.PuiseuxDomain σ u ∧ p.pit u ≤ S false + 1 := by
    rw [eventually_iff, mem_nhdsSet_iff_forall]
    rintro _ ⟨θ,rfl⟩
    have l := h.lake θ
    have c : ContinuousAt p.pit (p.tint S θ) :=
      by unfold pit
         refine ContinuousAt.neg (ContinuousAt.log ?_ (pow_ne_zero _ (norm_ne_zero_iff.mpr l.nz)))
         exact ((continuous_apply _).norm.pow _).continuousAt
    exact l.eventually.and (c.eventually (ge_mem_nhds (by rw [pit_tint]; linarith)))
  obtain ⟨r,hr,v⟩ := ((isCompact_range continuous_tint).nhdsSet_basis_uniformity
    Metric.uniformity_basis_dist_le).mem_iff.mp m
  exact ⟨r,hr,fun θ _ d => v (Set.mem_iUnion₂_of_mem (Set.mem_range_self θ)
    ((dist_comm ..).trans_le d))⟩

variable {o}

lemma MeshSubfield.arc {n d : ℕ} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X PuiseuxField}
    (h : p.MeshSubfield o n d g) {γ : ℂ → Place} {z : ℂ} (a : AnalyticAt ℂ γ z)
    (l : p.PuiseuxDomain σ (γ z)) :
    AnalyticAt ℂ (fun t => evalM σ (γ t) g) z := by
  rw [Leakage.analyticAt_l2]
  intro i j
  have df : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ (fun t => evalM σ (γ t) g i j) u := by
    filter_upwards [a.continuousAt.eventually l.eventually, a.eventually_analyticAt] with u lake an
    exact ((h.read lake le_rfl).2.2 i j).comp _ an.differentiableAt
  exact DifferentiableOn.analyticAt (s := {u | DifferentiableAt ℂ _ u})
    (fun _ hx => DifferentiableAt.differentiableWithinAt hx) df

variable (o)

/-- Finite-index uniform continuity preparation through cloud. -/
theorem clear (h : p.Aired σ S) (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C > 0, ∀ {ρ N}, 0 < ρ → 0 < N →
      ∃ δ > 0, ∀ᶠ (D : ℝ) in atTop, ∀ (d : ℕ), a*D ≤ d → (d:ℝ) ≤ b*D →
        ∀ {X : Type} [Fintype X] [DecidableEq X] (g : (Matrix X X PuiseuxField)ˣ),
          Splice (p.bits o d) n g →
          Clarified (mesh p.e) σ S C ρ N δ D g := by
  obtain ⟨r,hr,tb⟩ := tube h
  let c := S false + 1
  have cp : 0 < c := add_pos ((p.w.s.nonneg _).trans_lt (h false)) one_pos
  let H := 1 + b * (c * p.cutback n)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨2*H + 2, by positivity, ?_⟩
  intro ρ N hp hn
  let s := ρ / 2^n / 2
  have spos : 0 < s := by unfold s; positivity
  let k := N + H + n * (H + 1)
  obtain ⟨J,hJ,frac⟩ := fraction spos ha o.2.2 H (k+1)
  let R := r/2 * exp (-J)
  have hR : 0 < R := by unfold R; positivity
  have rr : R ≤ r/2 := mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by linarith))
  let u := p.tint S
  obtain ⟨δ,hd,sm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (f := u) continuous_tint) (R/2) (by positivity)
  refine ⟨δ/2, by positivity, ?_⟩
  filter_upwards [frac,eventually_ge_atTop 1,eventually_ge_atTop (p.loss o σ n c)]
    with D ft hd' big d lower upper X _ _ g hg
  have dp : (0:ℝ) < d := (mul_pos ha (by linarith)).trans_le lower
  obtain ⟨t,ht,ht'⟩ := ft
  have ctrl θ x (hx : dist x (u θ) ≤ r) : Holds (p.bits o d) n σ x (H*D) := by
    intro Y _ _ M hM
    obtain ⟨l,f⟩ := tb θ x hx
    obtain ⟨a,b',-⟩ := MeshSubfield.read hM l f
    refine ⟨a,b'.trans (exp_le_exp.mpr ?_)⟩
    rw [show H*D = D + (b*D)*(c*p.cutback n) by unfold H; ring]
    exact add_le_add big (mul_le_mul_of_nonneg_right upper (mul_nonneg cp.le (by positivity)))
  refine splice_clarified hH hp hn hd' (fun θ => ctrl θ _ ((dist_self _).trans_le hr.le)) ?_ hg
  intro θ φ near Y _ _ M node
  obtain ⟨x,hx,dθ⟩ := dense.exists_dist_lt (u θ) (half_pos hR)
  have dx : dist x (u θ) ≤ r/2 := by rw [dist_comm]; linarith
  have xm := (tb θ x (dx.trans (by linarith))).1
  have go y (dy : dist x y ≤ R) :
      Loss s (-(k+1)*D) (evalM σ y M - evalM σ x M) := by
    refine (line_loss (fun w => evalM σ w M) hJ dy ?_ t ?_).mono le_rfl ht'
    · intro γ z an dz
      have d' : dist (γ z) (u θ) ≤ r :=
        (dist_triangle _ x _).trans ((add_le_add dz dx).trans (by linarith))
      have wire : p.MeshSubfield o n d M := .seed node
      exact ⟨MeshSubfield.arc wire an (tb _ _ d').1, (ctrl _ _ d' wire).2⟩
    · intro γ eq an z
      apply le_of_mul_le_mul_left _ dp
      have hlt := Nat.cast_le (α := ℝ) |>.mpr
        (node.clip σ γ an (by rw [eq]; exact xm.wet) (by rw [eq]; exact hx) t z)
      push_cast at hlt
      refine hlt.trans ?_
      rw [← mul_assoc, mul_comm _ s]
      exact mul_le_mul_of_nonneg_right
        (ht.trans (mul_le_mul_of_nonneg_left lower spos.le)) (by positivity)
  have both := (go (u φ) (by
    have e := sm (near.trans_lt (half_lt_self hd))
    refine (dist_triangle _ (u θ) _).trans ?_
    rw [dist_comm x]
    linarith)).add (go (u θ) (by rw [dist_comm]; linarith)).neg
  rw [← sub_eq_add_neg, sub_sub_sub_cancel_right] at both
  exact both.mono (by unfold s; linarith) (by unfold k; linarith)

end Pool
end OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
