module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp

-- internal

/-!
# Multiplication on H^s by C^k coefficients

`op_mulD_cBd`: bounded on Sobolev levels [-k,k], with constant times
the C^k bound. First prove for +k by induction: use Plancherel at 0,
then Leibniz in coefficient space. Obtain -k by transposing the bound;
interpolate. We also prove associativity and compatibility with pairing.
For other regimes see `Sob.Products`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

variable {d k l : ℕ} {u v w : D d} {a b s : ℝ}

namespace CBdD

theorem of_fc {f : X d → ℂ} (pf : Per f) (hf : CBd k f a) : CBdD k (fc f) a := /-impl-/
  ⟨_, pf, hf, rfl⟩

theorem mono (hu : CBdD k u a) (hab : a ≤ b) : CBdD k u b := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  exact of_fc pf (hf.mono hab)

theorem lower (hu : CBdD k u a) (hl : l ≤ k) : CBdD l u a := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  exact of_fc pf (hf.lower hl)

theorem nonneg (hu : CBdD k u a) : 0 ≤ a := /-impl-/ by
  obtain ⟨_, _, hf, _⟩ := hu
  exact hf.nonneg

theorem dps (hu : CBdD k u a) (w : List (Fin d)) (hl : l + w.length ≤ k) :
    CBdD l (dps w u) a := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  have h : w.length ≤ k := by omega
  rw [← fc_pds pf w (hf.reg.of_le (by exact_mod_cast h))]
  exact of_fc (pf.pds w) (hf.pds w hl)

theorem dp (hu : CBdD (k+1) u a) (i : Fin d) : CBdD k (dp i u) a := /-impl-/
  hu.dps [i] le_rfl

theorem const (z : ℂ) : CBdD k (fc (fun _ : X d => z)) ‖z‖ := /-impl-/
  of_fc (per_const z) (CBd.const z)

theorem zero : CBdD k (0 : D d) 0 := /-impl-/ by
  simpa [fc_const] using (const (d := d) (k := k) 0)

theorem add (hu : CBdD k u a) (hv : CBdD k v b) : CBdD k (u+v) (a+b) := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  obtain ⟨_, pg, hg, rfl⟩ := hv
  rw [← fc_add (integrable_μ hf.continuous) (integrable_μ hg.continuous)]
  exact of_fc (pf.add pg) (hf.add hg)

theorem neg (hu : CBdD k u a) : CBdD k (-u) a := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  rw [← fc_neg]
  exact of_fc pf.neg hf.neg

theorem sub (hu : CBdD k u a) (hv : CBdD k v b) : CBdD k (u-v) (a+b) := /-impl-/ by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem smul (hu : CBdD k u a) (c : ℂ) : CBdD k (c • u) (‖c‖ * a) := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  rw [← fc_smul]
  exact of_fc (pf.const_smul _) (hf.const_smul _)

theorem conjD (hu : CBdD k u a) : CBdD k (conjD u) a := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  rw [← fc_conj]
  apply of_fc (pf.comp _)
  simpa using! hf.clm Complex.conjLIE.toLinearIsometry.toContinuousLinearMap

theorem transD (hu : CBdD k u a) (x : X d) : CBdD k (transD x u) a := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  rw [← fc_translate pf]
  exact of_fc (pf.translate _) (hf.translate _)

theorem mulD (hu : CBdD k u a) (hv : CBdD k v b) :
    CBdD k (mulD u v) (2^k * a * b) := /-impl-/ by
  obtain ⟨_, pf, hf, rfl⟩ := hu
  obtain ⟨_, pg, hg, rfl⟩ := hv
  rw [← fc_mul (memLp_μ hf.continuous _) (memLp_μ hg.continuous _)]
  exact of_fc (pf.mul pg) (hf.smul hg)

end CBdD

-- begin internal

private lemma op_mk (hu : (tor d).Has (-s) u)
    (h : ∀ {v b}, (tor d).Bd s v b → (tor d).Bd s (mulD u v) (a*b)) :
    (tor d).Op s (tor d) s (mulD u) a :=
  ⟨fun hx hy => mulD_add (hu.compat hx (by simp)) (hu.compat hy (by simp)),
    fun _ _ _ => mulD_smul .., h⟩

-- end internal

theorem op_fc_mul {g : X d → ℂ} (hg : AEStronglyMeasurable g (μ d))
    (hb : ∀ᵐ x ∂μ d, ‖g x‖ ≤ a) :
    (tor d).Op 0 (tor d) 0 (mulD (fc g)) a := /-impl-/ by
  obtain ⟨_, ha⟩ := hb.exists
  have hm : MemLp g 2 (μ d) := MemLp.of_bound hg a hb
  refine op_mk (by simpa using has_fc hm) (fun {v} _ hv => ?_)
  have h := bd_fc_mul (memLp_reprD v) hg hb
  rw [fc_mul hm (memLp_reprD v), fc_reprD hv.has] at h
  exact h.mono (mul_le_mul_of_nonneg_left hv.norm_le ((norm_nonneg _).trans ha))

namespace CBdD

theorem op_zero (hu : CBdD k u a) :
    (tor d).Op 0 (tor d) 0 (Torus.mulD u) a := /-impl-/ by
  obtain ⟨f, _, hf, rfl⟩ := hu
  exact op_fc_mul hf.continuous.aestronglyMeasurable (.of_forall hf.le)

theorem bd_zero (hu : CBdD k u a) : (tor d).Bd 0 u a := /-impl-/ by
  simpa [Torus.mulD_single] using hu.op_zero.bd (bd_single 0 0 1)

theorem bd (hu : CBdD k u a) : (tor d).Bd k u ((d+1 : ℝ)^k * a) := /-impl-/ by
  simpa using bd_of_dps k (s := 0) fun w hw =>
    (hu.dps w (l := 0) (by simpa)).bd_zero

theorem has (hu : CBdD k u a) : (tor d).Has k u := /-impl-/
  hu.bd.has

end CBdD

theorem Fast.cBdD (hu : Fast u) (k : ℕ) : ∃ a, CBdD k u a := /-impl-/ by
  obtain ⟨a, h⟩ := hu.test.per.cBd (hu.test.reg_nat k)
  exact ⟨a, syn u, hu.test.per, h, hu.fc_syn⟩

-- begin internal

private lemma op_nat (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : D d} {a}, CBdD k u a →
      (tor d).Op k (tor d) k (mulD u) (C*a) := by
  induction k with
  | zero => exact ⟨1, zero_lt_one, fun hu => by simpa using hu.op_zero⟩
  | succ k ih =>
    obtain ⟨C, hC, H⟩ := ih
    refine ⟨√(d+1)*(C+C), by positivity, fun {u a} hu => ?_⟩
    apply op_mk (hu.has.lower (neg_le_self (by positivity)))
    rw [Nat.cast_succ]
    intro v b hv
    have hu' := hu.lower (Nat.le_succ k)
    have hv' := hv.lower (show (k : ℝ) ≤ k+1 by simp)
    have h := (H hu').bd hv'
    rw [mul_assoc _ (C+C), mul_assoc _ (_ * a), add_mul, add_mul]
    refine bd_of_dp_uniform (h.mono (le_add_of_nonneg_right h.nonneg)) (fun i => ?_)
    have g : (tor d).Bd k (dp i v) b := by simpa using hv.dp i
    rw [dp_mulD i ((hu.dp i).has.compat hv'.has (by positivity))
      (hu'.has.compat g.has (by positivity))]
    exact ((H (hu.dp i)).bd hv').add ((H hu').bd g)

private lemma ext_pair_fast (h : ∀ z, Fast z → pair u z = pair v z) : u = v := by
  funext k
  simpa [pair_single] using h _ (Fast.single (-k) 1)

-- Transpose a multiplication bound at -s. The resulting representative
-- coincides with mulD: test against Fast data so triple products converge.

private lemma transpose_mulD (hv : (tor d).Has (-s) v)
    (H : (tor d).Op (-s) (tor d) (-s) (mulD v) b)
    (hu : (tor d).Bd s u a) :
    (tor d).Bd s (mulD v u) (b*a) ∧
      ∀ w, (tor d).Has (-s) w → pair (mulD u v) w = pair u (mulD v w) := by
  obtain ⟨z, hz, p⟩ := dual (s := -s) (fun w => pair u (mulD v w)) le_rfl
    (mul_nonneg H.nonneg hu.nonneg)
    (fun x y hx hy => by
      rw [H.add hx hy]
      exact pair_add (hu.has.compat (H.has hx) (by simp)) (hu.has.compat (H.has hy) (by simp)))
    (fun c x hx => by rw [H.smul c hx, pair_smul, smul_eq_mul])
    (fun x hx => (hu.tor_pair_le (H.bd hx.bd)).trans_eq (by ring))
  have eq : mulD u v = z := by
    apply ext_pair_fast
    intro w hw
    rw [pair_mulD (hu.has.compat₃_fast hv (by simp) hw), p w (hw.has _), pair_comm]
  rw [mulD_comm v u, eq]
  exact ⟨by simpa using hz, fun w hw => (pair_comm ..).trans (p w hw).symm⟩

-- end internal

set_option backward.isDefEq.respectTransparency.types false in
theorem op_mulD_cBd (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : D d} {a s}, CBdD k u a → |s| ≤ (k : ℝ) →
      (tor d).Op s (tor d) s (Torus.mulD u) (C*a) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := op_nat d k
  refine ⟨C, hC, fun {u a s} hu hs => ?_⟩
  have Hpos := h hu
  have Hneg : (tor d).Op (-k) (tor d) (-k) (mulD u) (C*a) := by
    have hx : (tor d).Has (- -(k : ℝ)) u := by simpa using hu.has
    exact op_mk hx fun hb => (transpose_mulD hx (by simpa using Hpos) hb).1
  exact Hneg.interp_solid_mem Hpos (abs_le.mp hs)

theorem CBdD.has_mulD (hu : CBdD k u a) (hv : (tor d).Has s v) (hs : |s| ≤ k) :
    (tor d).Has s (Torus.mulD u v) := /-impl-/ by
  obtain ⟨_, _, h⟩ := op_mulD_cBd d k
  exact (h hu hs).has hv

theorem Fast.op (hu : Fast u) (s : ℝ) :
    ∃ C, (tor d).Op s (tor d) s (Torus.mulD u) C := /-impl-/ by
  obtain ⟨_, _, h⟩ := op_mulD_cBd d ⌈|s|⌉₊
  obtain ⟨_, g⟩ := hu.cBdD ⌈|s|⌉₊
  exact ⟨_, h g (Nat.le_ceil _)⟩

theorem Fast.has_mulD (hu : Fast u) (hv : (tor d).Has s v) :
    (tor d).Has s (Torus.mulD u v) := /-impl-/ by
  obtain ⟨_, H⟩ := hu.op s
  exact H.has hv

theorem pair_mulD_cBd (hu : (tor d).Has s u) (hv : CBdD k v a)
    (hw : (tor d).Has (-s) w) (hs : |s| ≤ k) :
    pair (mulD u v) w = pair u (mulD v w) := /-impl-/ by
  obtain ⟨_, _, h⟩ := op_mulD_cBd d k
  have hneg : |-s| ≤ k := by simpa
  exact (transpose_mulD (hv.has.lower (le_trans (le_abs_self _) hneg)) (h hv hneg) hu.bd).2 w hw

theorem mulD_assoc_cBd (hu : (tor d).Has s u) (hv : CBdD k v a)
    (hw : CBdD k w b) (hs : |s| ≤ k) :
    mulD (mulD u v) w = mulD u (mulD v w) := /-impl-/ by
  apply ext_pair_fast
  intro z hz
  have huv : (tor d).Has s (mulD u v) := by
    rw [mulD_comm]
    exact hv.has_mulD hu hs
  rw [pair_mulD_cBd huv hw (hz.has _) hs,
    pair_mulD_cBd hu hv (hw.has_mulD (hz.has _) (by simpa)) hs,
    pair_mulD_cBd hu (hv.mulD hw) (hz.has _) hs,
    mulD_assoc (hv.has.compat₃_fast hw.has (by positivity) hz)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
