module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.More
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

-- internal

/-!
# Tile transform on Sobolev spaces

Exact analysis, synthesis and Parseval identities. Also analysis/synthesis
with auxiliary windows satisfying only an upper square bound.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

set_option autoImplicit false

open Torus
open scoped Real ComplexConjugate

variable {d : ℕ} (g : Grid d)

theorem proper_scale : g.scale.Proper := /-impl-/
  (proper_tor d).pi g.Cell

theorem window_fast (c : g.Cell) : Fast (g.window c) := /-impl-/
  (g.win_test c).fast

theorem conjD_window (c : g.Cell) : conjD (g.window c) = g.window c := /-impl-/
  conjD_fcr _

theorem syn_window (c : g.Cell) : syn (g.window c) = fun x => (g.win c x : ℂ) := /-impl-/
  (g.win_test c).syn_fc

theorem atom_fast (t : g.Idx) : Fast (g.atom t) := /-impl-/
  (g.wavelet_test t).fast

theorem syn_atom (t : g.Idx) : syn (g.atom t) = g.wavelet t := /-impl-/
  (g.wavelet_test t).syn_fc

theorem atom_apply (t : g.Idx) (k : Z d) : g.atom t k = g.window t.1 (k - t.2) := /-impl-/ by
  exact congrFun (fc_wave_mul _ (fun x => (g.win t.1 x : ℂ))) k

variable {s : ℝ} {u : D d} {v : g.Coeff}

theorem packWith_eq : g.packWith (fun c x => g.win c x) = g.pack := /-impl-/ by
  funext u t
  change mulD (conjD (g.window t.1)) u t.2 = _
  rw [conjD_window]
  rfl

theorem unpackWith_eq : g.unpackWith (fun c x => g.win c x) = g.unpack := /-impl-/
  rfl

-- begin internal

private def cells (v : g.Coeff) (c : g.Cell) : D d := fun k => v (c, k)

private lemma cells_bd {r : ℝ} :
    g.scale.Bd s v r ↔ ((tor d).pi g.Cell).Bd s (g.cells v) r :=
  ⟨fun h => ⟨h.toSq, fun _ => trivial⟩, fun h => ⟨h.toSq, trivial⟩⟩

private lemma cells_has (hv : g.scale.Has s v) :
    ((tor d).pi g.Cell).Has s (g.cells v) :=
  (g.cells_bd.mp hv.bd).has

private lemma pair_cells {w : g.Coeff} (hv : g.scale.Has s v) (hw : g.scale.Has (-s) w) :
    g.scale.pair v w = ∑ c, (tor d).pair (g.cells v c) (g.cells w c) := by
  simpa only [tsum_fintype] using! (g.cells_has hv).pair_pi (g.cells_has hw)

-- end internal

section Auxiliary
variable {ψ : g.Cell → X d → ℂ}

theorem packWith_op (hψ : ∀ c, Test (ψ c)) (s : ℝ) :
    ∃ C, (tor d).Op s g.scale s (g.packWith ψ) C := /-impl-/ by
  choose C h using fun c => (hψ c).fast.conjD.op s
  refine ⟨√(∑ c, C c ^ 2), ?_, ?_, ?_⟩
  · exact fun hx hy => funext fun t => congrFun ((h t.1).add hx hy) t.2
  · exact fun z _ hx => funext fun t => congrFun ((h t.1).smul z hx) t.2
  · intro x r hx
    have hb := HScale.bd_pi_finite (fun c => (h c).bd hx)
    simp only [mul_pow, ← Finset.sum_mul, Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq hx.nonneg] at hb
    exact g.cells_bd.mpr hb

theorem unpackWith_op (hψ : ∀ c, Test (ψ c)) (s : ℝ) :
    ∃ C, g.scale.Op s (tor d) s (g.unpackWith ψ) C := /-impl-/ by
  choose C h using fun c => (hψ c).fast.op s
  unfold unpackWith
  refine ⟨∑ c, C c, ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ =>
      (h c).add ((g.cells_has hx).eval c) ((g.cells_has hy).eval c)
  · intro z x hx
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => (h c).smul z ((g.cells_has hx).eval c)
  · intro x r hx
    rw [Finset.sum_mul]
    exact HScale.bd_sum fun c _ => (h c).bd ((g.cells_bd.mp hx).eval c)

theorem packWith_pair (hψ : ∀ c, Test (ψ c)) (hu : (tor d).Has s u)
    (hv : g.scale.Has (-s) v) :
    g.scale.pair (g.packWith ψ u) v = (tor d).pair u (g.unpackWith ψ v) := /-impl-/ by
  obtain ⟨_, hp⟩ := g.packWith_op hψ s
  rw [g.pair_cells (hp.has hu) hv, tor_pair, unpackWith, pair_sum]
  · apply Finset.sum_congr rfl
    intro c _
    change (tor d).pair (mulD (conjD (fc (ψ c))) u) _ = _
    rw [tor_pair, conjD_mulD, conjD_conjD, mulD_comm]
    exact pair_mulD (hu.conjD.compat₃_fast ((g.cells_has hv).eval c) (by simp)
      (hψ c).fast).swap.rotate
  · exact fun c _ => hu.conjD.compat ((hψ c).fast.has_mulD ((g.cells_has hv).eval c)) (by simp)

-- begin internal

private def total (ψ : g.Cell → X d → ℂ) (x : X d) :=
  ∑ c, ψ c x * conj (ψ c x)

/-- Synthesis ∘ analysis gives multiplication by the sum of squares
(by associativity), on any distribution. -/
private lemma reconstruct (hψ : ∀ c, Test (ψ c)) (hu : Slow u) :
    g.unpackWith ψ (g.packWith ψ u) = mulD (fc (g.total ψ)) u := by
  have h c := (hψ c).mul (hψ c).conjugate
  unfold total
  rw [fc_sum _ (fun i _ => (h i).integrable), sum_mulD _ (fun i _ => (hu.compat (h i).fast).symm)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fc_mul_test (hψ i).integrable (hψ i).conjugate, fc_conj,
    mulD_assoc (hu.compat₃ (hψ i).fast (hψ i).fast.conjD).rotate]
  rfl

private lemma norm_sq {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E) (x : E) :
    S.norm 0 x ^ 2 = ‖S.pair x x‖ := by
  have : S.pair x x = ((S.norm 0 x ^ 2 : ℝ) : ℂ) := by
    rw [S.norm_sq, Complex.ofReal_tsum]
    exact tsum_congr fun i => by simp [Complex.conj_mul', Real.rpow_zero]
  rw [this, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

-- end internal

/-- Bessel estimate with smooth auxiliary windows. Via `reconstruct`,
the `L²` bound for the corresponding multiplication operator suffices. -/
theorem packWith_bessel (hψ : ∀ c, Test (ψ c)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ∑ c, ‖ψ c x‖ ^ 2 ≤ C ^ 2) :
    (tor d).Op 0 g.scale 0 (g.packWith ψ) C := /-impl-/ by
  obtain ⟨_, op⟩ := g.packWith_op hψ 0
  refine ⟨op.add, op.smul, fun {x r} hx => ?_⟩
  have ht : Test (g.total ψ) := Test.sum _ fun i _ => (hψ i).mul (hψ i).conjugate
  have ht' y : ‖g.total ψ y‖ ≤ C ^ 2 := by
    refine (norm_sum_le ..).trans (le_trans ?_ (h y))
    simp [sq]
  have hy := op.has hx.has
  apply hy.bd.mono
  apply le_of_sq_le_sq _ (mul_nonneg hC hx.nonneg)
  rw [norm_sq, g.packWith_pair hψ hx.has (by simpa using hy), g.reconstruct hψ hx.has.slow,
    show (C * r) ^ 2 = r * (C ^ 2 * r) by ring]
  apply hx.pair_norm_le
  rw [neg_zero]
  exact (CBdD.of_fc ht.per (CBd.zero_iff.mpr ⟨ht.continuous, ht'⟩)).op_zero.bd hx

theorem unpackWith_bessel (hψ : ∀ c, Test (ψ c)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ∑ c, ‖ψ c x‖ ^ 2 ≤ C ^ 2) :
    g.scale.Op 0 (tor d) 0 (g.unpackWith ψ) C := /-impl-/ by
  obtain ⟨_, op⟩ := g.unpackWith_op hψ 0
  refine ⟨op.add, op.smul, fun {x r} hx => ?_⟩
  have hy := op.has hx.has
  apply hy.bd.mono
  have h' := ((g.packWith_bessel hψ hC h).bd hy.bd).pair_norm_le
    (show g.scale.Bd (-0) x r by simpa using hx)
  rw [g.packWith_pair hψ hy (by simpa using hx.has), ← norm_sq] at h'
  nlinarith only [h', mul_nonneg hC hx.nonneg]

end Auxiliary

theorem pack_op (s : ℝ) : ∃ C, (tor d).Op s g.scale s g.pack C := /-impl-/ by
  rw [← packWith_eq]
  exact g.packWith_op g.win_test s

theorem unpack_op (s : ℝ) : ∃ C, g.scale.Op s (tor d) s g.unpack C := /-impl-/
  g.unpackWith_op g.win_test s

theorem pack_has (hu : (tor d).Has s u) : g.scale.Has s (g.pack u) := /-impl-/ by
  obtain ⟨_, op⟩ := g.pack_op s
  exact op.has hu

theorem unpack_has (hv : g.scale.Has s v) : (tor d).Has s (g.unpack v) := /-impl-/ by
  obtain ⟨_, op⟩ := g.unpack_op s
  exact op.has hv

theorem pack_fast (hu : (tor d).Fast u) : g.scale.Fast (g.pack u) := /-impl-/
  fun _ => g.pack_has (hu _)

theorem unpack_fast (hv : g.scale.Fast v) : (tor d).Fast (g.unpack v) := /-impl-/
  fun _ => g.unpack_has (hv _)

theorem pack_pair (hu : (tor d).Has s u) (hv : g.scale.Has (-s) v) :
    g.scale.pair (g.pack u) v = (tor d).pair u (g.unpack v) := /-impl-/ by
  rw [← packWith_eq]
  exact g.packWith_pair g.win_test hu hv

/-- Analysis is testing against atoms. Even a formal identity beyond distributions. -/
theorem pack_eq (u : D d) (t : g.Idx) :
    g.pack u t = (tor d).pair (g.atom t) u := /-impl-/ by
  rw [pack, mulD_comm]
  refine tsum_congr fun l => ?_
  change u l * _ = conj (g.atom t l) * u l
  rw [atom_apply, mul_comm, ← congrFun (g.conjD_window t.1) (t.2 - l)]
  simp [conjD]

-- begin internal

private lemma fiber_sum {f : g.Idx → ℂ} {z : g.Cell → ℂ}
    (h : ∀ c, HasSum (fun k => f (c, k)) (z c)) : HasSum f (∑ c, z c) := by
  have hs : Summable f :=
    ((summable_prod_of_nonneg (f := fun t => ‖f t‖) (fun _ => norm_nonneg _)).mpr
      ⟨fun c => (h c).summable.norm, (hasSum_fintype _).summable⟩).of_norm
  rw [← (hs.hasSum.prod_fiberwise h).unique (hasSum_fintype z)]
  exact hs.hasSum

-- end internal

/-- Synthesis is a linear combination of atoms, with absolute convergence
at each Fourier coefficient. -/
theorem unpack_apply (hv : g.scale.Reg v) (k : Z d) :
    HasSum (fun t => v t * g.atom t k) (g.unpack v k) := /-impl-/ by
  obtain ⟨s, hv⟩ := hv
  rw [unpack, Finset.sum_apply]
  refine g.fiber_sum fun c => ?_
  rw [mulD_comm]
  simp only [atom_apply]
  exact (((g.cells_has hv).eval c).slow.compat (g.window_fast _) k).hasSum

/-- Exact reconstruction. -/
theorem unpack_pack (hu : (tor d).Reg u) : g.unpack (g.pack u) = u := /-impl-/ by
  have h : g.total (fun c x => g.win c x) = fun _ => 1 := by
    funext x
    simpa [total, sq] using congrArg Complex.ofReal (g.sum_win_sq x)
  rw [← packWith_eq, ← unpackWith_eq, g.reconstruct g.win_test hu.slow, h, fc_const,
    mulD_comm, mulD_single]
  simp

theorem pack_has_iff (hu : (tor d).Reg u) (s : ℝ) :
    g.scale.Has s (g.pack u) ↔ (tor d).Has s u := /-impl-/ by
  exact ⟨fun h => g.unpack_pack hu ▸ g.unpack_has h, g.pack_has⟩

theorem pack_pair_pack {u' : D d} (hu : (tor d).Has s u) (hu' : (tor d).Has (-s) u') :
    g.scale.pair (g.pack u) (g.pack u') = (tor d).pair u u' := /-impl-/ by
  rw [g.pack_pair hu (g.pack_has hu'), g.unpack_pack hu'.reg]

/-- Parseval. -/
theorem pack_norm (hu : (tor d).Has 0 u) :
    g.scale.norm 0 (g.pack u) = (tor d).norm 0 u := /-impl-/ by
  have h := g.pack_pair_pack hu (show (tor d).Has (-0) u by simpa using hu)
  exact (sq_eq_sq₀ (g.scale.norm_nonneg ..) ((tor d).norm_nonneg ..)).mp (by
    rw [norm_sq, norm_sq, h])

theorem pack_op_zero : (tor d).Op 0 g.scale 0 g.pack 1 := /-impl-/ by
  rw [← packWith_eq]
  apply g.packWith_bessel g.win_test zero_le_one
  simp [sum_win_sq]

theorem unpack_op_zero : g.scale.Op 0 (tor d) 0 g.unpack 1 := /-impl-/ by
  rw [← unpackWith_eq]
  apply g.unpackWith_bessel g.win_test zero_le_one
  simp [sum_win_sq]

section Vectors
variable {ι : Type} [Countable ι] {u : ι → D d} {v : ι → g.Coeff}

theorem unpackV_packV (hu : ((tor d).pi ι).Reg u) : g.unpackV (g.packV u) = u := /-impl-/ by
  obtain ⟨_, hu⟩ := hu
  exact funext fun i => g.unpack_pack (hu.eval i).reg

theorem packV_pair (hu : ((tor d).pi ι).Has s u) (hv : (g.scale.pi ι).Has (-s) v) :
    (g.scale.pi ι).pair (g.packV u) v = ((tor d).pi ι).pair u (g.unpackV v) := /-impl-/ by
  obtain ⟨_, h⟩ := g.pack_op s
  obtain ⟨_, h'⟩ := g.unpack_op (-s)
  have hu' : (g.scale.pi ι).Has s (g.packV u) := (h.pi ι).has hu
  have hv' : ((tor d).pi ι).Has (-s) (g.unpackV v) := (h'.pi ι).has hv
  rw [hu'.pair_pi hv, hu.pair_pi hv']
  exact tsum_congr fun i => g.pack_pair (hu.eval i) (hv.eval i)

theorem packV_norm (hu : ((tor d).pi ι).Has 0 u) :
    (g.scale.pi ι).norm 0 (g.packV u) = ((tor d).pi ι).norm 0 u := /-impl-/ by
  have h : (g.scale.pi ι).Has 0 (g.packV u) := (g.pack_op_zero.pi ι).has hu
  apply (sq_eq_sq₀ (HScale.norm_nonneg ..) (HScale.norm_nonneg ..)).mp
  rw [h.pi_norm_sq, hu.pi_norm_sq]
  exact tsum_congr fun i => congrArg (· ^ 2) (g.pack_norm (hu.eval i))

theorem packV_op_zero : ((tor d).pi ι).Op 0 (g.scale.pi ι) 0 g.packV 1 := /-impl-/
  g.pack_op_zero.pi _

theorem unpackV_op_zero : (g.scale.pi ι).Op 0 ((tor d).pi ι) 0 g.unpackV 1 := /-impl-/
  g.unpack_op_zero.pi _

end Vectors

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
