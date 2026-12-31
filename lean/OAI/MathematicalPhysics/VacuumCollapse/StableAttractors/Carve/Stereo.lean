module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Stereo pairs under coordinate changes and perturbations

Pullback, rescaling of the frequency, and nearby existence for small
perturbations of the metric and frequency. For the latter (`Stereo.perturb`):
project to Lorenz gauge using a partner covector that pairs to 1 with the
frequency; orthogonalize the second tensor against the first for de Witt;
then normalize the second energy to the first. Though the pairing is
indefinite, at each step the relevant energies remain positive since they
limit to the energy of the starting pair.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Stereo

set_option autoImplicit false

public section
noncomputable section

open ER Filter Topology
open scoped Accelerate

lemma pull {g : Ten ℝ} {q : X 4} {v : Fin 2 → Ten ℝ}
    (h : Stereo g q v) {A : Mat 4} (hA : A.det ≠ 0) :
    Stereo (pullSym A g) (A.tp.mv q) (fun i => pullSym A (v i)) := by
  obtain ⟨d, hd, hp⟩ := h.pair
  exact ⟨fun i => by rw [symC_pull hA, h.lorenz, Mat.mv_zero],
    d, hd, fun i l => by rw [deWitt_pull hA, hp]⟩

open scoped ER.PolyRel.Tactic

open ER.Raw

variable {g : Ten ℝ} {q : X 4} {v : Fin 2 → Ten ℝ}

lemma scale (h : Stereo g q v) (r : ℝ) : Stereo g (r • q) v := by
  refine ⟨fun i => ?_, h.pair⟩
  have hm' (u : Ten ℝ) (x) : mv u (r • x) = r • mv u x := Mat.mv_smul _ _ _
  have hz := congrArg (r • ·) (h.lorenz i)
  simpa only [symC, hm', smul_sub, smul_zero, smul_comm _ r] using hz

private abbrev V := Ten ℝ × X 4

private def speed (x : V) := mv (invTen x.1) x.2 0
private def partnerVec (x : V) := (Pi.single 0 (speed x)⁻¹ : X 4)

private def project (u : Ten ℝ) (x : V) :=
  u - liftC x.1 (invTen x.1) x.2 (partnerVec x) (symC (invTen x.1) x.2 u)

private lemma hits (u : Ten ℝ) (ht : Temporal (unpack g)) (hq : speed (g, q) ≠ 0) :
    symC (invTen g) q (project u (g, q)) = 0 := by
  have he : bil (invTen g) q (partnerVec (g, q)) = 1 := by
    rw [bil_comm, ←dot_mv, partnerVec, single_dotProduct]
    exact inv_mul_cancel₀ hq
  rw [project, (symC_linear (invTen g) q).map_sub,
    liftC_right_of_bil (invTen_isInv_temporal ht) he, sub_self]

section
variable {x : Ten ℝ × X 4} (ht : Temporal (unpack x.1))
include ht

private lemma inv : CAt ⊤ (fun x : V => invTen x.1) x :=
  Source.RootCalc.inv contDiffAt_fst ht

private lemma osc : CAt ⊤ speed x :=
  contDiffAt_pi.mp (Source.RootCalc.mv (inv ht) contDiffAt_snd) 0

private lemma continuous (u : Ten ℝ) (hq : speed x ≠ 0) :
    ContinuousAt (project u) x := by
  have hp : CAt ⊤ partnerVec x :=
    (contDiff_single (fun _ : Fin 4 => ℝ) _ 0).contDiffAt.comp x ((osc ht).inv hq)
  exact (contDiffAt_const.sub (Source.RootCalc.liftC contDiffAt_fst (inv ht)
    contDiffAt_snd hp (Source.RootCalc.symC (inv ht) contDiffAt_snd contDiffAt_const))).continuousAt

end

private lemma fixed (h : Stereo g q v) (k) : project (v k) (g, q) = v k := by
  simp only [project, h.lorenz, (liftC_linear _ _ _ _).map_zero, sub_zero]

private abbrev d (g : Ten ℝ) := deWitt (invTen g)

private def second (g a b : Ten ℝ) := b - (d g a b / d g a a) • a

private lemma pair_right {a b : Ten ℝ} (ha : 0 < d g a a) :
    d g a (second g a b) = 0 := by
  have h : IsLinearMap ℝ (d g a) := deWitt_linear _ _
  rw [second, h.map_sub, h.map_smul, smul_eq_mul, div_mul_cancel₀ _ ha.ne', sub_self]

private def factor (g a z : Ten ℝ) := Real.sqrt (d g a a / d g z z)

private lemma make {a z : Ten ℝ} (ha : 0 < d g a a) (hz : 0 < d g z z)
    (ha' : symC (invTen g) q a = 0) (hz' : symC (invTen g) q z = 0)
    (ho : d g a z = 0) :
    Stereo g q ![a, factor g a z • z] := by
  have sm (v : Ten ℝ) : d g v (factor g a z • z) = factor g a z * d g v z :=
    (deWitt_linear _ _).map_smul _ _
  have cm (v w : Ten ℝ) : d g v w = d g w v := deWitt_comm _ _ _
  refine ⟨?_, _, ha, ?_⟩
  · intro i
    fin_cases i
    · exact ha'
    · change symC _ _ (factor g a z • z) = 0
      rw [(symC_linear _ _).map_smul, hz', smul_zero]
  · intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · change d g a (factor g a z • z) = 0
      rw [sm, ho, mul_zero]
    · change d g (factor g a z • z) a = 0
      rw [cm, sm, ho, mul_zero]
    · change d g (factor g a z • z) (factor g a z • z) = d g a a
      rw [sm, cm, sm, ← mul_assoc, ← sq, factor, Real.sq_sqrt (div_pos ha hz).le,
        div_mul_cancel₀ _ hz.ne']

/-- Stability under perturbation; the pair obtained limits to the
given pair (both phases, not just modulo gauge). -/
theorem perturb (h : Stereo g q v) (ht : Temporal (unpack g))
    (hs : mv (invTen g) q 0 ≠ 0)
    {g' : ℋ (Ten ℝ)} {q' : ℋ (X 4)}
    (hg : Cv g' g) (hq : Cv q' q) (ht' : Ev (Temporal (unpack g'))) :
    ∃ (w : ℋ (Fin 2 → Ten ℝ)) (r : ℝ), Ev (Stereo g' q' w) ∧ (∀ i, Cv (w i) (v i)) ∧
      0 < r ∧ Cv (deWitt (invTen g') (w 0) (w 0)) r := by
  have hx : Cv (g', q') (g, q) := hg.prodMk_nhds hq
  have hv : Cv (invTen g') (invTen g) := hx.post (inv ht).continuousAt
  have pair {a b : ℋ (Ten ℝ)} {x y} (ha : Cv a x) (hb : Cv b y) :
      Cv (d g' a b) (d g x y) := by
    have reg : CAt ⊤ (fun p => deWitt p.1 p.2.1 p.2.2) (invTen g, x, y) := by polysmooth
    exact Cv.post (hv.prodMk_nhds (ha.prodMk_nhds hb)) reg.continuousAt
  let p : ℋ (Fin 2 → Ten ℝ) := fun i => project (v i) (g', q')
  have lim (i) : Cv (p i) (v i) := by
    simpa only [h.fixed] using! hx.post (continuous ht (v i) hs)
  obtain ⟨r, hr, hpair⟩ := h.pair
  change ∀ i j, d g _ _ = _ at hpair
  let z : ℋ (Ten ℝ) := second g' (p 0) (p 1)
  have h0 : Cv (d g' (p 0) (p 0)) r := by simpa [hpair] using pair (lim 0) (lim 0)
  have hc : Cv (d g' (p 0) (p 1) / d g' (p 0) (p 0)) 0 := by
    simpa [hpair] using! (pair (lim 0) (lim 1)).div h0 hr.ne'
  have hz : Cv z (v 1) := by simpa using! (lim 1).sub (hc.smul (lim 0))
  have hz' : Cv (d g' z z) r := by simpa [hpair] using pair hz hz
  have hf : Cv (factor g' (p 0) z) 1 := by
    simpa [hr.ne'] using! (h0.div hz' hr.ne').sqrt
  refine ⟨![p 0, factor g' (p 0) z • z], r, ?_, ?_, hr, h0⟩
  · have hs' : Ev (speed (g', q') ≠ 0) :=
      (hx.post (osc ht).continuousAt).ev (eventually_ne_nhds hs)
    evt [ht', hs', h0.ev (lt_mem_nhds hr), hz'.ev (lt_mem_nhds hr)] with ht hs ha hb
    have he k : symC (invTen g') q' (p k) = 0 := hits _ ht hs
    refine make ha hb (he 0) ?_ (pair_right ha)
    have hl := symC_linear (invTen g') q'
    simp only [z, second, hl.map_sub, hl.map_smul, he, smul_zero, sub_zero]
  · intro i
    fin_cases i
    · exact lim 0
    · simpa using hf.smul hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Stereo
