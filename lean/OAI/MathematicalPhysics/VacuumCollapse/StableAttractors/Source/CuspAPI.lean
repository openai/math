module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Application of schedules to singular fields [V] F3

Algebra and regularity of the singular term assembled by tree-word
expansion. `shell` for one pulse, `cusp` for a schedule (including a cutoff).
For estimates see CuspBounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology Cyl Wedge

open ER

variable {c : Config} {v : Rates}

theorem Node.need_le (n : Node c) : n.word.need c ≤ c.W := /-impl-/ by
  have := n.order
  unfold Word.need Config.moments Config.W
  omega

open ContinuousLinearMap in
/-- Contract word input with columns, indexed by nodes, as a bilinear map. -/
def mixCLM (c : Config) :
    (Node c → Fin 2 → Ten ℝ) →L[ℝ] (Node c → X 2) →L[ℝ] Ten ℝ := /-impl-/
  ∑ n : Node c, ∑ j : Fin 2, (lsmul ℝ ℝ).flip.bilinearComp
    (proj (φ := fun _ => Ten ℝ) j ∘L proj n)
    (proj (φ := fun _ => ℝ) j ∘L proj n)

theorem mixCLM_apply (B : Node c → Fin 2 → Ten ℝ) (d : Node c → X 2) :
    mixCLM c B d = ∑ n, ∑ j, d n j • B n j := /-impl-/ by
  simp only [mixCLM, sum_apply]
  rfl

/-- Bilinear presentation; only the node words are needed from `d`. -/
theorem singular_mix (g : Ten ℝ) (s : Slots c) (d : Word → X 2) :
    singular g s d = mixCLM c (column g s) (fun n => d n.word) := /-impl-/ by
  rw [mixCLM_apply]; rfl

theorem cut_reg (x : X 3) : CAt ⊤ cut x := /-impl-/ by
  refine CAt.thenPost ?_ Real.smoothTransition.contDiff.contDiffAt
  refine contDiffAt_const.sub (contDiffAt_const.mul ?_)
  exact CAt.Rules.len_sq (contDiffAt_id.sub contDiffAt_const)

theorem cut_one {x : X 3} (h : len (x - focus) ≤ 1 / 150) : cut x = 1 := /-impl-/ by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [len_nonneg (x - focus)]

theorem cut_zero {x : X 3} (h : 0.01 ≤ len (x - focus)) : cut x = 0 := /-impl-/ by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

section

variable {g : Ten ℝ} {s : Slots c} {φ ψ : Schedule} {L t : ℝ} {x : X 3}

theorem shell_eq_zero {φ : Profile} (hx : locate v t x ∉ tsupport φ) :
    shell g s v φ t x = 0 := /-impl-/ by
  simp [shell, singular, pulse_eq_zero hx]

theorem shell_zero : shell g s v 0 t x = 0 := /-impl-/ by
  simp [shell, singular, pulse_zero]

theorem cusp_eq_zero (hx : ∀ n : ℤ, locate v (t - n * L) x ∉ tsupport (φ n)) :
    cusp g s v L φ t x = 0 := /-impl-/ by
  simp [cusp, singular, message_eq_zero hx]

theorem cusp_zero : cusp g s v L 0 t x = 0 := /-impl-/ by
  simp [cusp, singular, message_zero]

/-- Cutoff times sum of shells (e.g., take `S` the audience). -/
theorem cusp_sum {S : Finset ℤ}
    (h : ∀ n ∉ S, locate v (t - n * L) x ∉ tsupport (φ n)) :
    cusp g s v L φ t x =
      cut x • ∑ n ∈ S, shell g s v (φ n) (t - n * L) x := /-impl-/ by
  simp only [cusp, shell, singular_mix, ← map_sum]
  congr 2
  funext n; rw [Finset.sum_apply, message_sum h]

theorem cusp_period (φ : Profile) :
    cusp g s v L (fun _ => φ) (t + L) x = cusp g s v L (fun _ => φ) t x := /-impl-/ by
  simp_rw [cusp, message_period]

theorem cusp_add (hv : Good c v) (hl : 0 < L)
    (hf : Playlist c.W φ) (hg : Playlist c.W ψ) :
    cusp g s v L (φ + ψ) t x = cusp g s v L φ t x + cusp g s v L ψ t x := /-impl-/ by
  simp only [cusp, singular_mix, ← smul_add, ← map_add]
  congr 2
  funext n
  have h : (n.word.need c : ℕ∞) ≤ c.W := Nat.cast_le.mpr n.need_le
  exact message_add hv hl (hf.lower h) (hg.lower h)

theorem cusp_smul (hv : Good c v) (hl : 0 < L)
    (hf : Playlist c.W φ) (r : ℝ) :
    cusp g s v L (r • φ) t x = r • cusp g s v L φ t x := /-impl-/ by
  unfold cusp; rw [smul_comm r]
  simp only [singular_mix, ← map_smul]
  congr 2
  funext n
  exact message_smul hv hl (hf.lower (Nat.cast_le.mpr n.need_le)) r

end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {g : P → Ten ℝ} {s : P → Slots c} {v : P → Rates}
  {φ : P → Schedule} {L t : P → ℝ} {x : P → X 3}
  (htem : Temporal (unpack (g p))) (hval : (s p).Valid)
  (hgood : Good c (v p))

include htem hval

theorem mix_reg {k : ℕ∞} (hg : CAt k g p) (hs : CAt k s p) :
    CAt k (fun q => mixCLM c (column (g q) (s q))) p := /-impl-/ by
  have hc := CAt.thenPost (hg.prodMk hs) ((smooth_column htem hval).lower le_top)
  exact hc.clm (mixCLM c)

theorem singular_reg {k : ℕ∞} {d : P → Word → X 2}
    (hg : CAt k g p) (hs : CAt k s p)
    (hd : ∀ n : Node c, CAt k (fun q => d q n.word) p) :
    CAt k (fun q => singular (g q) (s q) (d q)) p := /-impl-/ by
  simp_rw [singular_mix]
  exact (mix_reg htem hval hg hs).clm_apply (contDiffAt_pi.mpr hd)

include hgood

/-- Regularity, spending `W` derivatives of profile input. -/
theorem shell_reg {k : ℕ∞} {φ : P → Profile}
    (hg : CAt k g p) (hs : CAt k s p) (hv : CAt k v p)
    (hf : CAt (k + c.W) (fun z : P × X 3 => φ z.1 z.2)
      (p, locate (v p) (t p) (x p)))
    (ht : CAt k t p) (hx : CAt k x p) :
    CAt k (fun q => shell (g q) (s q) (v q) (φ q) (t q) (x q)) p := /-impl-/ by
  refine singular_reg htem hval hg hs fun n => ?_
  exact pulse_reg hgood.pos.ne' hv ht hx
    (hf.lower (add_le_add le_rfl (Nat.cast_le.mpr n.need_le)))

theorem cusp_reg_off {k : ℕ∞}
    (hl : 0 < L p) (hw : x p ≠ focus)
    (hg : CAt k g p) (hs : CAt k s p) (hv : CAt k v p) (hL : CAt k L p)
    (hf : Cue (k + c.W) φ p)
    (ht : CAt k t p) (hx : CAt k x p) :
    CAt k (fun q => cusp (g q) (s q) (v q) (L q) (φ q) (t q) (x q)) p := /-impl-/ by
  refine (hx.thenPost ((cut_reg _).lower le_top)).smul ?_
  refine singular_reg htem hval hg hs fun n => ?_
  exact message_reg_off hgood hl hw
    (hf.lower (add_le_add le_rfl (Nat.cast_le.mpr n.need_le))) hv hL ht hx

variable {ι : Type} [Axes P ι] [Fintype ι] {k : ℕ}
  (hl : 0 < L p) (hw : x p = focus → (k : ℝ) < m (v p))
  (hg : CAt k g p) (hs : CAt k s p) (hv : CAt k v p) (hL : CAt k L p)
  (hf : Cue (k + (c.W : ℕ∞)) φ p)
  (ht : CAt k t p) (hx : CAt k x p)

include ι hl hw hg hs hv hL hf ht hx

/-- Regularity of cusp. At center: since node words have nonnegative gain,
it suffices to check the exponent gap condition for `m`. -/
theorem cusp_reg :
    CAt k (fun q => cusp (g q) (s q) (v q) (L q) (φ q) (t q) (x q)) p := /-impl-/ by
  refine (hx.thenPost ((cut_reg _).lower le_top)).smul ?_
  refine singular_reg htem hval hg hs fun n => ?_
  exact message_reg hgood hl
    (fun h => (hw h).trans_le (le_add_of_nonneg_right (n.gain_nonneg hgood)))
    (hf.lower (add_le_add le_rfl (Nat.cast_le.mpr n.need_le))) hv hL ht hx

/-- Flat to this order on the axis. Zero message jets for every node,
then substitute by jet equivalence. -/
theorem cusp_flat (he : X.tail (x p - focus) = 0)
    (u : List ι) (hu : u.length ≤ k) :
    pds u (fun q => cusp (g q) (s q) (v q) (L q) (φ q) (t q) (x q)) p = 0 := /-impl-/ by
  have hm : JEq p k
      (fun q (n : Node c) => message c (v q) (L q) (φ q) n.word (t q) (x q)) (fun _ => 0) := by
    refine JEq.pi fun n => ?_
    have ha := hf.lower (add_le_add le_rfl (Nat.cast_le.mpr n.need_le))
    have hz := fun h => (hw h).trans_le (le_add_of_nonneg_right (n.gain_nonneg hgood))
    refine ⟨message_reg hgood hl hz ha hv hL ht hx, contDiffAt_const, fun w hw => ?_⟩
    exact (message_flat hgood hl hz ha hv hL ht hx he w (Nat.cast_le.mp hw)).trans
      (pds_zero w).symm
  have hb := JEq.refl (hx.thenPost ((cut_reg _).lower le_top))
  have ha := JEq.refl (mix_reg htem hval hg hs)
  have hj := (hb.prodMk (ha.prodMk hm)).post (p := fun z => z.1 • z.2.1 z.2.2)
    (contDiffAt_fst.smul (contDiffAt_snd.fst.clm_apply contDiffAt_snd.snd))
  simp_rw [cusp, singular_mix]
  simpa only [map_zero, smul_zero, pds_zero] using hj.jets u (Nat.cast_le.mpr hu)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
