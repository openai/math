module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSliceEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod

-- internal

/-!
# Limits of coefficients

Some useful tests: smooth convergence `JetsCv` implies uniform-in-time Sobolev
convergence of the slice coefficients. And for waves, uniform low bounds in the
sense of `LinearEq.Low`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Torus
open scoped Topology Matrix.Norms.Elementwise

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
variable {t u : ℝ}

open FIR

lemma FIR.Icc_nontrivial (htu : t < u) : (Icc t u).Nontrivial :=
  ⟨t, left_mem_Icc.mpr htu.le, u, right_mem_Icc.mpr htu.le, htu.ne⟩

/-! ## From jet convergence to slice convergence -/

namespace JetsCv
open Extensions
variable {k : ℕ∞} {n : ℕ} {f : ℋ (X 4 → E)} {g : X 4 → E} {W : Set (X 4)}

/-- Uniform bound on partial derivatives, on compact domains. -/
lemma ev_bd (h : JetsCv n W f g) (hc : IsCompact W) :
    ∀ᶠ C in atTop, Ev (JetsBd n f W C) := /-impl-/ by
  obtain ⟨B, hB⟩ := (JetsBd.eventually_compact h.smooth hc).exists
  refine (eventually_gt_atTop B).mono fun C hC => ?_
  have hb : Ev (∀ w : List (Fin 4), w.length ≤ n → ∀ x ∈ W, ‖pds w f x‖ ≤ C) := by
    refine Ev.forall_words fun w hw => ?_
    have hl : (w.length : ℕ∞) ≤ n := Nat.cast_le.mpr hw
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := exists_cv_mem hc hx
    exact ((h x hx y hy hxy).cv w hl).norm.eventually
      (ge_mem_nhds ((hB.bound w hl y hy).trans_lt hC))
  evt [hb, h.smooth_ev hc] with hb hs
  exact ⟨hs, fun w hw => hb w (Nat.cast_le.mp hw)⟩

/-- Uniform bound extended throughout a time slab by periodicity. -/
lemma ev_bd_slab (h : JetsCv n (strip t u) f g) (htu : t < u)
    (hf : Ev (COn n f (strip t u) ∧ SPer (Icc t u) f)) :
    ∀ᶠ C in atTop, Ev (JetsBd n f (strip t u) C) := /-impl-/ by
  refine ((h.subset brick_sub).ev_bd (compact_brick _ _)).mono fun _ hb => ?_
  evt [hb, hf]
  exact hf.2.bd htu hf.1 hb

lemma slice_pds (h : JetsCv n (strip t u) f g)
    {r : ℋ ℝ} {p : ℝ} (hr : Ev (r ∈ Icc t u)) (hc : Cv r p)
    {x : ℋ (X 3)} {y : X 3} (hx : Cv x y) (w : List (Fin 3)) (hw : w.length ≤ n) :
    Cv (pds w (slice f r) x) (pds w (slice g p) y) := /-impl-/ by
  have hp := hc.mem_closed isClosed_Icc hr
  have hj := h (X.cons r x) (hr.mono fun hr => slab_cons hr _)
    _ (slab_cons hp y) (hc.xcons hx)
  rw [pds_slice w (hj.reg.lower (by simpa))]
  exact (hj.cv _ (by simpa)).congr_ev
    ((hj.uc w.length (by simpa)).mono fun h => (pds_slice w h).symm)

variable [FiniteDimensional ℝ E]

/-- Even if the ambient C^k condition fails on some remote cell at slab edges,
we still get slice convergence. Two moving times allowed. -/
lemma slice_var (h : JetsCv n (strip t u) f g)
    (hf : Ev (SPer (Icc t u) f)) (hg : SPer (Icc t u) g)
    {r q : ℋ ℝ} {p : ℝ} (hr : Ev (r ∈ Icc t u)) (hq : Ev (q ∈ Icc t u))
    (hc : Cv r p) (hc' : Cv q p) {ε : ℝ} (hε : 0 < ε) :
    Ev (Bd n (slice f r - slice g q) ε) := /-impl-/ by
  obtain ⟨K, _, hK'⟩ := torus_bd_contDiff E 3 n
  obtain ⟨δ, hδ, hle⟩ := exists_pos_mul_lt hε K
  have hb : Ev (∀ w : List (Fin 3), w.length ≤ n → ∀ x ∈ cube 3,
      ‖pds w (slice f r) x - pds w (slice g q) x‖ ≤ δ) := by
    refine Ev.forall_words fun w hw =>
      Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, _, hxy⟩ := exists_cv_mem (isBounded_cube 3).isCompact_closure
      (hx.mono fun hx => subset_closure hx)
    exact ((h.slice_pds hr hc hxy w hw).sub
      ((fixed h.smooth).slice_pds hq hc' hxy w hw)).norm.eventually
        (ge_mem_nhds (by simpa))
  have hg' := (h.subset brick_sub).smooth
  evt [hb, hf, hr, hq, (h.subset brick_sub).smooth_ev (compact_brick _ _)] with hb hf hr hq hf'
  have F := slice_cd hr hf hf'
  have G := slice_cd hq hg hg'
  refine (hK' ((hf _ hr).sub (hg _ hq)) (by simpa using F.sub G)
    (fun w hw x hx => ?_)).mono hle.le
  rw [pds_sub w (CAt.lower F.contDiffAt (by simpa)) (CAt.lower G.contDiffAt (by simpa))]
  exact hb _ hw _ hx

/-- Slice-uniform Sobolev convergence. -/
lemma slice_same (h : JetsCv n (strip t u) f g)
    (hf : Ev (SPer (Icc t u) f)) (hg : SPer (Icc t u) g) {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ r ∈ Icc t u, Bd n (slice f r - slice g r) ε) := /-impl-/ by
  refine Ev.forall_imp.mpr fun r hr => ?_
  obtain ⟨_, _, hc⟩ := exists_cv_mem isCompact_Icc hr
  exact h.slice_var hf hg hr hr hc hc hε

end JetsCv

namespace JetsCv

variable {a : ℋ (LinearEq ι)} {b : LinearEq ι}

lemma wp {k : ℕ∞} {W : Set (X 4)} (h : JetsCv k W a b) : JetsCv k W a.wp b.wp := /-impl-/
  fun x hx y hy hc => (h x hx y hy hc).fst

/-- Put a uniform bound in the low-regularity hypotheses by convergence. -/
lemma uniform_low (h : JetsCv 5 (strip t u) a b) (htu : t < u)
    (ha : Ev (∃ M, a.Low (Icc t u) M)) (hb : ∀ x ∈ strip t u, (b.wp x).Good) :
    ∃ M, Ev (a.Low (Icc t u) M) := /-impl-/ by
  have g : JetsCv ((1 : ℕ) : ℕ∞) (brick t u) a.wp b.wp :=
    (h.wp.subset brick_sub).lower (by decide)
  obtain ⟨O, hO, hs, A, hA, hq⟩ := exists_quad_bound_open
    ((compact_brick _ _).image_of_continuousOn g.smooth.continuousOn)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hb x (brick_sub hx)).2)
  have ho : Ev (∀ x ∈ brick t u, a.wp x ∈ O) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := exists_cv_mem (compact_brick _ _) hx
    exact (g x hx y hy hxy).val.eventually (hO.mem_nhds (hs (mem_image_of_mem _ hy)))
  obtain ⟨B, hB⟩ := (g.ev_bd (compact_brick _ _)).exists
  obtain ⟨C, hC⟩ := ((h.subset brick_sub).ev_bd (n := 5) (compact_brick _ _)).exists
  obtain ⟨K, _, hK⟩ := slice_bd (Coeff ι) 5
  refine ⟨max A (max B (K * C)), ?_⟩
  evt [ha, hB, hC, ho]
  obtain ⟨_, ha⟩ := ha
  have hp : SPer (Icc t u) a := fun r hr => (ha.bd r hr).has.per
  have hw : SPer (Icc t u) a.wp := hp.comp _
  refine ⟨le_max_of_le_left hA, ha.c1, ha.cont, ha.good, ?_, ?_, ?_⟩
  · intro x hx ξ
    exact (hq _ (hw.of_brick (· ∈ O) ho x hx) ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) ((ha.good _ hx).quad_nonneg ξ))
  · intro x hx
    exact le_max_of_le_right (le_max_of_le_left ((hw.bd htu ha.c1 hB).bound [0] le_rfl x hx))
  · intro r hr
    exact (hK hp hC r hr).mono (le_max_of_le_right (le_max_right ..))

/-- A uniform low bound for periodic hyperbolic coefficients on the slab. -/
theorem low_event {ι : Type} [Fintype ι] {k : ℕ∞} {a : ℋ (LinearEq ι)} {b : LinearEq ι}
    (h : JetsCv k {x | x 0 ∈ Icc t u} a b) (hk : 5 ≤ k) (htu : t < u)
    (ha : Ev (COn k a {x | x 0 ∈ Icc t u} ∧
      (∀ r ∈ Icc t u, Per (slice a r)) ∧ ∀ x, x 0 ∈ Icc t u → (a.wp x).Good))
    (hg : ∀ x, x 0 ∈ Icc t u → (b.wp x).Good) :
    ∃ M, Ev (a.Low (Icc t u) M) := /-impl-/ by
  refine (h.lower hk).uniform_low htu ?_ hg
  evt [ha]
  exact LinearEq.exists_low_of_COn ordConnected_Icc isCompact_Icc (FIR.Icc_nontrivial htu)
    (ha.1.lower hk) ha.2.1 ha.2.2

end JetsCv

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
