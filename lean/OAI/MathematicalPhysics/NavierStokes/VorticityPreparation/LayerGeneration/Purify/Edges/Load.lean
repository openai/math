module

import OAI.Analysis.NormEstimates.Triangle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Executive.Margins
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Edges.Exit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.LPStatement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PacketAmplitudeRecordsAndPrices
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Counting.Packet
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Windows
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Gauge


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Edges

open Executive Brush
open Set Metric _root_.MeasureTheory Filter
open scoped FastVector ContDiff Topology

/-! ## Cubature at the entrance -/

section

variable {p : TierBudgets} {d : Port}

/-- Data pitch in label units. -/
def step (p : TierBudgets) (d : Port) := d.h⁻¹ * p.pitch .data

/-- Nearby enabled data sites, in label units. -/
def pool (p : TierBudgets) (d : Port) (K : Set R3) (x : R3) :=
  {z | dist z x ≤ 3 ∧ d.h • z ∈ enabledData p d K}

namespace Pool

variable {x y z : R3} {K : Set R3}

lemma far (low : ‖y‖ ≤ p.grid) (hz : z ∈ p.sites .spectator)
    (hy : y ∈ cube z (p.pitch .spectator)) : False := by
  have h := norm_sub_of_mem_cube (p.cube_sites_subset .spectator z hz hy)
  have : ‖p.depot .spectator‖ < p.storage :=
    (norm_le_insert y _).trans_lt (by payfund [h, low, (p.pitch_bounds .spectator).2])
  exact this.ne p.norm_depot_spec

variable (hd : d.OK p)
include hd

lemma pos : 0 < step p d := mul_pos (inv_pos.mpr (hpos hd)) (p.pitch_bounds _).1

lemma tiny : step p d ≤ p.E ^ (-0.99 : ℝ) := by
  simp only [step, TierBudgets.pitch, TierBudgets.hb, TierBudgets.Tb]
  payfund [hd.cell.2]

lemma eq : d.h * step p d = p.pitch .data :=
  mul_inv_cancel_left₀ (hpos hd).ne' _

lemma cube_eq :
    d.h • y ∈ cube (d.h • z) (p.pitch .data) ↔ y ∈ cube z (step p d) := by
  simpa only [eq hd] using smul_mem_cube_iff (x := z) (y := y) (h := step p d) (hpos hd)

lemma sep : CubeSep (pool p d K x) (step p d) :=
  ((p.cubeSep_sites .data).scaled (inv_pos.mpr (hpos hd)).le).mono
    (fun _ hz => ⟨_, hz.2.1, inv_smul_smul₀ (hpos hd).ne' _⟩)

lemma subset (z) (hz : z ∈ pool p d K x) : cube z (step p d) ⊆ cube x 40 := by
  intro y hy
  refine mem_cube_of_norm (err_via z ?_)
  linarith [show ‖z - x‖ ≤ 3 from hz.1, norm_sub_of_mem_cube hy,
    show step p d ≤ 1 by payfund [tiny hd]]

variable (low : ‖d.h • y‖ ≤ p.grid) (close : dist y x ≤ 1)
  (off : ∀ z ∈ pool p d K x, y ∉ cube z (step p d))

include close off in
lemma disabled (hy : d.h • y ∈ cube z (p.pitch .data)) : z ∉ enabledData p d K := by
  intro hz
  obtain ⟨z, rfl⟩ : ∃ w, d.h • w = z := ⟨_, smul_inv_smul₀ (hpos hd).ne' _⟩
  have h := (cube_eq hd).mp hy
  refine off z ⟨(dist_triangle z y x).trans ?_, hz⟩ h
  rw [dist_comm z y, dist_eq_norm y z]
  linarith [norm_sub_of_mem_cube h, show step p d ≤ 1 by payfund [tiny hd]]

include low close off

/-- If all nearby data sites are dark, then so is the prelude (would have enabled
the nearest one). -/
lemma silent {u} (hu : Prelude p d K u) : u y = 0 := by
  by_contra hy
  obtain ⟨w, hw, he⟩ := hu.supp y hy
  obtain ⟨z, hz, h⟩ := p.site_cover .data (by simpa [TierBudgets.depot] using low)
  refine disabled hd close off h ⟨hz, w, hw, (dist_triangle _ y w).trans ?_⟩
  have hy' : y ∈ cube (d.h⁻¹ • z) (step p d) := by
    rw [← cube_eq hd, smul_inv_smul₀ (hpos hd).ne']
    exact h
  rw [dist_comm _ y, dist_eq_norm y (_ • z)]
  payfund [norm_sub_of_mem_cube hy', he, tiny hd]

/-- Off the physical write spots too. -/
lemma outside {D : Design} (hs : D.enabled .spectator ⊆ p.sites .spectator)
    (he : D.enabled .data = enabledData p d K) : d.h • y ∉ D.inside p := by
  rintro ⟨b, z, hz, h⟩
  have hc : d.h • y ∈ cube z (p.pitch b) :=
    mem_cube_iff.mpr fun i => (h i).le.trans (by linarith [(p.pitch_bounds b).1])
  cases b
  · exact disabled hd close off hc (by rwa [← he])
  · exact far low (hs hz) hc

end Pool

/-- Impulse reads in one cell region (`pool` cubes and unit ball). -/
structure Samples (p : TierBudgets) (d : Port) (K : Set R3) (m u : R3 → R3) (x : R3) : Prop where
  size {z} (hz : z ∈ pool p d K x) {y} (hy : y ∈ cube z (step p d)) :
    ‖m y‖ ≤ p.T ^ 140
  mean {z} (hz : z ∈ pool p d K x) :
    ‖((step p d) ^ 3)⁻¹ • (∫ y in cube z (step p d), m y) - u z‖ ≤ p.T ^ (-0.002 : ℝ)
  quiet {y} (close : dist y x ≤ 1) (off : ∀ z ∈ pool p d K x, y ∉ cube z (step p d)) :
    ‖m y - u y‖ ≤ p.T⁻¹

variable {x : R3} {K : Set R3} {m u : R3 → R3}

/-- Convert loaded physical memory conditions, including transfer of mean
via strength conversion. -/
theorem read (hd : d.OK p) (hu : Prelude p d K u)
    (hx : d.h * ‖x‖ ≤ p.tierBudget 38000) {pair} (hl : Loaded p d K u pair) :
    Samples p d K pair.m u x := by
  obtain ⟨L, D, f, m, hL, hr, hs, he, hf, h⟩ := hl
  have low (y) (hy : y ∈ cube x 40) : d.h * ‖y‖ ≤ p.grid :=
    shift hd hx ((norm_sub_of_mem_cube hy).trans (by payfund [])) (by payfund [])
  have he' {z} (hz : z ∈ pool p d K x) : d.h • z ∈ D.enabled .data := he.symm ▸ hz.2
  constructor
  · intro z hz y hy
    have h1 := (max_le_iff.mp (hr.size _ _ (he' hz) _ ((Pool.cube_eq hd).mpr hy))).1
    rw [h _ (low _ (Pool.subset hd _ hz hy)), norm_smul, TierBudgets.strength, TierBudgets.Tb] at h1
    payfund [h1, hd.cell.2]
  · intro z hz
    have h0 := (cube_integral_scale (x := z) (h := step p d) m (hpos hd))
    rw [Pool.eq hd, setIntegral_congr_fun (measurableSet_cube z _)
      (g := fun y => (p.a * d.h ^ 2) • pair.m y)
      (fun y hy => h _ (low _ (Pool.subset hd _ hz hy))), integral_smul] at h0
    have hsamp : D.sample .data f (d.h • z) = (d.h / p.h₀) ^ 2 • u z := by
      rw [hf]
      change (_ : ℝ) • u _ = _
      rw [inv_smul_smul₀ (hpos hd).ne']
    have h1 := hr.mean _ _ (he' hz)
    rw [hsamp, TierBudgets.strength, TierBudgets.Tb] at h1
    have hn : d.h ^ 3 ≠ 0 := pow_ne_zero _ (hpos hd).ne'
    have heq : (p.a * p.h₀ ^ 2 * p.pitch .data ^ 3)⁻¹ * (d.h ^ 3 * (p.a * d.h ^ 2)) =
        (d.h / p.h₀) ^ 2 * ((step p d) ^ 3)⁻¹ := by
      rw [← Pool.eq hd]
      payfund [hd.cell.2, Pool.pos hd]
    rw [← smul_inv_smul₀ hn (∫ y in cube _ (p.pitch _), m y), ← h0, smul_smul (d.h ^ 3),
      smul_smul, heq, mul_smul, ← smul_sub, norm_smul] at h1
    payfund [h1, hd.cell.2]
  · intro y close off
    have hlow := low y (mem_cube_of_norm (close.trans (by norm_num)))
    have low' : ‖d.h • y‖ ≤ p.grid := by
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos hd)]
    rw [Pool.silent hd low' close off hu, sub_zero]
    have hL' : d.h • y ∈ cube 0 L := mem_cube_of_norm (by rw [sub_zero]; payfund [low', hL])
    have h1 := (max_le_iff.mp
      (hr.quiet _ hL' (Pool.outside hd low' close off hs he))).1
    rw [h _ hlow, norm_smul] at h1
    payfund [h1, hd.cell.2]

/-- Cubature: against a smooth kernel we recover the prelude. Sum on nearby
cubes; freeze kernel and use means on each; off cubes both are negligible. -/
theorem test (hd : d.OK p) (hs : Samples p d K m u x)
    (hu : Prelude p d K u) (hm : Continuous m) {g : R3 → ℝ} {A : ℝ}
    (hw : Wash g p.mist A) (hg : JetBoundOn 1 2 1 g univ (p.tierBudget 197000)) :
    ‖act g m x - act g u x‖ ≤ p.T ^ (-0.001 : ℝ) := by
  have uc := hu.jet.contDiff.continuous
  have hc : Continuous fun y => g (y - x) := hw.smooth.continuous.comp (by fun_prop)
  rw [← hw.act_sub hm.continuousOn uc.continuousOn, Wash.translate_cut (K := cube x 40)
    (fun _ h => mem_cube_of_norm
      (((mem_ball.mp (hw.add_mem h)).le.trans mist_le).trans (by norm_num)))]
  have he : 0 ≤ p.T ^ (-0.0015 : ℝ) := by payfund []
  refine ((Pool.sep (K := K) hd).estimate (f := fun y => g (y - x) • (m y - u y))
    (Pool.pos hd) he he
    (volume_cube_lt_top x 40) (Pool.subset hd) (volume_cube_lt_top x 40) (Pool.subset hd)
    ((hc.smul (hm.sub uc)).continuousOn.integrableOn_compact (isCompact_cube _ _)) ?_ ?_).trans (by
    rw [volume_real_cube x (by norm_num : (0 : ℝ) ≤ 40)]
    payfund [])
  · intro z hz
    have hv : ∀ y ∈ cube z (step p d), ‖u z - u y‖ ≤ p.E ^ (-0.9 : ℝ) :=
      fun y hy => (lip hu.jet z y).trans (by
        rw [norm_sub_rev]
        payfund [norm_sub_of_mem_cube hy, Pool.tiny hd])
    have herr := mean_err_cube (Pool.pos hd)
      (hm.continuousOn.integrableOn_compact (isCompact_cube _ _))
      (uc.continuousOn.integrableOn_compact (isCompact_cube _ _)) (hs.mean hz) hv
    refine (test_cube (L := fun y => g (y - x) • ContinuousLinearMap.id ℝ R3)
      (A := p.T ^ 150) (B := p.E ^ (-0.9 : ℝ)) (C := p.tierBudget 197000)
      (Pool.pos hd).le (hm.sub uc).continuousOn (hc.smul continuous_const).continuousOn
      ?_ ?_ ?_ herr).trans (by payfund [Pool.pos hd])
    · intro y hy
      change ‖m y - u y‖ ≤ _
      payfund [hs.size hz hy, (hu.jet.everywhere y).norm_le]
    · intro y hy
      rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact (lip hg _ _).trans (by
        rw [sub_sub_sub_cancel_right]
        payfund [norm_sub_of_mem_cube hy, Pool.tiny hd])
    · rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact (hg.everywhere _).norm_le
  · intro y _ off
    by_cases hy : y - x ∈ tsupport g
    · have hh : dist y x ≤ 1 := by
        have := (mem_ball.mp (hw.supp hy)).le.trans mist_le
        rwa [dist_zero_right] at this
      rw [norm_smul]
      payfund [hs.quiet hh off, (hg.everywhere (y - x)).norm_le]
    · simpa [image_eq_zero_of_notMem_tsupport hy] using he

lemma diff_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : (R3 → E) → R3 → E} {L : Fin 3 → E →L[ℝ] E} (op : IsDiffOp D L)
    {f g : R3 → E} {a : ℝ} (h : ∀ i, ‖partialDeriv i f x - partialDeriv i g x‖ ≤ a) :
    ‖D f x - D g x‖ ≤ 3 * a := by
  rw [op.apply, op.apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => a) ?_).trans (by simp)
  intro i _
  rw [← map_sub]
  exact (shrinks_norm (op.le i) _).trans (h i)

/-- Compare both fields after Load to the ideal scrub of the prelude. Curl through
the frozen wash: for cubature put derivative on kernel; for kernel replacement
put derivative on prelude. -/
theorem after (hd : d.OK p) (hu : Prelude p d K u)
    (hx : d.h * ‖x‖ ≤ p.tierBudget 38000) {g : Log} (h : Freeze g p .scrub true x)
    (hl : Loaded p d K u g.start) :
    ‖g.stop.m x - p.scrub u x‖ ≤ p.T ^ (-0.0009 : ℝ) ∧
    ‖g.stop.W x - curl (p.scrub u) x‖ ≤ p.T ^ (-0.0009 : ℝ) := by
  have hs := read hd hu hx hl
  have hm : Continuous g.start.m :=
    (h.rep.global (by decide) h.rep.left false).continuous
  have uc : ContDiff ℝ 1 u := hu.jet.contDiff
  have hg : JetBoundOn 2 2 1 (G g x) univ (p.tierBudget 196500) :=
    (((h.fine.jet 2).scale (a := p.tierBudget 196000) (by payfund [])).shrink
      (by payfund [])).weaken (by payfund [])
  have near {v : R3 → R3} (hv : JetBoundOn 0 1 1 v univ (p.D ^ (-0.001 : ℝ))) :
      ‖act (G g x) v x - p.scrub v x‖ ≤ p.T ^ (-0.8 : ℝ) :=
    (h.near (by payfund []) hv.contDiff.continuous.continuousOn
      (fun _ _ => (hv.everywhere _).norm_le)).trans (by payfund [])
  have center : x ∈ closedBall x 100 := mem_closedBall_self (by norm_num)
  constructor
  · exact err_chain (h.estimate false center) (err_link (test hd hs hu hm h.wash
      ((hg.order (by decide)).weaken (by payfund []))) (near (hu.jet.order (by decide))))
        (by payfund [])
  refine err_chain (h.vortex center) (diff_dist curl_op (a := p.T ^ (-0.00095 : ℝ)) ?_)
    (by payfund [])
  intro i
  have e : ‖partialDeriv i (act (G g x) g.start.m) x -
    partialDeriv i (act (G g x) u) x‖ ≤ p.T ^ (-0.001 : ℝ) := by
    rw [h.wash.pd_act_left _ hm.continuousOn, h.wash.pd_act_left _ uc.continuous.continuousOn,
      neg_sub_neg, norm_sub_rev]
    exact test hd hs hu hm (h.fine.wash_pd i) ((hg.partialDeriv i zero_lt_one).weaken (by
      rw [show pdCost 1 2 1 = 4 by norm_num [pdCost]]; payfund []))
  rw [h.wash.pd_act _ uc.contDiffOn] at e
  unfold TierBudgets.scrub
  rw [p.scrub_wash.pd_act _ uc.contDiffOn]
  exact err_chain e (near ((hu.jet.partialDeriv i zero_lt_one).weaken (by simp))) (by payfund [])

end

/-! ## Slice read-out at loading and conclusion -/

section

variable {p : TierBudgets} {d : Port}

open VortexLayer.Spec

def env (p : TierBudgets) (k : ℝ) (f : ℝ → C3) (t : ℝ) :=
  LP.wave (-carrier p 0 k) t • f t

/-- Carrier and controlled Gevrey demodulation in the first-coordinate variable. -/
def Tone (p : TierBudgets) (k : ℝ) (f : ℝ → C3) : Prop :=
  ∀ n, JetBoundOn n 2 (p.κ ^ (-0.9815 : ℝ)) (env p k f) univ (p.tierBudget 227000)

/-- One field restricted to an x-line with its approximate expansion. -/
structure Slice (p : TierBudgets) (Λ : Finset ℝ) (f : ℝ → ℝ → C3) (F : ℝ → R3) : Prop where
  list : ListOK p Λ
  tone : ∀ k ∈ Λ, Tone p k (f k)
  cts : Continuous F
  err (t) : |t| ≤ 2 → ‖ofRealVec ℂ (F t) - ∑ k ∈ Λ, f k t‖ ≤ p.b ^ 400

variable {x : R3} {k : ℝ} {Λ : Finset ℝ}

lemma tone {M : Amp.Packet}
    (h : ∀ n, JetBoundOn n 2 (p.κ ^ (-0.9815 : ℝ))
      (fun x => VortexLayer.wave (-carrier p 0 k) x • M x) univ (p.tierBudget 227000)) :
    Tone p k (fun t => M (x + t • unitVec 0)) := by
  let L : ℝ →L[ℝ] R3 := .toSpanSingleton ℝ (unitVec 0)
  have eq' : env p k (fun t => M (x + t • unitVec 0)) =
      fun t => LP.wave (carrier p 0 k) (x 0) •
        VortexLayer.wave (-carrier p 0 k) (x + L t) • M (x + L t) := by
    funext t
    have : (x + L t) 0 = x 0 + t := by simp [L]
    rw [show VortexLayer.wave _ _ = LP.wave (-carrier p 0 k) ((x + L t) 0) from rfl,
      this, LP.wave_add, smul_smul, ← mul_assoc, mul_comm (LP.wave _ (x 0)),
      LP.wave_neg_mul, one_mul]
    rfl
  intro n
  rw [eq']
  exact (((h n).pull L (by simp [L]) (mapsTo_univ _ _)).const_smul _).weaken (by simp)

lemma mod_env (p : TierBudgets) (k : ℝ) (f : ℝ → C3) (t : ℝ) :
    LP.wave (carrier p 0 k) t • env p k f t = f t := by
  rw [env, smul_smul, mul_comm, LP.wave_neg_mul, one_smul]

lemma Tone.continuous {f} (h : Tone p k f) : Continuous f :=
  ((LP.continuous_wave _).smul (h 0).contDiff.continuous).congr (mod_env p k f)

lemma Tone.size {f} (h : Tone p k f) (t) : ‖f t‖ ≤ p.tierBudget 227000 := by
  simpa [env, norm_smul] using ((h 0).everywhere t).norm_le

namespace Slice
variable {f : ℝ → ℝ → C3} {F : ℝ → R3} (h : Slice p Λ f F)
include h

lemma size : ‖F 0‖ ≤ p.D ^ (-0.01 : ℝ) := by
  have hs := norm_sum_le_of_le Λ (fun k hk => (h.tone k hk).size 0)
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  rw [← norm_ofRealVec (𝕜 := ℂ)]
  exact norm_chain (h.err 0 (by norm_num)) hs (by payfund [Tuned.few h.list])

/-- The `k` packet already accounts for almost exactly the LP reading. -/
lemma track [LPGood p] (hk : k ∈ Λ) (x : R3) :
    ‖p.band1 (carrier p 0 k) (ofRealVec ℂ ∘ F) - f k 0‖ ≤
    Amp.accrual p 1 * Amp.budget p x / max 1 |carrier p 0 k| := by
  have ct (l) (hl : l ∈ Λ) := (h.tone l hl).continuous
  have h₁ : ‖p.band1 (carrier p 0 k) (ofRealVec ℂ ∘ F) -
      ∑ l ∈ Λ, p.band1 (carrier p 0 k) (f l)‖ ≤ p.hard * p.b ^ 400 := by
    rw [← p.band1_sum _ _ ct, ← p.band1_sub _ ((ofRealVec ℂ).continuous.comp h.cts)
      (continuous_finsetSum _ ct)]
    exact p.norm_band1_le _ (fun t ht => h.err t (ht.trans (by norm_num)))
  have h₂ (l) (hl : l ∈ Λ) : ‖p.band1 (carrier p 0 k) (f l) -
      (if l = k then f k 0 else 0)‖ ≤ p.V ^ (-10 : ℝ) := by
    have ht := LPGood.test (p := p) (f := f l) (carrier p 0 k) (carrier p 0 l)
      (fun n => (((h.tone l hl n).subset (subset_univ _)).shrink (by payfund [])).weaken
        (by payfund []))
    split
    · subst l
      exact ht.1 (by rw [sub_self, abs_zero]; payfund [])
    · rename_i hn
      rw [sub_zero]
      exact ht.2 (by payfund [Tuned.gap h.list 0 hl hk hn])
  have hs := norm_sum_le_of_le Λ h₂
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' _ k (fun _ => f k 0), ite_eq_left hk,
    Finset.sum_const, nsmul_eq_mul] at hs
  refine err_chain h₁ hs ?_
  payfund [Tuned.few h.list, hard_le p, Tuned.size h.list (Nat.zero_le _) hk,
    (Amp.budget_mem p x).1, (Amp.accrual_mem p (show 1 ≤ count p by unfold count; omega)).1]

end Slice

variable {w : Weight}

/-- Price by multiplying the wave and envelope bounds. -/
lemma Tone.fee [FeeRule p] {f} (h : Tone p k f) (hw : Opening p Λ w) (hk : k ∈ Λ) :
    BoundOn w (cube2 2) (fun z => f (z 0)) (p.b ^ (-100.2 : ℝ)) := by
  have hb : BoundOn w (cube2 2) (fun z => env p k f (z 0))
      (p.tierBudget 227000 * p.tierBudget 227000) := by
    refine FeeRule.gev (R := p.κ ^ (0.9816 : ℝ)) hw.nice (by payfund []) (by payfund [])
      (fun _ hv => hw.allows _ (hv.trans (by payfund []))) ?_
      (fun z _ => ((h 0).everywhere (z 0)).norm_le)
    intro n z _
    let L : R2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hl : ‖L‖ ≤ 1 := opNorm_le_one_iff.mpr fun y => PiLp.norm_apply_le y 0
    exact (((h n).everywhere (L z)).precomp L (by payfund [hl])).weaken (by payfund [])
  refine (((boundOn_of_hor (hor_line w (carrier p 0 k) 0)).bilin_one hb
    (ContinuousLinearMap.lsmul ℝ ℂ) ContinuousLinearMap.opNorm_lsmul_le).mono ?_).congr
      (fun z => mod_env _ _ _ (z.val 0))
  rw [sheet_loss]; payfund [hw.cost k hk]

/-- Even for prices tuned to a reduced list (omitted tones vanishing locally). -/
lemma Slice.stamp [FeeRule p] {f F} (h : Slice p Λ f F)
    {Λ'} (hw : Opening p Λ' w)
    (hq : ∀ k ∈ Λ, k ∉ Λ' → ∀ t, |t| ≤ 2 → f k t = 0) :
    BoundOn w (cube2 2) (fun z => F (z 0)) (p.b ^ (-101 : ℝ)) := by
  have each (k) (hk : k ∈ Λ) :
      BoundOn w (cube2 2) (fun z => f k (z 0)) (p.b ^ (-100.2 : ℝ)) := by
    by_cases hk' : k ∈ Λ'
    · exact (h.tone k hk).fee hw hk'
    · apply sheet_tiny (by payfund [])
      intro z
      beta_reduce
      rw [hq k hk hk' _ z.property.1, norm_zero]
      exact mul_nonneg (by payfund []) (Real.exp_pos _).le
  have tiny : BoundOn w (cube2 2)
      (fun z => ofRealVec ℂ (F (z 0)) - ∑ k ∈ Λ, f k (z 0)) 1 := by
    apply sheet_tiny zero_le_one
    exact fun z => (h.err _ z.property.1).trans (by
      rw [Real.exp_neg]; payfund [hw.cap, Real.exp_pos w.cap])
  have complex : BoundOn w (cube2 2) (fun z => ofRealVec ℂ (F (z 0))) (p.b ^ (-101 : ℝ)) :=
    ((tiny.add (Gauge.sum _ each)).mono (by
      rw [Finset.sum_const, nsmul_eq_mul]; payfund [Tuned.few h.list])).congr
        (fun z => sub_add_cancel _ _)
  exact Counting.complex_bound.mp complex

lemma quiet_shift {t : ℝ} (hd : d.OK p) (hx : 2 * d.e ≤ d.h * x 0) (ht : |t| ≤ 2) :
    1.7 * d.e ≤ d.h * ((x + t • unitVec 0 : R3) 0) := by
  have h : d.h * |t| ≤ 0.3 * d.e := by
    unfold Port.e
    payfund [hd.cell.1, hd.size.2, ht]
  simp
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs t) (hpos hd).le]

def field : Bool → Amp.Packet → Amp.Packet
  | false => id
  | true => curl

lemma approx {a b : R3} {z : C3} (ha : ‖a - b‖ ≤ p.T ^ (-0.0009 : ℝ))
    (hb : ‖ofRealVec ℂ b - z‖ ≤ p.b ^ 500) :
    ‖ofRealVec ℂ a - z‖ ≤ p.b ^ 400 :=
  err_chain (a := p.T ^ (-0.0009 : ℝ)) (by rw [← map_sub, norm_ofRealVec]; exact ha) hb
    (by payfund [])

/-- Reading both amplitude and spectral budgets at the Load scrub. -/
public theorem load :
    ∀ᶠ p in funded, ∀ (d : Port) K Λ u M (main quiet : SpectralBudget p),
      d.OK p → LPGood p → ListOK p Λ →
      StartPattern p d K Λ u M →
      Opening p Λ (main.head 0) → Opening p {0} (quiet.head 0) →
      ∀ g : Log, hall p d ⊆ g.tape.dom →
        g.tape.Report p .scrub true g.fog → Loaded p d K u g.start →
        Lit d Λ M main quiet g.stop := by
  filter_upwards [fee_rule] with p hfee
    d K Λ u M main quiet hd hlp hΛ hs hm hq g hg hr hl
  have slice (j) (x) (hx : d.h * ‖x‖ ≤ p.tierBudget 37000) :
      Slice p Λ (fun k t => field j (M k) (x + t • unitVec 0))
        (fun t => g.stop.get j (x + t • unitVec 0)) := by
    refine ⟨hΛ, fun k hk => tone ?_, ?_, fun t ht => ?_⟩
    · cases j
      · exact (hs.chord k hk).envelope
      · exact (hs.chord k hk).vortex
    · exact (hr.global (by decide) hr.right j).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    · have low : d.h * ‖x + t • unitVec 0‖ ≤ p.tierBudget 38000 := by
        refine shift hd hx ?_ (by payfund [])
        simpa [dist_eq_norm, norm_smul] using
          ht.trans (by payfund [] : (2 : ℝ) ≤ p.V ^ (0.656 : ℝ))
      have hh := after hd hs.toPrelude low (g := g)
        ⟨hr, room hd low hg (by payfund []), rfl⟩ hl
      cases j
      · exact approx hh.1 (hs.impulse _)
      · exact approx hh.2 (hs.vortex _)
  constructor
  · intro j x hx
    simpa using (slice j x hx).size
  · intro x hx k hk
    unfold Amp.TracksAt Amp.proj
    rw [inv_one, one_smul]
    have h := (slice false x hx).track hk x
    simp only [zero_smul, add_zero] at h
    exact h
  · intro x hx
    refine ⟨fun j => (slice j x hx).stamp hm (fun _ hy hn => (hn hy).elim),
      fun hx' j => (slice j x hx).stamp hq ?_⟩
    intro k hk hn t ht
    have he := (hs.chord k hk).quiet (by simpa using hn) _ (quiet_shift hd hx' ht)
    cases j
    · exact he.1
    · exact he.2

end

end VorticityPreparation.LayerGeneration.Purify.Edges

end

end OAI.MathematicalPhysics.NavierStokes
