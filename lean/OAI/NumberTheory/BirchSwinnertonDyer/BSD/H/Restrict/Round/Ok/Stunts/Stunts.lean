module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Variation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart.Chart

/-!
# Pairwise estimates for moving levels

All tails, even tail second moments, bounded by a single exponential
density on each requisite event.

And the bin theorem, using the pathwise law since all its scores on
the primary space run in a single flat.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ok.Stunts

noncomputable section

open Prob P2 SharedCat Primary Real MeasureTheory ProbabilityTheory Set

set_option maxHeartbeats 30000

variable {ι : Type} [Fintype ι] {r : Round ι}

section Stunt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (μ : Measure E) [IsGaussian μ]
variable (hr : r.Ok) (s : Stage r)
include hr

private theorem tiny {z : ℝ} (hz : |z| ≤ log r.L) :
    exp (-(s.T*s.cut z - s.T^2/2 + 102*log s.T)) ≤ s.τ := by
  rw [Stage.τ,Stage.q]
  have := hr.T_pos s
  powerlog
  rw [hr.T_mul_cut]
  linarith only [abs_le.mp hz,hr.climb s,hr.steps]

variable (X : StrongDual ℝ E) (mx : avg μ X = 0) (vx : cvs μ X X = 1)
include mx vx

private theorem stunt (Y : StrongDual ℝ E) (my : avg μ Y = 0)
    {g b : ℝ} (hg : 1 ≤ g)
    (hb : 102*log s.T ≤ g*(b - s.T*cvs μ X Y) - g^2*cvs μ Y Y/2)
    {z : ℝ} (hz : |z| ≤ log r.L) :
    μ.real ({x | s.cut z ≤ X x} ∩ {x | b ≤ Y x}) ≤ s.τ ∧
    ∀ (f : E → ℝ) (C : ℝ), 0 ≤ C → (∀ x, f x ≤ C + exp (g*(Y x - b))) →
      (∫ x in {x | s.cut z ≤ X x}, f x ∂μ) ≤
        C * μ.real {x | s.cut z ≤ X x} + s.τ := by
  let L := s.T • X + g • Y
  let q := s.T*s.cut z - s.T^2/2 + 102*log s.T
  have bound (x : E) (h : s.cut z ≤ X x) :
      q + g*(Y x - b) ≤ L x - cg μ L := by
    simp [L,q,cg_add]
    simp [cg,mx,vx,my]
    have ht := hr.T_pos s
    linear_combination hb + s.T*h
  let A := {x | s.cut z ≤ X x}
  have ma : MeasurableSet A := X.continuous.measurable measurableSet_Ici
  constructor
  · refine le_trans ?_ (tiny hr s hz)
    apply chernoff μ L (ma.inter (Y.continuous.measurable measurableSet_Ici))
    intro x hx
    refine le_trans ?_ (bound x hx.1)
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr hx.2))
  · intro f C hC hf
    refine le_trans ?_ (add_le_add le_rfl (tiny hr s hz))
    by_cases hi : Integrable f (μ.restrict A)
    · calc
        _ ≤ C * μ.real A + exp (-q) * (Prob.shift μ L).real A := by
          rw [mul_comm C, ← smul_eq_mul, ←setIntegral_const,
            real_shift μ L ma,← integral_const_mul,
            ←integral_add (integrable_const _) ((integrable_density μ L).const_mul _).integrableOn]
          refine setIntegral_mono_on hi
            ((integrable_const _).add ((integrable_density μ L).const_mul _)).integrableOn ma ?_
          intro x hx
          rw [←exp_add]
          refine (hf x).trans ?_
          gcongr
          linarith only [bound x hx]
        _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (exp_pos _).le measureReal_le_one)
    · rw [integral_undef hi]
      positivity

private theorem intensity {z : ℝ} (hz : |z| ≤ log r.L) :
    (∫ x in {x | s.cut z ≤ X x}, X x ∂μ) / s.T ≤
      (1 + 1 / (r.N:ℝ)) * μ.real {x | s.cut z ≤ X x} + s.τ := by
  have ht := hr.T_pos s
  let b := 1 + 1/(r.N:ℝ)
  let Y := s.T⁻¹ • X
  have gain : 102*log s.T ≤ s.T*(b - s.T*cvs μ X Y) - s.T^2*cvs μ Y Y/2 := calc
    _ ≤ (r.N:ℝ) - 1/2 := by linarith only [hr.cliff, hr.steps, hr.T_log s]
    _ ≤ s.T * (1/(r.N:ℝ)) - 1/2 := by
      gcongr
      have := hr.N_pos
      powerlog
      linarith only [hr.steps,hr.climb s]
    _ = _ := by
      simp [Y,vx,b]
      field_simp
      ring
  rw [div_eq_inv_mul, ← integral_const_mul]
  refine (stunt μ hr s X mx vx Y (by simp [Y,mx]) (hr.T_one s) gain hz).2 Y b (by unfold b; positivity) ?_
  intro x
  rcases le_total (Y x) b with h|h
  · exact h.trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [← sub_le_iff_le_add']
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith only [h,hr.T_one s]

private theorem predict (Y : StrongDual ℝ E) (my : avg μ Y = 0)
    (hy : cvs μ Y Y ≤ (r.N / s.Λ)^2) (p : ℝ) (hp : s.T*cvs μ X Y = p)
    {z : ℝ} (hz : |z| ≤ log r.L) :
    μ.real ({x | s.cut z ≤ X x} ∩ {x | p + r.tol ≤ Y x}) ≤ s.τ ∧
    (∫ x in {x | s.cut z ≤ X x}, (max (Y x - p) 0)^2 ∂μ) ≤
      s.τ + r.tol * μ.real {x | s.cut z ≤ X x} := by
  have gg : (2:ℝ) ≤ (r.N:ℝ)^3 := hr.big_N.trans (le_self_pow₀ hr.one_le_N (by decide))
  suffices gain : 102*log s.T ≤ (r.N:ℝ)^3*(p+r.tol - s.T*cvs μ X Y) -
      ((r.N:ℝ)^3)^2*cvs μ Y Y/2 by
    obtain ⟨tail,int⟩ := stunt μ hr s X mx vx Y my (by linarith only [gg]) gain hz
    have tol : 0 ≤ r.tol := by rw [Round.tol]; positivity
    have one : r.tol ≤ 1 := by rw [Round.tol]; exact div_le_self (by norm_num) (one_le_pow₀ hr.one_le_N)
    refine ⟨tail, ?_⟩
    rw [add_comm]
    refine int _ _ tol ?_
    intro x
    rcases le_total (Y x) (p+r.tol) with h|h
    · refine le_trans (b := r.tol^2) ?_ ?_
      · gcongr; exact max_le (by linarith only [h]) tol
      · exact (pow_le_of_le_one tol one (by decide)).trans (le_add_of_nonneg_right (exp_pos _).le)
    · refine le_trans ?_ (le_add_of_nonneg_left tol)
      calc
        _ ≤ exp (Y x - (p+r.tol)) ^ 2 := by
          gcongr
          exact max_le (le_trans (by linarith only [one]) (add_one_le_exp _)) (exp_pos _).le
        _ ≤ _ := by
          rw [←exp_nat_mul]
          exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast gg) (sub_nonneg.mpr h))
  have hn := hr.N_pos
  have d : (r.N:ℝ)^3*(p+r.tol - s.T*cvs μ X Y) = r.N := by
    rw [hp,add_sub_cancel_left,Round.tol]; field_simp
  have e : ((r.N:ℝ)^3)^2*cvs μ Y Y ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
    have := (hr.Λ_pos s)
    powerlog
    linarith only [hr.steps,hr.climb_Λ s]
  linarith only [d,e,hr.cliff,hr.T_log s,hr.steps]

private theorem recover (Z : StrongDual ℝ E)
    (mz : avg μ Z = 0) (vz : cvs μ Z Z = 1) (hc : 1 - r.spacing ≤ cvs μ X Z)
    {z : ℝ} (hz : |z| ≤ log r.L) :
    μ.real ({x | s.cut z + r.δ^2 / s.T ≤ X x} ∩ {x | Z x < s.cut z}) ≤ s.τ := by
  have ht := hr.T_pos s
  have hl := hr.L_pos
  let b := r.δ^2 / s.T
  let g := 2*s.T*r.L^6
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (hr.T_one s)) (one_le_pow₀ hr.one_le_L)
  have hc' : cvs μ X (X-Z) ≤ 1 / (s.T^2*r.L^12) := by
    rw [map_sub,vx]
    exact le_trans (by linarith only [hc]) (hr.spacing_fine s)
  have loss : g^2*cvs μ X (X-Z) ≤ 4 := calc
    _ ≤ g^2*(1/(s.T^2*r.L^12)) := by gcongr
    _ = 4 := by dsimp [g]; field_simp; ring
  have inc : g*(s.T*cvs μ X (X-Z)) ≤ 2 := calc
    _ ≤ g*(s.T*(1/(s.T^2*r.L^12))) := by dsimp [g]; gcongr
    _ = 2/r.L^6 := by dsimp [g]; field_simp
    _ ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ hr.one_le_L)
  have gain : g*b = 2*r.L^4 := by
    dsimp only [g,b]
    rw [Round.δ]
    field_simp
  have vxz : cvs μ (X-Z) (X-Z) = 2*cvs μ X (X-Z) := by
    simp only [map_sub,sub_apply,vx,vz,cvs_comm μ Z X]
    ring
  have hb : 102*log s.T ≤ g*(b - s.T*cvs μ X (X-Z)) - g^2*cvs μ (X-Z) (X-Z)/2 := by
    rw [vxz]
    have h := pow_le_pow_left₀ (by norm_num) hr.hundred_le 2
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg r.L)
    linarith only [h,h',gain,inc,loss,hr.T_log s]
  refine le_trans ?_ (stunt μ hr s X mx vx _ (by simp [mx,mz]) hg hb hz).1
  refine measureReal_mono ?_
  intro x hx
  have hy : s.cut z + b ≤ X x := hx.1
  have hz : Z x < s.cut z := hx.2
  have : 0 ≤ b := by dsimp [b]; positivity
  change s.cut z ≤ X x ∧ b ≤ X x - Z x
  constructor <;> linarith only [hy,hz,this]

end Stunt

variable {X Y : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {G : Score X → Score Y}

private def res (s : Stage r) : ℝ := (√r.W * s.σ)⁻¹

section Pair

variable (hr : r.Ok) (s : Stage r)
include hr

private lemma res_pos : 0 < res s := by
  stage_pos hr s
  unfold res; positivity

private lemma res_sq : res s ^ 2 * (r.W * s.σ^2) = 1 := by
  stage_pos hr s
  rw [res,inv_pow,mul_pow,sq_sqrt hr.W_pos.le,inv_mul_cancel₀]
  positivity

section
omit [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

private lemma level (F : Score X) (c : ℝ) :
    (s.zoom G F).level (s.σ / s.Λ * c) = ((G F).scale (res s)).level c := by
  rw [Stage.zoom,Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s)),Score.level_scale _ (res_pos hr s)]
  congr 1
  rw [Stage.Δ,res]
  stage_pos hr s
  field_simp

private lemma hi (F : Score X) (z) :
    s.hi G F z = ((G F).scale (res s)).level (s.cut z) :=
  level hr s F _

end

variable (hG : Broad G)
include hG

private lemma duo {F g : Score X} (hF : s.Standard F) (hg : g.L2) {b : ℝ} (hb : 0 ≤ b) :
    ∃ u : Take Y Bool,
      u.mic false = (G F).scale (res s) ∧ u.mic true = (G g).scale b ∧
      cvs u.law (coord false) (coord false) = 1 ∧
      cvs u.law (coord true) (coord true) = b^2 * g.inner g ∧
      cvs u.law (coord false) (coord true) = res s*b * F.inner g := by
  have l2 := Score.Bounded.l2 (f := F) ⟨0,1,hF.lo,hF.hi⟩
  simpa only [hF.inner,res_sq hr] using hG.duet l2 hg (res_pos hr s).le hb

private lemma solo {F : Score X} (hF : s.Standard F) :
    ∃ u : Take Y Bool, u.mic false = (G F).scale (res s) ∧
      cvs u.law (coord false) (coord false) = 1 := by
  obtain ⟨u,m,_,v,_⟩ := duo hr s hG hF
    (Score.Bounded.l2 (f := F) ⟨0,1,hF.lo,hF.hi⟩) zero_le_one
  exact ⟨u,m,v⟩

private lemma degree {F : Score X} (hF : s.Standard F) {z : ℝ} (hz : |z| ≤ log r.L) :
    (G F).deg (s.hi G F z) / (√r.W * s.σ * s.T) ≤
      (1 + 1 / r.N) * size (s.hi G F z) + s.τ := by
  obtain ⟨u,m,v⟩ := solo hr s hG hF
  rw [← div_div,div_eq_inv_mul _ (√r.W * s.σ), ← res, ← Score.deg_scale _ (res_pos hr s).le]
  rw [hi hr,← m,u.level,Score.deg,Score.trace,u.restrict_law,integral_map]
  · exact intensity u.law hr s (coord false) (u.centered _) v hz
  all_goals fun_prop

private lemma cover {F F' : Score X} (hF : s.Standard F) (hF' : s.Standard F')
    (hc : r.W * s.σ^2 * (1 - r.spacing) ≤ F.inner F') {z : ℝ} (hz : |z| ≤ log r.L) :
    dirDist ((s.zoom G F).level (s.raised z)) (s.hi G F' z) ≤ s.τ := by
  obtain ⟨u,m,m',v,v',c⟩ := duo hr s hG hF
    (Score.Bounded.l2 (f := F') ⟨0,1,hF'.lo,hF'.hi⟩) (res_pos hr s).le
  rw [hF'.inner,res_sq hr] at v'
  rw [Stage.raised,level hr,hi hr,←m,←m',u.gap]
  refine recover u.law hr s (coord false) (u.centered _) v (coord true) (u.centered _) v' ?_ hz
  rw [c,← sq]
  simpa only [← mul_assoc,res_sq hr,one_mul] using mul_le_mul_of_nonneg_left hc (sq_nonneg (res s))

end Pair

public theorem tails (hr : r.Ok) (s : Stage r)
    (hX : size (⊤:X) = r.W) (hG : Broad G) :
    s.Tails G where
  mass {F} hF {z} hz := by
    obtain ⟨u,m,v⟩ := solo hr s hG hF
    rw [hi hr,←m,u.level]
    have law := map_normal u.law (coord false)
    rw [u.avg_zero,v,toNNReal_one] at law
    refine le_trans ?_ ((hr.gaussian_hit s _).trans
      (mul_le_mul_of_nonneg_left (hr.exp_window hz) (hr.q_pos s).le))
    rw [←law,map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact le_rfl
  degree := degree hr s hG
  cover := cover hr s hG
  prediction {F} hF {f} lo hu {z} hz := by
    obtain ⟨u,m,m',v,v',c⟩ := duo hr s hG hF
      (Score.Bounded.l2 (f := f) ⟨_,_,lo,hu⟩) (inv_pos.mpr (hr.Δ_pos s)).le
    have vy : cvs u.law (coord true) (coord true) ≤ (r.N / s.Λ)^2 := by
      rw [v']
      refine le_trans (mul_le_mul_of_nonneg_left (square_bound lo hu) (sq_nonneg _)) ?_
      rw [hX,Stage.Δ,inv_pow,mul_pow,sq_sqrt hr.W_pos.le]
      apply le_of_eq
      stage_pos hr s
      field_simp
    have p : s.T*cvs u.law (coord false) (coord true) = s.pred F f := by
      rw [c,Stage.T,Stage.Δ,res,Stage.pred]
      stage_pos hr s
      field_simp
      rw [sq_sqrt hr.W_pos.le,mul_comm]
    have lt := predict u.law hr s (coord false) (u.centered _) v
      (-coord true) (u.avg_zero _) (by simpa) (-s.pred F f) (by simp [p]) hz
    rw [hi hr,Stage.zoom,←m,←m',u.gap,u.level_inf,u.level,u.restrict_law]
    refine ⟨le_trans ?_ lt.1, (predict u.law hr s (coord false) (u.centered _) v
      _ (u.centered _) vy _ p hz).1, ?_⟩
    · refine measureReal_mono fun x hx => ⟨hx.1, ?_⟩
      have h : coord true x < s.pred F f - r.tol := hx.2
      change -s.pred F f + r.tol ≤ -coord true x
      linarith only [h]
    · rw [integral_map] <;> try fun_prop
      simpa [sub_eq_add_neg, add_comm] using lt.2

public theorem bin_mass {I : Ink ι} {g : Layout I X}
    (hr : r.Ok) (s : Stage r)
    (hX : size (⊤:X) = r.W) (hG : Broad G)
    (hg : g.Good r.W) (b : r.Bin) (x : ℝ)
    (a : r.Cell → Blob I) (ha : ∀ c, s.Shape (a c))
    (ht : ∀ c d, (a c).tint = (a d).tint)
    (hp : ∀ c d, (a c).paint = (a d).paint)
    (hx : ∀ c, (a c).B.x = x + s.ℓ * r.center b c)
    {z : ℝ} (hz : |z| ≤ log r.L) :
    size (⨆ c, s.hi G (g.simplex (a c)) z) ≤ exp (-z) * (1 + r.ε) * s.purse := by
  have flat : Score.Flat (fun c => g.simplex (a c)) := by
    let B : FreqBox := ⟨x-s.ℓ/2, x+3*s.ℓ/2, s.h, by linarith only [s.ℓ_pos],
      by linarith only [hr.ℓ_small s],s.h_pos⟩
    have hu : B.μ ≤ r.W := by
      have len : B.len = 2*s.ℓ := by dsimp [FreqBox.len,B]; ring
      rw [FreqBox.μ,len]
      exact hr.h_mul s
    let C := Chart.plain hg hu (a 0).tint (a 0).paint
    refine ⟨_,C.isFlatSet,fun c => C.runs_simplex ((ha c).ok hr) (ht c 0) ?_ (hp c 0)⟩
    refine ⟨FreqBox.band_subset.mpr ?_,(ha c).height.le⟩
    change x-s.ℓ/2 ≤ (a c).B.x ∧ (a c).B.y ≤ x+3*s.ℓ/2
    have l : (a c).B.y - (a c).B.x = s.ℓ := (ha c).len
    constructor <;> nlinarith only [l, hx c, s.ℓ_pos,r.ε_pos,
      abs_le.mp (r.center_bound b c)]
  obtain ⟨u,m,cov⟩ := hG.take _ (fun c => simplex_L2 g (a c)) flat (fun _ => (res_pos hr s).le)
  have law : r.CenterLaw u.law := by
    refine ⟨inferInstance,u.centered,fun c d => ?_⟩
    have dist : |(a c).B.x - (a d).B.x| = |r.center 0 c - r.center 0 d| * s.ℓ := by
      rw [hx,hx,add_sub_add_left_eq_sub,← mul_sub,r.center_sub,r.center_sub,abs_mul,
        abs_of_pos s.ℓ_pos,mul_comm]
    have lt : |(a c).B.x - (a d).B.x| < s.ℓ := by
      rw [dist]
      apply mul_lt_of_lt_one_left s.ℓ_pos
      rw [abs_lt]
      constructor <;> linarith only [r.ε_pos,abs_le.mp (r.center_bound 0 c),abs_le.mp (r.center_bound 0 d)]
    rw [cov,(ha c).overlap (ha d) hr hg (ht c d) (hp c d) lt,hX,dist,
      mul_div_cancel_right₀ _ s.ℓ_pos.ne',← sq,← mul_assoc,res_sq hr,one_mul,corr]
  have size_eq : size (⨆ c, s.hi G (g.simplex (a c)) z) =
      u.law.real {x | ∃ c, s.cut z ≤ x c} := by
    simp_rw [hi hr,← m]
    simpa only [Finset.sup_univ_eq_iSup,Finset.mem_univ,true_and] using
      u.plays.join (fun c => (measurable_pi_apply c).aemeasurable) Finset.univ (fun _ => s.cut z)
  rw [size_eq,_root_.Set.ofPred_exists]
  exact law.threshold_bound hr s hz

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ok.Stunts
