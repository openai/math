module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.Driver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalBaseE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Lyric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Overlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Congr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# From calibration to tracking

Here we build the `Drive` from the Lyric in the smooth-horizon case,
use `Solver`, and get the required attachment tracking at any slow
enough pace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Graph
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Geometry (edge)
open Cyl World

section
variable [Target] [Setup] [Lyric] [ECore]

structure Pins where
  src : Ang
  sink : Ang
  χ : ℝ
  c : ℝ

def G (x : Knob) := ge (Lyric.g x)

def H (x : Knob) := edge (G x) rim stop

def Pins.drive (s : Pins) : Drive where
  k := vesselOrder
  P := Setup.P
  g x := extendE (G x)
  r x := (H x).extGraph.r
  src := s.src
  sink := s.sink
  χ := s.χ
  c := s.c

structure Rig (s : Pins) : Prop where
  pos : 0 < s.drive.P
  sheet : Function.Periodic (s.drive.r 0) (s.drive.P, 0)
  solve : ∃ pace : Knob → ℝ, (∀ x, 0 < pace x) ∧
    ∀ r : Run, r.OK s.drive pace → ∃ H, r.Solution s.drive H
  tends (x p) : TendsCAt (vesselOrder+5 : ℕ) (𝓝 x) G (G x) p
  zero : Lyric.g 0 = Setup.g
  one : Lyric.g 1 = Setup.anchor.g
  fits (t x) : rad x = 1 → ECore.Γ.r (t,x) = s.drive.r 0 (t,x)

end

private lemma extend_shift (t) (g : MetricFn) :
    slide t (extendE g) = extendE (slide t g) := by
  funext p
  rw [slide, extendE_apply, extendE_apply, picker_add_tx, sp_add, sp_tx, add_zero]
  rfl

private lemma le_top_nat (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma err_extend {ι : Type} {l : Filter ι} {a : ι → ℝ} {k : ℕ}
    {f g : ι → MetricFn} {f₀ : MetricFn} (ha : Tendsto a l (𝓝[>] 0))
    (hf : ∀ p, TendsCAt k l f f₀ p)
    (hd : ∀ p, TendsCAt k l (fun i => (a i)⁻¹ • (g i - f i)) 0 p) (p) :
    TendsCAt k l (fun i => (a i)⁻¹ • (extendE (g i) - extendE (f i))) 0 p := by
  refine ((contDiff_picker.of_le (le_top_nat k)).contDiffAt.tendsCAt.andThen
    (g:=fun i x => (a i)⁻¹ •
      (flatten (shade (sp x)) (g i x) - flatten (shade (sp x)) (f i x)))
    (g₀:=0) ?_).congr ?_ .rfl
  case refine_2 => exact .of_forall fun _ => by rw [Pi.smul_apply,Pi.sub_apply,extendE_apply,extendE_apply]

  let x := picker p
  have hg : TendsCAt k l g f₀ x := by
    refine (((tendsCAt_const (ha.mono_right nhdsWithin_le_nhds)).smul (hd x)).add
      (hf x)).congr ?_ (.of_forall (fun _ => by simp))
    filter_upwards [tendsto_fst.eventually (ha.eventually self_mem_nhdsWithin)] with z hz
    rw [Pi.smul_apply, smul_inv_smul₀ (ne_of_gt hz), Pi.sub_apply, sub_add_cancel]
  have hs := ((contDiff_shade.comp contDiff_sp).of_le (le_top_nat k)).contDiffAt
    (x:=x) |>.tendsCAt (l:=l)
  refine ((hs.prodMk (hf x)).smul_sub_post (hs.prodMk hg) (c:=fun i => (a i)⁻¹) (d:=0) ?_
    flatten_smooth.contDiffAt.tendsCAt (by simp)
    (by simp)).congr (.of_forall fun _ => rfl) (.of_forall (fun _ => map_zero _))
  exact ((tendsCAt_fixed (c:=(0:ℝ))).prodMk (hd x)).congr (.of_forall (fun _ => by ext <;> simp))
    .rfl

def clamp (x : ℝ) : Knob := Set.projIcc 0 1 zero_le_one x

def run (R : Reel) : Run where
  δ j := clamp (R.δ j)
  u j n := clamp (R.s j n)
  g j := extendE (ge (R.g j))

section

variable [Target] [Setup] [Lyric] [ECore]
  {s : Pins} {pace : Knob → ℝ} {R : Reel} (h : R.Unspools (pace ∘ clamp))
include h

private lemma d_val (j) : ((run R).δ j : ℝ) = R.δ j :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self (h.delta j)))

private lemma u_val (j n) : ((run R).u j n : ℝ) = R.s j n :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨(h.delta j).1.le.trans (h.range j n).1,(h.range j n).2⟩)

private lemma d_pos (j) : 0 < (run R).δ j := by
  change (0:ℝ) < _
  rw [d_val h]
  exact (h.delta j).1

private lemma d_lim : Tendsto (run R).δ atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_subtype_rng.mpr (h.δ_lim.congr (fun j => (d_val h j).symm)),
     .of_forall (d_pos h)⟩

private lemma cd_ge (j) (p) : ContDiffAt ℝ reelOrder (ge (R.g j)) p := by
  have e := ((contDiff_frame .e).of_le (le_top_nat reelOrder)).contDiffAt (x:=p)
  have m := (h.cd j (Cyl.place_ne .e p)).comp p
    (((contDiff_place .e).of_le (le_top_nat _)).contDiffAt)
  have c : ContDiff ℝ reelOrder (fun z : Mat 4 4 × Mat 4 4 => pull z.1 z.2) :=
    (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  apply (c.contDiffAt.comp p (m.prodMk e)).congr_of_eventuallyEq
  exact .of_forall fun _ => by rw [ge, back, Function.comp_apply]; rfl

private lemma test {ι : Type} (l : Ultrafilter ι) (j : ι → ℕ) (n : ι → ℤ)
    (z : Knob → ℝ) (hj : Tendsto j l atTop) (hz : z = mid ∨ z = (↑) ∧ Tendsto n l atTop) :
    Tendsto (fun i => z ((run R).δ (j i))) l (𝓝[>] 0) ∧
      R.Test l j n (fun i => (z ((run R).δ (j i)))⁻¹) := by
  rcases hz with rfl|⟨rfl,hn⟩
  · unfold mid
    simp_rw [d_val h]
    have hd := (h.δ_lim.comp hj).sqrt
    simp only [Function.comp_def, Real.sqrt_zero] at hd
    refine ⟨tendsto_nhdsWithin_iff.mpr ⟨by simpa using hd.mul hd.sqrt, ?_⟩, Or.inl ?_⟩
    · exact .of_forall fun i => mul_pos (Real.sqrt_pos.mpr (h.delta _).1)
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (h.delta _).1))
    · have k := hd.sqrt
      rw [Real.sqrt_zero] at k
      refine k.congr (fun i => ?_)
      have hp := Real.sqrt_pos.mpr (h.delta (j i)).1
      dsimp
      rw [mul_inv_rev, mul_assoc, eq_inv_mul_iff_mul_eq₀ (Real.sqrt_pos.mpr hp).ne',
        eq_inv_mul_iff_mul_eq₀ hp.ne', ← sq, Real.sq_sqrt hp.le, ← sq,
        Real.sq_sqrt (h.delta _).1.le]
  · simp_rw [d_val h]
    exact ⟨tendsto_nhdsWithin_iff.mpr ⟨h.δ_lim.comp hj,.of_forall fun _ => (h.delta _).1⟩,
      Or.inr ⟨hn,rfl⟩⟩

private theorem run_ok [RoundCase] (hs : Rig s) : (run R).OK s.drive pace where
  δ_pos := d_pos h
  δ_lim := d_lim h
  lower j n := by
    change ((run R).δ j : ℝ) ≤ _
    rw [u_val h,d_val h]
    exact (h.range j n).1
  slow j n := by
    rw [Subtype.dist_eq, dist_comm, u_val h, u_val h, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (h.mono j (by omega)))]
    exact h.slow j n
  early N := (h.off_lim.eventually (eventually_ge_atTop N)).mono fun j hj n hn =>
    congrArg clamp (h.early j n (hn.trans hj))
  core j p hp := by
    change extendE _ _ = extendE _ _
    by_cases a : rad (sp (picker p)) ∈ Ioo 0.113 0.203
    · rw [extendE_apply,extendE_apply,h.coreE j _ (a.2.le.trans (by norm_num))
        (by rwa [time_picker])]
      simp [G,hs.zero]
    · rw [(extendE_out a).self_of_nhds,(extendE_out a).self_of_nhds]
  cd j := contDiff_extendE (le_top_nat _)
    (fun p _ => (cd_ge h j p).of_le
      (by change (↑(vesselOrder+6):ℕ∞ω) ≤ _; unfold vesselOrder reelOrder; norm_cast; omega))
  sliced j := sliced_extendE (fun _ hp => (h.base j).sliced_e (le_trans (by norm_num) hp.1.le))

  err l j n z hj hz p := by
    obtain ⟨hz,te⟩ := test h l j n z hj hz
    let x i := (run R).u (j i) (n i)
    obtain ⟨x₀,-,hx⟩ := compact_lim (u:=l) (x:=x) isCompact_univ (.of_forall fun _ => mem_univ _)
    refine (err_extend (k:=vesselOrder+4)
      (g:=fun i => slide (n i * Setup.P) (ge (R.g (j i)))) hz
      (fun q => ((hs.tends _ _).reindex hx).of_le (by norm_cast; omega)) ?_ p).congr ?_ .rfl
    · intro q
      refine ((h.err_ge l j n _ hj te (by simp [Reel.Focus, RoundCase.branch])
        q (mem_univ _)).of_le
        (show (↑(vesselOrder+4):ℕ∞ω) ≤ _ by unfold vesselOrder reelOrder; norm_cast; omega)).congr ?_ .rfl
      exact .of_forall (fun _ => by rw [G, u_val h]; rfl)
    · exact .of_forall fun _ => by rw [← extend_shift]; rfl

variable (hs : Rig s) {F : ℕ → RadGraph} (sol : (run R).Solution s.drive F)
include hs sol

private lemma margin {m : ℝ} (hm : 0 < m) :
    ∀ᶠ j in atTop, ∀ q : Q, rad q.2 = 1 → q.1 ≤ R.off j * Setup.P →
      (F j).r q ≤ ECore.Γ.r q + m := by
  have hp : 0 < Setup.P := hs.pos
  refine ev_all_ultra fun l hl y => Ultrafilter.eventually_imp.mpr fun hx =>
    Ultrafilter.eventually_imp.mpr fun ht => ?_
  choose n hn using fun j => (existsUnique_sub_zsmul_mem_Ico hp (y j).1 0).exists
  simp only [zsmul_eq_mul,zero_add] at hn
  let q j := ((y j).1 - n j * Setup.P,(y j).2)
  obtain ⟨q₀,h₀,hq⟩ := compact_lim (x:=q) (Aj.compact_cycle Setup.P)
    (hx.mono (fun j hj => ⟨Ico_subset_Icc_self (hn j),hj⟩))
  have kn : Tendsto (fun j => (run R).u j (n j)) l (𝓝 0) := by
    refine (((d_lim h).mono_left hl).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [ht] with j hj
    refine congrArg clamp (h.early j (n j) ?_).symm
    exact_mod_cast (mul_le_mul_iff_left₀ hp).mp ((sub_nonneg.mp (hn j).1).trans hj)
  have tr := sol.track l id n _ (tendsto_id.mono_left hl) kn q₀ h₀.2
  have mrg := (tr.tendsto_apply hq).eventually_lt
    ((tr.contDiffAt.continuousAt.tendsto.comp hq).add_const m) (lt_add_of_pos_right _ hm)

  filter_upwards [mrg,hx] with j mj xj
  have e : q j + n j • (s.drive.P, (0:Ang)) = y j := by simp [q,Pins.drive]
  have proj : Aj.proj (q j) = q j := Aj.proj_eq xj
  rw [hs.fits _ _ xj, ← e, hs.sheet.zsmul]
  simp only [Prod.smul_mk,smul_zero,zsmul_eq_mul]
  rw [← proj]
  rw [Aj.proj,Prod.mk_add_mk,add_zero]
  exact mj.le

private lemma sends :
    SendsH (R.vessel F) (edge (ge Setup.anchor.g) rim stop).radGraph := by
  intro q hx
  refine TendsCAt.of_ultrafilter fun l hl => ?_
  have k : Tendsto (fun j => (run R).u j (R.top j)) l (𝓝 1) :=
    tendsto_const_nhds.congr fun j => Subtype.ext (by rw [u_val h,h.late j _ (by omega)]; rfl)
  refine (sol.track l id R.top _ (tendsto_id.mono_left hl) k q hx).congr
    (.of_forall fun _ => by simp only [Reel.vessel, Reel.c, Real.log_exp]; rfl)
    (.of_forall fun y => ?_)
  change (H 1).extGraph.r (Aj.proj y) = _
  rw [Geometry.Sheet.ext_radius (q:=Aj.proj y) (rad_angle _), ← hs.one]
  rfl

end

open scoped _root_.Matrix in
private lemma null_gradient [SpeedAPI] {g : MetricFn} {F : RadGraph} {q}
    (hx : rad q.2 = 1) (hr : 0 < F.r q)
    (hd : DifferentiableAt ℝ F.r q) (hs : Sliced (g (F.pt q)))
    (hn : speed g (F.jet q) = 0) :
    let b := Coord.gradUp g (-F.gap) (F.pt q)
    0 < b 0 ∧ bil (g (F.pt q)) b b = 0 := by
  have opt := optimal_jet hx hr hs
  rw [hn] at opt
  have eq (i) := normal_gap hx hr hd (Pi.single i 1)
  simp only [dotProduct_single_one,place_pt F hx] at eq
  have e : (fun i => pd i (-F.gap) (F.pt q)) = cov q.2 (F.r q) (fderiv ℝ F.r q) 0 := by
    funext i
    rw [pd, fderiv_neg, neg_apply, ← eq i]
    simp [cov]
  simp only [Coord.gradUp,e]
  refine ⟨opt.pos, ?_⟩
  rw [opt.raise]
  rw [bil, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, ← bil, opt.null, smul_zero, smul_zero]

theorem Rig.api [Target] [Setup] [Lyric] [ECore] [RoundCase] [SpeedAPI]
    {s : Pins} (hs : Rig s) : API where
  round := by
    obtain ⟨pace,pos,solve⟩ := hs.solve
    refine ⟨pace ∘ clamp,fun _ _ => pos _,fun R h => ?_⟩
    obtain ⟨F,sol⟩ := solve _ (run_ok h hs)
    refine ⟨F,?_,sends h hs sol⟩
    obtain ⟨m,hm,vac⟩ := h.vacA RoundCase.branch
    filter_upwards [sol.late,margin h hs sol hm] with j hj mj
    have reg := hj.reg.of_le (show (1:ℕ∞ω) ≤ ↑vesselOrder by unfold vesselOrder; norm_cast; omega)
    have radq (q : Q) (hx : rad q.2 = 1) :
        rad (sp ((F j).pt q)) ∈ Ioo 0.136 0.183 := by
      rw [← place_pt _ hx,rad_place _ (reg.pos trivial hx)]
      exact hj.range hx
    have sl (q : Q) (hx : rad q.2 = 1) : Sliced (ge (R.g j) ((F j).pt q)) :=
      (h.base j).sliced_e (le_trans (by norm_num) (radq q hx).1.le)
    have nul (q : Q) (hx : rad q.2 = 1) : speed (ge (R.g j)) ((F j).jet q) = 0 := by
      have n : speed (extendE (ge (R.g j))) ((F j).jet q) = 0 := hj.null q hx
      simpa only [speed,RadGraph.jet,place_pt _ hx,
        extendE_eq _ (Icc_subset_Icc (by norm_num) (by norm_num)
          (Ioo_subset_Icc_self (radq q hx)))] using n

    exact {
      base := h.base j
      cd := fun hx => (h.cd j hx).of_le (by unfold reelOrder vesselOrder; norm_cast; omega)
      reg := hj.reg
      bound := fun hx => ⟨(hj.range hx).1,(hj.range hx).2.le.trans (by norm_num [wide])⟩
      vac := fun hu => vac j (F j) (hj.reg.of_le (by norm_cast; exact show 2 ≤ vesselOrder by unfold vesselOrder; omega))
        (fun t x hx => Ioo_subset_Icc_self (hj.range hx))
        ((outflow_iff reg (fun q _ => sl q)).mpr (fun q _ hx => (nul q hx).le))
        (fun t x hx => mj (t,x) hx) hu
      core := h.core j
      null := fun _ u hu => by
        have e : (F j).pt (RadGraph.base u) = u := RadGraph.proj_eq hu
        have hx : rad (RadGraph.base u).2 = 1 := rad_angle _
        rw [← e]
        exact null_gradient hx (reg.pos trivial hx)
          ((reg.cd trivial hx).differentiableAt one_ne_zero) (sl _ hx) (nul _ hx)
      top := fun _ x hx => (hj.core _ hx le_rfl).trans (hs.fits _ _ hx).symm
      below := fun _ t x hx => (hj.range hx).2
      stop := fun h => by rw [RoundCase.branch] at h; contradiction
    }

/-! ## From detuning to radius splitting -/

section
open Ultra Bichar

/-- For a path with a positive detuning slope, the split phase has a
leading displacement on the square-root scale, with negative contact
pairing. This is `offset_limit` after scaling out the detuning. -/
theorem path_offset [Pin.SignAPI]
    {ge : Knob → Met} {P : ℝ} {K} {e} {d : Pin.Device}
    (hs : ∀ x, Pin.Setup (ge x) P K)
    (ht : Pin.Tangency (ge 0) P K e)
    (hc : d.Centered (ge 0) P (Pin.cage K) e)
    (hg : ∀ x : Hy Knob, Near (𝓝[>] 0) x → ∃ U, Pin.cage K ⊆ U ∧
      Plus uf (fun [_i : UIdx] => ge x) (fun _ => Corr.unit) (ge 0) U)
    {f : Knob → Phase} (hf : ∀ᶠ x in 𝓝[>] 0, Pin.Split (ge x) P K (f x))
    {a : ℝ} (ha : 0 < a)
    (rate : Tendsto (fun x => d.read (ge x) P / x) (𝓝[>] 0) (𝓝 a))
    {w : Phase} (state : Tendsto (fun x : Knob => (x:ℝ)⁻¹ • (d.state (ge x) P - e))
      (𝓝[>] (0:Knob)) (𝓝 w)) :
    ∃ v, taut e v < 0 ∧
      Tendsto (fun x : Knob => (Real.sqrt x)⁻¹ • (f x - e)) (𝓝[>] (0:Knob)) (𝓝 v) := by

  let v := Real.sqrt (2 / d.shape (ge 0) P) • d.axis (ge 0) P
  let off x := (Real.sqrt (d.read (ge x) P))⁻¹ • (f x - d.state (ge x) P)
  have h (x : Hy Knob) (hx : Near (𝓝[>] 0) x) :
      taut e v < 0 ∧ Near (𝓝 v) (off x) := by
    obtain ⟨U,sub,k⟩ := hg x hx
    exact hc.offset_limit (hs 0) ht (.of_forall (by intro; exact hs _)) tendsto_const_nhds
      sub k (hx.ev hf)
  have := nhdsGT_neBot_of_exists_gt (a:=(0:Knob)) ⟨(1:Knob),show (0:ℝ) < 1 from zero_lt_one⟩
  have tv : taut e v < 0 :=
    (show ∀ᶠ _ in 𝓝[>] (0:Knob), taut e v < 0 from
      eventually_iff_near.mpr fun x hx => ev_const.mpr (h x hx).1).exists.choose_spec
  have lim : Tendsto off (𝓝[>] 0) (𝓝 v) :=
    tendsto_iff_near.mpr fun x hx => (h x hx).2
  refine ⟨Real.sqrt a • v, ?_, ?_⟩
  · simpa [taut, dotProduct_smul] using
      mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr ha) tv
  have sq : Tendsto (fun x : Knob => Real.sqrt x) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (continuous_subtype_val.sqrt.continuousWithinAt
      (x:=(0:Knob)) (s:=Ioi 0)).tendsto

  have j := (rate.sqrt.smul lim).add (sq.smul state)
  rw [zero_smul,add_zero] at j
  refine j.congr' ?_
  filter_upwards [self_mem_nhdsWithin,rate.eventually (lt_mem_nhds ha)] with x xp rp
  have xp : 0 < (x:ℝ) := xp
  have sp := Real.sqrt_pos.mpr ((div_pos_iff_of_pos_right xp).mp rp)
  dsimp only [off]
  rw [Real.sqrt_div' _ xp.le, smul_smul,smul_smul,
    div_mul_eq_mul_div,mul_inv_cancel₀ sp.ne',one_div]
  rw [show Real.sqrt x * (x:ℝ)⁻¹ = (Real.sqrt x)⁻¹ by
    have s := Real.sqrt_pos.mpr xp; field_simp; exact Real.sq_sqrt xp.le]
  rw [← smul_add,sub_add_sub_cancel]

/-- Read off splitting on the sheet: the derivative of the gap
applied to minus the leading phase displacement is the radius
splitting coefficient. Only spatial first derivatives of the
varying graphs are needed. -/
theorem split_of_phase {h : Knob → Geometry.Sheet} {g}
    (face : (h 0).Front g)
    {x} (hx : rad x = 1)
    (hr : TendsCAt 1 (𝓝[>] 0) (fun u => (h u).radGraph.r)
      (h 0).radGraph.r (0,x))
    {f : Knob → Phase} (hf : ∀ᶠ u in 𝓝[>] 0, (h u).gap (tx 0 (f u).1) = 0)
    {v} (hv : taut ((h 0).phase 0 x) v < 0)
    (ht : Tendsto (fun u : Knob => (Real.sqrt u)⁻¹ • (f u - (h 0).phase 0 x))
      (𝓝[>] 0) (𝓝 v)) :
    ∃ c > 0, Tendsto (fun u : Knob =>
      ((h 0).r 0 x - (h u).r 0 x) / Real.sqrt u) (𝓝[>] 0) (𝓝 c) := by
  let p := (h 0).pt 0 x
  let y u := tx 0 (f u).1
  let w := tx 0 v.1
  have ty : Tendsto (fun u : Knob => (Real.sqrt u)⁻¹ • (y u - p)) (𝓝[>] 0) (𝓝 w) := by
    refine (((txCLE 3).continuous.tendsto (0,v.1)).comp
      (tendsto_const_nhds.prodMk_nhds ht.fst_nhds)).congr (fun u => ?_)
    rw [show y u - p = _ from (tx_sub ..).symm, ← tx_smul, sub_self,mul_zero]
    rfl

  have sq : Tendsto (fun u : Knob => Real.sqrt u) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (continuous_subtype_val.sqrt.continuousWithinAt
      (x:=(0:Knob)) (s:=Ioi 0)).tendsto
  have ly : Tendsto y (𝓝[>] 0) (𝓝 p) := by
    have k := (sq.smul ty).add_const p
    rw [zero_smul,zero_add] at k
    refine k.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [smul_inv_smul₀ (Real.sqrt_pos.mpr hu).ne', sub_add_cancel]
  have ne : sp p ≠ 0 := by
    unfold p; rw [Geometry.Sheet.sp_pt]; exact face.phase_ne _ _
  have b : RadGraph.base p = (0,x) := by
    simp [RadGraph.base,p,face.angle_phase,angle_eq hx]
  have tg : TendsCAt 1 (𝓝[>] 0) (fun u => (h u).gap) (h 0).gap p :=
    ((contDiffAt_rad ne).comp p contDiff_sp.contDiffAt).tendsCAt.sub
      ((RadGraph.cd_base ne).tendsCAt.andThen (b.symm ▸ hr))
  refine ⟨_, ?_, (tg.tendsto_smul_sub tendsto_const_nhds ly ty).neg.congr' ?_⟩
  · apply neg_pos.mpr
    refine neg_of_mul_neg_right ?_ (face.face 0 x).le
    rw [← face.conormal]
    simpa [w,Geometry.Sheet.cov,Bichar.cov,wav,taut,dotProduct,Fin.sum_univ_succ] using hv
  · filter_upwards [hf] with u hu
    rw [show (h u).gap (y u) = _ from hu, zero_sub, smul_neg, neg_neg,
      Geometry.Sheet.gap,RadGraph.gap,b]
    unfold p
    rw [Geometry.Sheet.sp_pt,face.rad_phase,smul_eq_mul, ← div_eq_inv_mul]
    rfl

end

/-! ## Reading strict rate margins in radial normalization -/

section
open Geometry (Sheet)
open Bichar

variable {h : Sheet} {g : Met} {P : ℝ}

private lemma facing_bounds (v : h.Front g) (hp : h.Periodic g P) :
    ∃ a > 0, ∃ b > 0, ∀ s x, rad x = 1 → h.facing s x ∈ Icc a b := by
  let f (q : Q) := h.facing q.1 q.2
  have cf : ContinuousOn f (Aj.cycle P) := by
    intro q hq
    have ca := (Aj.cd_proj (m:=1) hq.2).snd.continuousAt
    have cb := (v.reg q.1 hq.2).snd.continuousAt
    have con : Continuous (fun z : Ang × Ang => z.1 ⬝ᵥ z.2) := by
      unfold dotProduct; fun_prop
    exact (con.continuousAt.comp (cb.prodMk ca)).continuousWithinAt
  obtain ⟨a,ha,lo⟩ := (Aj.compact_cycle P).exists_forall_le' cf (fun q _ => v.face ..)
  obtain ⟨b,hi⟩ := (Aj.compact_cycle P).bddAbove_image cf
  refine ⟨a,ha,max a b,ha.trans_le (le_max_left ..),?_⟩
  have fp : Function.Periodic f (P,0) := by
    rintro ⟨s,x⟩
    rw [Prod.mk_add_mk,add_zero]
    exact congrArg (fun h : Sheet => h.facing s x) hp.sheet
  exact fun s x hx => Aj.cycle_all (M:=fun q => f q ∈ Icc a _) hp.pos
    (fun q => congrArg (fun y => y ∈ Icc a _) (fp q)) (fun q hq => ⟨lo q hq,(hi ⟨q,hq,rfl⟩).trans (le_max_right ..)⟩)
    (s,x) hx

lemma strict_gain [Sheet.BridgeAPI] (v : h.Front g) (hp : h.Periodic g P)
    {J : ℕ} (strict : h.Strict g 1 J) (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, ∀ s t x, T ≤ t - s → rad x = 1 →
      ∀ j ≤ J, gain (h.B g) (h.exponent g) s t x * ‖NS.jacStep (h.B g) t s x‖ ^ j < ε := by
  obtain ⟨a,ha,b,hb,bd⟩ := facing_bounds v hp
  have e (j : Fin (J+1)) := strict j (by omega) (ε*a/2/b) (by positivity)
  choose L e using e
  refine ⟨Finset.univ.sup' Finset.univ_nonempty L, fun s t x ht hx j hj => ?_⟩
  let y := (odeC (h.B g)).flow t x s
  have hy : rad y = 1 := v.field.rad_flow trivial trivial hx
  have step (u) : h.step g s y u = (odeC (h.B g)).flow t x u := by
    rw [v.step_flow,angle_eq hy]
    exact v.field.flow_flow trivial trivial trivial hx
  have fin : h.step g s y t = x := by
    rw [v.step_flow, angle_eq hy]
    exact v.field.flow_back trivial trivial hx
  have r := v.rate s y t
  rw [fin] at r
  simp_rw [step] at r
  have d := e ⟨j,by omega⟩ s y t hy
    (by rw [one_mul]; exact (Finset.le_sup' L (Finset.mem_univ _)).trans ht)
  simp only [Pi.mul_apply, Pi.pow_apply, Sheet.a,fin,Sheet.b,v.step_jac _ _ _ hx] at d

  apply (mul_lt_mul_iff_of_pos_right (v.face t x)).mp
  rw [gain,mul_right_comm,r,mul_right_comm]
  calc
    _ ≤ (ε*a/2/b) * b := mul_le_mul d (bd s y hy).2 (v.face s y).le (by positivity)
    _ < ε*a := by rw [div_mul_cancel₀ _ hb.ne']; exact half_lt_self (mul_pos he ha)
    _ ≤ _ := mul_le_mul_of_nonneg_left (bd t x hx).1 he.le

end

/-! ## The Lyric path -/

section
open scoped Ultra.UPar

open Setup Bichar Ultra
open Geometry (EdgeLimit EdgeTransfer HasEdge StrictEdge Healthy Sheet)

lemma margins [Setup] [Target] [SetupBasic] :
    vesselOrder + 10 ≤ θ.G ∧ θ.G + 5 ≤ θ.M := by
  obtain ⟨gw, mg⟩ : θ.W < θ.G ∧ θ.G + 5 ≤ θ.M := by
    upar at SetupBasic.valid.tower
  have h := SetupBasic.large
  unfold vesselOrder
  omega

private lemma enough [Setup] [Target] [SetupBasic] : 24 ≤ θ.G := by
  have h := margins.1
  unfold vesselOrder at h
  omega

private def region : Set (V 4) := {x | 0.112 < rad (sp x)}

private lemma region_shell : Geometry.shell rim stop ⊆ region :=
  fun _ hp => lt_of_lt_of_le (by norm_num [rim]) hp.1

section

variable [Setup] [Lyric] [LyricBasic]

private lemma G_zero : G 0 = ge Setup.g :=
  congrArg ge LyricBasic.zero

private lemma G_sliced (u) (q) (hq : q ∈ region) : Sliced (G u q) :=
  (LyricBasic.floor u).base.sliced_e (le_of_lt hq)

private lemma periodic (u : Knob) :
    Function.Periodic (extendE (G u)) (tx P 0) :=
  periodic_extendE fun q _ => congrFun (LyricBasic.floor u).period q

private lemma sliced (u : Knob) : ∀ q, Sliced (extendE (G u) q) :=
  sliced_extendE (fun q hq => G_sliced u q (lt_trans (by norm_num) hq.1))

variable [Target] [SetupBasic]

private lemma G_tends (u : Knob) (q) :
    TendsCAt (θ.G+5 : ℕ) (𝓝 u) G (G u) q :=
  ((tendsCOn_back (le_top_nat _) (LyricBasic.cont u) .e q trivial).reindex
    continuous_subtype_val.continuousAt).of_le (by exact_mod_cast margins.2)

lemma edge_lim (u : Knob) :
    EdgeLimit (𝓝 u) G (G u) P rim stop θ.G := by
  have setup (x) : Geometry.EdgeSetup (G x) P rim stop θ.G :=
    ⟨SetupBasic.P_pos, (LyricBasic.floor x).period, by norm_num [rim],
      (LyricBasic.floor x).setup SetupBasic.proper,
      enough, fun q _ => (G_tends x q).contDiffAt⟩
  exact ⟨setup u, .of_forall setup, region,
    isOpen_lt continuous_const (continuous_rad.comp continuous_sp),
    region_shell, fun q _ => G_tends u q, G_sliced u, .of_forall G_sliced⟩

lemma tend_ext (u : Knob) (q) :
    TendsCAt (vesselOrder+10 : ℕ) (𝓝 u) (fun x => extendE (G x)) (extendE (G u)) q :=
  tendsCAt_extendE (le_top_nat _) (fun r _ =>
    (G_tends u r).of_le (by have := margins.1; norm_cast; omega)) _

/-- A drive solver just on this path suffices. Only the call to this lemma
in `connection` assumes a pin (to apply the pin solver via Drive.OK). -/
theorem connection_of_solve [RoundCase] [SpeedAPI] [BaseStation] [ECore] [PlacementBasic]
    (period : Function.Periodic (H 0).extGraph.r (P,0))
    (s : Pins) (solve : ∃ pace : Knob → ℝ, (∀ x, 0 < pace x) ∧
      ∀ r : Run, r.OK s.drive pace → ∃ F, r.Solution s.drive F) : API := by
  apply Rig.api (s:=s)
  have k := margins.1
  exact {
    pos := SetupBasic.P_pos
    sheet := period
    solve := solve
    tends := fun u q => (G_tends u q).of_le (by norm_cast; omega)
    zero := LyricBasic.zero
    one := congrArg Cal.Root.g (LyricBasic.right le_rfl)
    fits := fun t x hx => by
      rw [PlacementBasic.edge RoundCase.branch t x hx, ← G_zero]
      exact (Sheet.ext_radius (q:=(t,x)) hx).symm
  }

end

/-! ## Pinned case -/

attribute [local instance] LyricOK.basic SetupOK.basic Placement.basic

private lemma zone [Target] [Setup] [SetupOK] : Geometry.PinZone rim stop z.K :=
  ⟨SetupOK.proper.compact, fun _ hp => SetupOK.proper.subset hp⟩

private lemma incl_tends : Tendsto ((↑) : Knob → ℝ) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨continuous_subtype_val.continuousWithinAt, self_mem_nhdsWithin⟩

variable [Setup] [Lyric] [LyricOK]

private lemma strictEdge [RoundCase] {u : Knob} (hu : 0 < u) :
    StrictEdge (G u) rim stop θ.G :=
  (LyricOK.handle hu).edge RoundCase.branch

variable [Target] [SetupOK]

private lemma slow_ext (q) :
    TendsCAt (3:ℕ) (𝓝[>] 0)
      (fun x : Knob => (Real.sqrt x)⁻¹ • (extendE (G x) - extendE (G 0))) 0 q := by
  have hs : Tendsto (fun x : Knob => Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (incl_tends.mono_right nhdsWithin_le_nhds).sqrt
  refine err_extend (tendsto_nhdsWithin_iff.mpr
    ⟨hs, eventually_mem_nhdsWithin.mono fun _ => Real.sqrt_pos.mpr⟩)
    (fun r => (G_tends 0 r).contDiffAt.tendsCAt.of_le (by norm_cast; omega)) ?_ q
  intro r
  have h := (tendsCOn_back (le_top_nat _) LyricOK.secant .e r trivial).reindex incl_tends
  refine (((tendsCAt_const hs).smul h).of_le ?_).congr ?_
    (.of_forall (by simp))
  · unfold Cal.Zone.U
    have := margins.2
    exact_mod_cast show 3 ≤ 100 * θ.M by omega
  · filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with x hx
    have xp : 0 < (x.1:ℝ) := hx
    rw [back_smul,back_sub, Pi.smul_apply,smul_smul,G_zero,
      show Real.sqrt x.1 * (x.1:ℝ)⁻¹ = _ from ?_]
    · rfl
    · have := Real.sqrt_pos.mpr xp
      field_simp; exact Real.sq_sqrt xp.le

private lemma plus_near (x : Hy Knob) (hx : Near (𝓝[>] 0) x) :
    ∃ U, Pin.cage z.K ⊆ U ∧
      Plus uf (fun [_i : UIdx] => G x) (fun _ => Corr.unit) (G 0) U := by
  obtain ⟨U,op,sub,h,hs,hs'⟩ := (edge_lim 0).strong
  have h₂ := h.of_le (show 2 ≤ _ by norm_cast; omega)
  refine ⟨U,zone.sub.trans sub, Plus.reindex
    (plus_of_tends (baseLimit_of_sliced op h₂ hs ?_) h₂)
    (hx.mono_right nhdsWithin_le_nhds)⟩
  intro q hq
  filter_upwards [tendsto_fst.eventually hs', tendsto_snd.eventually (op.eventually_mem hq)]
    with y hy hqy using hy _ hqy

variable [RoundCase]

private lemma healthy : Healthy (G 0) P rim stop false θ.G z.K := by
  rw [G_zero, ← RoundCase.branch]
  exact SetupOK.stage.healthy

private lemma has (u : Knob) : HasEdge (G u) rim stop θ.G := by
  rcases (show 0 ≤ u from u.2.1).eq_or_lt with rfl|hu
  · rw [G_zero]
    exact SetupOK.north RoundCase.branch
  exact (strictEdge hu).toHasEdge

variable [EdgeTransfer]

private lemma r_tends (u : Knob) :
    TendsCOn θ.G (𝓝 u) (fun x => (H x).radGraph.r) (H u).radGraph.r shell := by
  suffices h : Geometry.EdgeConvergence (𝓝 u) G (G u) rim stop θ.G from
    fun q hq => (h q hq).fst
  rcases (show 0 ≤ u from u.2.1).eq_or_lt with rfl|hu
  · obtain ⟨e,d,he⟩ := LyricOK.onset
    have h : Pin.Up (G 0) P z.K e := G_zero.symm ▸ he.tangent.toUp
    refine (edge_lim 0).stability.converges zone healthy h ?_
    filter_upwards [eventually_nhdsWithin_iff.mp (incl_tends.eventually he.near)] with x hx
    rcases (show 0 ≤ x from x.2.1).eq_or_lt with rfl|xp
    · exact ⟨_,h⟩
    obtain ⟨-,-,_,b⟩ := hx xp
    exact ⟨_,b.split.toUp⟩
  exact ((edge_lim u).stability.strict (strictEdge hu)).2

private lemma splitting [Pin.SignAPI] {x : Ang} (hx : rad x = 1)
    {d} (he : Onset ((H 0).phase 0 x) d) :
    ∃ c > 0, Tendsto (fun u : Knob =>
      ((H 0).r 0 x - (H u).r 0 x) / Real.sqrt u) (𝓝[>] 0) (𝓝 c) := by
  -- Select the split phase on the edge.
  let R (u : Knob) (e : Phase) :=
    Pin.Split (G u) P z.K e ∧ (H u).gap (tx 0 e.1) = 0
  let f u := Classical.epsilon (R u)
  have hf : ∀ᶠ u in 𝓝[>] 0, R u (f u) := by
    filter_upwards [incl_tends.eventually he.near] with u hu
    obtain ⟨s,-,e,b⟩ := hu
    obtain ⟨src,_,-,rfl⟩ := (s.healthy.north e b.split.toUp RoundCase.branch).north
    exact Classical.epsilon_spec ⟨_,b.split,(has u).toValid.gap_pt 0 (src 0)⟩

  obtain ⟨a,ap,ha⟩ := he.rate
  obtain ⟨w,hw⟩ := he.state
  obtain ⟨v,hv,ht⟩ := path_offset (ge:=G)
    (fun u => (LyricOK.floor u).pin_setup SetupOK.proper)
    (G_zero.symm ▸ he.tangent) (G_zero.symm ▸ he.centered)
    plus_near (hf.mono fun _ => And.left) ap (ha.comp incl_tends) (hw.comp incl_tends)
  refine split_of_phase ⟨(has 0).toValid, (has 0).face⟩ hx ?_ (hf.mono fun _ => And.right) hv ht
  exact ((r_tends 0 (0,x) hx).reindex (tendsto_id.mono_left nhdsWithin_le_nhds)).of_le
    (by have := enough; norm_cast; omega)

/-- Putting together the pinned drive, solving and deriving tracking. -/
theorem connection [Pin.SignAPI] [Pin.CongrAPI] [Cal.OverlayAPI]
    [Sheet.RayAPI] [Sheet.BridgeAPI] [Solver] [SpeedAPI]
    [BaseStation] [ECore] [Placement] : API := by
  have overlay (u) : Cal.OnOverlay (H u) (G u) P :=
    ((LyricOK.floor u).overlay SetupOK.proper).onEdge (has u).toEdge
  have front (u) : (H u).Front (extendE (G u)) :=
    ⟨(overlay u).edge.toValid,(overlay u).edge.face⟩
  have k := margins.1
  have jle : vesselOrder + 4 ≤ θ.G + 5 := by omega

  -- Align the lifted sheet with the source.
  obtain ⟨e,d,he⟩ := LyricOK.onset
  have tg : Pin.Tangency (G 0) P z.K e := G_zero.symm ▸ he.tangent
  have tang : Pin.Tangency (extendE (G 0)) P z.K e := by
    refine tg.congr fun q hq => ?_
    have hr := zone.sub hq
    exact (extendE_germ
      (Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) hr)).mono
        fun _ h => (h _).symm
  obtain ⟨src,sink,n,rfl⟩ := (healthy.north _ tg.toUp rfl).north
  have hx := n.sourcePole.orbit.rad 0
  obtain ⟨c,hc,split⟩ := splitting hx he
  have north := (overlay 0).north n
  obtain ⟨pa,pb⟩ := north.toNS.periodic (front 0).toValid (overlay 0).periodic abs_one
  have flow : (H 0).PinFlow (extendE (G 0)) P src sink (vesselOrder + 4) :=
    ⟨north.toNS,pa,pb, fun i hi => north.decay i (hi.trans jle)⟩

  -- Pin and drive.
  let s : Pins :=
    ⟨src 0, sink 0, ((H 0).scene (extendE (G 0)) P src sink).χ, c⟩
  have ord : 2 ≤ vesselOrder := by unfold vesselOrder; omega
  apply connection_of_solve (overlay 0).periodic.ext_period s
  refine Solver.solve s.drive {
    order := ord
    pin := ((front 0).scene_local (overlay 0).periodic (by omega)
      ((has 0).high.of_le (by exact_mod_cast k))
      (contDiff_iff_contDiffAt.mpr fun q => (tend_ext 0 q).contDiffAt)
      (sliced 0) (has 0).bounds flow tang).1
    metric := periodic
    sliced := sliced
    sheet u := (overlay u).periodic.ext_period
    range u := fun q hq => by
      change (H u).extGraph.r q ∈ _
      rw [Sheet.ext_radius hq]
      exact (overlay u).bounds ..
    g_tends := tend_ext
    r_tends u q := ((Sheet.tends_ext (le_top_nat _) (r_tends u)) q trivial).of_le
      (by exact_mod_cast k)
    null u := (front u).null
    c_pos := hc
    split := split.congr fun _ => by
      simp only [Pins.drive,s, Sheet.ext_radius (q:=(0,src 0)) hx]
    slow := slow_ext
    strict := ?_
  }
  intro u hu ε hε
  obtain ⟨T,k⟩ := strict_gain (front u) (overlay u).periodic
    ((overlay u).strict (strictEdge hu).strict) ε hε
  exact ⟨T, fun s t x ht hx j hj => k s t x ht hx j (hj.trans jle)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Track.connection

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track
