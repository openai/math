module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Descend
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra
import all OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
import OAI.Analysis.Harmonic.SolidHarmonic.Sampling

/-! # Descending device playback

Once we have a lift of our request, apply an ordinary
synthesis device at suitable budgets and read off the
Colombeau motion and harmonic command.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.AsymptoticSynthesis

open Analysis.AsymptoticField Set Function
open Real (exp)
open scoped FastCol FastVector Matrix Matrix.Norms.Elementwise
open scoped FastVJet

/-! ## Extracting polynomial commands by finitely many observations

We'll want the sharp synthesis to output coefficients (a harmonic jet).
Once the velocity projects, we can read those coefficients off by a fixed
stencil, a linear combination (with matrix coefficients in coordinates) of
samples in the unit ball. Indeed, on the working ball we have the projection of
a harmonic gradient with cubic potential (`IsHarGrad3`).
This automatically gives NI, sharp bounds, and affine bounds for commands too.
-/

section
open Filter
open scoped Topology

private abbrev UnitPoint := Metric.ball (0 : R3) 1

private theorem unit_inj [HarmTheory] (j : VJet 2)
    (h : ∀ x : UnitPoint, j.eval x = 0) : j = 0 := by
  have he : j.eval =ᶠ[𝓝 0] (0 : VJet 2).eval := by
    filter_upwards [Metric.ball_mem_nhds (0 : R3) one_pos] with x hx
    exact (h ⟨x, hx⟩).trans (map_zero (VJet.evalL x)).symm
  have ht : VJet.taylor 2 j.eval 0 = VJet.taylor 2 (0 : VJet 2).eval 0 :=
    funext fun i => congrArg (Solid.fromVelocity i) (he.iteratedFDeriv ℝ i).self_of_nhds
  simpa [VJet.taylor_eval] using ht

theorem harm_eval [HarmTheory] {u : R3 → R3} (hu : IsHarGrad3 u) :
    ∃ j : VJet 2, j.eval = u := by
  have hp : IsPotentialOn u univ := by
    intro x _
    refine ⟨(hu.smooth.of_le (by norm_cast)).contDiffAt,
      .of_forall (congrFun hu.sol), .of_forall ?_⟩
    obtain ⟨φ, hφ, _, rfl⟩ := hu
    exact fun _ => curl_grad ((cubicSpace.smooth hφ).of_le (by norm_cast)).contDiffAt
  refine ⟨VJet.taylor 2 u 0, funext fun x => ?_⟩
  rw [VJet.eval_taylor_of_high _ hp (hu.high_deriv (by decide)), zero_add]

structure RealStencil where
  ι : Type
  [finite : Fintype ι]
  point : ι → R3
  K : (ι → R3) →L[ℝ] VJet 2
  read {r : ℝ} {v : R3 → R3} : 1 ≤ r → v ∈ PotentialSynthesis.HarmOn (Metric.ball 0 r) →
    ∀ {x}, ‖x‖ < r → v x = (K (fun a => v (point a))).eval x

attribute [instance] RealStencil.finite

theorem real_stencil_exists [HarmTheory] : Nonempty RealStencil := by
  let T (p : UnitPoint) : VJet 2 →L[ℝ] R3 := VJet.evalL p
  obtain ⟨s, K, hK⟩ := finite_tests T unit_inj
  let point (a : s) : R3 := a.val.val
  refine ⟨⟨s, point, K, ?_⟩⟩
  intro r v hr hv x hx
  obtain ⟨u, hu, he⟩ := hv
  obtain ⟨j, rfl⟩ := harm_eval hu
  have hj : (fun a => v (point a)) = (fun a : s => T a j) :=
    funext fun a => he (Metric.ball_subset_ball hr a.val.property)
  rw [hj, hK]
  exact he (by simpa using hx)

variable [Scale]

structure Stencil where
  ι : Type
  [finite : Fintype ι]
  node : ι → AsymptoticVector3
  L : (ι → AsymptoticVector3) →L[𝓡] Col (VJet 2)
  norm : ‖L‖ ≤ 1
  read {W : RepresentativeSequence ℝ} {w : RepresentativeSequence VF} {v} (yr : Represents w v)
    (yh : Ev i, 1 ≤ W i ∧ ∀ s, w i s ∈ PotentialSynthesis.HarmOn (Metric.ball 0 (W i)))
    (t : 𝓡) {y : RepresentativeSequence R3} {x} (yx : VRep y x) (yy : Ev i, ‖y i‖ < W i) :
    VJet.ceval (L (fun a => v t (node a))) x = v t x

attribute [instance] Stencil.finite

theorem stencil_exists [HarmTheory] [HarmCol] : Nonempty Stencil := by
  obtain ⟨σ⟩ := real_stencil_exists
  let s := σ.ι
  let point := σ.point
  choose node hn using fun a => VRep.of_poly (PolyGrowth.const (point a))
  let K := σ.K
  have d := cLin_const (s → E3) (Col (VJet 2)) K
  refine ⟨⟨s, node, _, d.norm, ?_⟩⟩
  intro W w v hr hh t y x hx hy
  obtain ⟨t₀, ht⟩ := exists_represents t
  let data i a := w i (t₀ i) (point a)
  have hd : Analysis.AsymptoticField.Represents data
    (fun a => CEu.ofVc (v t (node a))) := fun a => hr ht (hn a)
  refine (VJet.represents_ceval (d.rep hd) hx).eq ?_
  have he : Ev i, w i (t₀ i) (y i) = (K (data i)).eval (y i) := by
    filter_upwards [hh, hy] with i hi hy
    exact σ.read hi.1 (hi.2 _) hy
  exact (hr ht hx).congr he

namespace Stencil

variable (σ : Stencil) {a : ℝ} {r : 𝓡} {m : Travel}

def command (m : Travel) (t : 𝓡) := σ.L (fun k => m.v t (σ.node k))
def piece (m : Travel) : Piece := ⟨m, σ.command m⟩

theorem reg (h : Request a r m) : Regular (σ.command m) :=
  (RegularOn.pi (fun k => h.regular_v.after (.prod .id (.const (σ.node k))))).clm σ.L

theorem quiet (h : Request a r m) {t} (ht : t ∉ Ioo (0 : 𝓡) 1) :
    σ.command m t = 0 := by
  rw [command, h.silent ht]
  exact map_zero _

theorem rate (h : Request a r m) (t) : Rate a (σ.command m) t :=
  ((JetBound.pi (Real.exp_nonneg a) (fun k => time_rate (h.rate_v (t, σ.node k)))).clm σ.L).mono
    (mul_le_of_le_one_left (Real.exp_nonneg _) σ.norm)

theorem affine {ι : Type} [Fintype ι] (w : ι → 𝓡) (f : ι → Travel) {t D}
    (hv : ∀ x, ‖∑ k, w k • (f k).v t x‖ ≤ D) :
    ‖∑ k, w k • σ.command (f k) t‖ ≤ D := by
  have hd := (norm_nonneg _).trans (hv 0)
  unfold command
  simp only [← ContinuousLinearMap.map_smul, ← map_sum]
  refine (σ.L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) σ.norm).trans ?_)
  exact (pi_norm_le_iff_of_nonneg hd).mpr fun k => by simpa using hv (σ.node k)

theorem ni {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J} (f : J → Travel)
    (hv : NearlyInternalOn (fun p : J × 𝓡 × AsymptoticVector3 => (f p.1).v p.2.1 p.2.2) (S ×ˢ univ)) :
    NearlyInternalOn (fun p : J × 𝓡 => σ.command (f p.1) p.2) (S ×ˢ univ) := by
  have hl : Regular σ.L := RegularOn.id.clm _
  refine hl.ni.after (.pi (fun k => hv.comp
    (show NearlyInternalOn (fun p : J × 𝓡 => (p.1, p.2, σ.node k)) _ from by fun_prop)
    (fun _ hp => ⟨hp.1, trivial⟩)))

end Stencil

end

/-! ## Playback -/

open PotentialSynthesis (synthExp)

variable [Scale]

/-- Stage for synthesis in sharp scales. We set up an ordinary device
(plural: one at each representative index) with enough room and time.
The factor 270 anticipates the cost increase in the lifting step.
`2 * R` support, `U` workspace, `N` interior cost, `H` time cost. -/
structure Stage (a h : ℝ) (r W : 𝓡) where
  R : RepresentativeSequence ℝ
  U : RepresentativeSequence ℝ
  N : RepresentativeSequence ℝ
  H : RepresentativeSequence ℝ
  d : RepresentativeSequence PotentialSynthesis.Device
  nonneg : 0 ≤ a
  budget : a ≤ h
  one_le : 1 ≤ r
  workspace : r ≤ W
  represents_r : Analysis.AsymptoticField.Represents R r
  represents_u : Analysis.AsymptoticField.Represents U (3 * W)
  u_min : Ev i, 1 ≤ U i
  n_min : Ev i, 1 ≤ N i
  h_min : Ev i, scalePower h i ≤ H i
  growN : N ≼ scalePower (270 * a)
  growH : H ≼ scalePower (270 * h)
  loss : (fun i => (d i).L) ≼ 1
  rapid : Rapid (fun i => (d i).ε)
  good : Ev i, (d i).Good synthExp (2 * R i) (U i) (N i) (H i)

theorem twist_represents {K y k x} (hk : Analysis.AsymptoticField.Represents K k) (hx : VRep y x) :
    VRep (fun i => PotentialSynthesis.twist (K i) (y i)) (twist k x) := by
  have ht := hk.mul hx.norm_sq
  simp only [VRep, PotentialSynthesis.twist, ISynth.turn_z, twist]
  intro j
  fin_cases j
  · exact (ht.ccos.mul (hx 0)).sub (ht.csin.mul (hx 1))
  · exact (ht.csin.mul (hx 0)).add (ht.ccos.mul (hx 1))
  · exact hx 2

namespace Stage

variable {a h : ℝ} {r W : 𝓡} (s : Stage a h r W)
variable {F : RepresentativeSequence Motion} {m p : Travel}

private theorem growth_max {x y z : RepresentativeSequence ℝ} (hx : x ≼ z) (hy : y ≼ z) :
    (fun i => max (x i) (y i)) ≼ z := by
  rcases holds_or.mp (holds_of_all fun i => le_total (x i) (y i)) with h | h
  · exact hy.congr (h.mono fun _ hi => (max_eq_right hi).symm)
  · exact hx.congr (h.mono fun _ hi => (max_eq_left hi).symm)

/-- Plug in the ordinary synthesis theorem. Keep `R U N` explicit;
this is convenient when they are already set by real applications. -/
theorem setup (syn : PotentialSynthesis.Synthesis synthExp) (ha : 0 ≤ a) (hh : a ≤ h)
    (hr₀ : 1 ≤ r) (hw : r ≤ W) (hw' : ‖W‖ ≤ exp h)
    {R U N : RepresentativeSequence ℝ} (hr : Analysis.AsymptoticField.Represents R r)
      (hu : Analysis.AsymptoticField.Represents U (3 * W))
    (hn : Ev i, 2 * R i ≤ N i) (g : N ≼ scalePower (270 * a)) :
    ∃ s : Stage a h r W, s.R = R ∧ s.N = N ∧ s.U = U := by
  let H i := max (scalePower h i) (max (U i) (N i))
  have lo := Represents.one.lt (represents_two.mul hr) (by linarith)
  have ru := (represents_two.mul hr).lt hu (by linarith)
  have ug : U ≼ scalePower h := hu.norm_le_exp_iff.mp (by simpa [norm_mul])
  have le : h ≤ 270 * h := by linarith
  have hg : H ≼ scalePower (270 * h) := growth_max (growth_scalePower le)
    (growth_max (ug.mono_scalePower le) (g.mono_scalePower (by linarith)))
  obtain ⟨d, loss, rapid, good⟩ := syn (fun i => 2 * R i) U N H (by
    filter_upwards [lo, ru, hn] with i h₁ h₂ h₃
    exact ⟨h₁.le, h₂.le, h₃, by simp [H], by simp [H]⟩) hg.polyGrowth
  exact ⟨⟨R, U, N, H, d, ha, hh, hr₀, hw, hr, hu,
    (lo.and ru).mono (fun _ hi => hi.1.le.trans hi.2.le),
    (lo.and hn).mono (fun _ hi => hi.1.le.trans hi.2),
    holds_of_all (fun _ => le_max_left ..), g, hg, loss, rapid, good⟩,
    rfl, rfl, rfl⟩

def out (F : RepresentativeSequence Motion) :
    RepresentativeSequence Motion := fun i => (s.d i).refMotion (F i)
def wave (F : RepresentativeSequence Motion) :
    RepresentativeSequence VF := fun i => (s.d i).wave (F i)
def rate : RepresentativeSequence ℝ := fun i => (s.d i).L * s.H i ^ synthExp

abbrev Ready (m : Travel) (F : RepresentativeSequence Motion) :=
  Request a r m ∧ Lifted s.R s.N m F

private theorem spec (hF : s.Ready m F) :
    Ev i, PotentialSynthesis.Device.Spec synthExp (2 * s.R i) (s.U i) (s.N i) (s.H i)
      (s.d i).L (s.d i).ε (F i) (s.out F i) (s.wave F i) :=
  (s.good.and hF.2.input).mono fun _ hi => hi.1.spec hi.2

theorem represents_wave (hF : s.Ready m F) (hp : Projects (s.out F) p) :
    Represents (s.wave F) p.v := by
  intro t₀ t y x ht hx
  apply (hp.v.represents ht hx).congr_rapid
  apply s.rapid.mono
  refine (s.spec hF).mono fun i hi => ?_
  rw [Pi.sub_apply, norm_sub_rev]
  exact (hi.score.error 0 (t₀ i, y i)).norm_le.trans (le_abs_self _)

include s

theorem h_nonneg : 0 ≤ h := s.nonneg.trans s.budget
private theorem w_one : 1 ≤ W := s.one_le.trans s.workspace

private theorem accuracy : Ev i, (s.H i)⁻¹ ≤ 1 ∧ (s.H i)⁻¹ ≤ scalePower (-h) i := by
  refine s.h_min.mono fun i hi => ⟨inv_le_one_of_one_le₀
    ((one_le_scalePower s.h_nonneg i).trans hi), ?_⟩
  rw [scalePower_neg, Pi.inv_apply]
  simpa using one_div_le_one_div_of_le (scalePower_pos ..) hi

private theorem projects (hF : s.Ready m F) : Projects F m :=
  hF.2.projects s.represents_r hF.1 s.growN (by have := s.nonneg; positivity)

private theorem endpoint (hF : s.Ready m F) (hp : Projects (s.out F) p) : p.f 1 = m.f 1 := by
  funext x
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  exact (hp.f.represents Represents.one hy).eq_of_eq ((s.projects hF).f.represents Represents.one hy)
    ((s.spec hF).mono fun _ hi => congrFun hi.endpoint _)

private theorem radial (hF : s.Ready m F) (hp : Projects (s.out F) p) (t x) :
    |clen (p.f t x) - clen (m.f t x)| ≤ 1 ∧
    ‖clen (p.f t x) - clen (m.f t x)‖ ≤ exp (-h) := by
  obtain ⟨u, hu⟩ := exists_represents t
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  have hr := (hp.f.represents hu hy).clen.sub
    ((s.projects hF).f.represents hu hy).clen
  constructor
  · exact hr.abs.le Represents.one (((s.spec hF).and s.accuracy).mono fun i hi =>
      (hi.1.radial (u i) (y i)).trans hi.2.1)
  · exact hr.norm_le_exp_iff.mpr (Growth.of_le_scalePower
      (((s.spec hF).and s.accuracy).mono fun i hi => (hi.1.radial (u i) (y i)).trans hi.2.2))

private theorem exterior (hF : s.Ready m F) (hp : Projects (s.out F) p) (t) :
    ∃ k, ‖k‖ ≤ 1 ∧ ∀ {x}, 8 * r ≤ clen x → clen x ≤ W →
      ‖p.f t x - twist k x‖ ≤ exp (-h) := by
  obtain ⟨u, hu⟩ := exists_represents t
  obtain ⟨K, hK⟩ := holds_exists.mp ((s.spec hF).mono fun i hi => hi.exterior (u i))
  have gk : K ≼ scalePower 0 := by
    rw [scalePower_zero]
    exact s.loss.mono (hK.mono fun _ hi => hi.1.trans (le_abs_self _))
  obtain ⟨k, hk⟩ := (poly_iff_represents (X := 𝓡)).mp gk.polyGrowth
  refine ⟨k, by simpa using hk.norm_le_exp_iff.mpr gk, ?_⟩
  intro x hx hx'
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  apply ((hp.f.represents hu hy).sub (twist_represents hk hy)).norm_le_exp_iff.mpr
  apply Growth.of_le_scalePower
  filter_upwards [hK, s.accuracy, hy.clen.lt s.represents_u (by linarith [s.w_one]),
    (represents_two.mul (represents_two.mul s.represents_r)).lt hy.clen
      (by linarith [s.one_le])] with i hi ha h₁ h₂
  simpa only [dist_eq_norm_sub] using (hi.2 _ h₂.le h₁.le).trans ha.2

private theorem grow {q : ℝ} {X : RepresentativeSequence ℝ} (hx : X ≼ scalePower (270 * q)) :
    (fun i => (s.d i).L * X i ^ synthExp) ≼ scalePower (innerCost * q) := by
  rw [show innerCost * q = 0 + (270 * q) * synthExp by unfold innerCost; ring]
  exact (show _ ≼ scalePower 0 by rw [scalePower_zero]; exact s.loss).mul_scalePower
    (hx.pow_scalePower synthExp)

theorem rate_growth : s.rate ≼ scalePower (innerCost * h) := s.grow s.growH

omit s [Scale] in
theorem base_le {q : ℝ} (hq : 0 ≤ q) : innerCost * q ≤ cost * q :=
  mul_le_mul_of_nonneg_right (by unfold cost; linarith [innerCost_ge]) hq

private theorem spatial (hF : s.Ready m F) (hp : Projects (s.out F) p)
    {q} (hq : a ≤ q) (t) {x : AsymptoticVector3} (hx : ‖x‖ ≤ exp q) :
    Rate (cost * q) (p.f t) x ∧ Rate (cost * q) (p.b t) x := by
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  obtain ⟨u, hu⟩ := exists_represents t
  have hq' := s.nonneg.trans hq
  let X i := max (s.N i) ‖y i‖
  have hg : X ≼ scalePower (270 * q) := growth_max (s.growN.mono_scalePower (by linarith))
    ((hy.norm_le_exp_iff.mp hx).mag.mono_scalePower (by linarith))
  let P i := (s.d i).L * X i ^ synthExp
  have hg' : P ≼ scalePower (cost * q) := (s.grow hg).mono_scalePower (base_le hq')
  have hq'' : q ≤ cost * q := le_mul_of_one_le_left hq' cost_ge
  have hb : Ev i, 0 < P i ∧
      PotentialSynthesis.SpatialBound (s.out F i) (Metric.closedBall 0 (X i)) (P i) ∧
      y i ∈ Metric.closedBall 0 (X i) := by
    filter_upwards [s.spec hF, s.good, s.n_min] with i hi hd hn
    have hX : s.N i ≤ X i := by simp [X]
    exact ⟨mul_pos (lt_of_lt_of_le zero_lt_one hd.one_le) (pow_pos (by linarith) _),
      hi.local_bound _ hX, by simp [X]⟩
  have hx' := hx.trans (Real.exp_le_exp.mpr hq'')
  exact ⟨local_rate hp.f hg' (hq'.trans hq'') hx' hu hy
      (hb.mono fun _ hi => ⟨hi.1, fun k => hi.2.1.fwd _ k _ hi.2.2⟩),
    local_rate hp.b hg' (hq'.trans hq'') hx' hu hy
      (hb.mono fun _ hi => ⟨hi.1, fun k => hi.2.1.bwd _ k _ hi.2.2⟩)⟩

/-- Synthesize a single request given its lift: the matched velocity identifies
the input projection; the reference descends too; upgrade to all the promises
of `Success`, including the local (space only) bounds. The device's actual
command velocity represents the projection of the reference velocity
(`represents_wave`, by rapid agreement); that's how we read the command
coefficients at the end. -/
theorem play (σ : Stencil) (hF : s.Ready m F) :
    ∃ p, Projects (s.out F) p ∧ Success cost a h r W m (σ.piece p) := by
  have hr : Analysis.AsymptoticField.Represents (fun i => 8 * s.U i) (8 * (3 * W)) :=
    (show Analysis.AsymptoticField.Represents _
      (8 : 𝓡) by simpa using Represents.natCast (𝕜 := ℝ) 8).mul s.represents_u
  have hlt : 8 * (3 * W) < 32 * W := by linarith [s.w_one]
  have hb := mul_nonneg (zero_le_one.trans innerCost_ge) s.h_nonneg
  have hs := s.spec hF
  obtain ⟨p, hp, hm, hf, hg⟩ := descend (G := s.out F) s.rate_growth hb
    (b := cost * h) (by rw [cost, mul_assoc]) hr hlt.le
    (hs.mono fun _ hi => ⟨hi.move, hi.supp, hi.bound⟩)
  have hmove := hs.mono fun _ hi => hi.move
  refine ⟨p, hp, {
    toRequest := hm
    endpoint := s.endpoint hF hp
    det := hp.det
    support := fun t _ hx =>
      (hp.support hr (hs.mono fun _ hi => hi.supp) t (hlt.trans_le hx)).1
    before := fun ht => (hp.before hmove ht).1
    after := fun ht => (hp.after hmove ht).1
    wave := ?_
    regular_cmd := σ.reg hm
    quiet := σ.quiet hm
    rate_cmd := σ.rate hm
    joint_f := hf
    joint_b := hg
    space_f := fun hq t _ hx => (s.spatial hF hp hq t hx).1
    space_b := fun hq t _ hx => (s.spatial hF hp hq t hx).2
    radial := fun t x => (s.radial hF hp t x).1
    radial_sharp := fun t x => (s.radial hF hp t x).2
    exterior := s.exterior hF hp
  }⟩
  intro t x hx
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  exact σ.read (s.represents_wave hF hp)
    (s.u_min.and (hs.mono fun _ hi t => PotentialSynthesis.BasicOn_subset_HarmOn _
      (hi.score.allowed t))) t hy
    (hy.clen.lt s.represents_u (by linarith [s.w_one]))

end Stage

end VorticityPreparation.AsymptoticSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
