module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff

/-!
# Verification of a linear radial solution

Bring in the Vlasov moment as a fixed angular integral, completing
the cell coefficients. They are smooth through both horizons.
The Pipe moment uses *signed* radius on the live band; we identify
it with the ordinary moment by reflection and transport comparison.

On an open radial interval, suppose:

* an ordinary spacetime seed trial, single mode, metric seen on panel;
* radial equations (Run) with compatible launch;
* empty initial data somewhere in the interval.

Then the Cartesian linearized residual vanishes throughout that
interval. This is `Playback`. All equations here are linear, on the
two sheets of a mode.

We also pay off the layer estimates from `Cell`: the same comparison
with spacetime fields, but repeating a sheet, gives full balance and
hence the estimates (`Tender`, `BaseShot.allowance`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Matrix MeasureTheory Cyl Render Half
open scoped Real PipeFast RowFast

variable {n k m : ℕ} {S : Stage} {d : Half} {w y z : ℝ} {r : ℝ × ℝ}
section
variable {F : ℝ → Stage} {p : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Half

variable (d : Half) (S : Stage)

def wt (r : ℝ × ℝ) (g : SO) :=
  rad (d.point S r.1 g) ^ 2 * rad (d.mom S r g) ^ 4

def area (y : ℝ) := ((d.model S).a (0,y))⁻¹

def blade (r : ℝ × ℝ) (θ : ℝ) :=
  let v := arcCov (d.q S r.1) (polarW θ r.2)
  vecMulVec v v

@[no_expose] def sector (r : ℝ × ℝ) (g : SO) (i : Fin 2) (θ : ℝ) :
    Fv m →L[ℝ] M :=
  let h := g * SO.phase θ
  (((d.wt S r h)⁻¹ • ((FG m).val h).comp (ContinuousLinearMap.proj i))).smulRight
    (d.blade S r θ)

lemma sector_apply (r g i θ) (v : Fv m) :
    d.sector S r g i θ v =
      let h := g * SO.phase θ
      ((d.wt S r h)⁻¹ * (FG m).dval h v i) • d.blade S r θ := by rfl

def disk (r : ℝ × ℝ) (g : SO) (i : Fin 2) : Fv m →L[ℝ] M :=
  ∫ θ in Icc (-π) π, d.sector S r g i θ

@[no_expose] def kernel (r : ℝ × ℝ) (g : SO) : Fv m →L[ℝ] Duo M :=
  ContinuousLinearMap.pi fun i =>
    d.area S r.1 • d.twice S r • d.disk S r g i

lemma kernel_apply (r g) (v : Fv m) (i) :
    d.kernel S r g v i = d.area S r.1 • d.twice S r • d.disk S r g i v := by rfl

lemma kernel_zero {r} (hz : d.twice S r = 0) (g) : d.kernel (m := m) S r g = 0 :=
  ContinuousLinearMap.ext fun _ => funext fun _ => by
    rw [kernel_apply,hz,zero_smul,smul_zero]; rfl

@[no_expose] def localK (w y : ℝ) (g : SO) : Mv m →L[ℝ] Duo M :=
  let x := d.point S y g
  ContinuousLinearMap.pi fun i =>
    (pullMap (d.frame S y g)).comp ((localStress S x).comp (d.packet S w i x))

lemma localK_apply (w y g) (v : Mv m) (i) :
    d.localK S w y g v i =
    pull (localStress S (d.point S y g) (d.packet S w i (d.point S y g) v)) (d.frame S y g) := by
  rfl

def cell (m : ℕ) (w : ℝ) : Cell m where
  toModel := d.model S
  localK := d.localK S w
  kernel := d.kernel S
  stim := d.stim S w
  adv := d.adv S w 1

abbrev pipe (m : ℕ) (w : ℝ) := (d.cell S m w).pipe w

end Half

lemma BaseShot.wt_ne (b : BaseShot n S) (hy : r.1 ∈ d.span S) (g) : d.wt S r g ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (rad_eq_zero.not.mpr (d.nonzero _ _ _)))
    (pow_ne_zero _ (rad_eq_zero.not.mpr (b.mom_ne hy g)))

lemma cd_polarW {l : ℕ∞ω} {θ Z : P → ℝ} {v : P} (h : ContDiffAt ℝ l θ v)
    (hz : ContDiffAt ℝ l Z v) :
    ContDiffAt ℝ l (fun v => polarW (θ v) (Z v)) v := by
  apply contDiffAt_pi.mpr
  intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simp_rw [polarW_zero_slot]
    exact h.cos.mul hz
  · simp_rw [polarW_one_slot]
    exact h.sin.mul hz

namespace Selection
open SmoothBranching.Extensions

variable {A : P → ℝ} {R : P → ℝ × ℝ} {G : P → SO} {v : P}
  (s : Selection k d F A R G v) (h : Family n F)
include s

lemma fst (θ : ℝ) :
    Selection k d F (A ∘ Prod.fst) (R ∘ Prod.fst) (G ∘ Prod.fst) (v,θ) :=
  ⟨s.mem,cda s.a contDiffAt_fst rfl,cda s.r contDiffAt_fst rfl,cda s.g contDiffAt_fst rfl⟩

include h
variable (hk : (k:ℕ∞ω) ≤ n)
include hk

lemma area : ContDiffAt ℝ k (fun v => d.area (F (A v)) (R v).1) v := by
  have hb := ((h.model s.mem).of_le (hk.trans (by simp))).comp s.a
  exact (hb.cd_a (t := fun v => (0,(R v).1)) (contDiffAt_const.prodMk s.r.fst)).inv
    ((h.base _).view s.mem 0 1).pos.ne'

lemma wt : ContDiffAt ℝ k (fun v => d.wt (F (A v)) (R v) (G v)) v := by
  have x := cda (contDiffAt_rad (d.nonzero _ _ _)) (s.point h hk) rfl
  have z := cda (contDiffAt_rad ((h.base _).mom_ne (r := R v) s.mem _)) (s.mom h hk) rfl
  exact (x.pow _).mul (z.pow _)

lemma sector {θ : P → ℝ} (hθ : ContDiffAt ℝ k θ v) (i) :
    ContDiffAt ℝ k
      (fun v => d.sector (m := m) (F (A v)) (R v) (G v) i (θ v)) v := by
  refine cd_clm fun x => ?_
  simp_rw [sector_apply]
  have g : Selection k d F A R (fun v => G v * SO.phase (θ v)) v :=
    ⟨s.mem,s.a,s.r,s.g.matrix_mul (SO.contDiff_phase.contDiffAt.comp _ hθ)⟩
  have a := cd_arcCov (s.q h hk) (cd_polarW hθ s.r.snd)
  have w := (g.wt h hk).inv ((h.base _).wt_ne s.mem _)
  have q := (FG m).cd_val (g := fun v => G v * SO.phase (θ v)) g.g
  exact (w.mul (q.clm_apply (contDiffAt_const (c := x i)))).smul (Gas.cd_vecMulVec a a)

lemma disk (i) :
    ContDiffAt ℝ k (fun v => d.disk (m := m) (F (A v)) (R v) (G v) i) v :=
  contDiffAt_setIntegral_compact isCompact_Icc
    (fun θ _ => (s.fst θ).sector h hk contDiffAt_snd i) (by simp)

lemma kernel : ContDiffAt ℝ k (fun v => d.kernel (m := m) (F (A v)) (R v) (G v)) v := by
  refine cd_clm fun x => contDiffAt_pi.mpr fun i => ?_
  simp_rw [kernel_apply]
  exact (s.area h hk).smul ((s.twice h hk).smul ((s.disk h hk i).clm_apply contDiffAt_const))

omit hk in
lemma localK [VaryAPI] (hn : 100+k ≤ n) (w) :
    ContDiffAt ℝ k
      (fun v => d.localK (m := m) (F (A v)) w (R v).1 (G v)) v := by
  have hk : (k:ℕ∞ω) ≤ n := by exact_mod_cast le_trans (Nat.le_add_left ..) hn
  refine cd_clm fun x => contDiffAt_pi.mpr fun i => ?_
  simp_rw [localK_apply]
  have cp := s.a.prodMk (s.point h hk)
  have l := cda (VaryAPI.localStress_cd hn (h.smooth (A v))
    (Eventually.of_forall h.base) ((h.base _).leased s.mem _ _)) cp rfl
  have p := cda ((h.packet (m := m) (d.mem_image _ s.mem _ _) w i).of_le
    (hk.trans (by simp))) cp rfl
  exact cd_pull (l.clm_apply (p.clm_apply contDiffAt_const)) (s.frame h hk)

end Selection

lemma Family.cell [VaryAPI] (h : Family n F) (hk : 100+k ≤ n)
    (hy : y ∈ d.span (F p)) (m w) :
    Cell.Family k (fun p => d.cell (F p) m w) p y := by
  have kn : (k:ℕ∞ω)+1+1 ≤ n := by exact_mod_cast (by omega : k+1+1 ≤ n)
  have k1 := le_trans le_self_add kn
  have k0 := le_trans le_self_add k1
  refine ⟨(h.model hy).of_le (kn.trans (by simp)),?_,?_,
    fun z => h.stim kn hy w, fun z => h.adv k1 hy w 1⟩
  · intro g
    have s : Selection k d F (fun u => u.1.1) (fun u => (u.1.2,0))
        (fun u => snap u.2) ((p,y),g.1) :=
      ⟨hy, contDiffAt_fst.fst, contDiffAt_fst.snd.prodMk contDiffAt_const,
        cda (cd_snap g) contDiffAt_snd rfl⟩
    exact s.localK h hk w
  · intro z g
    have s : Selection k d F (fun u => u.1.1) (fun u => u.1.2)
        (fun u => snap u.2) ((p,y,z),g.1) :=
      ⟨hy, contDiffAt_fst.fst, contDiffAt_fst.snd, cda (cd_snap g) contDiffAt_snd rfl⟩
    exact s.kernel h k0

lemma BaseShot.cell [VaryAPI] (b : BaseShot n S) (hk : 100+k ≤ n)
    (hy : y ∈ d.span S) (m w) :
    Cell.Good k (d.cell S m w) y :=
  (b.const.cell hk (p := 0) hy m w).good

end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## Moment identity -/

lemma polar_flip (θ z) : polarW θ (-z) = polarW (θ+π) z := by
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simp [polarW_zero_slot]
  · simp [polarW_one_slot]

lemma disk_even (K : V 2 → P) (z) :
    (∫ θ in Ioc (-π) π, K (polarW θ (-z))) = ∫ θ in Ioc (-π) π, K (polarW θ z) := by
  let f := fun θ => K (polarW θ z)
  have per : Function.Periodic f (π+π) := by
    intro θ
    rw [← add_assoc]
    dsimp [f]
    rw [← polar_flip,← polar_flip,neg_neg]
  have h : -π ≤ π := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  simp_rw [polar_flip]
  rw [← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_add_right f, neg_add_cancel]
  simpa using (per.intervalIntegral_add_eq 0 (-π))

/-- Actual angular sector, from a physical distribution. -/
def Half.actual (d : Half) (S : Stage) (y : ℝ) (g : SO) (U : Light) (z θ : ℝ) :=
  arcKernel (d.frame S y g) (d.q S y) d.sign (Gas.phys U (d.point S y g)) (polarW θ z)

lemma BaseShot.actual (b : BaseShot n S) (hy : y ∈ d.span S) (g U z θ) :
    d.actual S y g U z θ =
    let h := g * SO.phase θ
    ((d.wt S (y,z) h)⁻¹ * Function.uncurry U (d.pos S (y,z) h)) • d.blade S (y,z) θ := by
  simp only [Half.actual, arcKernel, Gas.phys, wt, pos, blade, mom, Half.frame, point,
    Panel.atFrame_phase, (b.reg hy 0 g).momentum_phase, inv_mul_eq_div,
    Function.uncurry_apply_pair]

lemma BaseShot.disk (b : BaseShot n S) (hy : r.1 ∈ d.span S) (g i) (v : Fv m) :
    d.disk S r g i v = ∫ θ in Ioc (-π) π, d.sector S r g i θ v := by
  have ct : Continuous (d.sector (m := m) S r g i) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    let s : Selection (0 : ℕ) d (fun _ => S) (fun _ => 0) (fun _ => r) (fun _ => g) θ :=
      ⟨hy,contDiffAt_const,contDiffAt_const,contDiffAt_const⟩
    exact (s.sector b.const (by simp) contDiffAt_id i).continuousAt
  rw [Half.disk, ContinuousLinearMap.integral_apply ct.integrableOn_Icc,
    integral_Icc_eq_integral_Ioc]

def Half.total (d : Half) (S : Stage) (y : ℝ) (g : SO) (U : Light) (z : ℝ) :=
  d.area S y • ∫ θ in Ioc (-π) π, d.actual S y g U z θ

lemma Half.total_even (d : Half) (S : Stage) (y g U z) :
    d.total S y g U (-z) = d.total S y g U z := by
  rw [total,total]
  simp only [actual]
  exact congrArg _ (disk_even _ z)

lemma BaseShot.tensor [PlayAPI] (b : BaseShot n S) (hy : y ∈ d.span S)
    {U : Light} (hu : Gas.IsPhase 2 1 U) (g) :
    pull (Gas.tensor (met S.g (d.point S y g)) (Gas.phys U (d.point S y g))) (d.frame S y g)
      = ∫ z in Ioi 0, z • d.total S y g U z := by
  have hx := d.nonzero S (0,y) g
  have p := (b.view hy 0 g).polar (Gas.promote_homo 2 U _)
    (fun _ hp => (cda (Gas.contDiffAt_promote hx hp (hu.contDiffAt hx))
      (contDiffAt_const.prodMk contDiffAt_id) rfl).continuousAt)
  refine p.tensor_polar'.trans ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  simp only [polarKernel, integral_smul,total]
  rw [smul_comm]; rfl

variable {H : Duo Seed} {f : ℝ × ℝ → Fv m} {t : ℝ → Tv m}

namespace Trial
variable [VaryAPI] (h : Trial n m S w H)
include h

lemma vacant (hy : y ∈ d.span S) (hz : d.twice S (y,z) = 0) (g i) :
    d.total S y g (deltaU S (H i)) z = 0 := by
  simp [total,h.base.actual hy,h.dark (r := (y,z)) hy hz]

lemma occupied (hy : y ∈ d.span S) (ht : Traced d S H f y)
    (hz : Ray.Live (d.q S y) z) (g i) :
    d.kernel S (y,z) g (f (y,z)) i = d.total S y g (deltaU S (H i)) z := by
  rw [kernel_apply,h.base.disk (r := (y,z)) hy,total, ← integral_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  rw [sector_apply,h.base.actual hy]
  dsimp only
  rw [h.luminous hy ht hz,smul_smul,mul_left_comm]

variable [PlayAPI] [Gas.CoreAPI]

theorem moment (hy : y ∈ d.span S) (ht : Traced d S H f y) (g i) :
    Ray.moment (d.q S y) (fun z => d.kernel S (y,z) g (f (y,z)) i) =
      pull (Gas.tensor (met S.g (d.point S y g)) (Gas.phys (deltaU S (H i)) (d.point S y g)))
        (d.frame S y g) := by
  rw [h.base.tensor hy (h.sol i).phase]
  exact Ray.moment_true (fun _ hz => h.occupied hy ht hz g i)
    (d.total_even S y g _)
    (fun _ _ h₁ h₂ => h.vacant hy (h.base.vacant hy h₁ h₂) g i)

end Trial

/-! ## Sources and constraints -/

variable {T : Duo Tensor}

lemma Source.less {U : Duo Tensor} (h : Source k m w S T) (g : Source k m w S U)
    (hk : 1 ≤ k) : Source k m w S (T-U) where
  cd i := (h.cd i).sub (g.cd i)
  wave := h.wave.sub g.wave
  cons i x hx := by
    rw [Pi.sub_apply,(divert_linear _).sub ((h.of_le hk).cd i) ((g.of_le hk).cd i),
      Pi.sub_apply,h.cons i x hx,g.cons i x hx,sub_self]
  poly i x hx := by
    unfold orbit
    simp only [Pi.sub_apply,painted_sub,sub_pull]
    exact (h.poly i x hx).sub (g.poly i x hx)

lemma nil_source (k m w S) : Source k m w S 0 where
  cd _ := IsCd.zero
  wave := Wave.zero
  cons i x _ := by rw [Pi.zero_apply,(divert_linear _).zero]; rfl
  poly _ _ _ := by
    unfold orbit
    simp only [painted,Pi.zero_apply,map_zero,zero_pull]
    exact IsPoly.const _

lemma Source.constraint [VaryAPI] (h : Source 1 m w S T) (b : BaseShot n S) (d : Half) :
    Constraint d S T := by
  intro y hy g i
  have reg := b.regular hy 0 g
  have hx : (d.panel S).map g (center4 (0,y)) ∈ lease := by
    rw [Panel.map_center4]
    exact b.leased hy 0 g
  exact VaryAPI.cons_pull b (h.cd i) (reg.map.of_le (by norm_cast; omega)) reg.det
    hx.1 (h.cons i _ hx)

def feedback (S : Stage) (H : Duo Seed) : Duo Tensor :=
  fun i => stressLin S.seed (H i)

lemma Trial.source [VaryAPI] [Gas.CoreAPI] (h : Trial n m S w H) :
    Source 1 m w S (feedback S H) :=
  h.seed.source h.base h.high

/-! ## Row verification -/

abbrev Half.Run (d : Half) (k : ℕ) (S : Stage) (w : ℝ) (T : Duo Tensor)
    (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y : ℝ) :=
  Cell.Run k (d.cell S m w) w (ink d S T) t f y

open Cell (value velocity acceleration)

/-- At a single radial label: agreement with the physical perturbation.
No Einstein equation assumed yet. -/
structure Echo (d : Half) (S : Stage) (w : ℝ) (H : Duo Seed)
    (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y : ℝ) : Prop
    extends Tracing d S w H t f y where
  mem : y ∈ d.span S
  traced : Traced d S H f y
  cd : ContDiffAt ℝ 2 t y
  dv_near : ∀ᶠ x in 𝓝 y, HasDerivAt (value t) (velocity t x) x

lemma Trial.cell [VaryAPI] (h : Trial n m S w H) (hy : y ∈ d.span S) :
    Cell.Good 1 (d.cell S m w) y := by
  exact_mod_cast h.base.cell (k := 1) h.high hy m w

namespace Echo

variable (e : Echo d S w H t f y)
include e

lemma value_cd : ContDiffAt ℝ 2 (value t) y := contDiffAt_const.clm_apply e.cd

lemma dd : HasDerivAt (velocity t) (acceleration t y) y :=
  have h : ContDiffAt ℝ 2 (velocity t) y := contDiffAt_const.clm_apply e.cd
  (h.differentiableAt (by norm_num)).hasDerivAt

lemma gas : (d.cell S m w).GasAt t f y := ⟨e.diff,e.sweep⟩

variable [PlayAPI] [VaryAPI] [Gas.CoreAPI] (h : Trial n m S w H)
include h

lemma ink_response (g i) :
    ink d S (feedback S H) y g i =
      Coord.linRic (d.model S).back (dress ((d.model S).decode w g i) (value t)) (Model.o y) -
        (d.cell S m w).radiation y (value t y) f g i := by
  have a := VaryAPI.physical h.base h.high100 (h.seed100.toModeSeed.src i) _
    (h.base.leased e.mem 0 g)
  have c : IsCd 2 (H i).1 := (h.seed.cd i).of_le (by norm_num)
  have k := (e.seen i).self_of_nhds.packet h.base e.mem 0 g
  rw [← h.base.linRic e.mem (e.seen i) c g, Cell.radiation_apply e.gas.ct (h.cell e.mem)]
  change _ = _ - (d.localK S w y g (value t y) i + Ray.moment (d.q S y)
    (fun z => d.kernel S (y,z) g (f (y,z)) i))
  rw [h.moment e.mem e.traced,localK_apply,ink,field,feedback,a,k,sub_pull,sub_pull,sub_sub]
  rfl

lemma rows (T : Duo Tensor) (g i) :
    let R := ink d S (feedback S H - T) y g i +
      (d.cell S m w).net w y (ink d S T y) (t y) f g i
    regrow R = (RG m).dval g (acceleration t y).1 i ∧
    tf R = d.q S y • (SG m).dval g (acceleration t y).2 i := by
  have md : Model.Good 2 (d.model S) y :=
    (h.cell e.mem).model.of_le (by norm_num)
  have a := md.split e.value_cd e.dv_near e.dd w g i
  have group (a b c d : M) : a-b-c + (c+b-d) = a-d := by abel
  dsimp only
  simp only [ink_sub,Cell.net,Pi.sub_apply,Pi.add_apply,e.ink_response h]
  rw [value,group,map_sub,map_sub]
  exact ⟨sub_eq_iff_eq_add'.mpr a.1,sub_eq_iff_eq_add'.mpr a.2⟩

lemma picked (r : d.Run k S w T t f y) (hk : 0 < k) :
    pick m (ink d S (feedback S H - T) y) = 0 := by
  refine add_eq_right.mp (Eq.trans ?_ (r.pick_net (h.cell e.mem) hk).symm)
  rw [← map_add]
  have a := e.rows h T
  refine Prod.ext ?_ ?_
  · rw [pick_fst]
    simp only [Pi.add_apply,(a _ _).1]
    exact (RG m).scan_dval _
  · rw [pick_snd]
    simp only [Pi.add_apply,(a _ _).2]
    exact ((SG m).scan.map_smul (d.q S y) _).trans (by rw [Grid.scan_dval]; rfl)

lemma balance (eq : ink d S (feedback S H) y = ink d S T y) :
    Cell.Balance (d.cell S m w) w (ink d S T) t f y := by
  have a := e.rows h T
  simp only [ink_sub,Pi.sub_apply,eq,sub_self,zero_add] at a
  exact ⟨fun g i => (a g i).1,fun g i => (a g i).2⟩

lemma start (ht : t =ᶠ[𝓝 y] 0) (hf : ∀ z, Ray.Live (d.q S y) z → f (y,z) = 0) :
    ink d S (feedback S H) y = 0 := by
  funext g i
  have germ : dress ((d.model S).decode w g i) (value t) =ᶠ[𝓝 (Model.o y)] 0 := by
    have c : Tendsto (fun z => z 1) (𝓝 (Model.o y)) (𝓝 y) := (continuous_apply 1).continuousAt
    filter_upwards [c.eventually ht] with z hz
    rw [dress,value,hz,Pi.zero_apply,map_zero,map_zero]
    rfl
  have mon : Ray.moment ((d.cell S m w).q y)
      (fun z => (d.cell S m w).kernel (y,z) g (f (y,z))) = 0 :=
    Eq.trans (Ray.moment_congr (fun z hz => by rw [hf z hz, map_zero])) (Cell.moment_zero _)
  rw [e.ink_response h,linRic_local (.refl _ _) germ, Cell.radiation,
    mon,value,ht.self_of_nhds]
  simp [Coord.linRic]

end Echo

structure Playback (d : Half) (k : ℕ) (S : Stage) (w : ℝ) (T : Duo Tensor) (H : Duo Seed)
    (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (A : Set ℝ) : Prop where
  seg : Segment d S A
  op : IsOpen A
  level : 2 ≤ k
  run : ∀ y ∈ A, d.Run k S w T t f y
  seen : ∀ y ∈ A, ∀ i, Seen d S w i (H i).1 y (value t y)
  launch : Traced d S H f (d.launch S)
  start : ∃ y ∈ A, ink d S T y = 0 ∧ t =ᶠ[𝓝 y] 0 ∧
    ∀ z, Ray.Live (d.q S y) z → f (y,z) = 0

variable {A : Set ℝ}

namespace Playback
variable (p : Playback d k S w T H t f A)
include p

lemma pos : 0 < k := lt_of_lt_of_le (by decide) p.level

variable [VaryAPI] (h : Trial n m S w H)
include h

lemma tracing (hy : y ∈ A) : Tracing d S w H t f y where
  seen i := mem_of_superset (p.op.mem_nhds hy) fun _ hy => p.seen _ hy i
  dv := (p.run y hy).deriv_value (h.cell (p.seg.subset hy)) p.pos
  diff := ((p.run y hy).gas p.pos).diff
  sweep := ((p.run y hy).gas p.pos).eq

variable [PlayAPI] [Gas.CoreAPI]

lemma echo (hy : y ∈ A) : Echo d S w H t f y where
  toTracing := p.tracing h hy
  mem := p.seg.subset hy
  traced := h.comparison p.seg (fun _ => p.tracing h) p.launch hy
  cd := (p.run y hy).cd.of_le (by exact_mod_cast p.level)
  dv_near := mem_of_superset (p.op.mem_nhds hy) fun _ hy => (p.tracing h hy).dv

variable (s : Source 1 m w S T)
include s

lemma residual (hy : y ∈ A) : ink d S (feedback S H - T) y = 0 := by
  have g := h.source.less s le_rfl
  refine Constraint.zero h.base g (g.constraint h.base d) p.op p.seg.connected p.seg.subset
    (fun y hy => (p.echo h hy).picked h (p.run y hy) p.pos) ?_ y hy
  obtain ⟨x,hx,hz,ht,hf⟩ := p.start
  exact ⟨x,hx,by rw [ink_sub,Pi.sub_apply,(p.echo h hx).start h ht hf,hz,sub_self]⟩

lemma agrees (hy : y ∈ A) : ink d S (feedback S H) y = ink d S T y := by
  have e := p.residual h s hy
  rwa [ink_sub,Pi.sub_apply,sub_eq_zero] at e

theorem solves {x} (hx : x ∈ d.image S A) (i) : feedback S H i x = T i x := by
  obtain ⟨y,hy,r,g,rfl⟩ := hx
  have a := (h.source.less s le_rfl).ink_zero h.base (p.seg.subset hy)
  exact sub_eq_zero.mp (a.mp (p.residual h s hy) r g i)

end Playback

lemma ink_nil (d : Half) (S) : ink d S 0 = 0 := by
  funext y g i
  simp [ink,field,painted,zero_pull]

lemma run_zero (hz : ink d S T y = 0)
    (h : ∀ᶠ x in 𝓝 y, t x = 0 ∧ ∀ z, f (x,z) = 0) :
    d.Run k S w T t f y :=
  Pipe.at_zero h (show Cell.impulse m _ = _ by rw [hz,Cell.impulse_zero]) (fun _ => rfl)

/-- In particular the feedback of a later metric correction is zero
on any earlier segment. -/
theorem Trial.empty [VaryAPI] [Gas.CoreAPI] [PlayAPI] (h : Trial n m S w H)
    (hl : ∀ i, (H i).2 = 0)
    (seg : Segment d S A) (op : IsOpen A)
    (hz : ∀ x ∈ d.image S A, ∀ i, (H i).1 x = 0) :
    ∀ x ∈ d.image S A, ∀ i, feedback S H i x = 0 := by
  have p : Playback (m := m) d 2 S w 0 H 0 0 A := {
    seg := seg
    op := op
    level := le_rfl
    run := fun _ _ => run_zero (by rw [ink_nil]; rfl)
      (Eventually.of_forall fun _ => ⟨rfl,fun _ => rfl⟩)
    seen := by
      intro y hy i s g
      rw [Panel.read,met,hz _ (d.mem_image _ hy _ _), map_zero,zero_pull,
        value,Pi.zero_apply,map_zero,map_zero]
      rfl
    launch := h.launch_nil hl (fun _ _ => rfl)
    start := ⟨_,seg.launch,by rw [ink_nil]; rfl,.refl _ _,fun _ _ => rfl⟩
  }
  exact fun _ hx => p.solves h (nil_source ..) hx

/-! ## Consequences for steering -/

open Steer.Layer (Field response dx idx LayerGauge)

def Half.picture (d : Half) (S : Stage) (h : Tensor) : Field :=
  fun y g => d.area S y • field (d.panel S) (met h) y g

lemma Half.pictureI (S h) : past.picture S h = metricI S h := by
  funext y g
  rw [picture,area,a_past]
  rfl

lemma Half.pictureE (S h) : late.picture S h = metricE S h := by
  funext y g
  rw [picture,area,a_late]
  rfl

lemma Seen.picture {i} {h : Tensor} {u : Mv m} (s : Seen d S w i h y u)
    (b : BaseShot n S) (hy : y ∈ d.span S) (g) :
    d.picture S h y g = draw g u i := by
  change _ • (d.panel S).read (met h) (0,y) g = _
  rw [s,Model.view_zero,← Model.a_zero, area,
    inv_smul_smul₀ (b.view hy 0 g).pos.ne']

variable {v : Field}

/-- If a field agrees with the metric on the panel, it is drawn from
grid data, including its derivatives up to order two. We use this when
both metric sheets are identical. -/
lemma Echo.drawn (e : Echo d S w H t f y) (b : BaseShot n S)
    (hv : ∀ i, v =ᶠ[𝓝 y] d.picture S (H i).1) :
    Cell.Drawn t v y := by
  have a i : ∀ᶠ x in 𝓝 y, ∀ g, v x g = draw g (value t x) i := by
    filter_upwards [hv i,e.seen i,(d.open_span S).mem_nhds e.mem] with x hv hs hx g
    rw [hv,hs.picture b hx]
  have vel g i : ∀ᶠ x in 𝓝 y, HasDerivAt (fun z => v z g) (draw g (velocity t x) i) x := by
    filter_upwards [(a i).eventually_nhds,e.dv_near] with x he hd
    exact (hasDerivAt_pi.mp ((draw g).hasFDerivAt.comp_hasDerivAt x hd) i).congr_of_eventuallyEq
      (he.mono (fun _ h => h g))
  refine ⟨fun g i => (a i).self_of_nhds g,fun g i => (vel g i).self_of_nhds,
    e.dd.continuousAt, fun g i => ?_⟩
  exact (hasDerivAt_pi.mp ((draw g).hasFDerivAt.comp_hasDerivAt y e.dd) i).congr_of_eventuallyEq
    ((vel g i).mono (fun _ h => h.deriv))

lemma Cell.Drawn.mark (dr : Cell.Drawn t v y) : AtMark m v y := by
  constructor
  · let L : M × M →ₗ[ℝ] Steer.Trio := {
      toFun := fun p => (p.1 0 0 / 2, p.2 0 0 / 2, fun i => p.1 0 (idx i))
      map_add' := by intros; simp [add_div]; rfl
      map_smul' := by intros; simp [mul_div_assoc]; rfl
    }
    unfold response
    simp_rw [fun g => dr.val g 0,fun g => dr.dx_eq g 0]
    exact ((draw_framed _ _).poly.pair (draw_framed _ _).poly).map L
  intro g i
  rw [dr.val g 0]
  exact (draw_gauge ..).col i

lemma Trial.repeat (h : Trial n m S 0 H) (i) : Trial n m S 0 (fun _ => H i) where
  base := h.base
  high := h.high
  seed := {
    cd _ := h.seed.cd i
    phase _ := h.seed.phase i
    wave := wave_zero_iff.mpr (fun _ => wave_zero_iff.mp h.seed.wave i)
    poly _ := h.seed.poly i
    support _ := h.seed.support i
    launch_poly _ := h.seed.launch_poly i
  }

lemma Echo.repeat (e : Echo d S 0 H t f y) (b : BaseShot n S) (i) :
    Echo d S 0 (fun _ => H i) (fun z => Cell.bothSheets i (t z)) (fun r => twin i (f r)) y where
  toTracing := e.toTracing.repeat b e.mem i
  mem := e.mem
  traced := e.traced.repeat i
  cd := contDiffAt_const.clm_apply e.cd
  dv_near := e.dv_near.mono fun _ hd => (twins i).hasFDerivAt.comp_hasDerivAt _ hd

lemma Playback.mark [PlayAPI] [VaryAPI] [Gas.CoreAPI]
    (p : Playback d k S 0 T H t f A) (h : Trial n m S 0 H)
    (hy : y ∈ A) (i) (hv : v =ᶠ[𝓝 y] d.picture S (H i).1) : AtMark m v y :=
  (((p.echo h hy).repeat h.base i).drawn h.base (fun _ => hv)).mark

private lemma draw_limit (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {t : ℝ → Tv m} {v y}, Cell.Drawn t v y → ∀ g,
      ‖v y g‖ ≤ D * ‖t y‖ ∧ ‖dx v y g‖ ≤ D * ‖t y‖ := by
  obtain ⟨D,hD⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_draw (m := m)).continuousOn
  refine ⟨max 1 D, le_max_left .., fun {t v y} dr g => ?_⟩
  have b := (draw (m := m) g).le_of_opNorm_le ((hD g trivial).trans (le_max_right 1 D))
  rw [dr.val g 0,dr.dx_eq g 0]
  exact ⟨(norm_le_pi_norm _ _).trans ((b _).trans
    (mul_le_mul_of_nonneg_left (Cell.norm_val _) (by positivity))),
    (norm_le_pi_norm _ _).trans ((b _).trans
    (mul_le_mul_of_nonneg_left (Cell.norm_slope _) (by positivity)))⟩

/-- What we need in order to get a layer estimate anchored at the panel
horizon, with edge at `x`. Error measured against `target`. -/
structure Tender (d : Half) (n m : ℕ) (S : Stage) (x r : ℝ) (target v : Field) where
  k : ℕ
  T : Duo Tensor
  H : Duo Seed
  t : ℝ → Tv m
  f : ℝ × ℝ → Fv m
  A : Set ℝ
  i : Fin 2
  p : Playback d k S 0 T H t f A
  h : Trial n m S 0 H
  s : Source 1 m 0 S T
  mem : uIcc x (d.horizon S) ⊆ A
  field : ∀ y ∈ uIcc x (d.horizon S), v =ᶠ[𝓝 y] d.picture S (H i).1
  edge : ‖t x‖ ≤ r
  gas : ∀ z, Ray.Live (d.q S x) z → ‖f (x,z)‖ ≤ r
  error : ∀ y ∈ uIcc x (d.horizon S), ∀ g, ‖ink d S T y g i - target y g‖ ≤ r

/-- A layer allowance: constants are chosen to work uniformly in
the perturbation modes and forcing at fixed stage and angular grid. -/
def Allowance (d : Half) (n m : ℕ) (S : Stage) (σ K C rad : ℝ) : Prop :=
  ∀ l ∈ Ioc 0 rad, ∀ r ≥ 0, ∀ target v,
    Tender d n m S (d.horizon S + σ*l) (K*r) target v →
    LayerGauge σ (d.horizon S) l (1 - deriv (d.q S) (d.horizon S)) C r target v

lemma raiseGauge {σ x l a C C' r : ℝ} {target : Field}
    (g : LayerGauge σ x l a C r target v) (hl : 0 ≤ l) (hr : 0 ≤ r) (hc : C ≤ C') :
    LayerGauge σ x l a C' r target v where
  diff := g.diff
  bounded := g.bounded
  edge f :=
    have h := mul_le_mul_of_nonneg_right hc hr
    ⟨(g.edge f).1.trans h,(g.edge f).2.trans h⟩
  eqs H D R U Q hH hD hR hU hQ b p y hy f := by
    obtain ⟨i,j,k,m⟩ := g.eqs H D R U Q hH hD hR hU hQ b p y hy f
    refine ⟨i.trans ?_,j.trans ?_,fun i => (k i).trans ?_,m.trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma Allowance.mono {σ K C C' rad rad'}
    (a : Allowance d n m S σ K C rad) (hc : C ≤ C') (hr : rad' ≤ rad) :
    Allowance d n m S σ K C' rad' :=
  fun l hl r hp target v t =>
    raiseGauge (a l ⟨hl.1,hl.2.trans hr⟩ r hp target v t) hl.1.le hp hc

def threshold (k : ℕ) : ℝ := 1 / (1000 * ((k:ℝ)+1))

lemma threshold_pos (k) : 0 < threshold k := by unfold threshold; positivity

lemma threshold_anti : Antitone threshold := by
  intro i j h
  unfold threshold
  gcongr

namespace BaseShot

variable (b : BaseShot n S)
include b

lemma rateI : deriv (past.q S) (past.horizon S) = S.shot.κ :=
  (b.frozen.frozenI _ b.frozen.c_lt).dq.deriv

lemma rateE : deriv (late.q S) (late.horizon S) = 0 :=
  b.dry.dqE_zero

variable [PlayAPI]

lemma atRoot (hε : S.ε ≤ threshold k) (d : Half) (m w) :
    Cell.AtRoot k (d.cell S m w) w (d.horizon S) where
  q := b.horizon_zero d
  κ := by
    change |deriv (d.q S) _| < threshold k
    cases d
    · rw [b.rateI, abs_of_pos b.frozen.κ_pos]
      exact b.dry.double.κ_small.trans_le hε
    · rw [b.rateE,abs_zero]; exact threshold_pos k
  stim := b.stim_vanish (b.horizon_mem d) (b.twice_zero (b.horizon_mem d)) w
  adv := b.adv_root (b.horizon_mem d) (b.horizon_zero d) w

lemma atRoot1 (d : Half) (m w) : Cell.AtRoot 1 (d.cell S m w) w (d.horizon S) :=
  b.atRoot (b.dry.ε_range.2.trans (by norm_num [threshold])) d m w

variable [VaryAPI]

lemma approach (hn : 101 ≤ n) (d : Half) (m) :
    ∃ l > (0:ℝ), Cell.Approach (d.cell S m 0) (d.horizon S + -d.sign*l) (d.horizon S) := by
  have mm := b.horizon_mem d
  have a : ∀ᶠ y in 𝓝 (d.horizon S), y ∈ d.span S ∧ -1 < d.q S y :=
    ((d.open_span S).eventually_mem mm).and
      ((b.station mm).cd_q.continuousAt.eventually (lt_mem_nhds (by rw [b.horizon_zero]; norm_num)))
  obtain ⟨l,hl,ha⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp a
  rw [Real.closedBall_eq_Icc] at ha
  have hb : uIcc (d.horizon S + -d.sign*l) (d.horizon S)
      ⊆ Icc (d.horizon S - l) (d.horizon S + l) := by
    apply ordConnected_Icc.uIcc_subset
    · cases d <;> constructor <;> simp [sign] <;> linarith
    · constructor <;> linarith
  have gd y (hy : y ∈ d.span S) := b.cell (k := 1) hn hy m 0
  refine ⟨l,hl, ?_, fun y hy => (ha (hb hy)).2, b.atRoot1 d m 0, ?_⟩
  · intro y hy
    exact_mod_cast gd y (ha (hb hy)).1
  intro y hy ne
  cases d with
  | past =>
    have m : y < past.horizon S :=
      (hy.2.trans (max_le (by simp [sign]; linarith) le_rfl)).lt_of_ne ne
    exact mul_pos_of_neg_of_neg (sub_neg.mpr m) (b.frozen.qI_neg _ m)
  | late =>
    have m : late.horizon S < y :=
      lt_of_le_of_ne ((le_min (by simp [sign]; linarith) le_rfl).trans hy.1) ne.symm
    exact mul_pos (sub_pos.mpr m) (b.positive (ha (hb hy)).1 m)

variable [Gas.CoreAPI]

theorem allowance (hn : 101 ≤ n) (d : Half) (m) {K : ℝ} (hk : 0 ≤ K) :
    ∃ C > 0, ∃ rad > 0, Allowance d n m S (-d.sign) K C rad := by
  obtain ⟨a,ha,hc⟩ := b.approach hn d m
  obtain ⟨D,hd,dh⟩ := draw_limit m
  have hd0 := zero_le_one.trans hd
  obtain ⟨C,hC,rad,hr,g⟩ := hc.gauge (mul_nonneg hd0 hk)
  refine ⟨C,hC,min a rad,lt_min ha hr,?_⟩
  rintro l ⟨hl,hl'⟩ r hp target v ⟨k,T,H,t,f,A,i,p,h,s,ms,hv,edge,gas,error⟩
  obtain ⟨la,lr⟩ := le_min_iff.mp hl'
  have le : K*r ≤ D*K*r := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hd
  have sign : -d.sign = -1 ∨ -d.sign = 1 := by cases d <;> simp [sign]
  let x := d.horizon S + -d.sign*l
  have mem : x ∈ uIcc (d.horizon S + -d.sign*a) (d.horizon S) := by
    rw [mem_uIcc]
    unfold x
    rcases sign with hs|hs <;> rw [hs]
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have E y (hy : y ∈ uIcc x (d.horizon S)) :=
    (p.echo h (ms hy)).repeat b i
  have dr y hy := (E y hy).drawn b (fun _ => hv y hy)
  apply g (-d.sign) sign l ⟨hl,lr⟩ mem r hp target v
    (ink d S (fun _ => T i)) _ _
  refine ⟨fun y hy => (E y hy).gas,?_,dr,?_,
    fun z hz => (norm_twin ..).trans ((gas z hz).trans le),
    fun y hy g _ => (error y hy g).trans le⟩
  · intro y hy
    exact (E y hy).balance (h.repeat i)
      (funext fun g => funext fun _ => congrFun (congrFun (p.agrees h s (ms hy)) g) i)
  · intro g
    have a := dh (dr x left_mem_uIcc) g
    rw [mul_assoc]
    have c := mul_le_mul_of_nonneg_left ((Cell.norm_bothSheets i (t x)).trans edge) hd0
    exact ⟨a.1.trans c,a.2.trans c⟩

end BaseShot

/-! ## A compact interior estimate for transferring panels

For estimating errors from cutoffs in a regular overlap, the
solver also controls a second derivative (there, not in general).
Here we record the elementary bound with uniform constants.
-/

namespace Cell
open Ray

lemma jnorm_value (hd : HasDerivAt (value t) (velocity t y) y) :
    jnorm 1 (value t) y ≤ ‖t y‖ := by
  rw [jnorm_succ,jnorm_zero,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_one,hd.deriv]
  exact max_le (norm_val _) (norm_slope _)

lemma jnorm_two
    (hd : ∀ᶠ x in 𝓝 y, HasDerivAt (value t) (velocity t x) x)
    (ht : DifferentiableAt ℝ t y) :
    jnorm 2 (value t) y ≤ max ‖t y‖ ‖deriv t y‖ := by
  have e : deriv (value t) =ᶠ[𝓝 y] velocity t := hd.mono fun _ h => h.deriv
  have a : HasDerivAt (velocity t) (slope (deriv t y)) y :=
    slope.hasFDerivAt.comp_hasDerivAt y ht.hasDerivAt
  rw [jnorm_succ,norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,
    iteratedDeriv_one,e.deriv_eq,a.deriv]
  exact max_le_max (jnorm_value hd.self_of_nhds) (norm_slope _)

/-- Pointwise value envelope, also for solver prefixes. -/
structure Small (C : Cell m) (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y r : ℝ) : Prop where
  value : ‖t y‖ ≤ r
  gas : ∀ z, Live (C.q y) z → ‖f (y,z)‖ ≤ r

variable {C : Cell m} {ρ : ℝ}

lemma Small.mono (h : Small C t f y ρ) {a} (ha : ρ ≤ a) : Small C t f y a :=
  ⟨h.value.trans ha,fun z hz => (h.gas z hz).trans ha⟩

lemma Small.nonneg (h : Small C t f y ρ) : 0 ≤ ρ := (norm_nonneg _).trans h.value

lemma interior_bound (hA : IsCompact A) (g : ∀ y ∈ A, Good 1 C y)
    (hq : ∀ y ∈ A, C.q y ≠ 0) (w) :
    ∃ D ≥ 1, ∀ y ∈ A, ∀ (W : ℝ → SO → Duo M) (t f) (k), Run k C w W t f y →
      ∀ ρ, Small C t f y ρ → (∀ g i, ‖W y g i‖ ≤ ρ) →
      ‖deriv t y‖ ≤ D * ρ := by
  let p := C.pipe w
  have a y (hy : y ∈ A) : Pipe.Regular 1 p y :=
    Good.regular (by simpa using g y hy) w
  have c : ContinuousOn p.q A := fun y hy => (a y hy).q.continuousAt.continuousWithinAt
  obtain ⟨Z,hZ,hz⟩ := bound_live_compact hA c
  obtain ⟨L,hL⟩ := hA.exists_bound_of_continuousOn (f := p.L)
    (fun y hy => (a y hy).L.continuousAt.continuousWithinAt)
  obtain ⟨K,hK⟩ := (hA.prod (isCompact_Icc (a := -Z) (b := Z))).exists_bound_of_continuousOn
    (f := p.K) (fun x hx => ((a _ hx.1).K x.2).continuousAt.continuousWithinAt)
  let inv (y) : Tv m →L[ℝ] Tv m := Pipe.diag (p.q y)⁻¹
  obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn (f := inv)
    ((Pipe.cd_diag (k := 0)).continuous.comp_continuousOn (c.inv₀ hq))
  refine ⟨max 1 (|B| * (|L| + Z^2 * |K| + max ‖regrow‖ ‖tf‖)),le_max_left ..,?_⟩
  intro y hy W t f k r ρ s b
  have e : inv y (Pipe.diag (p.q y) (deriv t y)) = deriv t y :=
    by simpa using Pipe.diag_inv (show (p.q y)⁻¹ ≠ 0 from inv_ne_zero (hq y hy)) (deriv t y)
  have l : ‖p.L y (t y)‖ ≤ |L| * ρ :=
    (p.L y).le_of_opNorm_le_of_le ((hL y hy).trans (le_abs_self _)) s.value
  have v : ‖moment (p.q y) (fun z => p.K (y,z) (f (y,z)))‖ ≤ Z^2 * (|K| * ρ) := by
    refine moment_bound (mul_nonneg (abs_nonneg _) s.nonneg) hZ.le (fun z live => ?_)
    have h := hz y hy z live
    exact ⟨h,(p.K _).le_of_opNorm_le_of_le
      ((hK _ ⟨hy,abs_le.mp h⟩).trans (le_abs_self _)) (s.gas z live)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) s.nonneg)
  rw [← e, mul_assoc]
  refine (inv y).le_of_opNorm_le_of_le ((hB y hy).trans (le_abs_self _)) ?_
  rw [r.unpack.metric,add_mul,add_mul,mul_assoc (Z^2)]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add l v)) (norm_impulse b))

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
