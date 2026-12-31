module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.OpticsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# The metric in the scaled neck

First for tolerance after the choice of stage:

Reduction of the tolerance assertion to a limit problem with fixed
seed at a double. Divide the *physical metric error* (from the current
seed with the same primary setting) by the square root of the amplitude.
This still tends to zero smoothly, by a secant (seed agreement). Meanwhile
the E readings at actual amplitude, rescaled, agree with the design to
the given tolerance in the limit, by steering. We give local tests and
use compactness.

We phrase the resulting limit problem with hyperreals. The square root
division allows for clean scaling interpolation from the spherical metrics;
no need for rates or ordering of limits in wall/shoulder tests.

Second for scaling:

We scale with x = h⁴ X and T = -h⁴ t. The amplitude l is (h·V)².
As h tends to zero the pairing converges smoothly, by Taylor and by
the design of the readings. The scaling gives a product metric in
the optical sector (in corrected radial coordinate).

To also handle very long passages on the shoulder (spanning many
scales), we need smooth convergence *including in V*, with exact
sphericity at V=0. We achieve this by interpolation (using control
on the error divided by √l).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Real Ultra Cyl Geometry Steer
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## The limit problem -/

@[expose] public section

/-- Data at a primary setting and amplitude. -/
structure Batch where
  S : Stage
  l : ℝ
  g : V 4 → Fabric
  q : V 4 → V 3 → Trip

def Batch.err (b : Batch) (w : V 4) : Fabric :=
  (√b.l)⁻¹ • (b.g w - b.S.g)

structure Batch.Station (b : Batch) (w : V 4) : Prop where
  cd : IsCd 2 (b.g w)
  css : Render.IsCSS (b.g w)
  read (θ) : rad θ = 1 → (meterE b.S).read (ge (b.g w)) θ = scale b.l (b.q w θ)

/-- Double stage. -/
def Double (S : Stage) : Prop :=
  S.m = 0 ∧ ∃ m, S.Valid m

/-- Vary secondary settings along a curve in the steering box.
Used for the detuning knob or just frozen settings. -/
structure Tune (J : ℕ) (w : Hy (ℝ → V 4)) (w₀ : ℝ → V 4) (t₀ : ℝ) : Prop where
  tends : TendsCAt (J + 8 : ℕ) uf @w w₀ t₀
  mem (t : Hy ℝ) : Near (𝓝 t₀) t → Ev (w t ∈ box)

/-- Limit hypotheses for the scaling analysis. -/
structure Focus (J : ℕ) (b : Hy Batch) (S : Stage) (n : ℝ → Neck) : Prop where
  double : Ev (Double b.S)
  double₀ : Double S
  b_near : Near (𝓝 S.b) b.S.b
  coef_near : Near (𝓝 S.coef) b.S.coef
  bE : TendsCAt (J + 8 : ℕ) uf (fun _ => b.S.bE) S.bE 0
  seed : TendsCOn (J + 8 : ℕ) uf (fun _ => b.S.g) S.g X
  c (d) : (n d).c = S.coef
  small : Near (𝓝[>] 0) b.l
  ok : Ev (∀ w ∈ box, b.Station w)
  err {w : Hy (ℝ → V 4)} {w₀ t₀} : Tune J w w₀ t₀ → ∀ z ∈ X,
    TendsCAt (J + 8 : ℕ) uf (fun _ p => b.err (w p.1) p.2) 0 (t₀, z)
  reading {w : Hy (ℝ → V 4)} {w₀ t₀} : Tune J w w₀ t₀ → ∀ θ, rad θ = 1 →
    TendsCAt (J + 8 : ℕ) uf (fun _ p => b.q (w p.1) (dir p.2))
      (fun p => target (n (w₀ p.1 0)) (w₀ p.1 3) (w₀ p.1 2) (dir p.2)) (t₀, θ)

/-- Target to obtain `Ready`. -/
def Test (J : ℕ) (rho : ℝ) (ok : Sector.Rule) (gap δ K C : ℝ) (n : ℝ → ℝ → Neck) : Prop :=
  ∀ (b : Hy Batch) (S : Stage), Focus J b S (fun d => n d S.coef) → Wall rho ok gap S.g →
    ∀ τ : ℝ, 0 < τ → Ev (Run J rho ok δ K C τ n b.S b.l b.g)

end

/-! ## Local guard -/

variable {J : ℕ}

def Jet (k : ℕ) (e : ℝ) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ k f x ∧ jnorm k f x ≤ e

structure Guard (J : ℕ) (D : Design) (a e : ℝ) (b : Batch) : Prop where
  small : b.l ∈ Ioc 0 e
  ok : ∀ w ∈ box, b.Station w
  err : ∀ w ∈ box, ∀ z, rad z ∈ Icc e e⁻¹ →
    Jet (J + 8) e (Function.uncurry b.err) (w, z)
  reading : ∀ w ∈ box, ∀ θ, rad θ = 1 →
    Jet (J + 8) e (fun p => b.q p.1 (dir p.2) - D (a, p.1, dir p.2)) (w, θ)

lemma tends_of_jet {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    {f : Hy (E → F)} {g : Hy (F → G)} {e : Hy ℝ} {f₀ : E → F} {x : E}
    (hf : TendsCAt k uf @f f₀ x)
    (he : Near (𝓝 0) e)
    (hg : ∀ y : Hy E, Near (𝓝 x) y → Ev (Jet k e g (f y))) :
    TendsCAt k uf (fun _ => g ∘ f) 0 x := by
  have h := (eventually_prod_near (fun y => Jet k e g (f y))).mpr hg
  have hc := hf.eventually_contDiffAt le_rfl (by simp)
  apply TendsCAt.of_tendsto_jnorm
  · filter_upwards [h, hc] with p hp hcp using hp.1.comp _ hcp
  have ht := ((he.tendsto.comp (tendsto_fst (g := 𝓝 x))).const_mul (k.factorial : ℝ)).mul
    (((tendsto_const_nhds (x := 1)).max (hf.tendsto_jnorm le_rfl)).pow k)
  rw [mul_zero, zero_mul] at ht
  refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_ ht
  filter_upwards [h, hc] with p hp hcp
  exact (jnorm_comp hp.1 hcp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp.2 (by positivity)) (by positivity))

public lemma Tune.mem₀ {w : Hy (ℝ → V 4)} {w₀ t₀} (h : Tune J w w₀ t₀) :
    w₀ t₀ ∈ box :=
  (h.tends.near (.const t₀)).closed isCompact_box.isClosed (h.mem _ (.const t₀))

lemma err_limit {D : Design} {a e : Hy ℝ} {b : Hy Batch}
    (he : Near (𝓝[>] 0) e) (hg : Ev (Guard J D a e b))
    {w : Hy (ℝ → V 4)} {w₀ t₀} (hw : Tune J w w₀ t₀)
    (z : V 4) (hz : z ∈ X) :
    TendsCAt (J + 8 : ℕ) uf (fun _ p => b.err (w p.1) p.2) 0 (t₀, z) := by
  have hi : TendsCAt (J + 8 : ℕ) uf (fun _ => id) id (t₀, z) := tendsCAt_id
  have hn := he.mono nhdsWithin_le_nhds
  refine tends_of_jet (g := Function.uncurry b.err)
    ((hi.fst.andThen hw.tends).prodMk hi.snd) hn ?_
  intro y hy
  have hr := hy.snd.map continuous_rad.continuousAt
  filter_upwards [hg, hw.mem _ hy.fst, hn.ev_lt hr (rad_pos_iff.mpr hz),
    (hr.mul hn).ev_lt (.const 1) (by simp), he.mem self_mem_nhdsWithin]
    with _ hg' hw' hlo hhi he'
  exact hg'.err _ hw' _ ⟨hlo.le, by rw [← one_div]; exact (le_div_iff₀ he').mpr hhi.le⟩

lemma reading_limit {D : Design} {a e : Hy ℝ} {a₀ : ℝ} {b : Hy Batch}
    (hd : Spec (J + 8) D) (ha : Near (𝓝 a₀) a) (he : Near (𝓝 0) e) (hg : Ev (Guard J D a e b))
    {w : Hy (ℝ → V 4)} {w₀ t₀} (hw : Tune J w w₀ t₀)
    (θ : V 3) (hθ : rad θ = 1) :
    TendsCAt (J + 8 : ℕ) uf (fun _ p => b.q (w p.1) (dir p.2))
      (fun p => D (a₀, w₀ p.1, dir p.2)) (t₀, θ) := by
  have hn : θ ≠ 0 := rad_pos_iff.mp (hθ.symm ▸ zero_lt_one)
  have hi : TendsCAt (J + 8 : ℕ) uf (fun _ => id) id (t₀, θ) := tendsCAt_id
  have hf := (hi.fst.andThen hw.tends).prodMk (hi.snd.post (contDiffAt_dir hn))
  have h := tends_of_jet (g := fun p => b.q p.1 (dir p.2) - D (a, p.1, dir p.2)) hf he
    (fun y hy => by
      filter_upwards [hg, hw.mem _ hy.fst, hy.snd.ev (eventually_ne_nhds hn)]
        with _ hg' hw' hy' using hg'.reading _ hw' _ (rad_dir hy'))
  have h' := ((tendsCAt_const ha.tendsto).prodMk hf).post
    (hd.smooth a₀ _ hw.mem₀ _ (rad_dir hn))
  simpa only [Function.comp_def, id, dir_dir, sub_add_cancel, Pi.zero_apply, zero_add] using
    h.add h'

section

variable {γ H δ : ℝ} {creased : Bool} {n : ℝ → ℝ → Neck}
  {D : Design} {δ' ε : ℝ} {m : ℕ} {W : Stage.Show δ' ε m}

lemma guard_limit (hm : J + 15 ≤ m)
    (p : Book γ H δ creased n)
    (hd : Spec m D) (hd' : D = blueprint n (fun u => (W.stage u 0).coef))
    {a e : Hy ℝ} {a₀ : ℝ} {b : Hy Batch}
    (ha : Near (𝓝 a₀) a) (he : Near (𝓝[>] 0) e)
    (hs : Ev (b.S = W.stage a 0))
    (hg : Ev (Guard J D a e b)) :
    Focus J b (W.stage a₀ 0) (fun d => n d (W.stage a₀ 0).coef) := by
  have hc := W.smooth_zero a₀
  have hv := W.valid_zero a₀
  have hS (u : ℝ) : Double (W.stage u 0) := ⟨W.m_eq u 0, m, W.valid_zero u⟩
  have hle : ((J + 8 : ℕ) : ℕ∞ω) ≤ m := Nat.cast_le.mpr (by omega)
  have hle' : ((J + 8 : ℕ) : ℕ∞ω) ≤ (m + 2 : ℕ) := Nat.cast_le.mpr (by omega)
  have hn := he.mono nhdsWithin_le_nhds
  refine { double := hs.mono (fun h => h.symm ▸ hS a)
           double₀ := hS a₀
           b_near := (ha.map hc.b.continuousAt).congr ?_
           coef_near := (ha.map W.coef_cd.continuous.continuousAt).congr ?_
           bE := ?_
           seed := ?_
           c := fun d => p.c d _
           small := ?_
           ok := hg.mono (fun h => h.ok)
           err := err_limit he hg
           reading := ?_ }
  · exact hs.mono fun h => congrArg Stage.b h.symm
  · exact hs.mono fun h => congrArg Stage.coef h.symm
  · have hdry := hv.length_large
    have h : 0 < (W.stage a₀ 0).Y - (W.stage a₀ 0).c := lt_trans (by norm_num) hdry
    have ht := ((tendsCAt_const ha.tendsto).prodMk (tendsCAt_id (x := (0 : ℝ)))).post
      ((hc.bE hv.toDry h).of_le hle')
    refine ht.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually hs] with p hp
    rw [hp]
  · intro z hz
    have ht := ((tendsCAt_const ha.tendsto).prodMk (tendsCAt_id (x := z))).post
      ((hc.g hz).of_le hle)
    refine ht.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually hs] with p hp
    rw [hp]
  · refine Near.within ?_ (hg.mono fun h => h.small.1)
    exact squeeze_zero' (hg.mono fun h => h.small.1.le)
      (hg.mono fun h => h.small.2) hn.tendsto
  · subst D
    exact reading_limit (hd.of_le (by omega)) ha hn hg

lemma Test.guard {rho gap K C : ℝ} {ok : Sector.Rule}
    (ht : Test J rho ok gap δ K C n)
    (hm : J + 15 ≤ m) (hw : ∀ a, Wall rho ok gap (W.stage a 0).g)
    (p : Book γ H δ creased n)
    (hd : Spec m D) (hd' : D = blueprint n (fun u => (W.stage u 0).coef))
    {τ : ℝ} (hτ : 0 < τ)
    (a : ℝ) :
    ∀ᶠ z in 𝓝 a ×ˢ 𝓝[>] 0, ∀ b : Batch, b.S = W.stage z.1 0 → Guard J D z.1 z.2 b →
      Run J rho ok δ K C τ n b.S b.l b.g := by
  apply eventually_iff_near.mpr
  intro z hz
  simp only [ev_forall, ev_imp]
  intro b hs hg
  exact ht b _ (guard_limit hm p hd hd' (hz.map tendsto_fst) (hz.map tendsto_snd) hs hg)
    (hw a) τ hτ

end

/-! ## The local guard after steering -/

def batch (F : ℝ → Stage) (g : Par → Fabric) (R : Readout) (a l : ℝ) : Batch where
  S := F a
  l := l
  g w := g (a, w, l)
  q w θ := R ((a, w, l), θ)

section

variable {F : ℝ → Stage} {D : Design} {η : ℝ → ℝ}
  {g : Par → Fabric} {a l : Hy ℝ} {u : ℝ} {w : V 4}

lemma Meets.err_limit (h : Meets J F D η g) (R : Readout)
    (ha : Near (𝓝 u) a) (hl : Near (𝓝[>] 0) l) (hw : w ∈ box)
    {z : V 4} (hz : z ≠ 0) :
    TendsCAt (J + 8 : ℕ) uf (fun _ => Function.uncurry (batch F g R a l).err) 0 (w, z) := by
  let f (p : (ℝ × V 4 × V 4) × ℝ) := g (p.1.1, p.1.2.1, p.2) p.1.2.2
  let k := J + 8
  have hk : ((k : ℕ∞ω) + 1) ≤ (J + 10 : ℕ) := by exact_mod_cast (show J + 8 + 1 ≤ J + 10 by omega)
  have hc : ContDiffAt ℝ (k + 1) f ((u, w, z), 0) :=
    (((h.reg u w hw).smooth hz).of_le hk).comp
      (f := fun p => ((p.1.1, p.1.2.1, p.2), p.1.2.2)) ((u, w, z), (0:ℝ)) (by fun_prop)
  have hn := hl.mono nhdsWithin_le_nhds
  have ht := (((tendsCAt_const ha.tendsto).prodMk (tendsCAt_id (x := (w, z)))).prodMk
    (tendsCAt_const hn.tendsto)).post (dslope_smooth hc)
  refine ((tendsCAt_const hn.tendsto.sqrt).smul ht).congr ?_ ?_
  · refine (eventually_prod_near (fun p => √l • dslope (fun t => f ((a, p), t)) 0 l =
      (batch F g R a l).err p.1 p.2)).mpr ?_
    intro p hp
    filter_upwards [(ha.prodMk hp.fst).ev (h.seed u w hw), hl.mem self_mem_nhdsWithin]
      with _ hp' hl'
    change 0 < l at hl'
    change g (a, p.1, 0) = (F a).g at hp'
    change _ = (√l)⁻¹ • (g (a, p.1, l) p.2 - (F a).g p.2)
    apply (smul_right_inj (sqrt_pos_of_pos hl').ne').mp
    rw [smul_smul, mul_self_sqrt hl'.le, smul_dslope,
      smul_inv_smul₀ (sqrt_pos_of_pos hl').ne', ← hp']
  · exact Eventually.of_forall fun _ => by simp

lemma ev_jet {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {e : ℝ} {f : Hy (E → G)} {f₀ : E → G} {x : Hy E} {x₀ : E}
    (h : TendsCAt k uf @f f₀ x₀) (hx : Near (𝓝 x₀) x) (hn : jnorm k f₀ x₀ < e) :
    Ev (Jet k e f x) :=
  ev_and.mpr ⟨hx.index_pair.ev (h.eventually_contDiffAt le_rfl (by simp)),
    (hx.index_pair.map (h.tendsto_jnorm le_rfl)).mem (Iic_mem_nhds hn)⟩

lemma Meets.guard (h : Meets J F D η g) (hd : Spec (J + 8) D)
    (ha : Near (𝓝 u) a) (hl : Near (𝓝[>] 0) l) {e : ℝ} (he : 0 < e) (hu : η u < e) :
    ∃ R, Ev (Guard J D a e (batch F g R a l)) := by
  obtain ⟨k, hk, R, hr⟩ := h.reading
  let b : Hy Batch := batch F g R a l
  have hn := hl.mono nhdsWithin_le_nhds
  have hsmall : Ev (b.l ∈ Ioc 0 e) :=
    ev_and.mpr ⟨hl.mem self_mem_nhdsWithin, hn.mem (Iic_mem_nhds he)⟩
  have hok : Ev (∀ w ∈ box, b.Station w) := by
    simp only [ev_forall, ev_imp]
    intro w hw
    obtain ⟨w₀, hw₀, hw⟩ := isCompact_box.exists_near hw
    have hp := ha.prodMk (hw.prodMk hn)
    filter_upwards [hp.ev (h.reg u w₀ hw₀).eventually, hp.ev (hr.exact_read u w₀ hw₀)]
      with _ hg' hr' using
        ⟨hg'.isCd.of_le (by exact_mod_cast (show 2 ≤ J + 10 by omega)), hg'.css, hr'⟩
  have herr : Ev (∀ w ∈ box, ∀ z, rad z ∈ Icc e e⁻¹ →
      Jet (J + 8) e (Function.uncurry b.err) (w, z)) := by
    simp only [ev_forall, ev_imp]
    intro w hw z hz
    obtain ⟨w₀, hw₀, hw⟩ := isCompact_box.exists_near hw
    obtain ⟨z₀, -, hz'⟩ := (isCompact_rad_le e⁻¹).exists_near (ev_and.mp hz).2
    have hz₀ := (hz'.map continuous_rad.continuousAt).closed isClosed_Icc hz
    exact ev_jet (h.err_limit R ha hl hw₀ (rad_pos_iff.mp (he.trans_le hz₀.1)))
      (hw.prodMk hz') (by rwa [jnorm_zero_fun])
  refine ⟨R, ?_⟩
  suffices hread : Ev (∀ w ∈ box, ∀ θ, rad θ = 1 →
      Jet (J + 8) e (fun p => b.q p.1 (dir p.2) - D (a, p.1, dir p.2)) (w, θ)) by
    filter_upwards [hsmall, hok, herr, hread] with _ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  simp only [ev_forall, ev_imp]
  intro w hw θ hθ
  obtain ⟨w₀, hw₀, hw⟩ := isCompact_box.exists_near hw
  obtain ⟨θ₀, hθ₀, hθ⟩ := (isCompact_rad_eq 1).exists_near hθ
  have hne : θ₀ ≠ 0 := rad_pos_iff.mp (by rw [show rad θ₀ = 1 from hθ₀]; exact zero_lt_one)
  have hi : TendsCAt (J + 8 : ℕ) uf (fun _ => id) id (w₀, θ₀) := tendsCAt_id
  have ht := hi.snd.post (contDiffAt_dir hne)
  have hR := (((tendsCAt_const ha.tendsto).prodMk
    (hi.fst.prodMk (tendsCAt_const hn.tendsto))).prodMk ht).post
    ((hr.smooth u w₀ hw₀ _ (rad_dir hne)).of_le (Nat.cast_le.mpr (by omega)))
  have hD := ((tendsCAt_const ha.tendsto).prodMk (hi.fst.prodMk ht)).post
    (hd.smooth u w₀ hw₀ _ (rad_dir hne))
  exact ev_jet (hR.sub hD) (hw.prodMk hθ)
    ((jnorm_mono (by omega)).trans_lt ((hr.error u w₀ hw₀ θ₀ hθ₀).trans_lt hu))

end

/-! ## Selection of the tolerance -/

public theorem Test.ready {rho gap γ H δ K C : ℝ} {ok : Sector.Rule} {n : ℝ → ℝ → Neck}
    {creased : Bool}
    (ht : Test J rho ok gap δ K C n)
    (p : Book γ H δ creased n) :
    Ready J rho ok gap δ K C n := by
  intro δ' ε m W hm hw τ hτ D
  have hd : Spec m D := p.spec m W.coef_cd fun a => (W.valid_zero a).curvature
  obtain ⟨f, hf, hfpos, h⟩ :=
    small_width (P := fun u e => ∀ b : Batch, b.S = W.stage u 0 → Guard J D u e b →
      Run J rho ok δ K C τ n b.S b.l b.g) (ht.guard hm hw p hd rfl hτ)
  refine ⟨hd, fun a => f a / 2, hf.div_const _, fun a => half_pos (hfpos a),
    fun g hg a => eventually_iff_near.mpr ?_⟩
  intro z hz
  have ha := hz.map tendsto_fst
  have hl := hz.map tendsto_snd
  obtain ⟨e, he, he'⟩ := exists_between (half_lt_self (hfpos a))
  have hepos := (half_pos (hfpos a)).trans he
  obtain ⟨R, hr⟩ := hg.guard (hd.of_le (by omega)) ha hl hepos he
  filter_upwards [hr, (ha.map hf.continuousAt).mem (Ici_mem_nhds he')] with _ hr' hf'
  exact h _ _ ⟨hepos, hf'⟩ _ rfl hr'

/-! ## Convenience -/

public section

variable {S : Stage}

lemma Double.dry (h : Double S) : S.Dry := by
  obtain ⟨_, _, h⟩ := h; exact h.toDry

lemma Double.base (h : Double S) : Cyl.Base S.g := by
  obtain ⟨_, _, h⟩ := h; exact h.base

lemma Double.cd (h : Double S) : IsCd 2 S.g := by
  obtain ⟨_, m, h⟩ := h
  have hle : (2 : ℕ∞ω) ≤ m := by exact_mod_cast ((by decide : 2 ≤ 3).trans h.order)
  exact ⟨h.g_zero, fun hz => (h.g_cd hz).of_le hle⟩

lemma Double.live (h : Double S) : Live S.g :=
  h.base.good.live fun _ hz => (h.cd.contDiffAt hz).contDiffWithinAt

lemma Tune.frozen (J : ℕ) {w : Hy (V 4)} {w₀ : V 4}
    (hn : Near (𝓝 w₀) w) (hw : Ev (w ∈ box)) :
    Tune J (fun _ => w) (fun _ => w₀) 0 :=
  ⟨tendsCAt_const hn.tendsto, fun _ _ => hw⟩

lemma Tune.detune (J : ℕ)
    {d k s : Hy ℝ} {d₀ k₀ s₀ t₀ : ℝ}
    (hd : Near (𝓝 d₀) d) (hk : Near (𝓝 k₀) k) (hs : Near (𝓝 s₀) s)
    (hd' : Ev (|d| ≤ 1/2)) (hk' : Ev (|k| ≤ 1)) (hs' : Ev (s ∈ Icc 0 1))
    (ht : |t₀| < 1) :
    Tune J (fun t => knobs d k (s, t)) (fun t => knobs d₀ k₀ (s₀, t)) t₀ where
  tends := by
    have h : ContDiff ℝ (J + 8 : ℕ) (fun p : ℝ × ℝ × ℝ × ℝ => knobs p.1 p.2.1 p.2.2) := by
      refine contDiff_pi.mpr ?_
      intro i
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd.fst
      · exact contDiff_snd.snd.snd
      · exact contDiff_snd.snd.fst
    exact ((tendsCAt_const hd.tendsto).prodMk ((tendsCAt_const hk.tendsto).prodMk
      ((tendsCAt_const hs.tendsto).prodMk (tendsCAt_id (x := t₀))))).post h.contDiffAt
  mem t hn := by
    filter_upwards [hd', hk', hs', (hn.map continuous_abs.continuousAt).mem (Iic_mem_nhds ht)]
      with _ hd' hk' hs' ht' using ⟨hd', hk', ht', hs'⟩

lemma Batch.split {b : Batch} (hl : 0 < b.l) (w : V 4) :
    b.g w = b.S.g + √b.l • b.err w := by
  rw [err, smul_inv_smul₀ (sqrt_pos_of_pos hl).ne', add_sub_cancel]

namespace Focus
variable {b : Hy Batch} {n : ℝ → Neck}
  (h : Focus J b S n)
include h

lemma positive : Ev (0 < b.l) := h.small.mem self_mem_nhdsWithin
lemma tiny : Near (𝓝 0) b.l := h.small.mono nhdsWithin_le_nhds

lemma ratio_near (C : ℝ) : Near (𝓝 0) (ratio C b.S b.l) := by
  have hp : 0 < 35 * S.b := mul_pos (by norm_num) h.double₀.dry.b_pos
  have ht := ((h.tiny.tendsto.pow 2).mul_const C).div (h.b_near.tendsto.const_mul 35) hp.ne'
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div] at ht
  exact ht

lemma ratio_mem {C : ℝ} (hc : 0 < C) : Ev (ratio C b.S b.l ∈ Ioo 0 1) := by
  filter_upwards [h.positive, h.double, (h.ratio_near C).mem (Iio_mem_nhds zero_lt_one)]
    with _ hl hd hm
  have := hd.dry.b_pos
  exact ⟨by unfold ratio; positivity, hm⟩

variable {w : Hy (V 4)} (hw : Ev (w ∈ box))
include hw

lemma station : Ev (b.Station w) := by
  filter_upwards [h.ok, hw] with _ h' hw' using h' _ hw'

lemma echo : Ev (Echo 1 (b.g w)) := by
  filter_upwards [h.station hw] with _ h' using (h'.css.loops 1).echo

lemma tends : TendsCOn (J + 8 : ℕ) uf (fun _ => b.g w) S.g X := by
  obtain ⟨w₀, -, hn⟩ := isCompact_box.exists_near hw
  intro z hz
  have hi : TendsCAt (J + 8 : ℕ) uf (fun _ => id) id z := tendsCAt_id
  have he := (tendsCAt_fixed.prodMk hi).andThen (h.err (Tune.frozen J hn hw) z hz)
  refine ((h.seed z hz).add ((tendsCAt_const h.tiny.tendsto.sqrt).smul he)).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually h.positive] with p hp
    exact congrFun (Batch.split hp _).symm _
  · exact Eventually.of_forall fun _ => by simp

lemma base : Ev (Cyl.Base (b.g w)) :=
  h.double₀.base.stable_echo (by decide) (h.tends hw) (h.echo hw)

lemma live : Ev (Live (b.g w)) := by
  filter_upwards [h.station hw, h.base hw] with _ hs hb
  exact hb.good.live fun _ hz => (hs.cd.contDiffAt hz).contDiffWithinAt

end Focus

end

/-! ## Divided differences and smooth limits -/

section
variable {ι : Type} {l : Filter ι}
  {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {x : E} {f : ι → E × ℝ → G} {f₀ : E × ℝ → G}

lemma seg_eq (hf : TendsCAt 1 l f f₀ (x, 0)) :
    ∀ᶠ p in l ×ˢ 𝓝 (x, (0 : ℝ)),
      segDeriv (f p.1) (p.2.1, 0) p.2 (0, 1) =
        dslope (fun u => f p.1 (p.2.1, u)) 0 p.2.2 := by
  have ht : Tendsto (fun p => (p.1, (p.2.1, (0 : ℝ)), p.2)) (l ×ˢ 𝓝 (x, (0 : ℝ)))
      (l ×ˢ 𝓝 ((x, 0), (x, 0))) :=
    tendsto_fst.prodMk ((show ContinuousAt (fun p : E × ℝ => ((p.1, (0 : ℝ)), p))
      (x, 0) by fun_prop).tendsto.comp tendsto_snd)
  filter_upwards [ht.eventually hf.eventually_segDeriv,
    hf.eventually_contDiffAt le_rfl (by simp)] with ⟨i, p, u⟩ he hc
  change segDeriv (f i) (p, 0) (p, u) (0, 1) = dslope (fun t => f i (p, t)) 0 u
  by_cases hu : u = 0
  · subst u
    rw [segDeriv_self, dslope_same]
    exact (hc.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 p).prodMk (hasDerivAt_id _))).deriv.symm
  apply (smul_right_inj hu).mp
  rw [smul_dslope, ← map_smul, show u • ((0, 1) : E × ℝ) = (p, u) - (p, 0) by ext <;> simp]
  exact he

lemma tends_dslope (k : ℕ) (hf : TendsCAt (k + 1 : ℕ) l f f₀ (x, 0)) :
    TendsCAt k l (fun i p => dslope (fun t => f i (p.1, t)) 0 p.2)
      (fun p => dslope (fun t => f₀ (p.1, t)) 0 p.2) (x, 0) := by
  have hi : TendsCAt k l (fun _ => id) id (x, (0 : ℝ)) := tendsCAt_id
  have hon : TendsCOn (k + 1 : ℕ) l f f₀ (segment ℝ (x, 0) (x, 0)) := by
    rw [segment_same]; rintro _ rfl; exact hf
  have hs := (hi.fst.prodMk tendsCAt_fixed).segDeriv hi hon (by simp) (by simp)
  have hf₁ := hf.of_le (m := 1) (by simp)
  refine (hs.clm_apply (tendsCAt_fixed (c := (0, 1)))).congr (seg_eq hf₁) ?_
  exact (tendsto_id.prodMk tendsto_id).eventually
    (seg_eq (hf₁.contDiffAt.tendsCAt (l := 𝓝 (x, 0))))

end

/-! ## The scaled metric -/

@[expose] public section

/-- Coordinate vector in chamber variables. -/
def leg (S : Stage) (h : ℝ) (θ : V 3) (X : ℝ) (a : Trip) : V 4 :=
  let m := meterE S
  tx (-(a.1 / h ^ 4)) (m.toR (h ^ 4 * X) • a.2.2 + (m.gain⁻¹ * (h ^ 4 * a.2.1)) • θ)

/-- Data to evaluate a scaled pairing. -/
structure Scene where
  S : Stage
  g : Fabric
  q : Trip
  h : ℝ
  u : ℝ
  θ : V 3
  X : ℝ

namespace Scene
variable (c : Scene)

def m := meterE c.S
def G := c.m.G (ge c.g) c.θ
def x := c.h ^ 4 * c.X

/- In `Q,B`, substitute the scaled meter readings through the appropriate
order, plus Taylor remainder for the interpolating metric. -/

def origin : Trip :=
  Meter.shrink (c.u ^ 4) c.q

def data : Trip :=
  c.m.advance (ge c.g) c.θ (c.h ^ 4) c.X c.origin

def Q : ℝ := c.data.1

def B : V 3 := c.data.2.2

def D : ℝ :=
  c.m.radial (ge c.g) c.θ c.x

def Y (a : Trip) : V 4 :=
  tx 0 (c.m.toR c.x • a.2.2 + (c.m.gain⁻¹ * (c.h ^ 4 * a.2.1)) • c.θ)

def mix (a : Trip) : ℝ :=
  c.D * a.2.1 + c.B ⬝ᵥ a.2.2

def pair (a a' : Trip) : ℝ :=
  2 * c.Q * a.1 * a'.1 + a.1 * c.mix a' + a'.1 * c.mix a +
    bil (c.G c.x) (c.Y a) (c.Y a')

end Scene

def Batch.scene (b : Batch) (w : V 4) (h u : ℝ) (θ : V 3) (X : ℝ) : Scene :=
  ⟨b.S, b.S.g + (h * u) • b.err w, b.q w (dir θ), h, u, θ, X⟩

/-- Scaled pairing. Exact at actual u = √l/h and at u=0. -/
def Batch.pair (b : Batch) (w : V 4) (h u : ℝ) (θ : V 3) (X : ℝ) (a a' : Trip) : ℝ :=
  (b.scene w h u θ X).pair a a'

end

/-! ## Exactness -/

namespace Scene
variable {c : Scene}

def Fits (c : Scene) : Prop :=
  c.m.read (ge c.g) c.θ = scale ((c.h * c.u) ^ 2) c.q

lemma Fits.entries (hc : c.Fits) :
    c.m.entries (ge c.g) c.θ c.x = Meter.shrink (c.h ^ 4) c.data := by
  refine Meter.advance_exact _ ?_
  refine hc.trans ?_
  rw [Meter.scale_eq, ← pow_mul, mul_pow]
  simp only [origin, Meter.shrink, mul_pow, mul_assoc, mul_smul]

lemma Fits.value (hc : c.Fits) :
    c.m.value (ge c.g) c.θ c.x = (c.h ^ 4) ^ 2 * c.Q :=
  congrArg Prod.fst hc.entries

lemma Fits.drift (hc : c.Fits) :
    c.m.drift (ge c.g) c.θ c.x = c.h ^ 4 • c.B :=
  congrArg (fun x => x.2.2) hc.entries

def T (c : Scene) : V 4 :=
  (c.h ^ 4)⁻¹ • tx c.m.orient 0

lemma split (c : Scene) (a : Trip) : leg c.S c.h c.θ c.X a = a.1 • c.T + c.Y a := by
  rw [T, Y, smul_smul]
  rw [← tx_smul, ← tx_add, add_zero, smul_zero, zero_add,
    show c.m.orient = -1 from rfl, mul_neg_one, ← div_eq_mul_inv]
  rfl

lemma symm (c : Scene) : (c.G c.x).IsSymm :=
  (back_symm ..).smul _

lemma Fits.tt (hc : c.Fits) (hh : c.h ≠ 0) :
    bil (c.G c.x) c.T c.T = 2 * c.Q := by
  have he : (c.G c.x) 0 0 = (c.h ^ 4) ^ 2 * c.Q * 2 :=
    (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hc.value
  rw [T, bil_smul_left, bil_smul_right, Meter.bil_time, he, dotProduct_zero,
    show c.m.orient = -1 from rfl]
  field_simp
  rw [add_zero, neg_neg]

lemma Fits.ty (hc : c.Fits) (hh : c.h ≠ 0)
    {a : Trip} (ha : c.θ ⬝ᵥ a.2.2 = 0) :
    bil (c.G c.x) c.T (c.Y a) = c.mix a := by
  have he : c.Y a = c.m.vector c.θ c.x (-(0.01 * (c.h ^ 4 * a.2.1))) (c.h ^ 4 * a.2.1) a.2.2 := by
    simp [Y, Meter.vector]
  have hm : c.m.orient * c.m.orient = 1 := by simp [m, meterE]
  rw [T, bil_smul_left, he, G, Meter.timeRow _ _ hm ha, hc.drift, smul_dotProduct, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hh), mix, D]
  ring

lemma Fits.pair (hc : c.Fits) (hh : c.h ≠ 0) {a a' : Trip}
    (ha : c.θ ⬝ᵥ a.2.2 = 0) (ha' : c.θ ⬝ᵥ a'.2.2 = 0) :
    c.pair a a' = bil (c.G c.x) (leg c.S c.h c.θ c.X a) (leg c.S c.h c.θ c.X a') := by
  rw [split, split]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
  rw [hc.tt hh, bil_comm c.symm (c.Y a) c.T, hc.ty hh ha, hc.ty hh ha', Scene.pair]
  ring

end Scene

namespace Batch

public lemma pair_actual {b : Batch} {w : V 4} (hc : b.Station w) (hl : 0 < b.l)
    {h u X : ℝ} {θ : V 3} (hh : h ≠ 0) (hu : h * u = √b.l) (hθ : rad θ = 1)
    {a a' : Trip} (ha : θ ⬝ᵥ a.2.2 = 0) (ha' : θ ⬝ᵥ a'.2.2 = 0) :
    b.pair w h u θ X a a' =
      bil ((meterE b.S).G (ge (b.g w)) θ (h ^ 4 * X)) (leg b.S h θ X a) (leg b.S h θ X a') := by
  rw [pair, scene, hu, ← split hl, dir_eq hθ]
  refine Scene.Fits.pair ?_ hh ha ha'
  change (meterE b.S).read _ θ = scale ((h * u) ^ 2) _
  rw [hu, sq_sqrt hl.le, hc.read θ hθ]

public lemma pair_zero {b : Batch} (hc : Double b.S)
    (w : V 4) {h X : ℝ} {θ : V 3} (hh : h ≠ 0) (hθ : rad θ = 1)
    {a a' : Trip} (ha : θ ⬝ᵥ a.2.2 = 0) (ha' : θ ⬝ᵥ a'.2.2 = 0) :
    b.pair w h 0 θ X a a' =
      bil ((meterE b.S).G (ge b.S.g) θ (h ^ 4 * X)) (leg b.S h θ X a) (leg b.S h θ X a') := by
  obtain ⟨he, _, hc⟩ := hc
  rw [pair, scene, mul_zero, zero_smul, add_zero]
  refine Scene.Fits.pair ?_ hh ha ha'
  change (meterE b.S).read (ge b.S.g) θ = scale ((h * 0) ^ 2) _
  rw [readE hc hθ]
  simp [he, scale]

end Batch

public lemma leg_eq (S : Stage) (h : ℝ) (θ : V 3) (X : ℝ) (a : Trip) :
    leg S h θ X a = (meterE S).vector θ (h ^ 4 * X)
      (a.1 / h ^ 4 - 0.01 * (h ^ 4 * a.2.1)) (h ^ 4 * a.2.1) a.2.2 := by
  rw [Meter.vector, sub_add_cancel, show (meterE S).orient = -1 from rfl, neg_one_mul]
  rfl

/-! ## At zero scale -/

namespace Scene
variable {c : Scene} (hc : Double c.S) (hg : c.g = c.S.g)
  (hz : c.h = 0) (hθ : rad c.θ = 1)

include hc hg hz hθ

lemma qof :
    c.Q = c.S.coef * c.X ^ 2 + c.u ^ 4 * c.q.2.1 * c.X + (c.u ^ 4) ^ 2 * c.q.1 := by
  obtain ⟨_, _, h⟩ := hc
  rw [Q, data, m, hz, zero_pow (by decide : 4 ≠ 0), hg, Meter.advance_round h hθ]
  rfl

lemma Bof : c.B = c.u ^ 4 • c.q.2.2 := by
  obtain ⟨_, _, h⟩ := hc
  rw [B, data, m, hz, zero_pow (by decide : 4 ≠ 0), hg, Meter.advance_round h hθ]
  rfl

lemma Dof : c.D = -1 := by
  obtain ⟨he, _, h⟩ := hc
  have hx : c.x = 0 := by simp [x, hz]
  rw [D, m, hg, hx, (round_nearE h).self_of_nhds.radial hθ, h.qE_zero, he, mul_zero, sub_zero]

lemma bil_of {a a' : Trip} (ha : c.θ ⬝ᵥ a.2.2 = 0) (ha' : c.θ ⬝ᵥ a'.2.2 = 0) :
    bil (c.G c.x) (c.Y a) (c.Y a') = a.2.2 ⬝ᵥ a'.2.2 := by
  obtain ⟨_, _, h⟩ := hc
  have hx : c.x = 0 := by simp [x, hz]
  simpa [Meter.vector, G, m, hx, hg, Y, hz] using
    (round_nearE h).self_of_nhds.formula hθ ha ha' 0 0 0 0

lemma pair_of {a a' : Trip} (ha : c.θ ⬝ᵥ a.2.2 = 0) (ha' : c.θ ⬝ᵥ a'.2.2 = 0)
    {n : Neck} (hn : n.c = c.S.coef) {s w : ℝ} (hq : c.q = target n s w c.θ) :
    c.pair a a' = profile n s w (c.u ^ 4) c.θ c.X a.1 a.2.1 a.2.2 a'.1 a'.2.1 a'.2.2 := by
  rw [pair, mix, mix, bil_of hc hg hz hθ ha ha',
    qof hc hg hz hθ, Dof hc hg hz hθ, Bof hc hg hz hθ, ← hn, hq, neg_one_mul, neg_one_mul]
  rfl

end Scene

/-! ## Smooth convergence of scenes -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {p : E}

namespace Scene

structure Tends (k : ℕ) (c : Hy (E → Scene)) (c₀ : E → Scene) (p : E) : Prop where
  G : TendsCAt (k + 2 : ℕ) uf (fun _ y => (c y.1).G y.2) (fun y => (c₀ y.1).G y.2) (p, 0)
  R : TendsCAt (k + 2 : ℕ) uf (fun _ y => (c y.1).m.toR y.2) (fun y => (c₀ y.1).m.toR y.2) (p, 0)
  gain : TendsCAt k uf (fun _ y => (c y).m.gain⁻¹) (fun y => (c₀ y).m.gain⁻¹) p
  θ : TendsCAt (k + 2 : ℕ) uf (fun _ y => (c y).θ) (fun y => (c₀ y).θ) p
  h : TendsCAt k uf (fun _ y => (c y).h) (fun y => (c₀ y).h) p
  u : TendsCAt k uf (fun _ y => (c y).u) (fun y => (c₀ y).u) p
  X : TendsCAt k uf (fun _ y => (c y).X) (fun y => (c₀ y).X) p
  q : TendsCAt k uf (fun _ y => (c y).q) (fun y => (c₀ y).q) p
  zero : (c₀ p).h = 0

namespace Tends
variable {c : Hy (E → Scene)} {c₀ : E → Scene} (hc : Tends k c c₀ p)
include hc

omit hc in lemma lower : (k : ℕ∞ω) ≤ (k + 2 : ℕ) := by simp

lemma atX {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E × ℝ → F)} {f₀ : E × ℝ → F}
    (hf : TendsCAt k uf @f f₀ (p, 0)) :
    TendsCAt k uf (fun _ y => f (y, (c y).x)) (fun y => f₀ (y, (c₀ y).x)) p := by
  rw [← show (c₀ p).x = 0 by simp [x, hc.zero]] at hf
  exact (tendsCAt_id.prodMk ((hc.h.pow 4).mul hc.X)).andThen hf

lemma Q : TendsCAt k uf (fun _ y => (c y).Q) (fun y => (c₀ y).Q) p := by
  have ht := hc.G.post (g := fun A => A 0 0 / 2) (by fun_prop)
  have hs := hc.atX (tends_dslope k (tends_dslope (k + 1) ht))
  have hu := hc.u.pow 4
  exact ((hs.mul (hc.X.pow 2)).add ((hu.mul hc.q.snd.fst).mul hc.X)).add
    ((hu.pow 2).mul hc.q.fst)

lemma B : TendsCAt k uf (fun _ y => (c y).B) (fun y => (c₀ y).B) p := by
  have hp := (hc.G.prodMk hc.θ.fst').post (g := fun y => project y.2 (sp (y.1 0)))
    (by unfold project dotProduct sp; fun_prop)
  have hd := ((tendsCAt_fixed (c := -1)).mul hc.R).smul hp
  have hs := hc.atX (tends_dslope k (hd.of_le (Nat.cast_le.mpr (by omega))))
  exact ((hc.u.pow 4).smul hc.q.snd.snd).add (hc.X.smul hs)

lemma D : TendsCAt k uf (fun _ y => (c y).D) (fun y => (c₀ y).D) p := by
  have hd := (hc.G.prodMk hc.θ.fst').post (g := fun y => (-1) * (sp (y.1 0) ⬝ᵥ y.2))
    (by unfold dotProduct sp; fun_prop)
  unfold Scene.D Meter.radial
  simp only [div_eq_mul_inv]
  exact (hc.atX (hd.of_le lower)).mul hc.gain

variable {a a' : Hy (E → Trip)} {a₀ a₀' : E → Trip}
    (ha : TendsCAt k uf @a a₀ p)
include ha

lemma mix :
    TendsCAt k uf (fun _ y => (c y).mix (a y)) (fun y => (c₀ y).mix (a₀ y)) p :=
  (hc.D.mul ha.snd.fst).add ((hc.B.prodMk ha.snd.snd).post
    (contDiffAt_fst.dotProduct contDiffAt_snd))

lemma Y :
    TendsCAt k uf (fun _ y => (c y).Y (a y)) (fun y => (c₀ y).Y (a₀ y)) p := by
  have hr := (hc.atX (hc.R.of_le lower)).smul ha.snd.snd
  exact (hr.add ((hc.gain.mul ((hc.h.pow 4).mul ha.snd.fst)).smul (hc.θ.of_le lower))).post
    (contDiffAt_const.tx contDiffAt_id)

lemma pair (ha' : TendsCAt k uf @a' a₀' p) :
    TendsCAt k uf (fun _ y => (c y).pair (a y) (a' y))
      (fun y => (c₀ y).pair (a₀ y) (a₀' y)) p := by
  have hg := hc.atX (hc.G.of_le lower)
  have hb := (hg.prodMk ((hc.Y ha).prodMk (hc.Y ha'))).post
    (contDiffAt_fst.bil contDiffAt_snd.fst contDiffAt_snd.snd)
  have ht := (((tendsCAt_fixed (c := 2)).mul hc.Q).mul ha.fst).mul ha'.fst
  exact ((ht.add (ha.fst.mul (hc.mix ha'))).add (ha'.fst.mul (hc.mix ha))).add hb

end Tends
end Scene

/-! ## The smooth scaling limit -/

public lemma Double.bE_pos {S : Stage} (h : Double S) : 0 < S.bE 0 :=
  h.dry.bE_pos (edgeE h.dry)

public lemma Double.gain_neg {S : Stage} (h : Double S) : (meterE S).gain < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) h.dry.b_pos

namespace Focus
variable {J : ℕ} {b : Hy Batch} {S : Stage} {n : ℝ → Neck} (hf : Focus J b S n)
include hf

public lemma gain : Near (𝓝 (meterE S).gain) (meterE b.S).gain :=
  hf.b_near.tendsto.const_mul _

public lemma toR {x : Hy (E → ℝ)} {x₀ : E → ℝ} (hx : TendsCAt k uf @x x₀ p) :
    TendsCAt k uf (fun _ y => (meterE b.S).toR (x y)) (fun y => (meterE S).toR (x₀ y)) p :=
  tendsCAt_fixed.add ((hx.sub tendsCAt_fixed).div (tendsCAt_const hf.gain.tendsto)
    hf.double₀.gain_neg.ne)

variable {w : Hy (ℝ → V 4)} {w₀ : ℝ → V 4}
  {h : Hy ℝ} {t u : Hy (E → ℝ)} {t₀ u₀ : E → ℝ}

lemma interp (hk : k ≤ J + 8)
    (hh : Near (𝓝 0) h) (ht : TendsCAt k uf @t t₀ p) (hu : TendsCAt k uf @u u₀ p)
    (hw : Tune J w w₀ (t₀ p))
    {z : Hy (E → V 4)} {z₀ : E → V 4} (hz : TendsCAt k uf @z z₀ p) :
    TendsCAt k uf (fun _ y => ge (b.S.g + (h * u y) • b.err (w (t y))) (z y))
      (fun y => ge S.g (z₀ y)) p := by
  have hk' : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hp := hz.post ((contDiff_place .e).of_le hk').contDiffAt
  have hfr := hz.post ((contDiff_frame .e).of_le hk').contDiffAt
  have hp₀ : place .e (z₀ p) ∈ X := place_ne _ _
  have hs := hp.andThen ((hf.seed _ hp₀).of_le (Nat.cast_le.mpr hk))
  have he := (ht.prodMk hp).andThen ((hf.err hw _ hp₀).of_le (Nat.cast_le.mpr hk))
  have hg := (hs.add (((tendsCAt_const hh.tendsto).mul hu).smul he)).post
    EAlg.mat.contDiff.contDiffAt
  simp only [Pi.zero_apply, smul_zero, add_zero] at hg
  have hcd : ContDiff ℝ k (fun q : Mat 4 4 × Mat 4 4 => pull q.1 q.2) :=
    (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  exact (hg.prodMk hfr).post hcd.contDiffAt

public lemma scale (hk : k ≤ J + 6)
    (hh : Near (𝓝 0) h) (ht : TendsCAt (k + 2 : ℕ) uf @t t₀ p)
    (hw : Tune J w w₀ (t₀ p))
    (hu : TendsCAt (k + 2 : ℕ) uf @u u₀ p)
    {θ : Hy (E → V 3)} {θ₀ : E → V 3} (hθ : TendsCAt (k + 2 : ℕ) uf @θ θ₀ p)
    {X : Hy (E → ℝ)} {X₀ : E → ℝ} (hX : TendsCAt k uf @X X₀ p)
    {a a' : Hy (E → Trip)} {a₀ a₀' : E → Trip}
    (ha : TendsCAt k uf @a a₀ p) (ha' : TendsCAt k uf @a' a₀' p)
    (htang : ∀ᶠ y in 𝓝 p, rad (θ₀ y) = 1 ∧
      θ₀ y ⬝ᵥ (a₀ y).2.2 = 0 ∧ θ₀ y ⬝ᵥ (a₀' y).2.2 = 0) :
    TendsCAt k uf (fun _ y => b.pair (w (t y)) h (u y) (θ y) (X y) (a y) (a' y))
      (fun y => profile (n (w₀ (t₀ y) 0)) (w₀ (t₀ y) 3) (w₀ (t₀ y) 2) ((u₀ y) ^ 4) (θ₀ y) (X₀ y)
        (a₀ y).1 (a₀ y).2.1 (a₀ y).2.2 (a₀' y).1 (a₀' y).2.1 (a₀' y).2.2) p := by
  have hle : k + 2 ≤ J + 8 := by omega
  have hr := hf.toR (k := k + 2) (tendsCAt_snd (p := (p, 0)))
  let c : Hy (E → Scene) := fun y => b.scene (w (t y)) h (u y) (θ y) (X y)
  let c₀ (y : E) : Scene :=
    ⟨S, S.g, target (n (w₀ (t₀ y) 0)) (w₀ (t₀ y) 3) (w₀ (t₀ y) 2) (dir (θ₀ y)), 0, u₀ y, θ₀ y, X₀ y⟩
  have hc : Scene.Tends k c c₀ p := by
    refine { G := ?_, R := hr
             gain := tendsCAt_const (hf.gain.tendsto.inv₀ hf.double₀.gain_neg.ne)
             θ := hθ, h := tendsCAt_const hh.tendsto, u := hu.of_le Scene.Tends.lower
             X := hX, q := ?_, zero := rfl }
    · have hz := (hr.smul hθ.fst').post ((contDiffAt_const (c := 0)).tx contDiffAt_id)
      have hn := (hf.bE.of_le (Nat.cast_le.mpr hle)).inv hf.double₀.bE_pos.ne'
      have hn' := (tendsCAt_snd (p := (p, 0))).andThen hn
      exact hn'.smul (hf.interp hle hh ht.fst' hu.fst' hw hz)
    · have hq := hf.reading hw _ htang.self_of_nhds.1
      exact ((ht.prodMk hθ).andThen (hq.of_le (Nat.cast_le.mpr hle))).of_le Scene.Tends.lower
  refine (hc.pair ha ha').congr (.of_forall fun _ => rfl) ?_
  filter_upwards [htang] with y hy
  exact Scene.pair_of hf.double₀ rfl rfl hy.1 hy.2.1 hy.2.2 (hf.c _) (by simp [c₀, dir_eq hy.1])

end Focus

/-! ## Model fit -/

public lemma ge_atTime {g : Fabric} (h : Render.IsCSS g) (t : ℝ) (x : V 3) :
    ge g (tx t x) = ge g (tx 0 x) :=
  steady_back (fun _ ha _ => congrFun (h _ ha) _) .e t x

namespace Core

def push (C : ℝ) (y : V 3) (v : V 4) : Trip :=
  (v 0, Neck.dX C y (sp v), Neck.dθ y (sp v))

def metric (C : ℝ) (b : Batch) (w : V 4) (z : V 4) : Mat 4 4 :=
  Matrix.of fun i j =>
    b.pair w (√b.l) 1 (angle (sp z)) (Neck.X C (sp z))
      (push C (sp z) (Pi.single i 1)) (push C (sp z) (Pi.single j 1))

variable {C : ℝ}

lemma tangent {y : V 3} (hy : y ≠ 0) (v : V 4) :
    angle y ⬝ᵥ (push C y v).2.2 = 0 := by
  simp [push, Neck.dθ, fderiv_angle hy, dotProduct_smul, dotProduct_sub, ← rad_sq]

section
variable {b : Batch} (hl : 0 < b.l) (hs : ratio C b.S b.l ∈ Ioo 0 1)
  {z : V 4} (hz : rad (sp z) ∈ Icc 0.15 0.204)
include hl hs hz

omit hs hz in lemma gain :
    (meterE b.S).gain⁻¹ * ((√b.l) ^ 4 * -C) = ratio C b.S b.l := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt hl.le]
  simp only [meterE, ratio]
  ring

lemma r :
    (meterE b.S).toR ((√b.l) ^ 4 * Neck.X C (sp z)) =
      (rear C b.S b.l).r (rad (sp z)) := by
  rw [rear, Rechart.neck_r hs hz, ← gain hl, Meter.toR,
    show (meterE b.S).r0 = 0.17 from rfl, show (meterE b.S).x0 = 0 from rfl, Neck.X]
  ring

lemma leg_push (v : V 4) :
    fderiv ℝ (rear C b.S b.l).onE (Clock.read (-1 / (√b.l) ^ 4) 0 z)
        (fderiv ℝ (Clock.read (-1 / (√b.l) ^ 4) 0) z v) =
      leg b.S (√b.l) (angle (sp z)) (Neck.X C (sp z)) (push C (sp z) v) := by
  have hy := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1)
  have hd : deriv (rear C b.S b.l).r (rad (sp z)) = ratio C b.S b.l := by
    rw [rear, (Rechart.neck_r_nhds hs hz).deriv_eq]
    simp
  rw [Rechart.fderiv_onE, Clock.fderiv_read _ (by fun_prop), tx_zero, Clock.read_sp, sp_tx,
    Rechart.fderiv_space _ hy, hd]
  dsimp only [leg, push, Neck.dX, Neck.dθ]
  rw [fderiv_angle hy, angle_eq_dir hy, r hl hs hz, smul_smul,
    ← mul_assoc ((√b.l) ^ 4), ← mul_assoc, gain hl]
  congr 1
  · simp; ring
  · rw [add_comm, div_eq_mul_inv]

lemma exact_metric {w : V 4} (hw : b.Station w) :
    metric C b w z =
      (b.S.bE ((√b.l) ^ 4 * Neck.X C (sp z)))⁻¹ •
        Clock.back (-1 / (√b.l) ^ 4) 0 (ge ((rear C b.S b.l).fabric (b.g w))) z := by
  have hy := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1)
  ext i j
  refine Eq.trans ?_ (bil_single _ i j)
  rw [metric, Matrix.of_apply,
    Batch.pair_actual hw hl (sqrt_pos_of_pos hl).ne' (mul_one _) (rad_angle _)
      (tangent hy _) (tangent hy _), Meter.G,
    Clock.back, Coord.pullback, Rechart.ge_fabric_apply]
  rw [smul_bil, smul_bil, bil_pull, bil_pull]
  simp only [jacmat_mulVec, leg_push hl hs hz]
  rw [r hl hs hz, Rechart.onE, Rechart.space, Clock.read_sp, angle_eq_dir hy]
  rw [ge_atTime hw.css (Clock.read _ _ _ 0)]
  rfl

end

lemma tends {b : Hy Batch} {S : Stage} {J : ℕ} {n : ℝ → Neck}
    (hf : Focus J b S n)
    {d k s : Hy ℝ} {d₀ k₀ s₀ t₀ : ℝ}
    (hw : Tune J (fun t => knobs d k (s, t)) (fun t => knobs d₀ k₀ (s₀, t)) t₀)
    {z : V 4} (hz : sp z ≠ 0) :
    TendsCAt (J + 5 : ℕ) uf (fun _ y => metric C b (knobs d k (s, y.1)) y.2)
      (fun y => (n d₀).metric C s₀ y.1 y.2) (t₀, z) := by
  have hh : Near (𝓝 0) (√b.l) := by simpa [Near] using hf.tiny.tendsto.sqrt
  have hi : TendsCAt (J + 5 + 2 : ℕ) uf (fun _ => id) id (t₀, z) := tendsCAt_id
  have high := hi.snd.post contDiff_sp.contDiffAt
  have low := high.of_le Scene.Tends.lower
  have hp (v : V 4) :
      TendsCAt (J + 5 : ℕ) uf (fun _ y => push C (sp y.2) v)
        (fun y => push C (sp y.2) v) (t₀, z) :=
    tendsCAt_fixed.prodMk ((Neck.tends_dX tendsCAt_fixed low hz _).prodMk (Neck.tends_dθ low hz _))
  have hp' (v v' : V 4) := hf.scale (k := J + 5) (by omega) hh hi.fst hw
    (tendsCAt_fixed (c := 1)) (high.post (contDiffAt_angle hz))
    (Neck.tends_X (tendsCAt_fixed (c := C)) low hz) (hp v) (hp v') (by
      filter_upwards [high.contDiffAt.continuousAt.eventually_ne hz] with _ hy
      exact ⟨rad_angle _, tangent hy _, tangent hy _⟩)
  refine TendsCAt.pi fun i => .pi fun j => ?_
  refine (hp' (Pi.single i 1) (Pi.single j 1)).congr (.of_forall fun _ => rfl)
    (.of_forall fun y => ?_)
  rw [one_pow]
  exact profile_form (n d₀) s₀ y.1 C (sp y.2) (Pi.single i 1) (Pi.single j 1)

def Close (k : ℕ) (τ : ℝ) (f g : ℝ × V 4 → Mat 4 4) (z : ℝ × V 4) : Prop :=
  ContDiffAt ℝ k f z ∧ ContDiffAt ℝ k g z ∧ jnorm k (f - g) z ≤ τ

lemma Close.from_shift {f g : ℝ × V 4 → Mat 4 4} {z δ : ℝ × V 4} {τ : ℝ}
    (hf : ∀ y, f (y + δ) = f y) (hg : ∀ y, g (y + δ) = g y) (h : Close k τ f g (z + δ)) :
    Close k τ f g z := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Function.comp_def, hf] using
      h.1.comp z (contDiffAt_id.add contDiffAt_const)
  · simpa [Function.comp_def, hg] using
      h.2.1.comp z (contDiffAt_id.add contDiffAt_const)
  · have e : (fun y => (f - g) (y + δ)) = f - g := by ext; simp [hf, hg]
    exact (jnorm_comp_add_right k (f - g) δ z).trans_le h.2.2 |>.trans' (le_of_eq (by rw [e]))

lemma close_limit {τ : ℝ} (hτ : 0 < τ)
    {f g : Hy (ℝ × V 4 → Mat 4 4)} {f₀ : ℝ × V 4 → Mat 4 4}
    {z : Hy (ℝ × V 4)} {z₀ : ℝ × V 4} (hz : Near (𝓝 z₀) z)
    (hf : TendsCAt k uf @f f₀ z₀) (hg : TendsCAt k uf @g f₀ z₀) :
    Ev (Close k τ f g z) :=
  ev_and.mpr ⟨hz.index_pair.ev (hf.eventually_contDiffAt le_rfl (by simp)),
    ev_and.mpr ⟨hz.index_pair.ev (hg.eventually_contDiffAt le_rfl (by simp)),
    (hz.index_pair.map ((hf.sub hg).tendsto_jnorm le_rfl)).mem
      (Iic_mem_nhds (by change jnorm _ (f₀ - f₀) _ < _; rwa [sub_self, jnorm_zero_fun]))⟩⟩

lemma fitClock {J : ℕ} {τ μ : ℝ} {n : Neck} {g : ℝ × ℝ → Bichar.Met}
    (hμ : 0 < μ) (h : ℝ × ℝ → Bichar.Met)
    (steady : ∀ p, SteadyMetric (h p))
    (clock : ∀ p ∈ Tuning.box, ∀ z ∈ shell 0.159 0.181,
      ∃ a : ℝ, 0 < a ∧ h p z = a • Clock.back (-1 / μ) 0 (g p) z)
    (hc : ∀ p ∈ Tuning.box, ∀ z ∈ shell 0.159 0.181, Close (J + 5) τ
      (fun y => h (p.1, y.1) y.2) (fun y => n.metric C p.1 y.1 y.2) (p.2, z)) :
    FitClock τ J n C μ g := by
  refine ⟨⟨h, fun p _ => steady p, fun p hp => ⟨μ, hμ, clock p hp⟩,
    fun p z hp hz => (hc p hp z hz).1, fun p z hp hz => jnorm_le_iff.mp (hc p hp z hz).2.2⟩,
    fun s hs => ⟨h (s, 0), steady _, fun z hz => ?_⟩⟩
  have hp : (s, 0) ∈ Tuning.box := ⟨hs, by constructor <;> norm_num⟩
  obtain ⟨hf, hg, bound⟩ := hc _ hp z hz
  let i := ContinuousLinearMap.inr ℝ ℝ (V 4)
  refine ⟨clock _ hp z hz, hf.comp z i.contDiff.contDiffAt,
    (jnorm_comp_clm i (hf.sub hg)).trans ?_⟩
  rw [max_eq_left (ContinuousLinearMap.norm_inr_le_one ..), one_pow, one_mul]
  exact bound

variable {b : Hy Batch} {S : Stage} {J : ℕ} {n : ℝ → ℝ → Neck} {τ γ H δ : ℝ} {creased : Bool}
  (hf : Focus J b S (fun d => n d S.coef))
  (hn : Book γ H δ creased n)

include hf hn

lemma close (hτ : 0 < τ)
    {d k : Hy ℝ} (hd : Ev (|d| ≤ 1/2)) (hk : Ev (|k| ≤ 1)) :
    Ev (∀ p ∈ Tuning.box, ∀ z ∈ shell 0.159 0.181, Close (J + 5) τ
      (fun y => metric C b (knobs d k (p.1, y.1)) y.2)
      (fun y => (n d b.S.coef).metric C p.1 y.1 y.2) (p.2, z)) := by
  simp only [ev_forall, ev_imp]
  intro p hp z hz
  obtain ⟨d₀, -, hd₀⟩ := isCompact_Icc.exists_near (hd.mono abs_le.mp)
  obtain ⟨k₀, -, hk₀⟩ := isCompact_Icc.exists_near (hk.mono abs_le.mp)
  obtain ⟨p₀, hp₀, hp'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_near hp
  obtain ⟨x, -, hx⟩ := (isCompact_rad_le _).exists_near (ev_and.mp hz).2
  let Δ : Hy (ℝ × V 4) := (0, tx (-(z 0)) 0)
  have hz' : Near (𝓝 (p₀.2, tx 0 x)) ((p.2, z) + Δ) := by
    have ht := hx.map (continuousAt_const.tx continuousAt_id (f := fun _ => 0))
    refine (hp'.snd.prodMk ht).congr (.of_forall ?_)
    intro i
    simp [Δ]
    rw [← tx_sp (z + _)]
    simp [sp_add]
  have hne : sp (tx 0 x) ≠ 0 := by
    rw [sp_tx, ← rad_pos_iff]
    exact lt_of_lt_of_le (by norm_num)
      ((hx.map continuous_rad.continuousAt).closed isClosed_Icc hz).1
  have ht := tends (C := C) hf (Tune.detune J hd₀ hk₀ hp'.fst hd hk (ev_and.mp hp).1
    ((abs_le.mpr hp₀.2).trans_lt (by norm_num))) hne
  have hle : ((J + 5 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hs := hf.double₀.dry.curvature
  have pre := (tendsCAt_const (n := (J + 5 : ℕ)) hd₀.tendsto).prodMk
    ((tendsCAt_const hf.coef_near.tendsto).prodMk
      (tendsCAt_snd (p := (p₀.2, angle (sp (tx 0 x))))))
  have hmodel := Neck.tends_metric (x := p₀.2) (C := fun _ _ => C)
    (n := fun (i : UIdx) _ => n (@d i) (@b i).S.coef) (n₀ := fun _ => n d₀ S.coef)
    (by simp only [hn.c]; exact tendsCAt_const hf.coef_near.tendsto)
    (by rw [hn.c]; exact curv_pos hs)
    tendsCAt_fixed (tendsCAt_const hp'.fst.tendsto) tendsCAt_id hne
    (pre.post ((hn.k_cd _ _ hs _ (rad_angle _)).of_le hle))
    (pre.post ((hn.F_cd _ _ hs _ (rad_angle _)).of_le hle))
    (pre.post ((hn.B_cd _ _ hs _ (rad_angle _)).of_le hle))
  have hc := close_limit hτ hz' ht hmodel
  filter_upwards [hc] with _ hc'
  refine Close.from_shift ?_ ?_ hc'
  · intro y; simp [metric, Δ, sp_add]
  · intro y; ext i j; simp [Neck.metric, Δ, sp_add]

public lemma fits (hτ : 0 < τ) (hC : 0 < C) :
    Ev (∀ d k : ℝ, |d| ≤ 1 / 2 → |k| ≤ 1 →
      FitClock τ J (n d b.S.coef) C (b.l ^ 2) (fun p =>
        ge ((rear C b.S b.l).fabric (b.g (knobs d k p))))) := by
  have hn' : Ev (∀ z ∈ shell 0.159 0.181,
      0 < b.S.bE ((√b.l) ^ 4 * Neck.X C (sp z))) := by
    simp only [ev_forall, ev_imp]
    intro z hz
    obtain ⟨r, -, hr⟩ := isCompact_Icc.exists_near hz
    have hx := (hr.tendsto.sub_const 0.17).const_mul (-C)
    have ht := (hf.tiny.tendsto.sqrt.pow 4).mul hx
    rw [sqrt_zero, zero_pow (by decide : 4 ≠ 0), zero_mul] at ht
    exact (hf.bE.near ht).mem (Ioi_mem_nhds hf.double₀.bE_pos)
  simp only [ev_forall, ev_imp]
  intro d k hd hk
  filter_upwards [close (C := C) hf hn hτ hd hk, hf.ok, hf.positive,
    hf.ratio_mem hC, hn', hd, hk] with _ he h hl hs hn' hd hk
  have e : (√b.l) ^ 4 = b.l ^ 2 := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_sqrt hl.le]
  rw [← e]
  refine fitClock (by positivity) (fun p => metric C b (knobs d k p)) ?_ ?_ he
  · intro p t; funext z; simp [Bichar.shift, metric, sp_add]
  · exact fun p hp z hz => ⟨_, inv_pos.mpr (hn' z hz),
      exact_metric hl hs (Icc_subset_Icc (by norm_num) (by norm_num) hz)
        (h _ (knobs_mem_box hd hk hp))⟩

end Core

/-! ## Spacelike shoulders -/

@[expose] public section

def Ample (n : ℝ → Neck) (K : ℝ) : Prop :=
  1 ≤ K ∧
    ∀ χ, 0 ≤ χ → K * χ ≤ 1 →
    ∀ w ∈ box, ∀ θ, rad θ = 1 → ∀ X, |X| = 1 →
      Spare (n (w 0)) (w 3) (w 2) χ θ X

lemma Book.ample {γ H δ : ℝ} {crease : Bool} {f : ℝ → ℝ → Neck}
    (h : Book γ H δ crease f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c ∈ Curv, Ample (fun d => f d c) K := by
  obtain ⟨K, hK, h⟩ := h.spare
  exact ⟨K, hK, fun c hc => ⟨hK, fun χ hn hχ => h χ hn hχ c hc⟩⟩

/-- Spacelike shoulders before rear stretching. -/
def Shoulders (S : Stage) (g : Fabric) (l K : ℝ) : Prop :=
  ∀ r ∈ Icc 0.112 0.205, K * l ^ 2 ≤ |(meterE S).toX r| → Geometry.Radial (ge g) r

lemma radialAt_iff {g : V 4 → Mat 4 4} {z : V 4} (hne : sp z ≠ 0) :
    RadialAt g z ↔ (Cone.ofSlice (g z)).temporal (tx 0 (sp z)) := by
  rw [← rising_rad hne]
  simp only [RadialAt, Cone.temporal, grad_dot, Rising]

end

namespace Shoulder
open Cone.Extensions

section
variable {S : Stage} {θ : V 3} {X h : ℝ} {g : Mat 4 4}

lemma spacelike (hh : 0 < h) (hr : 0 < (meterE S).toR (h ^ 4 * X))
    (hpos : ∀ a : ℝ × V 3, ‖a‖ = 1 → θ ⬝ᵥ a.2 = 0 →
      let v := leg S h θ X (a.1, 0, a.2); 0 < bil g v v) :
    SpacelikeKer g (tx 0 θ) := by
  intro v hv hn
  let r := (meterE S).toR (h ^ 4 * X)
  let a := (-(h ^ 4 * v 0), r⁻¹ • sp v)
  have ha (t : ℝ) : leg S h θ X ((t • a).1, 0, (t • a).2) = t • v := by
    simp only [leg, a, Prod.smul_fst, smul_eq_mul, Prod.smul_snd, mul_zero, zero_smul, add_zero]
    rw [smul_comm _ t, smul_inv_smul₀ hr.ne',
      show -(t * -(h ^ 4 * v 0) / h ^ 4) = t * v 0 by field_simp,
      tx_smul, tx_sp]
  have hne : a ≠ 0 := by
    intro he
    apply hn
    simpa [he, leg] using (ha 1).symm
  rw [← tx_sp v, dot_tx, zero_mul, zero_add] at hv
  have ht := hpos (‖a‖⁻¹ • a) (by simp [norm_smul, hne]) (by simp [a, dotProduct_smul, hv])
  dsimp only at ht
  rw [ha, bil_smul_left, bil_smul_right, ← mul_assoc, ← sq] at ht
  exact pos_of_mul_pos_right ht (sq_nonneg _)

lemma temporal (hh : 0 < h) (hr : 0 < (meterE S).toR (h ^ 4 * X))
    (hg : Sliced g) (hn : (meterE S).gain < 0) (hθ : rad θ = 1)
    (hpos : ∀ a : ℝ × V 3, ‖a‖ = 1 → θ ⬝ᵥ a.2 = 0 →
      let v := leg S h θ X (a.1, 0, a.2); 0 < bil g v v)
    {s : ℝ} (hs : s < 0)
    (hwit : let v := leg S h θ X (-1, s, 0); bil g v v < 0) :
    (Cone.ofSlice g).temporal (tx 0 θ) := by
  have ht : (Cone.ofSlice g).time (leg S h θ X (-1, s, 0)) :=
    ⟨hwit, by simp only [leg, tx_zero, neg_div, neg_neg]; positivity⟩
  rw [hg.good.temporal_iff_bil ht, ← hg.good.spacelikeKer_iff]
  refine ⟨spacelike hh hr hpos, ?_⟩
  simp [leg, dot_tx, dotProduct_smul, ← rad_sq, hθ]
  exact mul_pos_of_neg_of_neg (inv_neg''.mpr hn)
    (mul_neg_of_pos_of_neg (pow_pos hh _) hs)

end

def Test (b : Batch) (w : V 4) (h u : ℝ) (θ : V 3) (X : ℝ) : Prop :=
  (∀ a : ℝ × V 3, ‖a‖ = 1 → θ ⬝ᵥ a.2 = 0 →
    0 < b.pair w h u θ X (a.1, 0, a.2) (a.1, 0, a.2)) ∧
  ∃ s < (0 : ℝ), b.pair w h u θ X (-1, s, 0) (-1, s, 0) < 0

lemma result {b : Batch} {w : V 4} (hst : b.Station w) (hb : Cyl.Base (b.g w)) (hl : 0 < b.l)
    {θ : V 3} (hθ : rad θ = 1) {h u r X : ℝ} (hh : 0 < h) (hu : h * u = √b.l)
    (he : (meterE b.S).toR (h ^ 4 * X) = r) (hr : 0.112 ≤ r)
    (hn : (meterE b.S).gain < 0) (hN : 0 < b.S.bE (h ^ 4 * X)) (ht : Test b w h u θ X) :
    (Cone.ofSlice (ge (b.g w) (tx 0 (r • θ)))).temporal (tx 0 (r • θ)) := by
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hp (a : Trip) (ha : θ ⬝ᵥ a.2.2 = 0) :
      b.pair w h u θ X a a =
        (b.S.bE (h ^ 4 * X))⁻¹ * bil (ge (b.g w) (tx 0 (r • θ)))
          (leg b.S h θ X a) (leg b.S h θ X a) := by
    rw [Batch.pair_actual hst hl hh.ne' hu hθ ha ha, Meter.G, smul_bil, he]
    rfl
  have hsp : 0.112 ≤ rad (sp (tx 0 (r • θ))) := by simpa [rad_smul, abs_of_pos hr', hθ]
  obtain ⟨ht, s, hs, hw⟩ := ht
  rw [show tx 0 (r • θ) = r • tx 0 θ by rw [← tx_smul, mul_zero]]
  rw [Cone.temporal_smul_iff _ hr', ← tx_smul, mul_zero]
  refine temporal hh (he.trans_gt hr') (hb.sliced_e hsp) hn hθ ?_ hs ?_
  · intro a ha hd
    have := ht a ha hd
    rw [hp _ hd] at this
    exact pos_of_mul_pos_right this (inv_nonneg.mpr hN.le)
  · rw [hp _ (by simp)] at hw
    exact neg_of_mul_neg_right hw (inv_nonneg.mpr hN.le)

variable {J : ℕ} {b : Hy Batch} {S : Stage} {n : ℝ → Neck} (hf : Focus J b S n)
  {w : Hy (V 4)} (hw : Ev (w ∈ box)) {θ : Hy (V 3)} {θ₀ : V 3}
include hf hw

lemma test {h u X : Hy ℝ} {u₀ X₀ : ℝ} {w₀ : V 4}
    (hw' : Near (𝓝 w₀) w) (hθ : Near (𝓝 θ₀) θ) (hθ' : rad θ₀ = 1)
    (hh : Near (𝓝 0) h) (hu : Near (𝓝 u₀) u) (hx : Near (𝓝 X₀) X)
    (hs : Spare (n (w₀ 0)) (w₀ 3) (w₀ 2) (u₀ ^ 4) θ₀ X₀) :
    Ev (Test b w h u θ X) := by
  have hp {a : Hy Trip} {a₀ : Trip} (ha : Near (𝓝 a₀) a) (ha' : θ₀ ⬝ᵥ a₀.2.2 = 0) :
      Near (𝓝 (profile (n (w₀ 0)) (w₀ 3) (w₀ 2) (u₀ ^ 4) θ₀ X₀ a₀.1 a₀.2.1 a₀.2.2
        a₀.1 a₀.2.1 a₀.2.2)) (b.pair w h u θ X a a) := by
    have ht := hf.scale (k := 0) (p := (0 : ℝ)) (by omega) hh tendsCAt_fixed
      (Tune.frozen J hw' hw) (tendsCAt_const hu.tendsto)
      (tendsCAt_const hθ.tendsto) (tendsCAt_const hx.tendsto)
      (tendsCAt_const ha.tendsto) (tendsCAt_const ha.tendsto)
      (.of_forall fun _ => ⟨hθ',ha',ha'⟩)
    exact ht.near (.const 0)
  unfold Test
  refine ev_and.mpr ⟨?_, ?_⟩
  · simp only [ev_forall, ev_imp]
    intro a ha hd
    obtain ⟨a₀, ha₀, ha'⟩ := (isCompact_sphere 0 1).exists_near
      (show Ev (a ∈ Metric.sphere 0 1) by simpa using ha)
    have hn : a₀.1 ≠ 0 ∨ a₀.2 ≠ 0 := by
      by_contra! he
      rw [show a₀ = 0 from Prod.ext he.1 he.2] at ha₀
      simp at ha₀
    have hd' : θ₀ ⬝ᵥ a₀.2 = 0 := by
      have hdot := (hθ.prodMk ha'.snd).map
        (continuous_fst.dotProduct continuous_snd).continuousAt
      exact hdot.closed isClosed_singleton hd
    exact (hp (ha'.fst.prodMk ((Near.const 0).prodMk ha'.snd)) hd').mem (Ioi_mem_nhds (hs.pos hn))
  · obtain ⟨s, hs', hp'⟩ := profile_witness (n (w₀ 0)) (w₀ 3) (w₀ 2) (u₀ ^ 4) θ₀ X₀
    filter_upwards [(hp (.const (-1, s, 0)) (by simp)).mem (Iio_mem_nhds hp')]
      with _ hp'' using ⟨s, hs', hp''⟩

omit hf hw in
lemma fourth {K l x : ℝ} (hk : 1 ≤ K) (hl : 0 < l) (hx : K * l ^ 2 ≤ |x|) :
    let h := √(√|x|)
    let u := √l / h
    let X := x / |x|
    0 < h ∧ h * u = √l ∧ u ∈ Icc 0 1 ∧ K * u ^ 4 ≤ 1 ∧ |X| = 1 ∧ h ^ 4 * X = x := by
  have hp := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one hk) (pow_pos hl 2)) hx
  intro h u X
  have hh : 0 < h := by unfold h; positivity
  have he : h ^ 4 = |x| := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp [h]
  have hu : K * u ^ 4 ≤ 1 := by
    rwa [show u = √l / h from rfl, div_pow, mul_div_assoc', div_le_one (pow_pos hh 4),
      he, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt hl.le]
  have hu' : u ≤ 1 := by
    by_contra! hgt
    exact (one_lt_mul_of_le_of_lt hk (one_lt_pow₀ hgt (by decide : 4 ≠ 0))).not_ge hu
  exact ⟨hh, mul_div_cancel₀ _ hh.ne', ⟨div_nonneg (sqrt_nonneg l) hh.le, hu'⟩, hu,
    by unfold X; rw [abs_div, abs_abs, div_self hp.ne'],
    by rw [he]; exact mul_div_cancel₀ _ hp.ne'⟩

lemma at_middle {r : Hy ℝ} (hr : Near (𝓝 0.17) r)
    {K : ℝ} (hk : Ample n K) (hx : Ev (K * b.l ^ 2 ≤ |(meterE b.S).toX r|)) (ht : Ev (rad θ = 1)) :
    Ev ((Cone.ofSlice (ge (b.g w) (tx 0 (r • θ)))).temporal (tx 0 (r • θ))) := by
  let x : Hy ℝ := (meterE b.S).toX r
  let h : Hy ℝ := √(√|x|)
  let u : Hy ℝ := √b.l / h
  let X : Hy ℝ := x / |x|
  have hx' : Near (𝓝 0) x := by
    have hx' := (Near.const 0).add (hf.gain.mul (hr.sub (.const 0.17)))
    rw [sub_self, mul_zero, add_zero] at hx'
    exact hx'
  have hh : Near (𝓝 0) h := by simpa [Near] using hx'.tendsto.abs.sqrt.sqrt
  have ha : Ev (0 < h ∧ h * u = √b.l ∧ u ∈ Icc 0 1 ∧ K * u ^ 4 ≤ 1 ∧ |X| = 1 ∧ h ^ 4 * X = x) :=
    (ev_and.mpr ⟨hf.positive, hx⟩).mono fun p => fourth hk.1 p.1 p.2
  simp only [ev_and] at ha
  obtain ⟨hh', he, hu', huK, hX', he'⟩ := ha
  obtain ⟨u₀, hu₀, hu⟩ := isCompact_Icc.exists_near hu'
  obtain ⟨θ₀, hθ₀, hθ⟩ := (isCompact_rad_eq _).exists_near ht
  obtain ⟨X₀, -, hX⟩ := isCompact_Icc.exists_near (hX'.mono fun e => abs_le.mp e.le)
  obtain ⟨w₀, hw₀, hw'⟩ := isCompact_box.exists_near hw
  have huK₀ := ((Near.const K).mul (hu.pow 4)).closed isClosed_Iic huK
  have hX₀ := (hX.map continuous_abs.continuousAt).closed isClosed_singleton hX'
  have htest := test hf hw hw' hθ hθ₀ hh hu hX
    (hk.2 _ (pow_nonneg hu₀.1 _) huK₀ _ hw₀ _ hθ₀ _ hX₀)
  filter_upwards [hf.station hw, hf.base hw, hf.positive, hf.double, ht, hh', he, he', htest,
    hr.mem (Ici_mem_nhds (by norm_num : (0.112 : ℝ) < 0.17)),
    (hf.bE.near hx').mem (Ioi_mem_nhds hf.double₀.bE_pos)]
    with _ hst hb hl hd ht hh he he' htst hr hN
  refine result hst hb hl ht hh he ?_ hr hd.gain_neg (by rwa [he']) htst
  rw [he']
  unfold x
  rw [Meter.toR, Meter.toX, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.gain_neg.ne,
    add_sub_cancel]

lemma point {x : Hy (V 3)} (hx : Ev (rad x ∈ Icc 0.112 0.205))
    {K : ℝ} (hk : Ample n K) (hr : Ev (K * b.l ^ 2 ≤ |(meterE b.S).toX (rad x)|)) :
    Ev ((Cone.ofSlice (ge (b.g w) (tx 0 x))).temporal (tx 0 x)) := by
  obtain ⟨x₀, -, hx'⟩ := (isCompact_rad_le _).exists_near (ev_and.mp hx).2
  have hn := hx'.map continuous_rad.continuousAt
  by_cases he : rad x₀ = 0.17
  · rw [he] at hn
    have ht := at_middle hf hw hn hk hr
      (hx.mono fun h => rad_dir (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1)))
    simpa only [rad_smul_dir] using ht
  have hr₀ := hn.closed isClosed_Icc hx
  have ht := hx'.map (continuousAt_const.tx continuousAt_id (f := fun _ => 0))
  have hg := tendsCOn_back (WithTop.coe_le_coe.mpr le_top) (hf.tends hw) .e
  have hc := ((hg _ trivial).near ht).tendsto.cone_ofSlice
    (hf.double₀.base.sliced_e (by simpa using hr₀.1))
    (.of_forall fun _ => back_symm ..)
  refine hc.eventually_temporal ht.tendsto ?_
  obtain ⟨hm, _, hv⟩ := hf.double₀
  have hrad : rad (sp (tx 0 x₀)) ∈ Icc 0.111 0.211 := by
    rw [sp_tx]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hr₀
  simpa only [sp_tx, id, ge] using hv.temporal_e_double hm hrad (by simpa using he)

end Shoulder

public lemma Focus.shoulders {J : ℕ} {b : Hy Batch} {S : Stage} {n : ℝ → Neck}
    (hf : Focus J b S n) {w : Hy (V 4)} (hw : Ev (w ∈ box))
    {K : ℝ} (hk : Ample n K) :
    Ev (Shoulders b.S (b.g w) b.l K) := by
  simp only [Shoulders, Geometry.Radial, ev_forall, ev_imp]
  intro r hr hx z hz
  have hr' : Ev (rad (sp z) ∈ Icc 0.112 0.205) := by
    filter_upwards [hr, hz] with _ hr hz
    rwa [hz]
  have hp := Shoulder.point hf hw hr' hk (by
    filter_upwards [hx, hz] with _ hx hz
    rwa [hz])
  filter_upwards [hp, hr', hf.station hw] with _ hp hr hs
  rw [radialAt_iff (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr.1))]
  have he := ge_atTime hs.css (z 0) (sp z)
  rw [tx_sp] at he
  rwa [he]

/-! ## Rechart for shoulders -/

public section

variable {C K r l : ℝ} {S : Stage}

lemma rear_zone (C l : ℝ) (S : Stage) (hr : r ∈ Icc 0.112 0.205) :
    (rear C S l).r r ∈ Icc 0.112 0.205 := by
  have h := (rear C S l).strictMono_r.monotone
  exact ⟨by simpa only [Rechart.r_left _ (by norm_num : (0.112 : ℝ) ≤ 0.145)] using h hr.1,
    by simpa only [Rechart.r_right _ le_rfl] using h hr.2⟩

lemma rear_x (hd : Double S) (hs : ratio C S l ∈ Ioo 0 1) (hr : r ∈ Icc 0.15 0.204) :
    (meterE S).toX ((rear C S l).r r) = l ^ 2 * (-C * (r - 0.17)) := by
  rw [rear, Rechart.neck_r hs hr]
  simp only [Meter.toX, meterE, add_sub_cancel_left, ratio]
  have := hd.dry.b_pos
  field_simp
  ring

lemma toX_anti (hd : Double S) : Antitone (meterE S).toX :=
  fun _ _ hab => add_le_add le_rfl
    (mul_le_mul_of_nonpos_left (by gcongr) hd.gain_neg.le)

lemma Shoulders.rear_radial {g : Fabric} (h : Shoulders S g l K)
    (hd : Double S) (hs : ratio C S l ∈ Ioo 0 1)
    (hk : 1 ≤ K) (hc : 100 * K ≤ C)
    (hr : r ∈ Icc 0.112 0.204) (hr' : K ≤ |C * (r - 0.17)|) :
    Geometry.Radial (ge ((rear C S l).fabric g)) r := by
  rw [Rechart.radial]
  apply h _ (rear_zone C l S (Icc_subset_Icc le_rfl (by norm_num) hr))
  rw [mul_comm K]
  rcases le_total 0.15 r with h' | h'
  · rw [rear_x hd hs ⟨h', hr.2⟩, abs_mul, abs_of_nonneg (sq_nonneg l), neg_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hr' (sq_nonneg l)
  · apply le_trans _ (le_abs_self _)
    apply le_trans _ (toX_anti hd ((rear C S l).strictMono_r.monotone h'))
    rw [rear_x hd hs ⟨le_rfl, by norm_num⟩]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg l)

lemma Shoulders.rear_base {g : Fabric} (h : Shoulders S g l K)
    (hd : Double S) (hs : ratio C S l ∈ Ioo 0 1)
    (hk : 1 ≤ K) (hc : 100 * K ≤ C) (hg : Cyl.Base g) :
    Cyl.Base ((rear C S l).fabric g) := by
  refine Rechart.base_of _ hg fun r hr => h.rear_radial hd hs hk hc
    (Icc_subset_Icc (by norm_num) (by norm_num) hr) ?_
  apply le_trans _ (le_abs_self _)
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hr.1 0.17) (by linarith))

end

/-! ## It remains to propagate through the neck -/

@[expose] public section

/-- Data for the neck proof. -/
structure Mission where
  J : ℕ
  b : Hy Batch
  w : Hy (V 4)
  w₀ : V 4
  S : Stage
  pages : ℝ → Neck
  H : ℝ
  C : ℝ
  K : ℝ
  creased : Bool
  rho : ℝ
  ok : Sector.Rule
  δ : ℝ
  γ : ℝ
  focus : Focus J b S pages
  mem : Ev (w ∈ box)
  near : Near (𝓝 w₀) w
  full : w₀ 3 = 1
  safe : |w₀ 2| ≤ 0.8
  valid : (pages (w₀ 0)).Valid H δ creased
  product : ProductZone γ (pages (w₀ 0))
  small : δ ≤ γ
  ample : Ample pages K
  large : 100 * K ≤ C
  base : Sector.Base rho ok ∅
  wall : Wall rho ok (8 * γ) S.g

abbrev Mission.n (m : Mission) := m.pages (m.w₀ 0)

/-- Cone optics, for any mission parameters. -/
def Service : Prop :=
  ∀ m : Mission, Ev (Sector.Cone m.rho m.ok (Neck.locus m.δ) 0.203
    ((rear m.C m.b.S m.b.l).fabric (m.b.g m.w)))

end

lemma wall_mono {rho : ℝ} {ok : Sector.Rule} {δ γ : ℝ} {g : Fabric}
    (h : Wall rho ok δ g) (he : γ ≤ δ) : Wall rho ok γ g := by
  intro ε hε
  obtain ⟨b, hb, hb', hc, h⟩ := h ε hε
  refine ⟨b, hb, hb', hc, fun x hx => ?_⟩
  obtain ⟨A, J, ht⟩ := h x hx
  exact ⟨A, J, { ht with clearance := fun p hp h' =>
    (ht.clearance p hp h').imp he.trans_lt he.trans_lt }⟩

lemma test (service : Service) {creased : Bool} {J : ℕ} {rho gap H δ γ K C : ℝ}
    {ok : Sector.Rule} (hb : Sector.Base rho ok ∅)
    {n : ℝ → ℝ → Neck} (p : Book γ H δ creased n) (he : 8 * γ ≤ gap)
    (ha : ∀ c ∈ Curv, Ample (fun d => n d c) K)
    (hc : 100 * K ≤ C) :
    Test J rho ok gap δ K C n := by
  intro b S hf hwall τ hτ
  have hs := hf.double₀.dry.curvature
  have hk := (ha _ hs).1
  have hc' : 0 < C := by linarith
  have hratio := hf.ratio_mem hc'
  have hsh : Ev (∀ w ∈ box, Cyl.Base (b.g w) ∧ Shoulders b.S (b.g w) b.l K) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hw =>
      ev_and.mpr ⟨hf.base hw, hf.shoulders hw (ha _ hs)⟩
  have hcone : Ev (∀ w ∈ box, w 3 = 1 → |w 2| ≤ 0.8 →
      Sector.Cone rho ok (Neck.locus δ) 0.203 ((rear C b.S b.l).fabric (b.g w))) := by
    simp only [ev_forall, ev_imp]
    intro w hw hfull hsafe
    obtain ⟨w₀, -, hn⟩ := isCompact_box.exists_near hw
    have hf₀ := (hn.map (continuous_apply 3).continuousAt).closed isClosed_singleton hfull
    have hs₀ := (hn.map (continuous_apply 2).abs.continuousAt).closed isClosed_Iic hsafe
    have page := p.page (w₀ 0)
    exact service ⟨J, b, w, w₀, S, _, H, C, K, creased, rho, ok, δ, γ,
      hf, hw, hn, hf₀, hs₀, page.valid _ hs, page.product _ hs, page.small, ha _ hs, hc, hb,
      wall_mono hwall he⟩
  filter_upwards [hratio, hsh, hcone, Core.fits hf p hτ hc', hf.double]
    with _ hr h hco hfit hd
  exact ⟨hr, hfit, fun w hw => (h w hw).1,
    fun w hw => (h w hw).2.rear_base hd hr hk hc (h w hw).1,
    fun w hw _ ht => (h w hw).2.rear_radial hd hr hk hc (Icc_subset_Icc le_rfl (by norm_num) ht),
    hco⟩

public lemma Service.plan (service : Service)
    {J : ℕ} {rho : ℝ} {ok : Sector.Rule} {gap : ℝ}
    (hb : Sector.Base rho ok ∅) {γ H δ : ℝ} {creased : Bool} {n : ℝ → ℝ → Neck}
    (p : Book γ H δ creased n) (he : 8 * γ ≤ gap) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ C : ℝ in atTop, Ready J rho ok gap δ K C n := by
  obtain ⟨K, hk, ha⟩ := p.ample
  refine ⟨K, hk, ?_⟩
  filter_upwards [eventually_ge_atTop (100 * K)] with C hc
  exact (test service hb p he ha hc).ready p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics
