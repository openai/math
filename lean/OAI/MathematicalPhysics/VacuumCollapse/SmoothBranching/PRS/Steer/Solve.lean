module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune.Caliper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Coupling

/-!
# Joint steering in the two chambers

Use Spec's paired solver to verify the comparison contract
`Access` for the attainable wind/gravity subspace,
the actual stress probes coming from Render.
Thus we conclude `Tune.API` via `Access.full`.
As a special case this gives the wind-only result `Steer.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Rendering the probes

Render the direct forcing from launch brightness:
the `Paint` contract, and suitability for the paired solver
(including conservation, mode property and central vanishing).
-/

open Sphere Spec Bichar Cyl Render Render.Gas

section Rendering

variable {S : Box} {k : ℕ} {b : Launch}

def seed (b : Launch) := pedestal ^ 2 * b

theorem Stencil.mem (hb : Stencil b) : (phaseGauge 2 k).mem (seed b) := by
  have hk : IsPhase 2 k (seed b) :=
    hb.phase_pedestal_sq_mul.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hc : IsCSS (seed b) := hb.css_pedestal_sq_mul
  have hp : IsCSS (pack (seed b)) := fun a ha => by rw [← pack_dilate ha, hc a ha]
  obtain ⟨r, hr⟩ := (hp.loops 1).echo.cd_mem Nat.one_pos (hk.pack (by decide))
  obtain ⟨C, -, h⟩ := unpack_bound 3 k 2 (by decide)
  exact ⟨C * r, by simpa only [unpack_pack hk.at_zero hk.profile] using h hr⟩

/-- Available renderer at this order. -/
structure Studio (S : Box) (k : ℕ) : Prop where
  high : S.High (k + 1)
  sound : Gas.Sound k S.g

theorem studio [CoreAPI] (hk : 8 ≤ k) (H : S.High (k + 1)) (hg : Damping.Gentle k S.g) :
    Studio S k := by
  have h : IsCSS S.g := fun _ ha => funext (H.css ha)
  have h8 := H.of_le (hk.trans (Nat.le_succ k)) (by decide)
  exact ⟨H, sound_of_echo hk Nat.one_pos (h.loops 1).echo ⟨H.g_zero, h8.g_cd⟩ hg⟩

def develop (S : Box) (b : Launch) := light S.g (seed b)

namespace Studio

theorem mem_src (hb : Stencil b) : (srcG 2 8).mem (0, seed b) :=
  srcG_mem.mpr ⟨(cdGauge_valid 8).zero_mem, hb.mem⟩

theorem d_seed (S : Box) (b : Launch) :
    develop S b = (dOutput 2 (S.g, 0) (0, seed b)).1 :=
  (dLight_zero_metric S.g 0 (seed b)).symm

theorem beam_at_zero (g : Fabric) (b : Launch) : beam g b 0 = 0 := by
  simp [beam, Gas.tensor, phys]

variable (D : Studio S k)
include D

theorem six : S.High 6 :=
  D.high.of_le (by have := D.sound.order; omega) (by decide)

theorem css : IsCSS S.g := fun _ ha => funext (D.high.css ha)

theorem mem : (cdGauge (k + 1)).mem S.g :=
  (D.css.loops 1).echo.cd_mem Nat.one_pos ⟨D.high.g_zero, D.high.g_cd⟩

variable {x : V 4}

theorem sliced (hx : x ≠ 0) : Sliced (met S.g x) := D.sound.base.good _ hx

theorem met_cd (hx : x ≠ 0) : ContDiffAt ℝ k (met S.g) x :=
  (contDiffAt_met (D.high.g_cd hx)).of_le (Nat.cast_le.mpr (Nat.le_succ _))

theorem ev (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, Sliced (met S.g y) :=
  (eventually_ne_nhds hx).mono fun _ hy => D.sliced hy

theorem two : (2 : ℕ∞ω) ≤ k := by
  exact_mod_cast (show 2 ≤ k by have := D.sound.order; omega)

variable (hb : Stencil b)
include hb

theorem sol : Sol S.g (seed b) (develop S b) := D.sound.sol hb.mem

theorem css_develop : IsCSS (develop S b) := by
  intro a ha
  have h := (D.sound.law₂ hb.mem).dilate_output ha
  have hc : IsCSS (seed b) := hb.css_pedestal_sq_mul
  rw [(D.css.prod hc) a ha] at h
  exact congrArg Prod.fst h

theorem phase : IsPhase 2 k (develop S b) := by
  obtain ⟨_, h⟩ := (D.sound.law₂ hb.mem).reg le_rfl (srcG_mem.mpr ⟨D.mem, hb.mem⟩)
  exact h.1.1

variable {p : V 3}

theorem phys_cd (hx : x ≠ 0) (hp : p ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry (phys (develop S b))) (x, p) :=
  contDiffAt_promote (k := 2) hx hp ((D.phase hb).contDiffAt hx)

theorem continuous (hx : x ≠ 0) (p : V 3) (hp : p ≠ 0) :
    ContinuousAt (phys (develop S b) x) p :=
  (D.phys_cd hb hx hp).continuousAt.comp (f := fun p => (x, p))
    (continuousAt_const.prodMk_nhds continuousAt_id)

theorem diff (hx : x ≠ 0) : DifferentiableAt ℝ (Function.uncurry (develop S b)) (x, p) :=
  ((D.sol hb).phase.contDiffAt hx).differentiableAt (by decide)

theorem gas (hx : x ≠ 0) (hp : p ≠ 0) :
    liouville (met S.g) (phys (develop S b)) x p = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (rad_pos_iff.mpr hx).ne'
  rw [liouville_phys ((D.met_cd hx).differentiableAt ((lt_of_lt_of_le (by decide) D.two).ne'))
      (D.ev hx) hx hp (D.diff hb hx),
    phys, (D.sol hb).eq _ _ hx (rad_pos_iff.mp (by rw [rad_dir hp]; norm_num)), zero_div]

theorem cd (hx : x ≠ 0) : ContDiffAt ℝ k (beam S.g b) x :=
  cd_tensor (D.met_cd hx) (D.sliced hx) (fun _ => D.phys_cd hb hx)
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

theorem scale (r : ℝ) (hr : 0 < r) (x : V 4) :
    beam S.g b (r • x) = (r ^ 2)⁻¹ • beam S.g b x := by
  have eg : met S.g (r • x) = met S.g x := congrArg EAlg.mat (D.high.css hr x)
  have ep : phys (develop S b) (r • x) = (r ^ 2)⁻¹ • phys (develop S b) x := by
    funext p
    have eu : develop S b (r • x) = develop S b x := congrFun (D.css_develop hb r hr) x
    rw [Pi.smul_apply, smul_eq_mul, phys, eu, rad_smul, abs_of_pos hr, phys, mul_pow,
      mul_assoc, div_mul_eq_div_div_swap, div_eq_inv_mul]
  exact (congrArg₂ Gas.tensor eg ep).trans (tensor_smul ..)

theorem paint {d a} (hs : Stamp b d a) : Paint S d a (develop S b) (beam S.g b) where
  start := ⟨b, hb, hs, fun _ _ => (D.sol hb).trace _⟩
  css := D.css_develop hb
  good _ hx _ hp := ⟨D.diff hb hx,
    (D.sol hb).eq _ _ hx (rad_pos_iff.mp (by rw [hp]; norm_num))⟩
  homo _ _ := promote_homo 2 _ _
  continuous _ hx := D.continuous hb hx
  tensor _ _ := rfl
  scale r hr x _ := D.scale hb r hr x
  cont _ hx := (D.cd hb hx).continuousAt

theorem develop_add {c} (hc : Stencil c) :
    develop S (b + c) = develop S b + develop S c := by
  rw [d_seed, d_seed, d_seed, show ((0 : Fabric), seed (b + c)) = (0, seed b) + (0, seed c) by
    simp [seed, mul_add],
    (D.sound.law₂ phaseGauge_valid.zero_mem).add (mem_src hb) (mem_src hc)]
  rfl

theorem develop_smul (r : ℝ) :
    develop S (r • b) = r • develop S b := by
  rw [d_seed, d_seed, show ((0 : Fabric), seed (r • b)) = r • (0, seed b) by
    simp [seed],
    (D.sound.law₂ phaseGauge_valid.zero_mem).smul (mem_src hb)]
  rfl

theorem add {c} (hc : Stencil c) :
    beam S.g (b + c) = beam S.g b + beam S.g c := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [beam_at_zero]
  have e : phys (develop S (b + c)) x = phys (develop S b) x + phys (develop S c) x := by
    funext p; rw [D.develop_add hb hc]; exact add_div ..
  exact (congrArg (Gas.tensor _) e).trans
    (tensor_add (D.sliced hx) (D.continuous hb hx) (D.continuous hc hx))

theorem smul (r : ℝ) : beam S.g (r • b) = r • beam S.g b := by
  funext x
  have e : phys (develop S (r • b)) x = r • phys (develop S b) x := by
    funext p; rw [D.develop_smul hb]; exact mul_div_assoc ..
  exact (congrArg (Gas.tensor _) e).trans (tensor_smul ..)

theorem conserved [EAlg.GeometryAPI] (hx : x ≠ 0) :
    Conserved (met S.g) (beam S.g b) x :=
  conserved_tensor ((D.met_cd hx).of_le D.two) (D.ev hx)
    (fun _ hp => (D.phys_cd hb hx hp).of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans D.two))
    (promote_homo 2 _ _) (fun _ => D.gas hb hx)

end Studio

/-- A real pair of stationary forcings. -/
def sends (S : Box) (b : Fin 2 → Launch) (j : Fin 2) := beam S.g (b j)

variable [PlayAPI] [EAlg.GeometryAPI]

theorem Studio.waves (D : Studio S k) {m}
    {a : Fin 2 → SO → ℝ} (ha : ∀ j, APoly m (a j))
    {d : ℝ → ℝ} (hd : ∀ e, 1 < |e| → d e = 0)
    {b : Fin 2 → Launch} (hb : ∀ j, Stencil (b j)) (hs : ∀ j, Stamp (b j) d (a j)) :
    WaveSource k m 0 (background S).g (sends S b) ∧ Gate.Clear S (sends S b) := by
  have paint j := D.paint (hb j) (hs j)
  refine ⟨⟨fun j _ hx => D.cd (hb j) hx, fun _ _ _ => isSymm_tensor ..,
    fun j _ => D.conserved (hb j), fun j _ hx => (paint j).poly D.six (ha j) hd hx,
    fun x _ => ?_⟩,
    fun i _ hx j => (lane D.six i).core (paint j) hd hx⟩
  rw [show (0 : ℂ) - 2 = ((-2 : ℝ) : ℂ) by norm_num, isWave_real]
  intro t j
  rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, ← sq]
  exact D.scale (hb j) _ (Real.exp_pos _) _

end Rendering

open scoped FastInstances.Normed Spec.Tempo

/-! ## Attainable subspace -/

section

variable {m : Motion} {T T' : Fin 2 → Met} {h h' : Fin 2 → Motion} {n : ℕ} {ν : ℂ}
  (hn : 3 ≤ n) (hm : ∀ x, x ≠ 0 → m.ExactAt 3 x)
include hn hm

lemma add_solution (h₁ : WaveSolution n ν m T h) (h₂ : WaveSolution n ν m T' h') :
    WaveSolution n ν m (T + T') (h + h') where
  wave x hx := (h₁.wave x hx).add (h₂.wave x hx)
  solves i x hx := by
    have d := hm x hx
    have f := h₁.solves i x hx
    have g := h₂.solves i x hx
    have fr := f.toReg.of_le hn
    have gr := g.toReg.of_le hn
    rw [Pi.add_apply, Pi.add_apply]
    refine ⟨f.toReg.add g.toReg, ?_, fun p hp => ?_⟩
    · rw [Motion.dE_add d.toReg d.sliced fr gr, f.E, g.E, Pi.add_apply]
    · rw [Motion.dL_add d.toReg d.sliced fr gr hp, f.L _ hp, g.L _ hp, add_zero]

lemma smul_solution (hs : WaveSolution n ν m T h) (c : ℝ) :
    WaveSolution n ν m (c • T) (c • h) where
  wave x hx :=
    ⟨(hs.wave x hx).1.map (c • LinearMap.id), (hs.wave x hx).2.map (c • LinearMap.id)⟩
  solves i x hx := by
    have d := hm x hx
    have f := hs.solves i x hx
    have fr := f.toReg.of_le hn
    rw [Pi.smul_apply, Pi.smul_apply]
    refine ⟨f.toReg.smul _, ?_, fun p hp => ?_⟩
    · rw [Motion.dE_smul d.toReg d.sliced fr, f.E, Pi.smul_apply]
    · rw [Motion.dL_smul d.toReg d.sliced fr _ hp, f.L _ hp, mul_zero]

end

open Tune

variable {n : ℕ} {S : Box}

lemma copy (hn : 3 ≤ n) {T h} (hs : WaveSolution n 0 (background S) T h) :
    ∃ f : Fabric, (∀ x ∈ X, ContDiffAt ℝ 3 f x) ∧ ∀ x ∈ X, met f x = (h 0).g x := by
  refine ⟨fun x => EAlg.ten ((h 0).g x), fun x hx => EAlg.ten.contDiff.comp_contDiffAt x
    (((hs.solves 0 x hx).toReg.of_le hn).metric), fun x hx => ?_⟩
  rw [met, EAlg.mat_ten]
  exact symmMat_of_isSymm (hs.solves 0 x hx).symm

namespace Studio

variable (D : Studio S (n + 100)) (hn : 3 ≤ n)
variable {b b' : Launch} {p p' : Pattern}

include D

lemma exact3 (x : V 4) (hx : x ≠ 0) : (background S).ExactAt 3 x :=
  (background_exact D.six.toValid (D.six.reg hx)).of_le (by decide)

lemma twenty : S.High 20 := D.high.of_le (by omega) (by decide)

include hn

lemma mix (hb : Response n S b p) (hb' : Response n S b' p') (r s : ℝ) :
    Response n S (r • b + s • b') (r • p + s • p') := by
  obtain ⟨a, T, h, e, w, ans⟩ := hb
  obtain ⟨a', T', h', e', w', ans'⟩ := hb'
  refine ⟨(a.smul r).add (a'.smul s), _, _, ?_, add_solution hn D.exact3
    (smul_solution hn D.exact3 w r) (smul_solution hn D.exact3 w' s), ?_⟩
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, e, e', D.add (a.smul r) (a'.smul s),
      D.smul a, D.smul a']
  · obtain ⟨f, cf, ef⟩ := copy hn w
    obtain ⟨k, ck, ek⟩ := copy hn w'
    intro l _ el i x hx
    rw [combine D.twenty cf ck (a := r) (b := s) _ hx, ans f cf ef i x hx, ans' k ck ek i x hx]
    · rfl
    · intro y hy
      rw [el y hy, ef y hy, ek y hy]
      rfl

lemma plus (hb : Response n S b p) (hb' : Response n S b' p') :
    Response n S (b + b') (p + p') := by simpa using D.mix hn hb hb' 1 1

lemma times (hb : Response n S b p) (r : ℝ) :
    Response n S (r • b) (r • p) := by simpa using D.mix hn hb hb r 0

def BaseTone (n : ℕ) (S : Box) : Prop := ∃ v, Response n S 1 (iso v)

def attainable (one : BaseTone n S) (m : ℕ) : Submodule ℝ (Bool → Dial m) where
  carrier := {w | ∃ b, Response n S b (display w)}
  zero_mem' := by
    obtain ⟨_, h⟩ := one
    exact ⟨0, by simpa using D.times hn h 0⟩
  add_mem' := by
    rintro _ _ ⟨_, h⟩ ⟨_, k⟩
    exact ⟨_, map_add display _ _ |>.symm ▸ D.plus hn h k⟩
  smul_mem' := by
    rintro r _ ⟨_, h⟩
    exact ⟨_, map_smul display _ _ |>.symm ▸ D.times hn h r⟩

/-! ## Using the paired solver -/

variable [EAlg.GeometryAPI] [PlayAPI]
variable {m : ℕ} {δ A : ℝ} {e : Bool}

omit hn in
lemma one {d : Bool → Drum 0} (gate : Gate S n 0 e δ d A) :
    BaseTone n S := by
  have hb : Stencil 1 := Stencil.const _
  have hd (l : ℝ) (hl : 1 < |l|) : fringe (l / boost l) ^ 2 = 0 := by
    rw [not_ne_iff.mp (fun h => hl.asymm (fringe_raw_support h))]
    norm_num
  obtain ⟨src, clear⟩ := D.waves (m := 0) (a := fun _ _ => 1)
    (b := fun _ => 1) (fun _ => IsPoly.const _) hd (fun _ => hb) (fun _ => stamp_one)
  obtain ⟨h, w, u, r, -⟩ := gate.solve _ src clear
  obtain ⟨v, hv⟩ := display_iso (fun i => caliper S 0 i (Drum.pitch (u i)))
  exact ⟨v, hv ▸ ⟨hb, _, h, rfl, w, fun _ => decode D.twenty r⟩⟩

open Coupling

/-- Verifying Access. Reading with this pairing is just
`Spec.rep` in the corresponding panel. -/
lemma access (one : BaseTone n S) {d : Bool → Drum m}
    (gate : Gate S n 0 e δ d A) :
    Access D.six (pairing m) m δ (fun i => device (caliper S m i) (d i))
      (D.attainable hn one m) := by
  let q i := sense (caliper S m i)
  refine ⟨fun i => ‖q i‖ * A, fun a ha f hf hs => ?_⟩
  choose b hb hb' using fun j => exists_stamp hf hs (ha j)
  have ht x (hx : 1 < |x|) : f x = 0 :=
    not_ne_iff.mp fun h => hx.not_ge ((hs x h).trans (by norm_num))
  obtain ⟨src, clear⟩ := D.waves ha ht hb hb'
  obtain ⟨h, sol, v, hv, estimate⟩ := gate.solve _ src clear
  refine ⟨sends S b, fun j => ⟨_, D.paint (hb j) (hb' j)⟩, fun i y hy =>
    (src.rep_cd D.six.toDry ((lane D.six i).track_lt hy)).continuousAt.continuousWithinAt,
    fun R _ W hW => ?_⟩
  have tr : Gate.Trial S e δ d (sends S b) W R :=
    ⟨fun i => ⟨(hW i).edge _ (.inl rfl)⟩,
     fun i => ⟨(hW i).edge _ (.inr rfl)⟩,
     fun y hy => (hW _).zero y ⟨hy.1.le, hy.2⟩,
     fun i y hy => (hW i).bound y ⟨hy.1, hy.2.le⟩⟩
  refine ⟨fun i => q i (v i),
    ⟨b 0, hb 0, _, h, rfl, sol, fun _ => decode D.twenty hv⟩, fun i => ?_⟩
  change ‖q i (v i) - q i (Drum.strike (W i))‖ ≤ _
  rw [← map_sub, mul_assoc]
  exact ((q i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (estimate W R tr i) (norm_nonneg _))

lemma rank [FluxAPI]
    {test} (sound : Spec.Sound test) (pass : S.p.AxisPass test e)
    (he : ∀ k : ℕ, 2 * S.p.b e ≠ k)
    (hw : |2 * S.p.b false - 2 * S.p.b true| ≤ 1) :
    Rank n S := by
  have high : S.High (n + 100) := D.high.of_le (by omega) (by omega)
  have gate m := FluxAPI.gate sound high (ν := 0) le_rfl (pass m 0 rfl)
  have one : BaseTone n S := by
    obtain ⟨_, _, _, g⟩ := (gate 0).exists
    exact D.one g
  have collar := eventually_all.mpr fun i => (lane D.six i).eventually_collar
  obtain ⟨δ, hc, d, A, g⟩ := (collar.and (gate 4)).exists
  have full := (D.access hn one g).full
    (fun i => ready (by omega) (g.good i rfl) (hc i) caliper_fair) hw (i := e) he
  refine ⟨D.plus hn, D.times hn, fun m => ?_, one⟩
  obtain ⟨u, eq⟩ := display_design m
  obtain ⟨b, hb, T, h, e, w, ans⟩ := full u
  exact ⟨b, hb, T, h, e, w, fun _ c d i x hx => (ans _ c d i x hx).trans (eq i x hx)⟩

end Studio

public theorem Tune.makeAPI [EAlg.GeometryAPI] [PlayAPI] [CoreAPI] [FluxAPI] : Tune.API where
  steer := by
    intro n hn S test sound H hg spread axis
    have D : Studio S (n + 100) :=
      studio (by omega) (H.of_le (by omega) (by omega)) (hg.of_le (by omega))
    obtain ⟨e, pass, he⟩ := axis
    apply D.rank (by omega) sound pass he
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    darith [spread]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Steer.Tune.makeAPI

/-- As a special case, wind-only steering with a positive stencil. -/
public theorem makeAPI [Tune.API] : API where
  dark _ H := dark (H.of_le (by decide) (by decide))
  steer := by
    intro n hn S test sound H hg spread axis
    have rank := Tune.API.steer hn sound H hg spread axis
    obtain ⟨m, hm⟩ := aim
    obtain ⟨b, hb⟩ := rank.full m
    obtain ⟨M, hM⟩ := hb.1.bounded
    obtain ⟨v, hv⟩ := rank.one
    obtain ⟨a, T, h, e, w, ans⟩ := rank.add (rank.smul hb (-1)) (rank.smul hv (M + 1))
    refine ⟨_, T, h, a, fun x p => ?_, e, w, fun f cf ef => Eye.GoodRead.exact_aim ?_⟩
    · change 1 ≤ -1 * b x p + (M + 1) * 1
      rarith [(abs_le.mp (hM x p)).2]
    · intro i x hx
      change (answer S.g f i x).2 = _
      rw [ans f cf ef i x hx]
      simp [iso, hm i x hx]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Steer.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer
