module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Mode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestAPI

/-!
# Script analysis: nonlinear wave terms in rendering

Definitions of the factory, script and takes: Factory.
Goal: verify the *equation* side of the Studio hypotheses, and prepare
transfer to and from actual interior Einstein-component equations --
including the linearized equation, including channel terms.

1. **Channel contribution.** `smooth_env`, `env_eq`, `Con.ice`
   (smoothness, agreement, convergence).
2. **Regularity of the script.** Smoothness including nonlinear para
   (`Range.rem`, `script_smooth`); smoothing of D at backgrounds
   (`Album.lin`, via linear para with regular coefficients);
   bootstrap of the fixed point (`Master.climb`); high estimate for
   part of the linearized splitting (`high_part`).
3. **Comparison with actual equation.** `wave_eq`, `lin_force`,
   `raw_wave`, `law_solves`.

Further hypotheses are verified in subsequent files: trial geometry
and high invertibility in Mark, cusp analysis in Lines, assembly including
profile choice in Production.

## Channel contribution

The path of environment data is the sum of the base, the auxiliary
channels, and minus the constraint channels (using that cap and scale
channels are empty). Here we prove:

* base regularity and convergence;
* channel terms smooth, indeed infinite smoothing even in time;
* agreement of this smooth script interpretation with the actual
  environment of the law, for minimally regular trials.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

noncomputable section
open scoped Factory
set_option autoImplicit false
open scoped Accelerate FastAdditive

section

open Set Cyl ER Wave Torus
open scoped ContDiff

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {k : ℕ∞}

theorem scene_zero : Scene L k (0 : X 4 → E) :=
  ⟨fun _ => rfl, fun _ _ => contDiffAt_const⟩

end

variable {L : ℝ} {k m : ℕ∞} {a b : AuxF} {f g : TenF}

theorem Scene.data (hl : k+1 ≤ m) (ha : Scene L m a) (hf : Scene L k f) :
    Scene L k (dry a f).data := by
  have link : FrozenLink univ L (dry a f) (dry a f) :=
    ⟨.of_eq (funext ha.per), Match.zero, .of_eq (funext hf.per)⟩
  exact ⟨fun _ => congrFun link.data.shift_eq _,
    fun _ hx => Frozen.data_cAt ((ha.reg _ hx).lower hl) contDiffAt_const (hf.reg _ hx)⟩

theorem Scenes.data (hl : k+1 ≤ m) {c : ℋ AuxF} {v : ℋ TenF}
    (ha : Scenes L m c a) (hf : Scenes L k v f) :
    Scenes L k (dry c v).data (dry a f).data :=
  ⟨ha.scene.data hl hf.scene, (ha.ev.and hf.ev).mono fun h => h.1.data hl h.2,
    fun _ _ hc hx => Frozen.data_cvJet ((ha.cv _ _ hc hx).lower hl) (.const cv_const)
      (hf.cv _ _ hc hx)⟩

theorem data_add {x} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    (dry (a+b) (f+g)).data x = (dry a f).data x + (dry b g).data x := by
  funext i
  cases i with
  | a | f => rfl
  | lam => exact (zero_add (0:ℝ)).symm
  | da i j => exact congrFun (pd_add i ha hb) j

/-! ### Stock (base settings in data form) and raw input -/

namespace Factory
variable (F : Factory)

theorem reg_wall : (F.wall : ℕ∞) + 1 ≤ F.prev := by bill F

abbrev aux (i : ℝ) := (F.settings i).base.a
abbrev stock (i : ℝ) := (F.settings i).base.data

theorem settings_zero : F.settings 0 = F.b.par .inner :=
  congrFun F.zero _

theorem inner (i : ℝ) : (F.settings i).Inner 0 F.L (F.b.H .inner) :=
  (F.setup i).inner

theorem base_dry (i : ℝ) : (F.settings i).base = dry (F.aux i) 0 :=
  congrArg₂ (Frozen.mk (F.aux i))
    (Settings.lam_zero (F.inner i).periodic.Lambda) (F.inner i).f

theorem regBase (i) : (F.settings i).RegBase F.prev (Cyl.tube 1) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [F.settings_zero]
    exact F.raw.reg _
  · exact (F.smooth hi _).lower le_top

private theorem period_link (i) : LawLink univ F.L (F.law i) (F.law i) :=
  (F.inner i).periodic.rep_link 0 F.pos

theorem aux_scene {i} (hr : (F.settings i).RegBase k (Cyl.tube 1)) :
    Scene F.L k (F.aux i) :=
  ⟨fun _ => congrFun (F.period_link i).base.a.shift_eq _, fun _ hx => Ports.base_a hr hx⟩

theorem scene_aux (i) : Scene F.L F.prev (F.aux i) := F.aux_scene (F.regBase i)

theorem scene_stock (i : ℝ) : Scene F.L F.wall (F.stock i) := by
  rw [stock, F.base_dry]
  exact (F.scene_aux i).data F.reg_wall scene_zero

theorem scene_stock_top {i : ℝ} (hi : i ≠ 0) : Scene F.L ⊤ (F.stock i) := by
  rw [stock, F.base_dry]
  exact (F.aux_scene (F.smooth hi _)).data le_top scene_zero

theorem scenes_aux : Scenes F.L F.prev (F.aux F.index) (F.aux 0) := by
  refine ⟨F.scene_aux _, Ev.all (F.scene_aux _), ?_⟩
  simp_rw [aux, F.settings_zero]
  intro _ _ hc hx
  exact (F.move.cvSettings F.raw.reg .inner).base_a _ hx _
    (hc.mem_closed (tube_closed _) hx) hc

theorem scenes_stock : Scenes F.L F.wall (F.stock F.index) (F.stock 0) := by
  simp_rw [stock, F.base_dry]
  exact F.scenes_aux.data F.reg_wall scene_zero.fixed

theorem reg_bg : (F.bg : ℕ∞) + F.t ≤ F.wall := by
  bill F

theorem env_has (i : ℝ) : F.Z.Has (F.envIn i) :=
  (Room.full_has i).pair ((F.scene_stock i).wide F.pos (by bill F) F.reg_bg)

/-- The script's environment input from the settings, tagged and extended,
converges in the environment room Z. -/
theorem env_con : F.Z.Con (F.envIn F.index) (F.envIn 0) :=
  ((Room.full ℝ).con F.cv).pair (F.scenes_stock.wide F.pos (by bill F) F.reg_bg)

theorem via_back_top {ι : Type} [Fintype ι] {u : ℋ (X 4 → ι → ℝ)} {v}
    (h : Scenes F.L ⊤ u v) (k) (s) :
    (fields _ F.L k s).Con (widen u) (widen v) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 s)
  have : 2 ≤ n := by exact_mod_cast (le_max_left 2 s).trans hn.le
  exact (fields_lower _ _ le_rfl ((le_max_right _ _).trans hn.le)).con
    (h.wide F.pos this le_top)

theorem env_top {i : ℝ} (hi : i ≠ 0) (k) (s) :
    (F.back k s).Has (F.envIn i) :=
  (Room.full_has i).pair (F.via_back_top (F.scene_stock_top hi).fixed k s).has

theorem scene_raw : Scene F.L F.prev (F.b.g .inner) :=
  ⟨F.raw.good.geometry.periodic _, fun x hx =>
    (F.raw.metric _ x hx).lower (by bill F)⟩

theorem star_bg : F.Bg.Has F.star :=
  F.scene_raw.enc F.pos (by bill F) (by bill F)

/-! ### Repeated channels and smoothing -/

abbrev hall := room 0 F.L (F.b.H .inner)

theorem repeat_hall : repeatSet F.L F.hall ⊆ interior (Cyl.tube 1) := by
  rw [tube_interior]
  rintro _ ⟨m, x, ⟨_, hx, _⟩, rfl⟩
  have hh := (F.raw.good.geometry.geo.horizon .inner).range x trivial
  change rad _ < 1
  rw [← X.cons_tail x, ← X.cons_add, add_zero]
  exact ((sub_neg.mp hx).trans hh.2).trans (by norm_num)

theorem seam (i) : ∃ d, (F.settings i).Seamed ⊤ F.hall d 0 F.L := by
  obtain ⟨d, _, hd⟩ := (F.inner i).channels
  exact ⟨d, F.pos, fun _ hx => hx.1, hd, by simp [Settings.ScaleEnds, (F.inner i).scale]⟩

theorem frozen_reg (i) (g) : COn F.wall ((F.law i).freeze g).data (Cyl.tube 1) := by
  obtain ⟨_, hs⟩ := F.seam i
  exact hs.data_reg (F.inner i).periodic ((F.regBase _).lower F.reg_wall) _

theorem law_ia (i) : (F.law i).ia = (F.b.law .inner).ia := by
  unfold law settings
  rw [F.fixed i]; rfl

theorem law_ic (i) : (F.law i).ic = (F.b.law .inner).ic := by
  unfold law settings
  rw [F.fixed i]; rfl

theorem law_cap (i) : (F.law i).cap = 0 := by
  change responseRep _ _ (F.settings i).cap = _
  rw [(F.inner i).cap]
  funext _ _
  rw [responseRep, shift, response_nil]
  rfl

end Factory

/-- A smoothing channel on the tube. -/
structure Loud (L : ℝ) {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (X 4 → U) → X 4 → E) : Prop where
  reg u : ContDiff ℝ ∞ (A u)
  per {u} : Periodic u L → Periodic (A u) L
  cv {u : ℋ (X 4 → U)} {v} : TubeCv 0 u v → TubeCv ⊤ (A u) (A v)
  add {u v} : ContinuousOn u (Cyl.tube 1) → ContinuousOn v (Cyl.tube 1) → A (u+v) = A u + A v
  congr {u v} : EqOn u v (Cyl.tube 1) → A u = A v

namespace Loud

variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : (X 4 → U) → X 4 → E}

theorem zero : Loud L (fun _ : X 4 → U => (0 : X 4 → E)) where
  reg _ := contDiff_const
  per _ _ := rfl
  cv _ := (scene_zero (L := L)).fixed.cv
  add _ _ := (zero_add _).symm
  congr _ := rfl

theorem response {ι : Type} [Fintype ι] {cs : List (Channel ι E)} {W : Set (X 4)} {d t}
    (h : RepeatOn ⊤ W d t L cs) (hw : repeatSet L W ⊆ Cyl.tube 1) :
    Loud L (responseRep t L cs) where
  reg := h.cd
  per {u} hp := by
    have a := responseRep_shift (t := t) cs h.pos 1 u
    rw [Int.cast_one, one_mul, show shift L u = u from funext hp] at a
    exact fun x => congrFun a.symm x
  cv he _ _ hc _ := h.cvJet (k := 0)
    (fun y hy z _ h => he y z h (hy.mono fun e => hw e)) hc
  add hu hv := h.add (hu.mono hw) (hv.mono hw)
  congr he := h.congr (he.mono hw)

theorem scene (h : Loud L A) {u} (hp : Periodic u L) : Scene L ⊤ (A u) :=
  ⟨h.per hp, fun _ _ => (h.reg _).contDiffAt⟩

theorem scenes (h : Loud L A) {u : ℋ (X 4 → U)} {v} (hu : Scenes L 0 u v) :
    Scenes L ⊤ (A u) (A v) :=
  ⟨h.scene hu.scene.per, hu.ev.mono (fun e => h.scene e.per), h.cv hu.cv⟩

end Loud

namespace Factory

variable (F : Factory)

theorem ia : Loud F.L (F.b.law .inner).ia := by
  obtain ⟨_, h⟩ := F.seam 0
  rw [F.settings_zero] at h
  exact Loud.response h.aux (F.repeat_hall.trans interior_subset)

theorem ic : Loud F.L (F.b.law .inner).ic := by
  obtain ⟨_, h⟩ := F.seam 0
  rw [F.settings_zero] at h
  exact Loud.response h.constraint (F.repeat_hall.trans interior_subset)

/-- Channel transmission followed by data construction and torus
extension. Continuous linear with arbitrary gain in both time and space.
Use additive + continuous, and for continuity the full pipeline
of jet convergence on the tube and boundedness of torus extension. -/
private theorem via_lin {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U]
    {A : (X 4 → U) → AuxF} {B : (X 4 → U) → TenF}
    (a : Loud F.L A) (b : Loud F.L B) (j) (s) :
    (fields U F.L 0 5).Lin (fields _ F.L j s)
      (fun u => widen (dry (A (merge u)) (B (merge u))).data) := by
  let D u := (dry (A (merge u)) (B (merge u))).data
  have sc {u} (h : (fields U F.L 0 5).Has u) : Scene F.L 0 (merge u) :=
    h.scene (k := 0) le_rfl (by norm_num)
  have reg {u} (h : (fields U F.L 0 5).Has u) : COn 2 (D u) (Cyl.tube 1) :=
    ((a.scene (sc h).per).data le_top ((b.scene (sc h).per).lower le_top)).reg
  have diff v := (a.reg v).differentiable (by simp)
  apply Room.lin_of_con
  · intro u v hu hv
    apply Eq.trans _ (widen_add (reg hu) (reg hv))
    refine congrArg widen ?_
    have cu := (sc hu).reg.continuousOn
    have cv := (sc hv).reg.continuousOn
    unfold D
    rw [show merge (u+v) = merge u + merge v from rfl, a.add cu cv, b.add cu cv]
    exact funext fun x => data_add (diff _ _) (diff _ _)
  · intro u v h
    have e := h.scenes (k := 0) le_rfl (by norm_num)
    exact F.via_back_top ((a.scenes e).data le_top (b.scenes e)) j s

theorem viaAux_lin (j) (s) :
    (fields (Ten ℝ) F.L 0 5).Lin (fields _ F.L j s) (fun u => F.viaAux (merge u)) :=
  F.via_lin F.ia Loud.zero j s

theorem viaStress_lin (j) (s) :
    (fields (X 4) F.L 0 5).Lin (fields _ F.L j s) (fun u => F.viaStress (merge u)) :=
  F.via_lin Loud.zero F.ic j s

end Factory

/-! ### Smoothness of the effective data -/

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : ℝ} {j : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℝ A] {X₀ : Room A}
    {u : A → ℝ → X 3 → E} {v : A → ℝ → X 3 → H}

theorem Room.Lin.pair_field (h : X₀.Lin (fields E L j s) u)
    (l : X₀.Lin (fields H L j s) v) :
    X₀.Lin (fields (E × H) L j s) (fun a t x => (u a t x, v a t x)) := by
  have t : ((Fbox E s).prod (Fbox H s)).Lin (Fbox _ s)
      (fun y x => (y.1 x, y.2 x)) := ⟨Fld.pair, Fld.val_pair⟩
  exact (h.pair l).trans ((Room.pair_arc ..).trans (t.arc L j))

variable (j) in
theorem post_field [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {g : E → H} (h : ContDiff ℝ ∞ g) (hL : 0 < L) (hs : 2 ≤ s) :
    (fields E L j s).Smooth (fields H L j s)
      (fun f t x => g (f t x))
      (fun f v t x => fderiv ℝ g (f t x) (v t x)) := by
  have := fbox_complete H hs
  suffices (Fbox E s).Smooth (Fbox H s) (fun f x => g (f x))
      (fun f v x => fderiv ℝ g (f x) (v x)) from this.arc j hL
  have a : ((3:ℕ):ℝ)/2 < s := lt_of_lt_of_le (by norm_num) hs
  exact ⟨Fld.post g, contDiff_iff_contDiffAt.mpr
    (fun _ => Fld.cAt_post_top a (fun _ => h.contDiffAt)),
    fun f => Fld.val_post ((Fld.has f).post_top (by linarith only [hs]) (fun _ => h.contDiffAt)),
    fun _ _ => funext (Fld.fderiv_post a (fun _ => h.contDiffAt) _)⟩

end

namespace Factory
variable (F : Factory)

abbrev stage (j : ℕ) (s : ℝ) := (F.back j s).prod F.studio.X₀

variable (j : ℕ) {s : ℝ}

variable (s) in
theorem lin_prelim : (F.stage j s).Lin (fields _ F.L j s) F.prelim :=
  have lab := (Room.snd (F.back j s) F.studio.X₀).trans (syn_reel _ _ _ (by norm_num))
  ((Room.fst ..).trans (Room.snd ..)).add
    ((lab.trans (fields_lower _ _ (by decide) (by norm_num))).trans (F.viaAux_lin j s))

theorem lin_cRaw (hs : 5 ≤ s) :
    (F.stage j s).Lin (fields CRaw F.L 0 5)
      (fun x t y => (F.prelim x t y, (duo x.2 t).phys.slots y)) :=
  have slots : (Ybox (ι := IdS) 20).Lin (Fbox _ 5) (fun y => y.phys.slots) :=
    ⟨Y.slots (by norm_num) (by norm_num), fun _ => rfl⟩
  have y := (Room.snd (F.back j s) F.studio.X₀).trans (lin_duo ..)
  ((F.lin_prelim j s).trans (fields_lower _ _ (Nat.zero_le _) hs)).pair_field
    ((y.trans (slots.arc ..)).trans (fields_lower _ _ (by decide) le_rfl))

/-- Smoothness into the room of effective data, with respect to
*both* inputs (stage = variable environment room × low metric room). -/
theorem smooth_env (hs : 5 ≤ s) :
    (F.stage j s).Smooth (fields _ F.L j s) F.env F.dEnv :=
  have h := ((F.lin_cRaw j hs).smooth.trans (post_field 0 F.cd F.pos (by norm_num))).trans
    (F.viaStress_lin j s).smooth
  (F.lin_prelim j s).smooth.sub h

/-! ### Agreement with the channels on the tube -/

theorem pre_eq (i) (g) :
    (F.law i).pre g = dry (F.aux i + (F.b.law .inner).ia g) 0 := by
  unfold Law.pre
  rw [F.law_ia i, F.law_cap i, show (F.law i).base = _ from F.base_dry i]
  simp only [dry, Pi.zero_apply, zero_mul, add_zero, Frozen.mk.injEq, and_true, true_and]
  rfl

theorem freeze_eq (i) (g) :
    (F.law i).freeze g = dry (F.aux i + (F.b.law .inner).ia g)
      (-(F.b.law .inner).ic ((F.law i).C g)) := by
  unfold Law.freeze
  rw [F.law_ic i, F.pre_eq]; simp [dry]

end Factory

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X 4 → E} {x : X 4}

theorem tube_jEq (hu : CAt k u x) (hv : CAt k v x)
    (e : EqOn u v (Cyl.tube 1)) (hx : x ∈ Cyl.tube 1) : JEq x k u v :=
  JEq.of_closure hu hv
    (closure_mono (interior_mono (fun _ h => e h)) (tube_thick zero_lt_one hx))

end

namespace Take
variable {F : Factory} {t : Take F}

theorem Plays.scene (h : t.Plays) : Scene F.L 5 t.lab :=
  h.low.scene_decode le_rfl (by norm_num)

theorem Plays.scene_ice (h : t.Plays) : Scene F.L F.wall t.ice.data :=
  ⟨congrFun ((F.period_link t.i).freeze (.of_eq (funext h.scene.per))).data.shift_eq,
    F.frozen_reg _ _⟩

private theorem wide_eq' {a : AuxF} {f : TenF} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) :
    EqOn (merge (widen (dry a f).data)) (dry a f).data (Cyl.tube 1) :=
  widen_eq fun _ _ => Frozen.data_cAt
    (CAt.lower ha.contDiffAt le_top) contDiffAt_const (CAt.lower hf.contDiffAt le_top)

theorem prelim_eq (t : Take F) :
    EqOn (merge (F.prelim t.x)) (t.law.pre t.lab).data (Cyl.tube 1) := by
  rw [F.pre_eq]
  intro x hx
  have hp := widen_eq ((F.scene_stock t.i).lower (by bill F)).reg hx
  have hq := wide_eq' (f := 0) (F.ia.reg t.lab) contDiff_const hx
  have hd := ((F.scene_aux t.i).reg x hx).diff (by bill F)
  have e := data_add (f := 0) (g := 0) hd (((F.ia.reg t.lab).differentiable (by simp)) x)
  rw [zero_add] at e
  refine (congrArg₂ (·+·) hp hq).trans ?_
  rw [Factory.stock, F.base_dry]
  exact e.symm

theorem Plays.cAt (h : t.Plays) (x) : CAt 2 t.lab x :=
  h.low.cAt_decode (k := 2) (by decide) (by norm_num) x

theorem Plays.phys (h : t.Plays) (r) : (duo t.g r).phys = ydata t.lab r := by
  unfold ydata lab
  rw [← h.low.decode_dot (by decide) (by norm_num)]
  rfl

theorem Plays.slot_eq (h : t.Plays) (x) :
    (duo t.g (x 0)).phys.slots (X.tail x) = Wave.slots t.lab (pd 0 t.lab) x := by
  rw [h.phys, slot_slice (h.cAt _), X.cons_tail]

theorem Plays.C_eq (h : t.Plays) :
    EqOn (F.C ∘ F.cRaw t.x) (t.law.C t.lab) (Cyl.tube 1) := by
  intro x hx
  let v : CRaw := ((t.law.pre t.lab).data x, Wave.slots t.lab (pd 0 t.lab) x)
  have hv : v.grad = grad4 t.lab x := by funext i; cases i using Fin.cases <;> rfl
  have e : F.cRaw t.x x = v := Prod.ext (t.prelim_eq hx) (h.slot_eq x)
  change F.C _ = _
  rw [e, F.c_eq (v := v) (h.safe hx), Render.constraint, hv]
  rfl

/-- The ambient data agree on the tube with the actual frozen law
at low plays. Both the preliminary auxiliary response and constraint
feedback are exact there, so the latter may equivalently use the
clipped constraint built from the preliminary ambient data. -/
theorem Plays.env_eq (h : t.Plays) :
    EqOn (merge (F.env t.x)) t.ice.data (Cyl.tube 1) := by
  intro x hx
  refine (congrArg₂ (·-·) (t.prelim_eq hx) (wide_eq' (a := 0) contDiff_const
    (F.ic.reg (F.C ∘ F.cRaw t.x)) hx)).trans ?_
  change _ = ((F.law t.i).freeze t.lab).data x
  rw [F.ic.congr h.C_eq, F.pre_eq, F.freeze_eq]
  funext i
  cases i <;> simp [dry, Frozen.data, Data.mk, grad4, pd]

theorem ice_z (t : Take F) (x) : Raw.z (t.ice.a x) = -dtCov := by
  obtain ⟨_, _, h⟩ := (F.inner t.i).channels
  change Raw.z ((((F.settings t.i).repeated 0 F.L).freeze t.lab).a x) = _
  rw [h.rep_a (F.inner t.i).scale]
  change grad4 (F.settings t.i).ell x = _
  rw [show (F.settings t.i).ell = _ from (F.setup t.i).ell .inner]
  funext i
  change pd i (fun x : X 4 => -x 0) x = _
  rw [pd_neg, pd_apply i (f := fun y => y) differentiableAt_id, pd_id]
  simp [dtCov, Pi.single_apply, eq_comm]

end Take
end

section
open Set Cyl ER Wave Filter
open scoped ContDiff

/-! ### Convergence and continuation of low trials -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞}

theorem tube_congr {u v : ℋ (X 4 → E)} {f g} (hc : TubeCv k u f)
    (hv : Ev (COn k v (Cyl.tube 1))) (hg : COn k g (Cyl.tube 1))
    (e : Ev (EqOn v u (Cyl.tube 1))) (e₀ : EqOn g f (Cyl.tube 1)) :
    TubeCv k v g := by
  intro x y cv hx
  have h := hc x y cv hx
  have hy := cv.mem_closed (tube_closed _) hx
  have reg := (hx.and hv).mono (fun p => p.2 _ p.1)
  refine ⟨.of_ev reg, hg y hy, fun w hw => ?_⟩
  rw [(tube_jEq (hg y hy) h.reg e₀ hy).jets w hw]
  refine (h.cv w hw).congr_ev ?_
  evt [reg, h.uc _ hw, e, hx] with reg hr e hx
  symm
  exact (tube_jEq (reg.lower hw) hr e hx).jets _ le_rfl

variable {F : Factory}

theorem Factory.bg_work (F : Factory) : F.Bg.Lin F.studio.X (fun u => u) :=
  (Wave.Acc _).cycle_lower _ le_rfl (show F.studio.floor ≤ F.bg by bill F)

namespace Take

variable {a : Take F} {z : ℋ (Take F)}

theorem Audition.plays (h : a.Audition) : a.Plays :=
  ⟨F.studio.low.has h.work, h.safe⟩

/-- The metric stays in the safe open under perturbation in the low room. -/
theorem Plays.continue_ev (h : a.Plays) (hz : F.studio.X₀.Con z.g a.g) :
    Ev z.Plays := by
  have he := hz.scenes_decode le_rfl (by norm_num)
  have e : Ev (∀ x ∈ Cyl.tube 1, z.lab x ∈ F.U) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨y, hy, c⟩ := (PeriodCompact.tube F.pos 1).jet_limit
      (he.ev.mono fun hp => hp.per) (fun _ hx _ _ hc => he.cv _ _ hc hx) hx
    exact c.val (F.open_U.mem_nhds (h.safe hy.1))
  evt [hz.ev, e] with hg h
  exact ⟨hg, h⟩

theorem Audition.lab_scene (h : a.Audition) : Scene F.L F.t a.lab :=
  h.work.scene_decode le_rfl (show F.t+2 ≤ F.studio.floor by bill F)

theorem Con.lab (h : Take.Con z a) : Scenes F.L F.t z.lab a.lab :=
  h.work.scenes_decode le_rfl (show F.t+2 ≤ F.studio.floor by bill F)

theorem Con.environment (h : Con z a) :
    (fields _ F.L F.t F.bg).Con (F.env z.x) (F.env a.x) :=
  (F.smooth_env _ (by bill F)).con (h.env.pair (F.studio.low.con h.work))

/-- Transfer convergence in the script setting to spacetime convergence
of the actual frozen data up to t. Uses agreement and separate regularity
on the tube; no condition on how the settings tag varies beyond what is
packaged in `Con`. -/
theorem Con.ice (h : Con z a) (ha : a.Plays) :
    TubeCv F.t z.ice.data a.ice.data := by
  have ht : (F.t:ℕ∞) ≤ F.wall := le_add_self.trans F.reg_bg
  have hz := ha.continue_ev (F.studio.low.con h.work)
  exact tube_congr (h.environment.scenes le_rfl (by bill F)).cv
    (hz.mono fun e => (e.scene_ice.lower ht).reg) (ha.scene_ice.lower ht).reg
    (hz.mono fun e => e.env_eq.symm) ha.env_eq.symm

theorem Audition.fixed (h : a.Audition) : Con a a :=
  ⟨(F.env_has _).const, h.work.const⟩

end Take

namespace Factory

variable (F)

theorem star_lab : EqOn F.first.lab (F.b.g .inner) (Cyl.tube 1) :=
  decode_encode (F.scene_raw.lower (by bill F)).reg

theorem first_play : F.first.Plays :=
  ⟨F.studio.low.has (F.bg_work.has F.star_bg), fun _ hx => F.star_lab hx ▸ F.safe hx⟩

theorem first_law : F.first.law = F.b.law .inner :=
  congrArg (fun p : Settings => p.repeated 0 F.L) F.settings_zero

end Factory
end

/-!
## Regularity of the ambient script

The paralinearized remainder has high regularity as function of the
trial metric. Also prove smoothing estimates on its differential
(with coefficient variation correction), at a more regular metric.
-/

section
open Set Cyl ER Torus Wave
open scoped ContDiff

namespace Factory

variable (F : Factory) {h l s t : ℝ}

/-! ### Variable depth

Pair of fields at spatial depths h (data) and l (metric data pair
as a Fourier state), then path of such pairs. Smoothness is transferred
by the room path machinery: slice operators Q give smooth maps, so do
their path versions on the inlet; precompose with the smooth feed
from the deck (effective data and the metric pair). -/

/-- Spatial inlet to Q. -/
abbrev Inlet (h l : ℝ) := (Fbox (Data ℝ) h).prod (Ybox (ι := IdS) l)

abbrev inlet (j : ℕ) (h l : ℝ) := (Inlet h l).arc F.L j

theorem local_act (L : QSym.Level h l s) :
    (Inlet h l).Smooth (Fbox (Ten ℝ) s)
      (fun u => F.Q.act u.1 u.2)
      (fun u v => F.Q.dact u.1 u.2 v.1 v.2) :=
  ⟨_, F.nice.smooth_actMap L, F.nice.val_actMap L, F.nice.fderiv_actMap L⟩

theorem local_lin (L : QSym.Level h l s) :
    (Inlet h l).Smooth (Fbox (Coeff IdS) s)
      (fun u => F.Q.lin u.1 u.2)
      (fun u v => F.Q.dlin u.1 u.2 v.1 v.2) :=
  ⟨_, F.nice.smooth_linMap L, F.nice.val_linMap L, F.nice.fderiv_linMap L⟩

theorem local_rest (L : QSym.Gain h l s t) :
    (Inlet h l).Smooth (Sbox (ι := IdS) t)
      (fun u => F.Q.rest F.drum.c F.drum.b u.1 u.2)
      (fun u v => F.Q.drest F.drum.c F.drum.b u.1 u.2 v.1 v.2) :=
  ⟨_, F.nice.smooth_restMap _ _ L, F.nice.val_restMap _ _ L, F.nice.fderiv_restMap _ _ L⟩

theorem inlet_act (L : QSym.Level h l s) (j) :
    (F.inlet j h l).Smooth (reel (ι := IdS) F.L j s)
      (fun u t => fcrPi (F.Q.act (u t).1 (u t).2))
      (fun u v t => fcrPi (F.Q.dact (u t).1 (u t).2 (v t).1 (v t).2)) :=
  ((F.local_act L).trans (fcr_lin IdS s).smooth).arc j F.pos

theorem inlet_pair (j) {e y} (he : (fields (Data ℝ) F.L j h).Has e)
    (hy : (traj (ι := IdS) F.L j l).Has y) :
    (F.inlet j h l).Has (fun t => (e t, y t)) :=
  (Room.pair_arc ..).has (he.pair hy)

def input (x : Point) := fun t => (F.env x t, duo x.2 t)
def dinput (x v : Point) := fun t => (F.dEnv x v t, duo v.2 t)

/-- General rectangular room for the metric; fixed time depth for the environment. -/
abbrev deck (j : ℕ) (h l : ℝ) :=
  (F.back F.t h).prod (reel (ι := IdS) F.L (j+1) l)

structure Range (j : ℕ) (h l : ℝ) : Prop where
  low : 4 ≤ j
  time : j ≤ F.studio.k
  env : 5 ≤ h
  body : 20 ≤ l

namespace Range
variable {F} {j : ℕ} (r : F.Range j h l)
include r

theorem stage : (F.deck j h l).Lin (F.stage F.t h) (fun x => x) :=
  (Room.fst _ _).pair
    ((Room.snd _ _).trans ((Wave.Acc IdS).cycle_lower F.L (Nat.succ_le_succ r.low) r.body))

theorem env_smooth : (F.deck j h l).Smooth (fields (Data ℝ) F.L j h) F.env F.dEnv :=
  (r.stage.smooth.trans (F.smooth_env _ r.env)).trans
    (fields_lower _ _ (r.time.trans (Nat.le_succ _)) le_rfl).smooth

theorem input : (F.deck j h l).Smooth (F.inlet j h l) F.input F.dinput :=
  (r.env_smooth.pair ((Room.snd _ _).trans (lin_duo IdS F.L j l)).smooth).trans
    (Room.pair_arc ..).smooth

theorem act (L : QSym.Level h l s) :
    (F.deck j h l).Smooth (reel F.L j s) F.accel F.dAccel :=
  r.input.trans (F.inlet_act L j)

theorem coeff (L : QSym.Level h l s) :
    (F.deck j h l).Smooth (fields _ F.L j s) F.coeff F.dCoeff :=
  have := fbox_complete (Coeff IdS) ((by norm_num : (2:ℝ) ≤ 5).trans L.low)
  r.input.trans ((F.local_lin L).arc j F.pos)

theorem kick (t) :
    (F.deck j h l).Lin (reel F.L j t) (fun x => F.band.kick x.2) :=
  (Room.snd _ _).trans (F.band.kick_lin j j (by linarith only [r.body]) _)

theorem rem (L : QSym.Gain h l s t) :
    (F.deck j h l).Smooth (reel F.L j t) F.rem F.drem :=
  -- Accel minus osc gives exactly the local rest; then add the kick and project.
  have rest := r.input.trans ((F.local_rest L).arc j F.pos)
  (rest.add (r.kick t).smooth).trans (F.band.cut_lin ..).smooth

end Range

/-! ### Working depths

Here are the main decks, in terms of (environment, trial) regularity:

* bare: environment in Z, metric in the low X₀;
* mid: environment in Z, metric in X;
* fine: like mid, with higher spatial regularity of the environment
  (main use: higher spatial regularity of R);
* full: environment in Z and metric at background regularity Bg
  (main use: the gain estimate for D).
-/

abbrev bare := F.deck 4 F.bg 20
abbrev mid := F.deck F.studio.k F.bg F.studio.floor
abbrev fine := F.deck F.studio.k F.studio.top F.studio.floor
abbrev full := F.deck F.studio.k F.bg F.bg

theorem bare_range : F.Range 4 F.bg 20 := by constructor <;> bill F
theorem mid_range : F.Range F.studio.k F.bg F.studio.floor := by constructor <;> bill F
theorem fine_range : F.Range F.studio.k F.studio.top F.studio.floor := by constructor <;> bill F
theorem full_range : F.Range F.studio.k F.bg F.bg := by constructor <;> bill F

theorem bare_level : QSym.Level F.bg 20 5 := by constructor <;> bill F

abbrev timbre := fields (Coeff IdS) F.L F.studio.k (F.studio.floor-2)

theorem coeff_timbre : F.mid.Smooth F.timbre F.coeff F.dCoeff :=
  F.mid_range.coeff (by constructor <;> bill F)

/-- Verify smooth script hypotheses of Studio (in particular,
smoothness of R to a spatial depth *above* that of X). -/
theorem script_smooth : F.script.Smooth F.Z where
  coeff := F.mid_range.coeff (by constructor <;> bill F)
  rem := F.mid_range.rem (s := F.studio.floor-2) (by refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> bill F)
  jac _ _ _ := rfl

theorem fine_rem : F.fine.Smooth (F.studio.F F.studio.top) F.rem F.drem :=
  F.fine_range.rem (s := F.studio.floor-2) (by refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> bill F)

theorem accel_bare : F.bare.Smooth F.band.forces F.accel F.dAccel :=
  (F.bare_range.act F.bare_level).trans
    ((Wave.Acc IdS).cycle_lower _ (Nat.zero_le _) (by norm_num)).smooth

theorem coeff_bare : F.bare.Smooth (fields _ F.L 4 5) F.coeff F.dCoeff :=
  F.bare_range.coeff F.bare_level

/-- Actual equation output on the torus; no final projection. -/
def defect (x : Point) := dot (dot x.2) - F.accel x

def ddefect (x v : Point) := dot (dot v.2) - F.dAccel x v

theorem defect_smooth : F.bare.Smooth F.band.forces F.defect F.ddefect :=
  (((Room.snd ..).trans F.studio.base_low).trans (F.band.ddy_lin ..)).smooth.sub F.accel_bare

end Factory

/-! ### Small-room algebra

Everything already works at low regularity with metric in X₀.
Both nonlinear and linearized identities boil down to the same
algebra of the corrected operator: see Packet, `Band.load`.
-/

namespace Take.Plays
variable {F : Factory} {a : Take F} (ha : a.Plays) {u : Reel IdS}
include ha

theorem point : F.bare.Has a.x := (F.env_has _).pair ha.low

theorem input : (F.inlet 4 F.bg 20).Has (F.input a.x) := F.bare_range.input.has ha.point

theorem base : F.band.base.Has a.g := F.studio.base_low.has ha.low

theorem coef : F.band.Compatible (F.coeff a.x) :=
  (fields_lower _ _ (Nat.zero_le _) le_rfl).has (F.coeff_bare.has ha.point)

theorem accel : F.band.forces.Has (F.accel a.x) :=
  F.accel_bare.has ha.point

theorem cut_R : F.band.cut a.d.R = a.d.R :=
  ha.coef.cut_load ha.base ha.accel

/-- W minus target R is exactly the projected defect. -/
theorem residual : a.d.W a.g - a.d.R = F.band.cut (F.defect a.x) :=
  ha.coef.load_sub ha.base (F.band.ddy ha.base) ha.accel

variable (hu : F.studio.X₀.Has u)
include hu

omit ha in theorem var : F.bare.Has (0, u) := F.Z.has_zero.pair hu

theorem dcoef : F.band.Compatible (F.dCoeff a.x (0, u)) :=
  (fields_lower _ _ (Nat.zero_le _) le_rfl).has
    ((F.coeff_bare.dlin ha.point).has (var hu))

theorem daccel : F.band.forces.Has (F.dAccel a.x (0, u)) :=
  (F.accel_bare.dlin ha.point).has (var hu)

/-- Compatibility of the script's prescription (differentiate R,
accounting for the variation of W) with loading the linearized acceleration directly. -/
theorem D_eq : a.d.D u = F.band.load (F.coeff a.x) u (F.dAccel a.x (0, u)) := by
  have f := ha.daccel hu
  have h := ha.coef.load_sub (F.studio.base_low.has hu) f (f.sub ((ha.dcoef hu).osc ha.base))
  rw [sub_sub_cancel] at h
  exact (sub_eq_iff_eq_add'.mp h).symm

theorem cut_D : F.band.cut (a.d.D u) = a.d.D u := by
  rw [ha.D_eq hu]; exact ha.coef.cut_load (F.studio.base_low.has hu) (ha.daccel hu)

theorem dresidual :
    a.d.W u - a.d.D u = F.band.cut (F.ddefect a.x (0, u)) := by
  have v := F.studio.base_low.has hu
  rw [ha.D_eq hu]; exact ha.coef.load_sub v (F.band.ddy v) (ha.daccel hu)

end Take.Plays

/-! ### Smoothing of the differential at backgrounds

The metric enters acceleration directly and also via the data slots.
The latter route maps low to high since the data slots depend smoothly
on low norms through channels. On the direct route use linear para
remainder with high-reg coefficients.
-/

namespace Take

variable {F : Factory} {a : Take F} {u : Reel IdS}

/-- Indirect contribution through data variation. -/
def indirect (a : Take F) (u : Reel IdS) : Reel IdS :=
  fun t => fcrPi (F.Q.dact (F.env a.x t) (duo a.g t) (F.dEnv a.x (0, u) t) 0)

/-- Local direct contribution (the data held fixed). -/
def direct (a : Take F) (u : Reel IdS) : Reel IdS :=
  fun t => Mode.raw.acc (F.coeff a.x t) ((Y IdS).re (duo u t))

theorem Plays.parts (ha : a.Plays) (hu : F.studio.X₀.Has u) :
    F.dAccel a.x (0, u) = indirect a u + direct a u := by
  have l := (F.inlet_act F.bare_level 4).dlin ha.input
  have e := (F.bare_range.env_smooth.dlin ha.point).has (var hu)
  have y := (lin_duo ..).has hu
  have p := F.inlet_pair 4 e ((traj (ι := IdS) F.L 4 20).has_zero)
  have q := F.inlet_pair 4 ((fields (Data ℝ) F.L 4 F.bg).has_zero) y
  have add := l.map_add p q
  simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_add, Prod.snd_add, add_zero, zero_add] at add
  refine add.trans (congrArg (_ + ·) (funext fun t => ?_))
  have hy := (y.lower le_rfl (by norm_num : (5:ℝ) ≤ 20)).slice t
  rw [direct, Mode.raw_acc (fbox_has.mp (ha.coef.slice t)) (HScale.box_has.mp hy)]
  exact congrArg fcrPi (funext fun x => F.nice.dact_zero _ _ _ x)

/-- Plays at background regularity. -/
structure Album (a : Take F) : Prop extends a.Plays where
  bg : F.Bg.Has a.g

namespace Album
variable (ha : a.Album)
include ha

theorem point : F.full.Has a.x := (F.env_has _).pair ha.bg

theorem input : (F.inlet F.studio.k F.bg F.bg).Has (F.input a.x) :=
  F.full_range.input.has ha.point

/-- Indirect term is smoothing in both time and space. -/
theorem indirect : F.studio.X₀.Lin (F.studio.F F.studio.raw) a.indirect :=
  let e := (F.smooth_env F.t (by bill F : (5:ℝ) ≤ F.bg)).dlin ha.toPlays.point
  let e' := e.trans (fields_lower _ _ (Nat.le_succ _) le_rfl)
  let f := ((Room.lin_zero _ _).pair F.studio.X₀.refl).trans e'
  ((f.pair (Room.lin_zero _ (traj (ι := IdS) F.L F.studio.k F.bg))).trans (Room.pair_arc ..)).trans
    ((F.inlet_act (by constructor <;> bill F) F.studio.k).dlin ha.input)

variable {j : ℕ}

theorem coeff (hj : j ≤ F.studio.k) : (fields _ F.L j (F.bg-2 : ℝ)).Has (F.coeff a.x) :=
  (fields_lower _ _ hj le_rfl).has
    ((F.full_range.coeff (by constructor <;> bill F)).has ha.point)

theorem gap (hj : j ≤ F.studio.k) :
    (reel F.L (j+1) 20).Lin (reel F.L j (F.studio.raw-1))
      (fun u => F.band.osc (F.coeff a.x) u - a.direct u) := by
  have bil : (Fbox (Coeff IdS) (F.bg-2 : ℝ)).Bilin (Ybox 20) (Sbox (F.studio.raw-1))
      (fun b y => F.band.mode.acc b y - Mode.raw.acc b y) := by
    obtain ⟨_, _, _, h⟩ := Mode.clm_rem IdS (F.bg-2) 20 (F.studio.raw-1)
      (by bill F) (by bill F) (by bill F) (by bill F)
    obtain ⟨A, _, he⟩ := h F.drum.c F.drum.b
    exact ⟨A, he⟩
  exact ((lin_duo IdS F.L j 20).trans ((Room.box_re (Y IdS) _).arc F.L j)).trans
    ((bil.arc F.L j).right (ha.coeff hj))

/-- The smoothing estimate used for both the raw and final displays. -/
theorem lin (hl : 4 ≤ j) (hj : j ≤ F.studio.k) :
    (reel F.L (j+1) 20).Lin (reel F.L j (F.studio.raw-1)) a.d.D := by
  have low := (Wave.Acc IdS).cycle_lower F.L (Nat.succ_le_succ hl) (le_refl 20)
  have i := (low.trans ha.indirect).trans ((Wave.Acc IdS).cycle_lower _ hj le_rfl)
  have f := (i.sub (ha.gap hj)).add (F.band.kick_lin j j (by norm_num) _)
  refine (f.trans (F.band.cut_lin ..)).congr fun u hu => ?_
  rw [ha.toPlays.D_eq (low.has hu), Band.load, ha.toPlays.parts (low.has hu)]
  congr 1
  abel

theorem gain (h : a.d.Live) : a.d.Gain :=
  ⟨h, ha.lin, fun _ => ha.toPlays.cut_D⟩

end Album

/-! ### Regularity upgrade of the rendered fixed point -/

/-- A rendered fixed point with the input regularity of its seed cusp. -/
structure Master (a : Take F) (p : Line) : Prop extends a.Cut p where
  ready : a.d.Ready
  cusp : (traj F.L 0 F.body).Has (duo (a.d.S p))

variable {p : Line}

namespace Master
variable (ha : a.Master p)
include ha

theorem wave : a.d.W a.g = a.d.R := by
  rw [ha.fixed]; exact (ha.ready.solves p).wave

theorem clear : F.band.Clear a.g := by
  rw [ha.fixed]; exact (ha.ready.solves p).toClear

theorem eqn : dot (dot a.g) = F.band.cut (F.accel a.x) := by
  have hp := ha.toAudition.plays
  have h := hp.residual
  change _ = F.band.cut (dot (dot a.g) - F.accel a.x) at h
  rw [ha.wave, sub_self, (F.band.cut_lin ..).map_sub (F.band.ddy hp.base) hp.accel,
    ha.clear.cut_ddy] at h
  exact sub_eq_zero.mp h.symm

theorem seed : F.band.Clear (a.d.S p) :=
  (ha.ready.trace p).toClear

theorem tail_clear : F.band.Clear (a.g - a.d.S p) := ha.clear.sub ha.seed

theorem tail : (traj F.L 0 F.studio.top).Has (duo (a.g - a.d.S p)) := by
  rw [ha.fixed]; exact ha.ready.tail p

theorem spatial : (traj F.L 0 F.body).Has (duo a.g) := by
  have h := ha.tail
  rw [(lin_duo ..).map_sub ha.clear.has ha.seed.has] at h
  exact ((h.lower le_rfl (by bill F)).add ha.cusp).congr (sub_add_cancel ..)

/-- Time differentiation now doesn't require differentiating channels,
since their output is smooth. -/
theorem env (j) : (fields _ F.L j F.body).Has (F.env a.x) :=
  (F.smooth_env j (by bill F)).has
    ((F.env_top ha.fresh j F.body).pair ha.toAudition.plays.low)

/-- Starting with spatial regularity from seed + tail,
upgrade time regularity via the second derivative equation.
Work in the pair, paying one spatial derivative per time derivative. -/
theorem climb {j : ℕ} (hj : j ≤ F.endReg) :
    (traj F.L j (F.body-j)).Has (duo a.g) := by
  induction j with
  | zero => simpa only [Nat.cast_zero, sub_zero] using ha.spatial
  | succ j ih =>
    have y := ih (Nat.le_of_succ_le hj)
    rw [Nat.cast_succ, ← sub_sub]
    have k : QSym.Level F.body (F.body-j) (F.body-j-1-1) := by
      constructor <;> bill F [hj]
    have w : (reel F.L j (F.body-j-1-1)).Has (dot (dot a.g)) := by
      rw [ha.eqn]
      have w := (F.inlet_act k j).has (F.inlet_pair j (ha.env j) y)
      exact (F.band.cut_lin ..).has w
    have dy := (cycle_pair IdS F.L j le_rfl).has ((((Ysnd ..).arc F.L j).has y).pair w)
    exact Room.Has.succ F.pos (v := duo (dot a.g)) (y.lower (Nat.zero_le _) (by linarith only))
      (dOn_pair.mpr ⟨ha.clear.has.dOn, ha.clear.has.dot.dOn⟩) dy

theorem metric_reel {j : ℕ} (hj : j ≤ F.endReg) :
    (reel F.L j (F.body-j)).Has a.g := ((Yfst ..).arc F.L j).has (ha.climb hj)

theorem album : a.Album :=
  ⟨ha.toAudition.plays, (ha.metric_reel (by bill F)).lower le_rfl (by bill F)⟩

theorem cAt (x) : CAt F.endReg a.lab x := by
  have h : Mixed F.L F.endReg (fun t => synrPi (a.g t)) := by
    intro j l hj
    exact (syn_reel _ _ _ (by linarith only)).has
      ((ha.metric_reel (by omega)).lower le_rfl (by bill F [hj]))
  exact h.cAt x

end Master

/-! ### Remainders and coefficients through the rendering -/

theorem Audition.mid (ha : a.Audition) : F.mid.Has a.x :=
  (F.env_has _).pair ha.work

theorem Audition.coeff (ha : a.Audition) : F.studio.tones.Has a.d.aPath :=
  F.script_smooth.coeff.has ha.mid

theorem Audition.fine (ha : a.Audition) (hi : a.i ≠ 0) : F.fine.Has a.x :=
  (F.env_top hi _ _).pair ha.work

theorem Audition.ready (ha : a.Audition) (hi : a.i ≠ 0) (hl : a.d.Live) : a.d.Ready :=
  ⟨hl, F.fine_rem.has (ha.fine hi), ha.plays.cut_R⟩

theorem Audition.timbre (ha : a.Audition) : F.timbre.Has (F.coeff a.x) :=
  F.coeff_timbre.has ha.mid

theorem Plays.wave_space (ha : a.Plays) (t) : Per (slice a.wave t) :=
  (fbox_has.mp (ha.coef.slice t)).per

theorem Plays.wave_time (ha : a.Plays) : Periodic a.wave F.L :=
  ha.coef.per_merge

theorem wave_hyp (a : Take F) (x) : (a.wave x).p.Good := F.good _

theorem Audition.wave_reg (ha : a.Audition) : COn F.studio.k a.wave univ :=
  fun x _ => (ha.timbre.mixed le_rfl (by bill F)).cAt x

namespace Con
variable {z : ℋ (Take F)} (h : Con z a)
include h

theorem mid : F.mid.Con z.x a.x := h.env.pair h.work

theorem coeff : F.studio.tones.Con z.d.aPath a.d.aPath :=
  F.script_smooth.coeff.con h.mid

theorem timbre : F.timbre.Con (F.coeff z.x) (F.coeff a.x) :=
  F.coeff_timbre.con h.mid

theorem jets : JetsCv F.studio.k univ z.wave a.wave :=
  fun _ _ _ _ hx => h.timbre.merge_jet le_rfl (by bill F) hx

theorem high (hi : a.i ≠ 0) (he : Ev (z.i = a.i)) :
    (F.studio.F F.studio.top).Con z.d.R a.d.R :=
  F.fine_rem.con
    (((F.env_top hi _ _).const.congr (by evt [he]; rw [he]) rfl).pair h.work)

end Con

/-! ### High estimate for the regular/cusp splitting

Formally
`D h - W S' = (R' - W' tail) - (W S)'`. The first parenthesis is
regular (here); the second requires the variation of the cusp equation.
-/

/-- Minus the variation of W, varying in u, applied to v. -/
def modulation (a : Take F) (u v : Reel IdS) :=
  F.band.cut (F.band.osc (F.dCoeff a.x (0, u)) v)

theorem Plays.mod_lin (ha : a.Plays) (hu : F.studio.X₀.Has u) :
    F.band.base.Lin F.band.forces (a.modulation u) :=
  (((Wave.Acc IdS).cycle_lower F.L (by norm_num) le_rfl).trans
    ((F.band.osc_lin ..).right (ha.dcoef hu))).trans (F.band.cut_lin ..)

namespace Master
variable (ha : a.Master p)
include ha

theorem tail_one : (reel F.L 1 (F.studio.top-1)).Has (a.g-a.d.S p) :=
  (F.band.climb_zero ha.tail_clear.has ha.tail_clear.has.const.ev ha.tail.const).has

/-- Regular term from above, written as `D u + W' S`. -/
theorem high_part (hu : F.studio.X.Has u) :
    (F.studio.forcesAt F.studio.high).Has (a.d.D u - a.modulation u (a.d.S p)) := by
  have fine := ha.toAudition.fine ha.fresh
  have r := (F.fine_rem.dlin fine).has ((F.back ..).has_zero.pair hu)
  have hl := F.studio.low.has hu
  have osc := (F.band.cut_lin ..).has
    ((F.band.osc_lin ..).has (ha.toAudition.plays.dcoef hl) ha.tail_one)
  change (reel ..).Has (a.modulation u (a.g - a.d.S p)) at osc
  change (F.studio.forcesAt F.studio.high).Has
    (F.drem a.x (0, u) + a.modulation u a.g - a.modulation u (a.d.S p))
  rw [add_sub_assoc, ← (ha.toAudition.plays.mod_lin hl).map_sub ha.clear.has ha.seed.has]
  exact (r.lower (Nat.zero_le _) (by bill F)).add (osc.lower le_rfl (by bill F))

end Master
end Take

end

/-!
## Comparison with actual equation

Some parameter regularity (first order calculus; also joint regularity as
we'll need later for cusps). Then relate the script and actual equations.
This includes identification of the linearization, despite channel feedback.
-/

open Set Cyl ER Torus Wave Filter Topology
open scoped ContDiff

namespace Take
variable {F : Factory} {a : Take F} {u : Reel IdS}

/-- Vary along a line in the metric only. -/
def line (a : Take F) (u : Reel IdS) (z : ℝ) : Take F := ⟨a.i, a.g + z • u⟩

theorem line_zero : a.line u 0 = a := by simp [line]

theorem line_x : (fun z => (a.line u z).x) = (fun z => a.x + z • (0, u)) :=
  funext fun z => Prod.ext (by change F.envIn a.i = F.envIn a.i + z • 0; simp) rfl

namespace Plays
variable (ha : a.Plays) (hu : F.studio.X₀.Has u)
include ha hu

theorem line_lab (z) : (a.line u z).lab = a.lab + z • decode u := by
  rw [← hu.decode_smul (by norm_num) z]
  exact ha.low.decode_add (hu.smul z) (by norm_num)

theorem line_play : ∀ᶠ z in 𝓝 (0:ℝ), (a.line u z).Plays :=
  eventually_of_follows fun _ hz => ha.continue_ev
    (((Room.regular_line ha.low hu).con hz).congr (Ev.all rfl) (by simp))

theorem slope : F.bare.Slope (fun z => (a.line u z).x) (0, u) 0 := by
  rw [line_x]; exact Room.slope_line ha.point (var hu) 0

theorem coeff_slope :
    (fields _ F.L 4 5).Slope (fun z => F.coeff (a.line u z).x) (F.dCoeff a.x (0, u)) 0 :=
  (F.coeff_bare.slope (ha.slope hu)).congr .rfl (by rw [line_zero])

end Plays

theorem Audition.wave_joint (ha : a.Audition) (hu : F.studio.X.Has u) (x) :
    CAt F.studio.k (fun z : ℝ × X 4 => (a.line u z.1).wave z.2) x := by
  have r : F.mid.Regular (fun z => (a.line u z).x) := by
    rw [line_x]; exact Room.regular_line ha.mid (F.Z.has_zero.pair hu)
  exact (F.coeff_timbre.regular r).joint le_rfl (by bill F) x

end Take

/-! ### Slot comparison -/

namespace Take.Plays

variable {F : Factory} {a : Take F} (ha : a.Plays) {x : X 4}
include ha

theorem temporal (hx : x ∈ Cyl.tube 1) : Temporal (unpack (a.lab x)) :=
  F.temporal (ha.safe hx)

theorem clip (hx : x ∈ Cyl.tube 1) :
    F.Q.Agrees qsym (a.ice.data x) (Slot.lower (Wave.slots a.lab (pd 0 a.lab) x) none) :=
  F.agree _ (ha.safe hx)

/-- The linear wave coefficients agree with those for the actual frozen equation. -/
theorem wave_eq : EqOn a.wave (a.ice.eWave a.lab) (Cyl.tube 1) := by
  intro x hx
  change F.Q.coeff (merge (F.env a.x) x) ((duo a.g (x 0)).phys.slots (X.tail x)) = _
  rw [ha.slot_eq, ha.env_eq hx, ← Frozen.linear_eq _ (ha.temporal hx) (ha.cAt x)]
  exact (ha.clip hx).coeff

theorem accel_eq (hx : x ∈ Cyl.tube 1) :
    decode (F.accel a.x) x = QSym.acc a.ice.qeq a.lab x := by
  have h : Has 5 (F.Q.act (F.env a.x (x 0)) (duo a.g (x 0))) :=
    have k := (F.local_act F.bare_level).has (ha.input.slice (x 0))
    fbox_has.mp k
  change synrPi (fcrPi (F.Q.act (F.env a.x (x 0)) (duo a.g (x 0)))) (X.tail x) = _
  rw [h.synrPi_fcrPi (by norm_num), QSym.acc, ← QSym.rhs_slots]
  change F.Q.rhs (merge (F.env a.x) x) ((duo a.g (x 0)).phys.slots (X.tail x)) = _
  rw [ha.slot_eq, ha.env_eq hx]
  exact (ha.clip hx).rhs

/-- Agreement with the actual repeated equation (clipping is harmless
at a play, the environment encodes the actual data, and the local
expression in terms of slots is exactly right). -/
theorem defect_eq : EqOn (decode (F.defect a.x)) (a.law.F a.lab) (Cyl.tube 1) := by
  intro x hx
  change decode (dot (dot a.g) - F.accel a.x) x = a.ice.F a.lab x
  rw [(F.band.ddy ha.base).decode_sub ha.accel (by norm_num),
    Frozen.F_eq_acc _ (ha.temporal hx) (ha.cAt _),
    Pi.sub_apply, ha.accel_eq hx, ha.base.dot.decode_dot le_rfl (by norm_num),
    ha.base.decode_dot (by decide) (by norm_num)]

theorem law_eq {g : TenF} (hg : COn 2 g (Cyl.tube 1)) (e : EqOn a.lab g (Cyl.tube 1)) :
    EqOn (decode (F.defect a.x)) (a.law.F g) (Cyl.tube 1) := by
  -- Compare the two actual equations: localize on the open tube,
  -- which contains even the repeats of the hall, then use continuity.
  obtain ⟨_, hs⟩ := F.seam a.i
  have hm : Match (interior (Cyl.tube 1)) 0 a.lab g :=
    Match.at0_iff.mpr fun _ hx => e.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)
  have l := (hs.localize (fun _ _ _ hx => F.repeat_hall hx.1)).F hm
  have c {u} (hr : COn 2 u (Cyl.tube 1)) (hu : EqOn a.lab u (Cyl.tube 1)) :
      ContinuousOn (a.law.F u) (Cyl.tube 1) := by
    refine COn.continuousOn (k := 0) fun x hx => Frozen.F_cAt (hr x hx) ?_
      ((F.frozen_reg _ _).lower bot_le x hx)
    rw [← hu hx]; exact ha.temporal hx
  exact ha.defect_eq.trans (l.eqOn.of_subset_closure
    (c (fun x _ => ha.cAt x) (eqOn_refl ..)) (c hg e) interior_subset (tube_thick zero_lt_one))

end Take.Plays

/-! ### Variation of the actual repeated law -/

namespace Factory
variable (F : Factory)

theorem per_lin (i) {g h : TenF} (hg : Periodic g F.L) (hh : Periodic h F.L) :
    Periodic ((F.law i).linF g h) F.L :=
  congrFun ((F.period_link i).linF (.of_eq (funext hg)) (.of_eq (funext hh))).shift_eq

private theorem deriv_block (i) {g h : TenF} (hg : COn 2 g (Cyl.tube 1))
    (ht : ∀ x ∈ Cyl.tube 1, Temporal (unpack (g x))) (hh : COn 2 h (Cyl.tube 1))
    {x} (hx : x ∈ Cyl.slab (Icc 0 F.L)) :
    HasDerivAt (fun z : ℝ => (F.law i).F (g + z • h) x) ((F.law i).linF g h x) 0 := by
  have b : BlockOK 2 (Cyl.tube 1) (F.settings i) g := by
    obtain ⟨d, hd, hc⟩ := (F.inner i).channels
    have hh : F.hall ⊆ interior (Cyl.tube 1) :=
      fun y hy => F.repeat_hall ⟨0, y, hy, by simp⟩
    exact ⟨(F.regBase i).lower (by bill F), ⟨d, hd, hc.weaken le_top hh le_rfl⟩, hg, ht⟩
  obtain ⟨_, hs⟩ := F.seam i
  have l := hs.start (F.inner i).periodic.Lambda
  rw [zero_add] at l
  rw [(l.linF (Match.refl _) (Match.refl _)).eqOn hx.2]
  exact (b.linF_deriv le_rfl hh hx.1).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (l.F (Match.refl _)).eqOn hx.2)

end Factory

namespace Take.Plays
variable {F : Factory} {a : Take F} {u : Reel IdS} (ha : a.Plays)
include ha

/-- Comparison even to first variation, without sensitivity to the
representatives g, h. If they represent the metric and u, and solve
the linearized equation on the tube with force f, then u solves
the script linearization with encoded force. -/
theorem lin_force (hu : F.studio.X₀.Has u)
    {g h : TenF} (hg : Scene F.L 2 g) (hh : Scene F.L 2 h)
    (eg : EqOn a.lab g (Cyl.tube 1)) (eh : EqOn (decode u) h (Cyl.tube 1))
    {f} (hf : EqOn (a.law.linF g h) f (Cyl.tube 1)) :
    a.d.W u - a.d.D u = encode f := by
  -- By the algebraic identity it's enough to identify
  -- the decoded room derivative of the defect.
  have hp := F.defect_smooth.slope (ha.slope hu)
  rw [line_zero] at hp
  refine (ha.dresidual hu).trans
    (encode_of_eq (hp.has.lower le_rfl (by norm_num)).slice (EqOn.trans ?_ hf)).symm
  have ht : ∀ x ∈ Cyl.tube 1, Temporal (unpack (g x)) := by
    intro x hx; rw [← eg hx]; exact ha.temporal hx
  have pd := (hp.has.scene_decode le_rfl (by norm_num)).per
  have pl := F.per_lin a.i hg.per hh.per
  refine (PeriodCompact.tube F.pos 1).all_of_block (fun x _ => by rw [pd x, pl x]) ?_
  intro y hy
  -- Differentiate at y in the fundamental slab; there we can use
  -- block theory for the derivative on the physical side.
  have hd := ((decode_eval _ _ _ (by norm_num) y).slope hp).full
  refine hd.unique ((Factory.deriv_block F a.i hg.reg ht hh.reg hy).congr_of_eventuallyEq ?_)
  refine (ha.line_play hu).mono fun z hz => hz.law_eq (g := g+z • h) ?_ ?_ hy.1
  · exact fun _ hw => (hg.reg _ hw).add (contDiffAt_const.smul (hh.reg _ hw))
  · intro w hw
    simp only [ha.line_lab hu, Pi.add_apply, Pi.smul_apply, eg hw, eh hw]

end Take.Plays

namespace Factory
variable (F : Factory)

/-- At raw we solve the nonlinear script equation, because we have
the actual equation. -/
theorem raw_wave : F.first.d.R = F.first.d.W F.star := by
  have ex := F.first_play.law_eq (F.scene_raw.reg.lower (by bill F)) F.star_lab
  rw [F.first_law] at ex
  have hp := F.defect_smooth.has F.first_play.point
  have e := encode_of_eq (hp.lower le_rfl (by norm_num)).slice
    (f := 0) (ex.trans fun x hx => F.raw.good.solved _ _ hx)
  rw [encode_zero] at e
  exact (sub_eq_zero.mp (F.first_play.residual.trans e.symm)).symm

end Factory

/-- Conversely the rendered solution solves the actual equation too. -/
theorem Take.Master.law_solves {F : Factory} {a : Take F} {p : Line} (ha : a.Master p) :
    EqOn (a.law.F a.lab) 0 (Cyl.tube 1) := by
  have hp := ha.toAudition.plays
  have d := hp.residual.symm.trans (sub_eq_zero.mpr ha.wave)
  have h := F.defect_smooth.has hp.point
  intro x hx
  have e : decode (F.band.cut (F.defect a.x)) x = decode (F.defect a.x) x :=
    (Framed.cap ((h.lower le_rfl (by norm_num)).slice _)).eq (show X.tail x ∈ ball 1 from hx)
  rw [← hp.defect_eq hx, ← e, d, decode_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
