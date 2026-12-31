module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Reel.FreqBraid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKAdjustAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.FreqConnector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineLoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneTripleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim

/-!
# Reading a neutral core

Apply gauge adjustment to a second-order filling and infer cone and
pole readings. Integer periods used here are over `K`.

Assemble `Connector`, the bridge between the regular solver and the pulse
formula. The phase-averaging algebra is in `Braid`. After this averaging,
the remaining error in the readings here is purely from amplitude expansion;
we don't replace the single-site responses by their flat formulas here.
To connect with the *actual* curvature (not just the cubic-order field equation),
we finish with direct second-order estimates near the center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Reel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory]
  [WAction.Theory] [FG.Theory] [Ward.KStripTheory]
  [ZoomTheory] [KmanTheory]
  [SiteTheory] [TorusTheory]
  [Request] [Design] [Block] [Loom]

variable [LinChangeTheory] [TubeTheory] [KPolarAPI] [KBridgeTheory]
  [Ward.AdjustTheory] [ResponseTheory]

variable {p r k : ℝ} {σ : Seal} {c : Convoy}

/-! ## Core -/

def Core (k : ℝ) := {y : KV 4 | High k (tail y)}

variable {y : KV 4}

theorem center (k : ℝ) (t : K) : put t 0 ∈ Core k := by
  change High k (ksp (ktx t (0:KV 3)))
  rw [ksp_ktx]
  exact High.zero

theorem core_shift (m : y ∈ Core k) (t) : y + slide t ∈ Core k := by
  rw [← transform_one,Hyp.transform,Matrix.one_mulVec]
  change High k (ksp (ktx _ _))
  rw [ksp_ktx]
  exact m

theorem core_hood (m : y ∈ Core k) : Core k ∈ hood y := by
  refine (disc_mem_nhdsZ k).mono fun x d => ?_
  change High k (tail x)
  have a : High k (tail x - tail y) :=
    let ⟨r,e,h⟩ := d; ⟨r,e,p_tail h⟩
  simpa using a.add (show High k (tail y) from m)

theorem core_mem (h : 0 ≤ k) (m : y ∈ Core k) : y ∈ kTube ∧ z y ≠ 0 := by
  change High _ _ at m
  have a : High 0 (tail y ⬝ᵥ tail y) := by zprice [m,h]
  have d := (le_abs_self _).trans_lt (a.abs_lt (show Low 0 (1 : K) by zprice []))
  rw [abs_one] at d
  exact ⟨d.le,fun n => d.ne (FG.z_eq_zero.mp n)⟩

/-! ## Locality -/

open Ext.EE.Spot
variable {j j' : Disk K K}

theorem tap {f g : KV 4 → K} (e : Set.EqOn f g (Core k)) (m : y ∈ Core k) (i) :
    D i f y = D i g y :=
  difZ_congr ((show ∀ᶠ x in hood y, x ∈ Core k from core_hood m).mono fun _ h => e h) _

theorem dm_eq (e : Set.EqOn j j' (Core k)) (m : y ∈ Core k) :
    dm j y = dm j' y := by
  ext i a b
  exact tap (f:=fun z => j z a b) (g:=fun z => j' z a b)
    (fun _ h => by dsimp only; rw [e h]) m i

theorem ddm_eq (e : Set.EqOn j j' (Core k)) (m : y ∈ Core k) :
    ddm j y = ddm j' y := by
  funext i l
  exact congrFun (dm_eq (j:=fun y => dm j y l) (j':=fun y => dm j' y l)
    (fun _ h => by dsimp only; rw [dm_eq e h]) m) i

theorem pie (e : Set.EqOn j j' (Core k)) :
    Set.EqOn (phys z j) (phys z j') (Core k) :=
  fun _ m => by rw [phys,phys,e m]

theorem four_eq {F G : KV 4 → R4 K} (e : Set.EqOn F G (Core k)) (m : y ∈ Core k) (g) :
    nablaFour g F y = nablaFour g G y := by
  have a : dFour F y = dFour G y := by
    funext i j k l p
    exact tap (f:=fun x => F x j k l p) (g:=fun x => G x j k l p)
      (fun _ h => by dsimp only; rw [e h]) m i
  rw [nablaFour,nablaFour,a,e m]

theorem second_eq {F G : KV 4 → R4 K} (e : Set.EqOn F G (Core k)) (m : y ∈ Core k) (g) :
    secondFour g F y = secondFour g G y := by
  have a b : nablaFour g (fun x => nablaFour g F x b) y =
      nablaFour g (fun x => nablaFour g G x b) y :=
    four_eq (fun _ h => congrFun (four_eq e h g) b) m _
  funext i b k l p q
  simp only [secondFour,nablaFive, a b, four_eq e m g]

theorem curv_eq (e : Set.EqOn j j' (Core k)) :
    Set.EqOn (linCurv j) (linCurv j') (Core k) := by
  intro y m
  simp only [linCurv,linRiemann,pie e m,dm_eq (pie e) m,ddm_eq (pie e) m]

theorem readings_eq (e : Set.EqOn j j' (Core k)) :
    linPole j = linPole j' ∧ ∀ t, linTide j t = linTide j' t := by
  constructor
  · unfold linPole
    have a (t) : linChrist (phys z kBg) (phys z j) (put t 0) =
        linChrist (phys z kBg) (phys z j') (put t 0) := by
      rw [linChrist,linChrist,pie e (center k t),dm_eq (pie e) (center k t)]
    simp_rw [a]
  · intro t
    have m := center k t
    simp only [linTide, second_eq (curv_eq e) m, curv_eq e m]

theorem body_zero (e : Set.EqOn j 0 (Core k)) (m : y ∈ Core k) :
    body j y = 0 := by
  have h : body j y = body 0 y := by
    simp only [body,linWeyl,e m,dm_eq e m,ddm_eq e m]
  exact h.trans ((linWeyl_linear kBg).zero y)

theorem Parade.periodic (a : Parade σ p r c) (θ) (d : y ∈ kTube) (j) (m : IntK j) :
    c.flag θ (y + slide (τ*j)) = c.flag θ y := by
  have e := play_congr (b:=fun s => c.boat s (y + slide (τ*j)))
    (c:=fun s => c.boat s y)
    (fun s ms => let ⟨_,_,g⟩ := a.gust s ms
                 g.packet_periodic _ (subset_kThick d) _ m) θ
  exact congrArg (fun q => (2:K) • real q) e

theorem slide_line (t x b) : ktx (t + b) x = ktx t x + slide b := by
  funext i
  cases i using Fin.cases
  · rfl
  · rw [Pi.add_apply, show slide b _ = 0 from rfl,add_zero]; rfl

theorem Parade.normal (a : Parade σ p r c) (θ) : Ward.KNormal (c.flag θ) :=
  (a.fleet.keel θ).normal (fun t _ d _ m =>
    (congrArg (c.flag θ) (slide_line ..)).trans (a.periodic θ (ktx_tube t d) _ m))

/-! ## Adjustment -/

open Ward

structure Shell (h j : Disk K K) : Prop where
  first : KNormal h
  first_inv : InvK h
  odd : OddK h
  linear (y : _) (d : y ∈ kTube) : dN z kBg h y = 0
  second : KNormal j
  second_inv : InvK j
  even : EvenK j
  pair : vacuumPair h j

/-- The compact-disk problem in a neutral core. -/
structure Pool (k : ℝ) (c : Convoy) (h j : Phase → Disk K K) : Prop where
  width : 0 ≤ k
  shell (θ) : Shell (h θ) (j θ)
  quiet (θ) : Set.EqOn (h θ) 0 (Core k)
  coherent (θ) : Set.EqOn (j θ) (j 0) (Core k)
  echo (θ) (y : _) (d : y ∈ kTube) : body (h θ) y = body (c.flag θ) y

theorem Fleet.fed {b : Label → Disk K KC} {w : Label → Weave}
    (f : Fleet σ r w b) {θ} (jn : KNormal j) (ji : InvK j) (je : EvenK j)
    (v : vacuumPair (fan b θ) j) :
    FedBy j (fuel (fan b θ)) := by
  refine ⟨jn,ji,je,f.source θ,fun y d => ?_⟩
  have e : dN z kBg j y = (-(1/2):K) • crest .ric (fan b θ) y :=
    by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (v _ d)
  have q : dB z kBg j y = trough (fan b θ) y := by
    rw [ric_d y (jn.symm _ d),e,trough,Pi.smul_apply,(f.keel θ).reverse d]
    exact EE.rev_smul ..
  have e := hood_self ((f.cargo θ).eqn y d)
  exact q.trans e

namespace Pool
variable {h j : Phase → Disk K K}
variable (v : Pool k c h j) (a : Parade σ p r c)
include v a

theorem flag_zero (θ) : Set.EqOn (c.flag θ) 0 (Core k) := by
  intro y m
  obtain ⟨d,n⟩ := core_mem v.width m
  have s : High k (tail y) := m
  exact a.depth d n (s.mono v.width) (fun x t => by
    rw [← v.echo _ _ (slide_tube d t)]
    exact body_zero (v.quiet x) (core_shift m t)) θ

theorem adjusted (θ) :
    ∃ l, FedBy l (fuel (c.flag θ)) ∧ Set.EqOn l (j 0) (Core k) := by
  have s := v.shell θ
  obtain ⟨l,n,e,i,p,d⟩ := AdjustTheory.adjust s.first s.odd s.first_inv s.linear
    (a.normal θ) (a.odd θ) (a.inv θ) (fun _ d => (a.fleet.keel θ).linear d)
    (v.echo θ) s.second s.even s.second_inv s.pair
  refine ⟨l,a.fleet.fed n i e p,fun y m => ?_⟩
  have t : ∀ᶠ x in hood y, x ∈ Core k := core_hood m
  exact (d y (core_mem v.width m).1
    (t.mono fun _ h => v.quiet θ h) (t.mono fun _ h => v.flag_zero a θ h)).trans (v.coherent θ m)

theorem pole_phase (θ) : poleH (fuel (c.flag θ)) = linPole (j 0) :=
  let ⟨_,f,e⟩ := v.adjusted a θ
  (ResponseTheory.pole f).symm.trans (readings_eq e).1

variable {w : Waterline} {cone : Disk K K → K → Spectrum}

theorem cone_phase (l : Wash w cone) (θ t) : cone (fuel (c.flag θ)) t = linTide (j 0) t :=
  let ⟨_,f,e⟩ := v.adjusted a θ
  (l.at_solution f t).trans ((readings_eq e).2 t)

end Pool

/-! ## Averaging -/

open Phase (haar)

variable {A R : Type} [Reps A R]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]

structure Reader (L : Disk K K → A) : Prop where
  zero : L 0 = 0
  lifts {X T : Type} [Reps X T] {F : X → Disk K K} {S : Set X} {p : ℝ}
    (f : Batch p S kTube F) : LiftsOn (fun i => L (F i)) S
  integral {X T : Type} [Reps X T] {μ : MeasureZ X} [μ.Finite]
    {F : X → Disk K K} {p : ℝ} (f : Batch p μ.set kTube F)
    {H : Disk K K} (e : ∀ y ∈ deck, H y = ∫ᶻ i, F i y ∂μ) :
      L H = ∫ᶻ i, L (F i) ∂μ

theorem read_pole : Reader poleH where
  zero := pole_zero
  lifts f := Pointer.joint_pole (f.lifts.mono fun _ m => ⟨m.1, subset_kThick m.2⟩)
  integral f _ e := Pointer.integral
    (f.lifts.mono fun _ m => ⟨m.1, subset_kThick m.2⟩) (fun _ d => e _ (subset_kThick d))

variable {w : Waterline} {cone : Disk K K → K → Spectrum}

theorem read_cone (l : Wash w cone) (t) : Reader (fun F => cone F t) where
  zero := l.at_zero t
  lifts f := (l.lifts f.reg f.lifts).comp (.pair .id (.const t)) (fun _ h => h)
  integral f _ e := l.integral f.reg f.lifts
    (fun _ d => (deck_mem (subset_kThick d)).mono fun _ => e _) t

theorem Reader.switch {L : Disk K K → A} (l : Reader L)
    (a : Parade σ p r c)
    {x} (e : ∀ θ, L (fuel (c.flag θ)) = x) :
    x = ∫ᶻ i, (∫ᶻ j, L (c.stress (i,j)) ∂gridZ) ∂siteZ := by
  have g : Batch r haar.set kTube (fun θ => fuel (c.flag θ)) :=
    a.fleet.gas.mono (Set.subset_univ _)
  have s : Batch r labels kTube c.stress := a.fleet.sea
  let H y := ∫ᶻ θ, fuel (c.flag θ) y ∂haar
  have t : Tape σ (fun i => L (c.stress i)) :=
    ⟨l.lifts s,fun i m n => by rw [Convoy.stress,a.zero i m n,stress_zero,l.zero]⟩
  have h : L H = x := by
    rw [l.integral g (fun _ _ => rfl)]
    simp_rw [e,Phase.haar_const]
  exact h.symm.trans
    ((l.integral (s.mono track_label) (fun _ d => a.fleet.torque d)).trans t.sum.symm)

/-! ## Obtaining the pool from first-order data -/

abbrev record (c : Convoy) (s : Label) := oscPacket (c.q s) (c.u s) (c.x s)

/-- Synthesis of the free curvature. -/
def Music (c : Convoy) (a : Phase → WallOsc) : Prop :=
  ∀ θ x, kGraviton (a θ) x = play (fun s => kGraviton (record c s) x) θ

variable {a : Phase → WallOsc}

theorem play_panes (b : Label → panes) (θ) :
    play b θ = (play (fun s => (b s).1) θ, play (fun s => (b s).2) θ) :=
  Prod.ext (play_map (LinearMap.fst KC _ _) b θ) (play_map (LinearMap.snd KC _ _) b θ)
theorem Music.frame (g : Music c a) (θ y) :
    summit c.mast θ y = frameWave (a θ) y := by
  let pair (v : WallOsc) : panes := (kGraviton v (lens y), kGraviton v (lens y).mirror)
  let b s := pair (record c s)
  have e : play b θ = pair (a θ) := by
    rw [play_panes]
    dsimp only [pair,b]
    rw [g θ (lens y),g θ (lens y).mirror]
  let L := twinLin.comp (coating (glaze y))
  have d := (play_map L b θ).symm.trans (congrArg L e)
  exact d

theorem frame_re (x : WallOsc) (y : KV 4) (i j k l) :
    2 * (WCart.disk y (frameWave x y) i j k l).re =
      WCart.disk y (spinFrame x y) i j k l := by
  have e : spinFrame x y = (2:K) • (fun i j k l => (frameWave x y i j k l).re) := rfl
  rw [e,disk_smul]
  simp [WCart.disk,WCart.pull]

theorem Music.echo (g : Music c a) (v : Parade σ p r c) (θ) (d : y ∈ kTube) :
    body (c.flag θ) y = z y • WCart.disk y (spinFrame (a θ) y) := by
  have h := v.fleet.aggregate θ
  funext i j k l
  rw [Convoy.flag,fan,body_double h (subset_kThick d),h.weyl d,g.frame]
  simp only [Pi.smul_apply,smul_eq_mul, ← frame_re]
  rw [mul_left_comm (z y)]
  simp

theorem Shell.echo {h j : Disk K K} (v : Shell h j) {x : WallOsc}
    (p : Pos x) (e : cornerK h = Grav.kWallReal x) (d : y ∈ kTube) :
    body h y = z y • WCart.disk y (spinFrame x y) :=
  AdjustTheory.weyl v.first v.linear p e _ d

/-! ## The station -/

open Lab Echo

variable [OptNorm] [SecNorm] [Tidy] [Portal] [HubTheory]
  [LoadTheory] [FitTheory] [PaletteTheory] [TidyTheory] [FreeArcTheory]

structure Station (v : Boat) (k : ℝ) (l : Strip) where
  C : Tray
  e : Bool
  p : ℝ
  m : Bool
  port : v.Port C e p
  berth : v.Berth C e p k m l

variable {v : Boat} {l : Strip} (s : Station v k l)
namespace Station

def plan := v.grid.plan s.C s.m s.p l

def flotilla (v : Boat) (k : ℝ) : Convoy where
  q i := v.grid.q i.1
  u i := max (v.grid.u i.1) (mon k)
  x i := v.x i.1 i.2

include s

theorem plain : Bank.Plain v.x := s.port.toMatchGrid.plain

theorem valid : s.plan.Valid k := s.berth.cert

theorem cargo : s.plan.Cargo v.x :=
  s.valid.cargo (s.port.tight.extend s.berth.ext) s.port.absent

def seals : Seal where
  keys := {i | v.x i.1 i.2 ≠ 0}
  short _ := (s.plain.site _).short
  apart i h m := by
    have a := ((s.port.tight.site i.1).shot h).2
    have b := ((s.port.tight.site i.1).shot m).2
    simp [Canopy.F] at b
    exact a.not_gt b

theorem pos : 0 ≤ k := by zprice [s.berth.min]

theorem parade : Parade s.seals 10 (2*k) (flotilla v k) where
  pos := by norm_num
  rate := by linarith [s.pos]
  gust i _ := by
    let u := max (v.grid.u i.1) (mon k)
    have lo : mon k ≤ u := le_max_right ..
    have n := lt_of_lt_of_le (mon_pos k) lo
    obtain ⟨U,h⟩ := exists_exact n.ne'
    have a := h.price.le (lower_right (mon_pos k).le lo (show Low k (mon k) by zprice []))
    have b : Price (4 * Jj) u := by
      rcases max_choice (v.grid.u i.1) (mon k) with t|t <;> dsimp only [u] <;> rw [t]
      · exact s.port.reg.small _
      · zprice [s.berth.min]
    refine ⟨U, by unfold width; zprice [s.berth.min,a], by norm_num,
      by zprice [h,b], n,h,(s.plain.site _).band _,(s.port.tight.site _).flip _⟩
  zero _ _ := not_not.mp
  q := s.port.reg.lifts_q.comp (.fst .id) (fun _ _ => trivial)
  u := (s.port.reg.lifts_u.comp (.fst .id) (fun _ _ => trivial)).max (.const _)
  x := s.plain.lifts.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
    (fun _ h => h)

theorem scale_or_blank (i : Label) :
    (flotilla v k).u i = v.grid.u i.1 ∨ v.x i.1 i.2 = 0 := by
  by_cases n : v.grid.u i.1 = 0
  · exact .inr (congrFun (s.port.absent _ n) _)
  have h : Low (ADS.c 112) (v.grid.u i.1) := by zprice [n,s.port.reg.lower i.1]
  have m := (show High (ADS.c 112) (mon k) by zprice [s.berth.min]).abs_lt h
  rw [abs_of_nonneg (s.port.reg.nonneg _)] at m
  exact .inl (max_eq_left ((le_abs_self _).trans m.le))

theorem board (i) : record (flotilla v k) i = v.grid.board v.x i.1 i.2 := by
  change oscPacket (v.grid.q _) _ (v.x _ _) = oscPacket (v.grid.q _) _ _
  rcases s.scale_or_blank i with h|h
  · rw [h]
  · rw [h,osc_zero,osc_zero]

theorem music : Music (flotilla v k) v.wave := by
  intro θ x
  simp_rw [s.board]
  exact (s.valid.load.charted s.cargo).grav_render θ x

abbrev cap (_ : Station v k l) := Boat.cap k
abbrev dress (_ : Station v k l) (b) := v.regAt b l
abbrev note := Lab.second v.speed s.dress
abbrev tone := Lab.first s.dress

theorem free : FreeArc s.cap v.speed v.wave s.dress := s.port.free s.berth le_rfl

theorem neutral {b} (h : High s.cap b) (m : y ∈ Core k) (θ) :
    s.dress b θ y = s.dress b 0 y := by
  have a := HubTheory.open_amp s.port.toLight s.berth.min' s.berth.toSpan le_rfl h.price
  have e := PaletteTheory.neutral_core (TidyTheory.fill a).metric.bulk s.valid (s.valid.central m) θ
  exact sub_left_inj.mp e

theorem inside (m : y ∈ Core k) : y ∈ shell 0 1 := by
  have h : High 0 (krad (space y)) := high_krad_iff.mpr (.mono m s.pos)
  exact ⟨krad_nonneg _, le_of_abs_le (by simpa using
    (h.abs_lt (show Low 0 (1:K) by zprice [])).le)⟩

theorem even {b} (h : High s.cap b) (m : y ∈ Core k) (θ) :
    s.dress (-b) θ y = s.dress b θ y := by
  have a := s.inside m
  rw [← ktx_ksp y] at a ⊢
  rw [← (s.free.fit _ h.neg).deck θ _ _ a, s.free.flip _ h _ _ _ a,ktx_ksp,
      s.neutral h m (θ+_),s.neutral h m θ]

omit s in
theorem gate_zero {p : ℝ} : ∀ᶠ x : K in nhdsZ 0, High p x :=
  (disc_mem_nhdsZ p).mono fun _ h => by change High _ (_ - 0) at h; simpa using h

omit s in
theorem inflection {f : K → K} (h : Hol f (disc p 0))
    (e : ∀ x, High p x → f (-x) = f x) : difZ f 0 1 = 0 := by
  have a : HolAt f 0 := ⟨p,h⟩
  have u : difZ f 0 (-1) = difZ f 0 1 :=
    difZ_congr_line ((gate_zero (p:=p)).mono fun x hx => by simpa using e x hx)
  rw [a.difZ_dir_neg] at u
  linarith

theorem quiet (θ) : Set.EqOn (s.tone θ) 0 (Core k) := by
  intro y m
  ext i j
  change difZ (fun b => s.dress b θ y i j) 0 1 / _ = 0
  rw [inflection (p:=s.cap),zero_div]
  · exact fun _ a n => (s.free.hol θ _ (s.inside m) a n) i j
  · exact fun _ h => by rw [s.even h m]

theorem coherent (θ) : Set.EqOn (s.note θ) (s.note 0) (Core k) := by
  intro y m
  ext i j
  unfold note Lab.second Cal.coeffM
  simp only [Matrix.of_apply, Cal.coeff, Function.iterate_succ_apply', Function.iterate_zero_apply]
  refine congrArg (· / _) (difZ_congr ((eventually_eventually_nhdsZ (gate_zero (p:=s.cap))).mono
    fun b t => difZ_congr (t.mono fun b h => ?_) _) _)
  rw [s.neutral h m θ]
  rfl

theorem leading : LeadingField s.cap s.note :=
  let ⟨_,t⟩ := FreeArcTheory.triple s.free
  t.second

theorem pool : Pool k (flotilla v k) s.tone s.note := by
  obtain ⟨_,t⟩ := FreeArcTheory.triple s.free
  have a θ : Shell (s.tone θ) (s.note θ) :=
    ⟨t.first.normal θ,t.first.inv θ,t.odd θ,(t.vacuum θ).one,
     t.second.normal θ,t.second.inv θ,t.even θ,(t.vacuum θ).two⟩
  exact ⟨s.pos,a,s.quiet,s.coherent,fun θ _ d =>
    ((a θ).echo (s.free.wave_pos θ) (t.corner θ) d).trans (s.music.echo s.parade θ d).symm⟩

omit s in
abbrev scale := (2 * K.real qOpt)⁻¹

theorem pole : ppBank v = scale • linPole (s.note 0) := by
  rw [read_pole.switch s.parade (s.pool.pole_phase s.parade)]
  unfold ppBank
  refine congrArg (scale • ·) (integralZ_congr fun i _ => integralZ_congr fun j hj => ?_)
  obtain ⟨_,_,h⟩ := s.parade.gust (i,j) (gridZ_word.mp hj)
  rw [Convoy.stress,h.pole]
  change _ = pp _ (v.x i j)
  rcases s.scale_or_blank (i,j) with e|e
  · rw [e]
  · change v.x i j = 0 at e
    rw [e,pp_zero,pp_zero]

omit s in
theorem tide_zero (h : Wash w cone) (q u t) : w.tide q u 0 t = 0 := by
  rw [← h.at_packet,stress_zero,h.at_zero]

theorem cone_read (h : Wash w cone) (t) :
    tideBank w v t = scale • linTide (s.note 0) t := by
  rw [(read_cone h t).switch s.parade (fun θ => s.pool.cone_phase s.parade h θ t)]
  unfold tideBank
  refine congrArg (scale • ·) (integralZ_congr fun i _ => integralZ_congr fun j _ => ?_)
  rw [Convoy.stress,h.at_packet]
  change _ = w.tide (v.grid.q i) _ (v.x i j) _
  rcases s.scale_or_blank (i,j) with e|e
  · rw [e]
  · change v.x i j = 0 at e
    rw [e,tide_zero h,tide_zero h]

end Station

end

/-! ## Accounting for amplitude expansion

`Spec` compares the actual value to the detuned background plus the
second-order perturbation; multiplication uses dual numbers at *zero*
detuning. In `Proof`, on a central disc, this is closed under derivative
with a loss.
-/

section
open ZoomCalc Ext Lab Screen Ext.EE.Spot
open Collar (M4 put tail z)
open FG (Disk)
open scoped Matrix FastAdd ZFast

variable [Request] [Design] [Block] [Loom] [OptNorm]
  [ArcTheory] [ElemTheory] [GenericTheory] [KmanTheory]
variable {d p q : ℝ}

abbrev a2 := amp^2

variable {A : Type} [Ring A] [Prices A] [Algebra K A] [Arcs A] [Cart A] [PriceMul A]

structure Spec (p : ℝ) (f b g j : A) : Prop where
  base : Price (-p) g
  coef : Price (-p) j
  detune : Price (lumen-p) (b-g)
  error : Price (1.5*lumen-p) (f-b-a2 • j)

namespace Spec
variable {f b g j F B G J : A}

theorem a2_price : Price lumen a2 := by unfold a2; zprice [exact_amp]

variable (h : Spec p f b g j)
include h

theorem mono (e : p ≤ q) : Spec q f b g j :=
  ⟨h.base.mono (by linarith),h.coef.mono (by linarith),
    h.detune.mono (by linarith), h.error.mono (by linarith)⟩

theorem change_price : Price (lumen-p) (f-b) := by
  zprice [h.error,h.coef,a2_price]

theorem gap : Price (lumen-p) (f-g) := by
  rw [← sub_add_sub_cancel f b]
  exact h.change_price.add h.detune

theorem bg : Price (-p) b := by zprice [h.detune,h.base]

theorem full : Price (-p) f := by zprice [h.gap,h.base]

theorem add (i : Spec p F B G J) : Spec p (f+F) (b+B) (g+G) (j+J) := by
  refine ⟨h.base.add i.base,h.coef.add i.coef,?_,?_⟩
  · rw [add_sub_add_comm]
    exact h.detune.add i.detune
  · rw [add_sub_add_comm,smul_add,add_sub_add_comm]
    exact h.error.add i.error

theorem neg : Spec p (-f) (-b) (-g) (-j) := by
  refine ⟨h.base.neg,h.coef.neg,?_,?_⟩
  · rw [← neg_sub']; exact h.detune.neg
  · rw [← neg_sub',smul_neg,← neg_sub']; exact h.error.neg

theorem mul (i : Spec q F B G J) : Spec (p+q) (f*F) (b*B) (g*G) (g*J+j*G) := by
  constructor
  · zprice [h.base,i.base]
  · zprice [h.base,i.base,h.coef,i.coef]
  · rw [show b*B-g*G = (b-g)*B+g*(B-G) by noncomm_ring]
    zprice [i.bg,h.detune,h.base,i.detune]
  · rw [show f*F-b*B-a2 • (g*J+j*G) =
        (f-b-a2 • j)*G + g*(F-B-a2 • J) + (f-g)*(F-G) - (b-g)*(B-G) by
          rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm]; noncomm_ring]
    zprice [h.error,i.error,h.base,i.base,h.gap,i.gap,h.detune,i.detune]

end Spec

theorem Spec.inv {f b g j F B G : A} (h : Spec p f b g j)
    (np : 0 ≤ p) (sp : p ≤ 0.5*lumen)
    (gf : F*f = 1) (gb : B*b = 1) (gg : g*G = 1)
    (pf : Price 0 F) (pb : Price 0 B) (pg : Price 0 G) :
    Spec p F B G (-(G*j*G)) := by
  have sf : F-G = -(F*(f-g)*G) := by rw [mul_sub,gf,sub_mul,one_mul,mul_assoc,gg,mul_one,neg_sub]
  have sb : B-G = -(B*(b-g)*G) := by rw [mul_sub,gb,sub_mul,one_mul,mul_assoc,gg,mul_one,neg_sub]
  have df : Price (lumen-p) (F-G) := by rw [sf]; zprice [pf,pg,h.gap]
  have db : Price (lumen-p) (B-G) := by rw [sb]; zprice [pb,pg,h.detune]
  refine ⟨pg.mono (by linarith),by zprice [pg,h.coef], db,?_⟩
  rw [show F-B-a2 • (-(G*j*G)) =
      -(G*(f-b-a2 • j)*G) - (F-G)*(f-g)*G + (B-G)*(b-g)*G by
        rw [show F-B = _ from (sub_sub_sub_cancel_right F B G).symm.trans (congrArg₂ (· - ·) sf sb)]
        rw [smul_neg, ← smul_mul_assoc, ← mul_smul_comm]
        noncomm_ring]
  zprice [pg,h.error,h.gap,h.detune,df,db,sp]

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

abbrev Reg (d) (f : KV 4 → A) := RegularZ d f (Core d)

structure Proof (d p) (f b g j : KV 4 → A) : Prop where
  full : Reg d f
  bg : Reg d b
  base : Reg d g
  coef : Reg d j
  spec : ∀ {y}, y ∈ Core d → Spec p (f y) (b y) (g y) (j y)

theorem same_disc : kThick d (Core d) ⊆ Core d :=
  fun x ⟨y,m,r,e,h⟩ =>
    have n : High d (tail y) := m
    have q : High d (tail x - tail y) := ⟨r,e,fun i => h i.succ⟩
    show High _ _ by simpa using q.add n

namespace Proof
variable {f b g j F B G J : KV 4 → A} (h : Proof d p f b g j)
include h

theorem mono (e : p ≤ q) : Proof d q f b g j :=
  ⟨h.full,h.bg,h.base,h.coef,fun m => (h.spec m).mono e⟩

theorem congr (t : Set.EqOn f F (Core d)) (u : Set.EqOn b B (Core d))
    (v : Set.EqOn g G (Core d)) (w : Set.EqOn j J (Core d)) : Proof d p F B G J :=
  ⟨h.full.congr (t.mono same_disc),h.bg.congr (u.mono same_disc),
    h.base.congr (v.mono same_disc),h.coef.congr (w.mono same_disc),
    fun m => by rw [← t m,← u m,← v m,← w m]; exact h.spec m⟩

theorem last (e : ∀ y, j y = J y) : Proof d p f b g J := (funext e : j = J) ▸ h

theorem neg : Proof d p (fun y => -f y) (fun y => -b y) (fun y => -g y) (fun y => -j y) :=
  ⟨h.full.neg,h.bg.neg,h.base.neg,h.coef.neg,fun m => (h.spec m).neg⟩

theorem add (t : Proof d p F B G J) :
    Proof d p (fun y => f y+F y) (fun y => b y+B y) (fun y => g y+G y) (fun y => j y+J y) :=
  ⟨h.full.add t.full,h.bg.add t.bg,h.base.add t.base,h.coef.add t.coef,
    fun m => (h.spec m).add (t.spec m)⟩

theorem sub (t : Proof d p F B G J) :
    Proof d p (fun y => f y-F y) (fun y => b y-B y) (fun y => g y-G y) (fun y => j y-J y) := by
  simpa only [sub_eq_add_neg] using h.add t.neg

theorem mul (t : Proof d q F B G J) :
    Proof d (p+q) (fun y => f y*F y) (fun y => b y*B y) (fun y => g y*G y)
      (fun y => g y*J y+j y*G y) :=
  ⟨h.full.mul t.full,h.bg.mul t.bg,h.base.mul t.base,
    (h.base.mul t.coef).add (h.coef.mul t.base),fun m => (h.spec m).mul (t.spec m)⟩

theorem null_mul {F J : KV 4 → A} (t : Proof d q F (fun _ => 0) (fun _ => 0) J) :
    Proof d (p+q) (fun y => f y*F y) (fun _ => 0) (fun _ => 0) (fun y => g y*J y) := by
  simpa only [mul_zero,add_zero] using h.mul t

omit h

theorem stationary (t : Reg d f) (a : ∀ y ∈ Core d, Price (-p) (f y)) :
    Proof d p f f f (fun _ => 0) :=
  ⟨t,t,t,.const _,fun m => ⟨a _ m,.zero,by rw [sub_self]; exact .zero,
    by rw [sub_self,smul_zero,sub_zero]; exact .zero⟩⟩

theorem sum {ι : Type} {s : Finset ι} {f b g j : ι → KV 4 → A}
    (t : ∀ i ∈ s, Proof d p (f i) (b i) (g i) (j i)) :
    Proof d p (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, b i y)
      (fun y => ∑ i ∈ s, g i y) (fun y => ∑ i ∈ s, j i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact stationary (.const _) (fun _ _ => .zero)
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (t _ (Finset.mem_insert_self ..)).add (ih (fun _ m => t _ (Finset.mem_insert_of_mem m)))

end Proof

abbrev part (i : Fin 4) (f : KV 4 → K) (y) := difZ f y (Pi.single i 1)

theorem Reg.near {f : KV 4 → K} (h : Reg d f) {y} (m : y ∈ Core d) :
    HolAt f y := ⟨_,h.hol y m⟩

theorem Reg.price_part {f : KV 4 → K} (h : Reg d f) (hp : ∀ y ∈ Core d, Price p (f y))
    (i) {y} (m : y ∈ Core d) : Price (p-d) (part i f y) := by
  have t : Hol f (disc d y) := h.hol y m
  have e : Price 0 (Pi.single i 1 : KV 4) := by
    intro j; rw [Pi.single_apply]; split <;> zprice []
  simpa using t.price_difZ_disc (fun _ n => hp _ (same_disc ⟨_,m,n⟩)) mem_disc_self e

theorem Reg.diff {f : KV 4 → K} (h : Reg d f) (i) : Reg d (part i f) :=
  RegularZ.difZ_self h (.const _)

theorem Proof.diff {f b g j : KV 4 → K} (h : Proof d p f b g j) (i) :
    Proof d (p+d) (part i f) (part i b) (part i g) (part i j) := by
  refine ⟨h.full.diff _,h.bg.diff _,h.base.diff _,h.coef.diff _,fun {y} m => ?_⟩
  constructor
  · exact (h.base.price_part (fun _ m => (h.spec m).base) i m).mono (by linarith)
  · exact (h.coef.price_part (fun _ m => (h.spec m).coef) i m).mono (by linarith)
  · rw [part,part,← (h.bg.near m).difZ_sub (h.base.near m)]
    exact (Reg.price_part (h.bg.sub h.base) (fun _ m => (h.spec m).detune) i m).mono (by linarith)
  · let a : Reg d (fun y => f y-b y) := h.full.sub h.bg
    let l : Reg d (fun y => a2 • j y) := .smul (.const _) h.coef
    rw [part,part,part, ← (h.full.near m).difZ_sub (h.bg.near m),
      ← (h.coef.near m).difZ_const_smul, ← (a.near m).difZ_sub (l.near m)]
    exact (Reg.price_part (a.sub l) (fun _ m => (h.spec m).error) i m).mono (by linarith)

namespace Proof
variable {f b g j : Disk K K}

theorem entry (h : Proof d p f b g j) (i l) :
    Proof d p (fun y => f y i l) (fun y => b y i l) (fun y => g y i l) (fun y => j y i l) :=
  ⟨h.full.entry ..,h.bg.entry ..,h.base.entry ..,h.coef.entry ..,fun m =>
    ⟨(h.spec m).base i l,(h.spec m).coef i l,(h.spec m).detune i l,(h.spec m).error i l⟩⟩

theorem matrix (h : ∀ i l,
    Proof d p (fun y => f y i l) (fun y => b y i l) (fun y => g y i l) (fun y => j y i l)) :
    Proof d p f b g j :=
  ⟨.matrix (fun i l => (h i l).full),.matrix (fun i l => (h i l).bg),
    .matrix (fun i l => (h i l).base),.matrix (fun i l => (h i l).coef),fun m =>
    ⟨fun _ _ => ((h _ _).spec m).base,fun _ _ => ((h _ _).spec m).coef,
     fun _ _ => ((h _ _).spec m).detune,fun _ _ => ((h _ _).spec m).error⟩⟩

theorem dmat (h : Proof d p f b g j) (i) :
    Proof d (p+d) (fun y => dm f y i) (fun y => dm b y i) (fun y => dm g y i) (fun y => dm j y i) :=
  matrix (fun _ _ => (h.entry ..).diff i)

end Proof

theorem Reg.hard {f : Disk K K} (h : Reg d f)
    (s : ∀ y ∈ Core d, Crate (f y)) : Reg d (fun y => (f y)⁻¹) where
  lifts := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact ((h.lifts.post Hol.id.detZ.lifts_univ).inv
      (fun _ m => (s _ (same_disc m)).unit.ne_zero)).smul
      (h.lifts.post Hol.id.adjugateZ.lifts_univ)
  hol _ m := (h.hol _ m).matrix_invZ (fun _ n => (s _ (same_disc ⟨_,m,n⟩)).det)

structure Model (d : ℝ) (f b g j : Disk K K) : Prop where
  pos : 0 ≤ d
  room : 10*d ≤ 0.5*lumen
  metric : Proof d (10*d) f b g j
  stiff : ∀ y ∈ Core d, Crate (g y)

namespace Model
variable {f b g j : Disk K K} (h : Model d f b g j)
include h

theorem inverse : Proof d (10*d)
    (fun y => (f y)⁻¹) (fun y => (b y)⁻¹) (fun y => (g y)⁻¹)
    (fun y => EE.linInv (g y)⁻¹ (j y)) := by
  have e : 0 < lumen - 10*d := by zprice [h.room]
  have a y m := (h.stiff y m).via ((h.metric.spec m).gap.high e)
  have b' y m := (h.stiff y m).via ((h.metric.spec m).detune.high e)
  have u := h.metric.base.hard h.stiff
  exact ⟨h.metric.full.hard a,h.metric.bg.hard b',u,
    ((u.mul h.metric.coef).mul u).neg,fun m =>
    (h.metric.spec m).inv (by linarith [h.pos]) h.room
      (a _ m).inv_mul (b' _ m).inv_mul (h.stiff _ m).mul_inv
      (a _ m).inv.price (b' _ m).inv.price (h.stiff _ m).inv.price⟩

omit h in
private theorem billet {r} (le : p+q ≤ r)
    (u : Proof d p f b g j)
    {F B G J : KV 4 → Fin 4 → M4 K}
    (v : ∀ i, Proof d q (fun y => F y i) (fun y => B y i) (fun y => G y i) (fun y => J y i))
    (i k l) :
    Proof d r (fun y => EE.christ (f y) (F y) i k l)
      (fun y => EE.christ (b y) (B y) i k l)
      (fun y => EE.christ (g y) (G y) i k l)
      (fun y => EE.christ (g y) (J y) i k l + EE.christ (j y) (G y) i k l) := by
  let a : KV 4 → K := fun _ => EE.half
  have w : Proof d 0 a a a (fun _ => 0) := .stationary (.const _) (fun _ _ => by
    simp [a,EE.half]; zprice [])
  refine (((w.mul (Proof.sum (s:=Finset.univ) (fun z _ =>
    (u.entry i z).mul ((((v k).entry l z).add ((v l).entry k z)).sub ((v z).entry k l))))
    ).mono (by linarith)).last (fun y => ?_))
  simp [EE.christ,a,Finset.sum_add_distrib,mul_add]

theorem gamma (i k l) :
    Proof d (21*d)
      (fun y => christ f y i k l) (fun y => christ b y i k l)
      (fun y => christ g y i k l) (fun y => linChrist g j y i k l) :=
  billet (by linarith) h.inverse h.metric.dmat i k l

omit h in
abbrev rise (f : Disk K K) (y) := EE.linInv (f y)⁻¹

theorem stair (m) :
    Proof d (31*d)
      (fun y => rise f y (dm f y m)) (fun y => rise b y (dm b y m))
      (fun y => rise g y (dm g y m))
      (fun y => -EE.linRaise (g y)⁻¹ (j y) (dm g y m) (dm j y m)) := by
  refine ((((h.inverse.mul (h.metric.dmat m)).mul h.inverse).neg).mono
    (by linarith)).last (fun y => ?_)
  rw [EE.linRaise, EE.raise, add_mul, add_comm]

omit h in
abbrev dc (g : Disk K K) (y) := EE.dChrist (g y)⁻¹ (dm g y) (ddm g y)
omit h in
abbrev dcl (g j : Disk K K) (y) :=
  EE.linDChrist (g y)⁻¹ (dm g y) (ddm g y) (j y) (dm j y) (ddm j y)

theorem incline (m i k l) :
    Proof d (42*d)
      (fun y => dc f y m i k l) (fun y => dc b y m i k l)
      (fun y => dc g y m i k l) (fun y => dcl g j y m i k l) := by
  have dd n := (h.metric.dmat n).dmat m
  refine ((billet (by linarith [h.pos]) h.inverse dd i k l).add
    (billet (by linarith) (h.stair m) h.metric.dmat i k l)).last (fun y => ?_)
  rw [← add_assoc]
  rfl

omit h in
abbrev up (g : Disk K K) (y) := EE.riemannUp (g y)⁻¹ (dm g y) (ddm g y)
omit h in
abbrev upl (g j : Disk K K) (y) :=
  EE.linRiemannUp (g y)⁻¹ (dm g y) (ddm g y) (j y) (dm j y) (ddm j y)

theorem raised (i a k l) :
    Proof d (42*d)
      (fun y => up f y i a k l) (fun y => up b y i a k l)
      (fun y => up g y i a k l) (fun y => upl g j y i a k l) := by
  refine (((h.incline k i l a).sub (h.incline l i k a)).add
    ((Proof.sum (s:=Finset.univ) (fun z _ =>
      ((h.gamma i k z).mul (h.gamma z l a)).sub
      ((h.gamma i l z).mul (h.gamma z k a)))).mono (by linarith))).last (fun y => ?_)
  simp_rw [add_sub_add_comm, Finset.sum_add_distrib]
  rw [add_comm (∑ _ : Fin 4, _), ← add_assoc]
  rfl

theorem curvature (i a k l) :
    Proof d (52*d)
      (fun y => riemann f y i a k l) (fun y => riemann b y i a k l)
      (fun y => riemann g y i a k l) (fun y => linRiemann g j y i a k l) :=
  (Proof.sum (s:=Finset.univ) (fun z _ => (h.metric.entry i z).mul
    (h.raised z a k l))).mono (q:=52*d) (by linarith)

omit h in
abbrev linGlass (g j : Disk K K) (y) :=
  linRiemann g j y + EE.kul (g y) (j y)

theorem glass (i a k l) :
    Proof d (52*d)
      (fun y => Optic.curv 1 f y i a k l) (fun y => Optic.curv 1 b y i a k l)
      (fun y => Optic.curv 1 g y i a k l) (fun y => linGlass g j y i a k l) := by
  simp only [Optic.curv,one_mul]
  refine ((h.curvature i a k l).add
    ((((h.metric.entry i k).mul (h.metric.entry a l)).sub
      ((h.metric.entry i l).mul (h.metric.entry a k))).mono
      (by linarith [h.pos]))).last (fun y => ?_)
  simp only [linGlass,EE.kul,Pi.add_apply]
  ring

end Model

abbrev Ray (d p : ℝ) (f j : KV 4 → K) := Proof d p f (fun _ => 0) (fun _ => 0) j

abbrev Quad := KV 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → K

def Beam (d p : ℝ) (F J : Quad) :=
  ∀ i a k l, Ray d p (fun y => F y i a k l) (fun y => J y i a k l)

namespace Model
variable {f b g j : Disk K K} {F J : Quad} (h : Model d f b g j)
include h

theorem four (w : Beam d p F J) (n) :
    Beam d (21*d+p) (fun y => nablaFour f F y n) (fun y => nablaFour g J y n) := by
  intro i a k l
  have t := ((((w i a k l).diff n).mono (q:=21*d+p) (by linarith [h.pos])).sub
    (Proof.sum (s:=Finset.univ) (fun z _ =>
      ((((h.gamma z n i).null_mul (w z a k l)).add
        ((h.gamma z n a).null_mul (w i z k l))).add
        ((h.gamma z n k).null_mul (w i a z l))).add
        ((h.gamma z n l).null_mul (w i a k z)))))
  simp only [part,difZ_const,add_zero,Finset.sum_const_zero,sub_zero] at t
  exact t

theorem six (w : Beam d p F J) (m n) :
    Beam d (21*d+(21*d+p))
      (fun y => secondFour f F y m n) (fun y => secondFour g J y m n) := by
  intro i a k l
  have t := (h.four (h.four w n) m i a k l).sub
    (Proof.sum (s:=Finset.univ) (fun z _ => (h.gamma z m n).null_mul (h.four w z i a k l)))
  simp only [Finset.sum_const_zero,sub_zero] at t
  exact t

theorem light (t : Set.EqOn (Optic.curv 1 b) 0 (Core d))
    (u : Set.EqOn (Optic.curv 1 g) 0 (Core d)) :
    Beam d (52*d) (Optic.curv 1 f) (linGlass g j) :=
  fun i a k l => (h.glass i a k l).congr (fun _ _ => rfl)
    (fun _ m => by dsimp only; rw [t m]; rfl)
    (fun _ m => by dsimp only; rw [u m]; rfl)
    (fun _ _ => rfl)

end Model

end
/-! ## Reading on the regular filling -/

section
open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory]
  [WAction.Theory] [FG.Theory] [Ward.KStripTheory]
  [ZoomTheory] [KmanTheory]
  [SiteTheory] [TorusTheory]
  [Request] [Design] [Block] [Loom]

variable [LinChangeTheory] [TubeTheory] [KPolarAPI] [KBridgeTheory]
  [Ward.AdjustTheory] [ResponseTheory]

open Lab Ext.EE.Spot

variable [OptNorm] [SecNorm] [Tidy] [Portal] [HubTheory]
  [LoadTheory] [FitTheory] [Echo.PaletteTheory] [TidyTheory] [FreeArcTheory]
  [FrameTheory] [Collar.ShiftAPI]

variable {k d : ℝ} {y : KV 4} {v : Boat} {l : Echo.Strip}

open Echo.Trim

theorem small (hd : 0 ≤ d) (m : y ∈ Core d) : High 0 (tail y) := .mono m hd

theorem path (hd : 0 ≤ d) : Road d (fun y => y) (Core d) :=
  ⟨.id',fun _ m => (small hd (same_disc m)).price,fun _ _ _ h => High.mono h hd⟩

theorem bg_reg (hd : 0 ≤ d) (σ : Speed) : Reg d (bgT σ 0) := by
  have h := path hd
  have t : Reg d (co σ) := by
    refine RegularZ.matrix (fun i j => ?_)
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact .const _
    · exact .const _
    · simp only [co, Collar.tilt, Collar.block_succ, Collar.put_zero,
        Pi.neg_apply, Collar.spin]
      split_ifs <;> exact .neg (.sub (.mul (.const _) (h.reg.apply (Fin.succ _)))
        (.mul (.const _) (h.reg.apply (Fin.succ _))))
    · exact .const _
  have q : Reg d (fun y => (co σ y)ᵀ) := .matrix (fun i j => t.entry j i)
  exact (q.mul h.base).mul t

theorem rest : bgT 0 0 = kBg := Collar.shift_zero

theorem stiff_bg (hd : 0 ≤ d) (m : y ∈ Core d) : Crate (kBg y) :=
  kBg_crate (small hd m).price

theorem z_OK (hd : 0 ≤ d) (m : y ∈ Core d) : ExactPrice 0 (z y) ∧ 0 < z y := by
  have a := small hd m
  have t : High 0 (z y - 1) := by
    let u := tail y ⬝ᵥ tail y
    have hu : High 0 u := by unfold u; zprice [a]
    change High _ (2/(1+u)-1-1)
    have n : 1+u ≠ 0 := by zprice [hu]
    rw [show 2/(1+u)-1-1 = (-2)*u/(1+u) by field_simp; ring]
    zprice [hu]
  have i := t.abs_lt (show Low 0 (1:K) by zprice [])
  rw [abs_one,abs_lt] at i
  exact ⟨by zprice [t],by linarith⟩

abbrev stretch (y : KV 4) := (z y ^ 2)⁻¹

theorem length_price (hd : 0 ≤ d) (m : y ∈ Core d) : ExactPrice 0 (stretch y) := by
  unfold stretch; zprice [(z_OK hd m).1]

theorem length_reg (hd : 0 ≤ d) : Reg d stretch :=
  ((path hd).boundary.pow _).inv (p:=0) (fun _ m => by zprice [(z_OK hd (same_disc m)).1])

theorem Model.physical {f b g j} (h : Model d f b g j) :
    Model d (WAction.phys z f) (WAction.phys z b) (WAction.phys z g) (WAction.phys z j) where
  pos := h.pos
  room := h.room
  metric := by
    have a : Proof d 0 stretch stretch stretch (fun _ => 0) :=
      Proof.stationary (length_reg h.pos) (fun _ m => by simpa using (length_price h.pos m).price)
    refine Proof.matrix (fun i k => ?_)
    have t := a.mul (h.metric.entry i k)
    simp only [zero_add, zero_mul, add_zero] at t
    exact t
  stiff y m := by
    have a := h.stiff y m
    have b := length_price h.pos m
    change Crate (stretch y • g y)
    refine ⟨by zprice [b,a.1],?_⟩
    rw [Matrix.det_smul]
    zprice [a.2,b]

theorem mask {f : K → K} (hd : 0 ≤ d) (r : d < lumen/2)
    (h : Hol f (disc d 0)) (p : ∀ x ∈ disc d 0, Price (-d) (f x))
    (z : f 0 = 0) (e : ∀ x, High d x → f (-x) = f x) :
    Price (1.5*lumen - 10*d) (f amp - a2 • Cal.coeff 2 f 0) := by
  have c : coeffZ f 2 = Cal.coeff 2 f 0 := by
    rw [coeffZ,smul_eq_mul, mul_comm, Cal.coeff, div_eq_mul_inv]; rfl
  have t := h.price_sub_sum_range p r exact_amp.price 3
  simp only [Finset.sum_range_succ,Finset.sum_range_zero, coeffZ_zero,coeffZ_one,c,z,
    Station.inflection h e, smul_zero, zero_add] at t
  exact t.mono (by push_cast; linarith)

/-! ## Initial array -/

namespace Station
variable (s : Station v k l)

abbrev cloth (_ : Station v k l) := regular l v.actual v.target
abbrev lining (_ : Station v k l) := bgT v.actual

include s

theorem cap_pos : 0 ≤ s.cap := s.free.pos.le
theorem margin : 1000 * s.cap ≤ 0.001*lumen := by zprice [s.berth.max]
theorem next : s.cap < lumen/2 := by zprice [s.margin]
theorem seed : High s.cap amp := exact_amp.price.high s.next
theorem district (m : y ∈ Core s.cap) : y ∈ Core k := High.mono m (by zprice [s.pos])

theorem spool : s.dress amp = s.cloth := v.regAt_amp l

theorem actual_price : Price (lumen - 10*s.cap) v.actual := by
  change Price _ ((mon lumen / K.pi) • v.speed)
  apply Price.mono (Price.smul (show Price lumen (mon lumen / K.pi) by zprice []) s.free.speed_price)
  linarith [s.cap_pos]

theorem dial_price {b} (h : High s.cap b) : Price 0 (dial v.speed b) := by
  apply Price.mono (Price.smul
    (show Price (2*s.cap) (b^2 * (2*K.real qOpt) / K.pi) by zprice [h]) s.free.speed_price)
  linarith [s.cap_pos]

theorem residual (m : y ∈ Core s.cap) :
    Price (1.5*lumen - 10*s.cap) (s.cloth 0 y - s.lining 0 y - a2 • s.note 0 y) := by
  let g b := s.dress b 0 y - bgT (dial v.speed b) 0 y
  have sh := s.inside (s.district m)
  have a : Hol g (disc s.cap 0) := by
    refine (s.free.hol _ _ sh).sub (fun b h _ => ?_)
    have a := ((h.pow 2).mul (.const (2*K.real qOpt))).mul (.const K.pi⁻¹)
    have t : Arc (fun i => {(dial v.speed (b i)) with ν := 0}) := by
      simp only [dial,div_eq_mul_inv]
      exact Speed.arc_iff.mpr ⟨a.mul (.const v.speed.d0),a.smul (.const v.speed.Ω),.const _⟩
    exact arc_bg t 0 y
  have pg b (h : High s.cap b) : Price (-s.cap) (g b) :=
    (s.free.price _ h _ _ sh).sub ((unit_bg (s.dial_price h) _ (small s.cap_pos m).price).mono
      (by linarith [s.cap_pos]))
  have eg : g 0 = 0 := by
    simp [g,s.free.zero _ _ sh,dial,rest]
  have sym b (h : High s.cap b) : g (-b) = g b := by
    simp [g,dial,s.even h (s.district m)]
  have actual : s.cloth 0 y - s.lining 0 y = g amp := by
    dsimp only [g]; rw [dial_amp,s.spool]; rfl
  rw [actual]
  intro i j
  exact mask (f:=fun b => g b i j) s.cap_pos s.next
    (fun _ h m => (a h m).entry i j)
    (fun b m => pg b (by change High _ (_ - 0) at m; simpa using m) i j)
    (by simp [eg]) (fun b h => by rw [sym b h])

theorem compact : Model s.cap (s.cloth 0) (s.lining 0) kBg (s.note 0) where
  pos := s.cap_pos
  room := by zprice [s.margin]
  stiff _ := stiff_bg s.cap_pos
  metric := {
    full := by
      rw [← s.spool]
      exact (s.free.regular _ s.seed).right (fun _ m => ⟨trivial,s.inside (s.district m)⟩)
    bg := bg_reg s.cap_pos _
    base := (path s.cap_pos).base
    coef := s.leading.regular.right (fun _ m => ⟨trivial,(core_mem s.cap_pos m).1⟩)
    spec := fun m =>
      ⟨(stiff_bg s.cap_pos m).1.mono (by linarith [s.cap_pos]),
       (s.leading.price _ _ (core_mem s.cap_pos m).1).mono (by linarith [s.cap_pos]),
       bg_price s.actual_price (by zprice [s.margin]) _ (small s.cap_pos m).price,s.residual m⟩
  }

abbrev white := WAction.phys z kBg

abbrev silver := WAction.phys z (s.note 0)

theorem physical : Model s.cap (centerMetric s.cloth) (centerMetric s.lining) white s.silver :=
  s.compact.physical

theorem centered : Centered s.cloth := (TidyTheory.fill (s.port.open s.berth)).centered

theorem ticking : 0 < 1 + v.actual.d0 := speed_pos (s.actual_price.high (by zprice [s.margin]))

omit s in
theorem blank {d : ℝ} (hd : 0 ≤ d) (σ : Speed) (hp : 0 < 1 + σ.d0) :
    Set.EqOn (Optic.curv 1 (centerMetric (bgT σ))) 0 (Core d) :=
  fun _ m => (FrameTheory.bg σ hp).1 _ (z_OK hd m).2

omit s in
theorem white_rest : white = centerMetric (bgT 0) := by
  rw [white,← rest]; rfl

omit s in
theorem zero_pos : 0 < 1 + (0 : Speed).d0 := by change (0:K) < 1+0; simp

theorem light : Beam s.cap (52*s.cap)
    (Optic.curv 1 (centerMetric s.cloth)) (linCurv (s.note 0)) :=
  s.physical.light (blank s.cap_pos _ s.ticking)
    (by rw [white_rest]; exact blank s.cap_pos _ zero_pos)

theorem hess (m n) : Beam s.cap (94*s.cap)
    (fun y => Optic.hess 1 (centerMetric s.cloth) y m n)
    (fun y => secondFour white (linCurv (s.note 0)) y m n) := by
  rw [show 94*s.cap = 21*s.cap + (21*s.cap + 52*s.cap) by ring]
  exact s.physical.six s.light m n

/-! ## Scaling and observation -/

theorem lapse_gap : Price (lumen-10*s.cap) (lapse s.cloth^2-1) := by
  have a := (s.physical.metric.spec (center _ 0)).gap 0 0
  change Price _ (_ - white _ _ _) at a
  obtain ⟨_,_,e,h,_⟩ := FrameTheory.bg _ zero_pos
  rw [white_rest] at a
  change Price _ (centerMetric s.cloth (ktx 0 0) 0 0 -
    centerMetric (bgT 0) (ktx 0 0) 0 0) at a
  rw [s.centered.value,h.value,e] at a
  change Price _ (-(lapse s.cloth)^2 - -(1+0)^2) at a
  rw [add_zero,one_pow,← neg_sub'] at a
  simpa using a.neg

omit s in
theorem miss {p x b j} (c : Price (1.5*lumen-p) (x-b-a2 • j)) :
    Price (0.5*lumen-p) (mon (-lumen) * (x-b) - scale * j) := by
  have e : mon (-lumen) * a2 = scale := by
    rw [a2,amp_sq, ← mul_div_assoc, ← mon_add, neg_add_cancel,mon_zero,one_div]
  rw [← e, mul_assoc,← mul_sub]
  exact ((Price.mon _).mul c).mono (by linarith)

theorem lapse_low : ExactPrice 0 (lapse s.cloth^2) := by zprice [s.lapse_gap,s.margin]

theorem slot {p x j} (r : p ≤ 94*s.cap) (h : Spec p x (0:K) 0 j)
    {c : K} (u : ExactPrice 0 c) :
    Price (0.48*lumen)
      (mon (-lumen)*(x/(c*lapse s.cloth^2)) - scale*(j/c)) := by
  have a := miss h.error
  rw [sub_zero] at a
  have t : Price 0 scale := by unfold scale; zprice [OptNorm.pos]
  let l := lapse s.cloth^2
  have n : l ≠ 0 := s.lapse_low.low.ne_zero
  rw [show mon (-lumen)*(x/(c*l)) - scale*(j/c) =
    ((mon (-lumen)*x - scale*j) - scale*j*(l-1))/(c*l) by
      field_simp; ring]
  have b : ExactPrice 0 l := s.lapse_low
  have g : Price (lumen-10*s.cap) (l-1) := s.lapse_gap
  zprice [a,t,h.coef,u,b,g,r,s.margin]

variable {w : Waterline} {cone : Disk K K → K → Spectrum}

theorem view (h : Wash w cone) (t) :
    Price (0.48*lumen) (lamp s.cloth t - tideBank w v t) := by
  rw [s.cone_read h]
  constructor
  · intro i j
    exact s.slot (by linarith [s.cap_pos])
      ((s.light i.succ 0 j.succ 0).spec (center _ t)) (show ExactPrice 0 (4:K) by zprice [])
  · intro m n i j
    exact s.slot le_rfl ((s.hess m.succ n.succ i.succ 0 j.succ 0).spec (center _ t))
      (show ExactPrice 0 (16:K) by zprice [])

omit s in
theorem average {x : K} {f : K → K} {p} (l : Lifts f)
    (h : ∀ t, Price p (x - scale*f t)) :
    Price p (x - scale*((2*K.pi)⁻¹ • ∫ᶻ t in -K.pi..K.pi, f t)) := by
  let μ := boxZ (-K.pi) K.pi
  have m : μ.mass = 2*K.pi := by simp [μ,boxZ_mass_k,two_mul]
  have a := price_integralZ_finite (show Price 0 μ.mass by rw [m]; zprice [])
    ((LiftsOn.const x).sub ((LiftsOn.const scale).smul (l.restrict _))) (fun t _ => h t)
  rw [integralZ_sub,integralZ_const,m,integralZ_smul,smul_eq_mul,smul_eq_mul,zero_add] at a
  have b := (show Price 0 (2*K.pi)⁻¹ by zprice []).mul a
  rw [mul_sub, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) K.pi_ne_zero),
      mul_left_comm,zero_add] at b
  exact b

theorem rod (i a b : Fin 3) (e : ∀ x, skewAxle x a b = x i) :
    Price (0.48*lumen)
      (mon (-lumen)*centerConn s.cloth i -
        (scale*((2*K.pi)⁻¹ • ∫ᶻ t in -K.pi..K.pi,
          linChrist white s.silver (put t 0) a.succ 0 b.succ) - K.pi⁻¹*v.speed.Ω i)) := by
  have g := s.physical.gamma a.succ 0 b.succ
  obtain ⟨_,r,_,u,_⟩ := FrameTheory.bg _ s.ticking
  rw [sub_sub_eq_add_sub]
  refine average (g.coef.lifts.comp (lifts_ktx .id (.const 0))
      (fun _ _ => subset_kThick (center ..))) (fun t => ?_)
  have line := (FrameTheory.conn s.centered t a b).trans (e _)
  have sail : christ (centerMetric s.lining) (put t 0) a.succ 0 b.succ =
      -(mon lumen / K.pi * v.speed.Ω i) :=
    ((FrameTheory.conn u t a b).trans (e _)).trans (congrFun r _)
  change christ _ (put t 0) _ _ _ = _ at line
  have h := miss (g.spec (center _ t)).error
  rw [line,sail,sub_neg_eq_add,mul_add,← mul_assoc (mon (-lumen)) (_/_),
      ← mul_div_assoc,← mon_add,neg_add_cancel,mon_zero,one_div] at h
  exact h.mono (by zprice [s.margin])

theorem slot_pole :
    Price (0.48*lumen)
      (mon (-lumen) • centerConn s.cloth - (ppBank v - K.pi⁻¹ • v.speed.Ω)) := by
  rw [s.pole,linPole]
  intro i
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      integralZ_apply]
  fin_cases i
  · exact s.rod 0 2 1 (fun x => by simp [skewAxle,cross3,arr3])
  · exact s.rod 1 0 2 (fun x => by simp [skewAxle,cross3,arr3])
  · exact s.rod 2 1 0 (fun x => by simp [skewAxle,cross3,arr3])

end Station

theorem connector : Connector where
  pole p b := Station.slot_pole ⟨_,_,_,_,p,b⟩
  view :=
    let ⟨_,_,h⟩ := ResponseTheory.cone
    ⟨_,Station.tide_zero h, fun p b => Station.view ⟨_,_,_,_,p,b⟩ h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Reel.connector

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Reel
