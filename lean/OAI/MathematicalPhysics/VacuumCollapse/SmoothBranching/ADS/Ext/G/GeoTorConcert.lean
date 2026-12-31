module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Harps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Photon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest.GeoNestOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchMinted
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The moment theorem; completion of the soft optical solver

Extend the given moment datum from a disk of labels, then expand
it on a torus. Send each mode into the moving fold controls and sum
the result. This constructs the strip extension needed by Chime.

Then complete the solver: transfer the low order geometry tests
to the zoom used at iteration stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith
section
namespace Tor.Harps

open ZoomCalc Set TS
open scoped FastAdd

variable [Zoom]

def turn (x : K) :=
  K.arctan (K.sin x / soothe (K.cos x))

theorem turn_shift {n} (h : IntK n) (x) : turn (x+n*lap) = turn x := by
  rw [turn,lap,K.sin_add_int_mul_two_pi x h,K.cos_add_int_mul_two_pi x h]
  rfl

theorem turn_eq {x} (h : |x| ≤ 1) : turn x = x := by
  have k := K.cos_add (x/2) (x/2)
  rw [add_halves] at k
  have b : |x/2| ≤ 1/2 := by rw [abs_div,abs_of_pos (by karith : (0:K)<2)]; karith [h]
  have d : 0.002 ≤ K.cos x := by
    have e := (K.abs_sin_le_abs _).trans b
    karith [sq_le_sq.mpr (e.trans (le_abs_self _)),K.sin_sq_add_cos_sq (x/2),k]
  rw [turn,soothe_eq d]
  exact K.arctan_tan (by karith [h,pi_bounds.1])

def surround (x y : K) :=
  guardLow 0.0001 0.00345 (1-x*x-y*y)

theorem cropped (x y : K) :
    0.00345 ≤ 1-(surround x y*x)^2-(surround x y*y)^2 := by
  by_cases z : surround x y = 0
  · rw [z]; karith
  have l : 0 ≤ surround x y := K.smoothTransition.nonneg _
  have g : surround x y ≤ 1 := K.smoothTransition.le_one _
  have e : 0 ≤ 1-surround x y^2 := by karith [g*l,g]
  karith [low_support (by karith) z,e*sq_nonneg x,e*sq_nonneg y]

theorem diskCrop (x y : K) : Disk (surround x y*x) (surround x y*y) :=
  ⟨by karith [cropped x y],low_coin (by karith [cropped x y])⟩

variable (a : Harps) {V : KV 3} {z : TS K}

def seat (l x y : K) :=
  dial a.t₀ l (surround x y*x) (surround x y*y) (-1) 3 0

def foyer (V : KV 3) :=
  a.seat (V 0) (turn (V 1)) (turn (V 2))

theorem seat_cue (l x y) : a.Cue (a.seat l x y) := by
  have h := diskCrop x y
  have m := h.dial (p:=-1) (by karith) (.neg .one) a.t₀ l 3 0
  rw [seat]
  refine a.cue_of m.crown (dial_foot ..) rfl ?_ rfl
  rw [m.c]
  exact le_of_sq_le_sq (by karith [h.cap_sq,cropped x y]) h.cap_pos.le

theorem foyer_cue (V) : a.Cue (a.foyer V) := a.seat_cue ..

theorem foyer_shift (V) {n : KV 3} (hn : CartInt n) :
    a.foyer (V+lap • n) = a.foyer V + slide 0 (lap*n 0) := by
  have g (i) : IntK (n i) := hn ⟨i,()⟩
  simp only [foyer,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm _ (n 1),mul_comm _ (n 2),turn_shift (g 1),turn_shift (g 2)]
  exact dial_lon ..

theorem foyer_label (hz : a.Cue z) (b : 0.060 ≤ z.c) :
    a.foyer (label z) = z := by
  have h := hz.deep.crown
  have k : z.u^2+z.v^2 ≤ 1-0.0036 := by
    karith [h.circle,pow_le_pow_left₀ (by karith) b 2]
  have f : surround z.u z.v = 1 :=
    low_one (by karith) (by karith [k])
  have x : |z.u| ≤ 1 :=
    le_of_sq_le_sq (by rw [sq_abs]; karith [k,sq_nonneg z.v]) zero_le_one
  have y : |z.v| ≤ 1 :=
    le_of_sq_le_sq (by rw [sq_abs]; karith [k,sq_nonneg z.u]) zero_le_one
  change a.seat z.L (turn z.u) (turn z.v) = _
  rw [turn_eq x,turn_eq y,seat,f,one_mul,one_mul,← hz.p,← hz.time]
  exact h.foot.dial_eq.trans hz.foot

abbrev vault := (Mesh.disc a.ρ (univ : Set (KV 3))).pad

def recital (R : TS K → K) (V : KV 3) :=
  KC.ofK (a.moment R (a.foyer (lap • V)))

section
variable [ArcTheory] [ElemTheory]

theorem foyer_ok : Light a.vault a.ρ a.foyer :=
  let g : Light a.vault a.ρ (fun x => x) := Light.id
  let p := a.live.le
  let s (i) : Star a.vault a.ρ (fun V => turn (V i)) :=
    (((g.apply i).sin p).div (((g.apply i).cos p).soothe p) p (fun _ _ => soothe_low _)).arctan p
  let t := ((Star.one.sub ((s 1).mul (s 1))).sub ((s 2).mul (s 2))).gate p
    (low_coin (x:=0.0001) (by karith)) 0.00345
  (Beam.light (fun _ _ => diskCrop ..) p (t.mul (s 1)).toLight
    (t.mul (s 2)).toLight).dial (.const _) (g.apply 0)
    (.const (.neg .one)) (.const _) (.const _)

variable [IntegrationTheory] [GenericTheory]
variable {p : ℝ} {R : TS K → K} (h : a.Silk p R)
include h

theorem recital_ok : Fringe a.vault p (a.recital R) :=
  let l : Light a.vault a.ρ (fun V => lap • V) :=
    ⟨(LiftsOn.const _).smul .id,
      fun g => (Arc.const _).smul g.plot.1,
      fun g _ ht => by
        rw [← smul_sub]
        exact (lap_val.price.smul_high (mem_disc.mp (g.plot.2 ht))).mono (zero_add _).ge⟩
  ((a.moment_ok h).toFringe.comp ((a.foyer_ok.comp (l.map (mapsTo_univ ..))).map
    (fun _ _ => (a.foyer_cue _).deep))).ofK

theorem encore : PeriodicZ (a.recital R) := by
  intro V n hn
  have k : Slides lap (lap*n 0) := ⟨_,hn ⟨0,()⟩,mul_comm ..⟩
  have g := (a.foyer_cue (lap • V+lap • n)).deep
  rw [a.foyer_shift _ hn] at g
  rw [recital,recital,smul_add,a.foyer_shift _ hn,
    (a.moment_ok h).slide_eq ⟨.zero,k⟩ (a.foyer_cue _).deep g]

end

def stringCoeff (R : TS K → K) := fourierCoeffZ (a.recital R)

structure Banner (p : ℝ) (B : KV 3 → KC) : Prop where
  lift : LiftsOn B gridZ.set
  price : ∀ k, Price p (B k)
  band {k} : CartInt k → B k ≠ 0 → Price (-a.ρ) k

variable {p : ℝ} {R : TS K → K}

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
variable (h : a.Silk p R)
include h

theorem banner : a.Banner p (a.stringCoeff R) :=
  let g := a.recital_ok h
  let f : Lifts (a.recital R) := g.lift
  ⟨(lifts_fourierCoeffZ f).mono (subset_univ _),
    price_fourierCoeffZ (f.mono (subset_univ _)) (fun V _ => g.price (mem_univ V)),
    (hol_iff_fourierCoeffZ f (a.encore h)).mp
      (fun V => g.hol Mesh.cozy_disc_univ (mem_univ V)) _⟩

theorem expand (hz : a.Cue z) (b : 0.060 ≤ z.c) :
    synthZ (a.stringCoeff R) (lap⁻¹ • label z) = KC.ofK (a.moment R z) := by
  rw [stringCoeff,synthZ_fourierCoeffZ (a.recital_ok h).lift (a.encore h)
    ⟨_,fun _ => (a.banner h).band⟩,
    recital,smul_inv_smul₀ lap_pos.ne',a.foyer_label hz b]

end

/-! ## Synthesis in mixed space -/

def musicBox (B : KV 3 → KC) (z : TS K) :=
  ∫ᶻ k, a.mode k z * B k ∂gridZ

variable {a} {B : KV 3 → KC}

namespace Banner
open scoped RealArith

variable [IntegrationTheory] (h : a.Banner p B)
include h

theorem support : SupportZ B gridZ.set :=
  (integrableZ_gridZ.mpr ⟨h.lift,_,fun _ => h.band⟩).support

variable [ArcTheory] [ElemTheory] [GenericTheory]

theorem song (k) (g : CartInt k) :
    Fringe a.row (p-a.ρ) (fun z => a.mode k (probe z.1 z.2) * B k) := by
  by_cases l : B k = 0
  · simp only [l,mul_zero]; exact .zero
  exact ((a.mode_ok (h.band g l)).mul (.const (h.price k))).mono (by rarith)

theorem lifts {A R : Type} [Reps A R] {S : Set A} {m : A → TS K}
    (hm : LiftsOn m S) (hs : MapsTo m S a.stageDoor) :
    LiftsOn (fun y => a.mode y.2 (m y.1) * B y.2) (S ×ˢ gridZ.set) :=
  (a.mode_lift (hm.comp LiftsOn.id.fst (fun _ hy => hy.1)) (fun _ hy => hs hy.1)
    LiftsOn.id.snd).mul (h.lift.comp LiftsOn.id.snd (fun _ hy => hy.2))

omit [ArcTheory] [ElemTheory] in
private theorem sum_modes {A R : Type} [Reps A R] {P : Pad A} (f : A → KV 3 → KC)
    (l : LiftsOn (fun y => f y.1 y.2) (P.s ×ˢ gridZ.set))
    (g : ∀ k, CartInt k → Fringe P (p-a.ρ) (fun z => f z k))
    (s : ∀ z k, f z k ≠ 0 → B k ≠ 0) :
    Fringe P (p-50*a.ρ) (fun z => ∫ᶻ k, f z k ∂gridZ) := by
  have m (z) (hz : z ∈ P.s) : LiftsOn (f z) gridZ.set :=
    l.comp ((LiftsOn.const z).pair .id) (fun _ hk => ⟨hz,hk⟩)
  have b (z k) (hk : CartInt k) (e : f z k ≠ 0) : Price (-a.ρ) k :=
    h.band hk (s _ _ e)
  refine ⟨LiftsOn.integralZ (f:=f) l ?_,fun {z} hz => (price_gridZ (m z hz)
      (fun k hk => (g k hk).price hz) (b z)).mono ?_,
    fun {y} hy => arc_integralZ (f:=fun t => f (y t)) (fun k hk => (g k hk).arc hy)
      (fun _ ht => integrableZ_gridZ.mpr ⟨m _ (hy.maps ht),_,b _⟩)⟩
  · obtain ⟨t,c,k,u⟩ := h.support
    exact ⟨t,c,k,fun _ _ j hj e => u j hj (s _ _ e)⟩
  · have t : Nat.card (Cart.Index (KV 3)) = 3 := by
      change Nat.card ((i : Fin 3) × Unit) = 3
      simp
    rw [t,min_eq_left (by rarith [a.live])]
    push_cast; rarith [a.live]

attribute [local irreducible] Harps.mode

theorem ok : Fringe a.row (p-50*a.ρ) (fun z => a.musicBox B (probe z.1 z.2)) :=
  h.sum_modes (P:=a.row) (fun z k => a.mode k (probe z.1 z.2) * B k)
    (h.lifts (a.light_probe a.half_le).lift (fun _ hz => a.probe_door hz.1 hz.2))
    h.song (fun _ _ e => (mul_ne_zero_iff.mp e).2)

theorem chime : a.Chime (p-50*a.ρ) (fun z => (a.musicBox B z).re) where
  ok := h.ok.re
  lon hx hq hφ :=
    congrArg KC.re (integralZ_congr' (fun k hk => by rw [a.mode_lon hx hq hk hφ]))
  small {z} _ _ _ e := by
    by_contra not_small
    apply e
    rw [musicBox,integralZ_congr' (g:=fun _ => 0) ?_,integralZ_zero, KC.zero_re]
    intro k _
    by_contra g
    have l := a.amp_bound (a.mode_support (mul_ne_zero_iff.mp g).1)
    exact not_small ⟨l.1,l.2.1⟩

theorem integrate (hz : a.Cue z) :
    ∫ᶻ t, a.musicBox B (a.soar z t) ∂a.watch = synthZ B (lap⁻¹ • label z) := by
  have l : LiftsOn (a.soar z) a.watch.set :=
    (a.soar_ok a.base).lift.comp ((LiftsOn.const _).pair .id)
      (fun _ ht => ⟨hz.deep,a.watch_hours ht⟩)
  unfold musicBox
  rw [integralZ_swap (h.lifts l (fun _ ht => a.through hz (a.watch_hours ht))) ?_,synthZ_apply]
  · refine integralZ_congr' (fun k hk => ?_)
    trans (∫ᶻ t, a.mode k (a.soar z t) ∂a.watch) * B k
    · exact (map_integralZ a.watch _ ((LinearMap.mul K KC).flip (B k))).symm
    by_cases e : B k = 0
    · rw [e,mul_zero,smul_zero]
    rw [a.mode_integral hz (h.band hk e)]
    rfl
  obtain ⟨s,c,k,m⟩ := h.support
  exact ⟨_,MeasureZ.Finite.compact_set.prod c,prod_mono le_rfl k,
    fun _ hx e => ⟨hx.1,m _ hx.2 (mul_ne_zero_iff.mp e).2⟩⟩

end Banner

variable (a)

/-- Exact moment control by the two control components of the fold. -/
theorem symphony [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [KSee] [KSeeGeometry] [FourierTheory] : a.Symphony := by
  apply a.symphony_of
  intro p R h
  let g := a.banner h
  refine ⟨_,g.chime, fun z hz b => ?_⟩
  have e := (g.integrate hz).trans (a.expand h hz b)
  apply (map_integralZ _ _ KC.reₗ).symm.trans
  unfold soar at e
  rw [e]
  simp

end Tor.Harps
end

/-! ## Transferring Vitric

We have strict tests from nominal construction. Formulate corresponding
real conditions; they intervene between strict and relaxed tests when
passing between real and K data. This will give us the established
solver for stages.
-/

section
namespace Tor.Vitric

open ZoomCalc Ultra Set Archive
open scoped FastAdd

variable [Zoom]

/-- Real predicate sits between the strict and closed tests. -/
structure Brace (p : Bool → Prop) (q : Hy Prop) : Prop where
  tight : p true → Ev q
  loose : Ev q → p false

namespace Brace

section
omit [Zoom]

variable {p r : Bool → Prop} {q t : Hy Prop}

theorem and (a : Brace p q) (b : Brace r t) :
    Brace (fun i => p i ∧ r i) (q ∧ t) :=
  ⟨fun h => (a.tight h.1).and (b.tight h.2),
    fun h => ⟨a.loose h.left,b.loose h.right⟩⟩

theorem or (a : Brace p q) (b : Brace r t) :
    Brace (fun i => p i ∨ r i) (q ∨ t) :=
  ⟨fun h => ev_or.mpr (h.imp a.tight b.tight),
    fun h => (ev_or.mp h).imp a.loose b.loose⟩

theorem arr (a : Brace p q) (b : Brace r t) :
    Brace (fun i => p (!i) → r i) (q → t) :=
  ⟨fun h => ev_imp.mpr fun g => b.tight (h (a.loose g)),
    fun h g => b.loose (ev_imp.mp h (a.tight g))⟩

theorem all {P : Bool → Fin 3 → Prop} {Q : Hy (Fin 3 → Prop)}
    (a : ∀ j, Brace (fun i => P i j) (Q j)) :
    Brace (fun i => ∀ j, P i j) (∀ j, Q j) :=
  ⟨fun h => ev_fin.mpr fun j => (a j).tight (h j),
    fun h j => (a j).loose (ev_fin.mp h j)⟩

end

theorem cut {x y : K} {u v : Hy ℝ} {b : Bool}
    (a : Reads x u) (c : Reads y v) :
    Brace (fun i => under i x y) (under b u v) := by
  cases b
  · exact ⟨fun h => (a.ev_lt c h).mono fun e => e.le,a.le c⟩
  · exact ⟨a.ev_lt c,fun h => a.le c (h.mono fun e => LT.lt.le e)⟩

end Brace

open Brace (cut)
variable {b : Bool} {s : Seed K} {u : Hy (Seed ℝ)} {t φ : Hy ℝ}
  {z v : TS K} {y w : Hy (TS ℝ)}

theorem br_bounds {d : K} {D : Hy ℝ} (a : Reads d D) (c : Reads v w) :
    Brace (fun i => bounds i d v) (bounds b D w) :=
  .and (cut c.fst.abs a) (.and (.all fun j => cut (c.snd.fst.apply j).abs a)
    (.all fun j => cut (c.snd.snd.apply j).abs a))

theorem br_scope (h : Shot s u t φ z y) (m : Reads v w) :
    Brace (fun i => scope i z v) (scope b y w) :=
  .and (cut h.radius.abs (.ofNat _)) <|
  .and (cut h.lat.abs (dec ..)) <|
  .and (cut (h.mom.apply 0) (dec ..).neg) <|
  .and (.all fun j => cut (h.mom.apply j).abs (.ofNat _)) (br_bounds (.ofNat _) m)

section
variable {d c I r l q : K} {D C J R L Q : Hy ℝ}

theorem br_wide (a : Reads d D) (h : Shot s u t φ z y)
    (cm : Reads c C) (im : Reads I J) :
    Brace (fun i => wide i d z c I) (wide b D y C J) :=
  let p := (h.mom.apply 0).neg
  .and (cut (dec ..) p) <| .and (cut p (dec ..)) <|
  .and (cut h.lat.abs (dec ..)) <| .and (cut (dec ..) cm) <|
  .and (cut (h.radius.sub (.ofNat _)).abs ((dec ..).mul a))
    (cut (h.mom.apply 1).abs (((dec ..).mul a).mul im))

theorem br_strip (a : Reads d D) (k : Reads r R) (m : Reads l L) (n : Reads q Q) :
    Brace (fun i => strip i d r l q) (strip b D R L Q) :=
  .and (cut (k.sub (.ofNat _)).abs ((dec ..).mul a))
    (.and (cut m.abs ((Reads.ofNat _).mul ((a.pow 20).pow _))) (cut n.abs (dec ..)))

theorem br_aside (a : Reads d D) (m : Reads l L) (n : Reads q Q) :
    Brace (fun i => aside i d l q) (aside b D L Q) :=
  .or (cut ((dec ..).mul a) n.abs)
    (.and (cut ((dec ..).mul (a.pow _)) n.abs) (cut m.abs ((Reads.ofNat _).mul (a.pow _))))

theorem br_fair {x : StripSample K} {X : Hy (StripSample ℝ)}
    (a : Reads d D) (m : Reads l L) (n : Reads q Q)
    (p : Reads x.slope X.slope) (j : Reads x.second X.second)
    (e : Reads x.equator X.equator) :
    Brace (fun i => Fair i d l q x) (Fair b D L Q X) :=
  let k := a.pow 20
  .and ((br_aside k m n).arr (cut (n.mul p) ((a.pow _).neg.mul (n.pow _)))) <|
  .and ((cut n.abs ((Reads.ofNat 3).mul k)).arr (cut j ((dec ..).neg.mul a)))
    (cut e.abs (k.pow _))

theorem br_decent {x : WideSample K} {X : Hy (WideSample ℝ)}
    (a : Reads d D) (k : Reads x.residual X.residual) (m : Reads x.hess X.hess)
    (n : Reads x.freq X.freq) (f : Reads x.rr X.rr) (g : Reads x.rp X.rp)
    (h : Reads x.pp X.pp) :
    Brace (fun i => Decent i d x) (Decent b D X) :=
  .and (br_bounds ((dec ..).mul a) k) <| .and (br_bounds (dec ..) m) <|
  .and (cut n.abs (dec ..)) <| .and (cut f.abs (dec ..)) <|
  .and (cut g.abs (dec ..)) (cut h.abs (dec ..))

end

/-! Real-side observations of a seed -/

def vert (i : Fin 3) : TS ℝ := (0,0,Pi.single i 1)
def diffP (i : Fin 3) (f : TS ℝ → ℝ) (z : TS ℝ) := fderiv ℝ f z (vert i)
def diffR (f : TS ℝ → ℝ) (z : TS ℝ) := fderiv ℝ f z (0, Pi.single 1 1, 0)

def nuR := 1 / Real.sqrt 27

def surveyR (s : Seed ℝ) (z v : TS ℝ) : WideSample ℝ where
  residual := gradTSR s.aR z - (s.boost (z.2.1 2) - s.scale * z.cR) • vert 1
  hess := fderiv ℝ (gradTSR s.aR) z v
  freq := s.freq (z.1,z.cR) + z.cR * (-fderiv ℝ s.freq (z.1,z.cR) (0,1)) - nuR
  rr := -(diffR (diffR s.hiR) z.foot) / z.IR - nuR/3
  rp := diffP 1 (diffR s.hiR) z.foot
  pp := z.IR * diffP 1 (diffP 1 s.hiR) z.foot - 3*nuR

def limb {α : Type} [Field α] (z : TS α) (l : α) :=
  TS.of z.1 (z.2.1 0) (z.2.1 1) l (-1) 0 (z.2.2 2)

def reachR (s : Seed ℝ) (z : TS ℝ) := 3 - (gradTSR s.aR z).2.2 1

def scanR (s : Seed ℝ) (z : TS ℝ) : StripSample ℝ where
  slope := diffP 2 (reachR s) (limb z (z.2.1 2))
  second := diffP 2 (diffP 2 (reachR s)) (limb z (z.2.1 2))
  equator := (gradTSR s.aR (limb z 0)).2.2 2

def sampleR (s : Seed ℝ) (z v : TS ℝ) : Sample ℝ where
  boosted := s.boost (angle v)
  c := z.cR
  I := z.IR
  wide := surveyR s z v
  strip := scanR s z

open TS

theorem reads_nu : Reads nu nuR :=
  Reads.one.div (Reads.ofNat 27).sqrt (K.sqrt_pos.mpr (by karith)).ne'

theorem tail_zero {l : K} {L : Hy ℝ} (a : Reads l L) : Reads l (L - 0) :=
  a.congr (.of_forall (sub_zero _).symm)

theorem shot_limb (h : Shot s u t φ z y) {l : K} {L : Hy ℝ}
    (a : Reads l L) : Shot s u t φ (limb z l) (limb y L) := by
  refine ⟨h.toStrip,h.reads.fst,?_,?_⟩
  · intro j
    fin_cases j
    · exact h.reads.snd.fst.apply 0
    · exact h.reads.snd.fst.apply 1
    · exact tail_zero a
  · intro j
    fin_cases j
    · exact tail_zero Reads.one.neg
    · exact tail_zero Reads.zero
    · exact h.reads.snd.snd.apply 2

section
variable [TransferTheory]

section
variable {d : Hy (TS ℝ)} {f : TS K → K} {g : Hy (TS ℝ → ℝ)}
  (h : Focus z d f g)
include h

theorem lens_r : Focus z d (dr f) (diffR g) :=
  h.deriv (.pair .zero (.pair (.basis 1) .zero))

theorem lens_p (i) : Focus z d ((ep i).part f) (diffP i g) :=
  h.deriv (.pair .zero (.pair .zero (.basis i)))

end

local notation "shift" => Archive.dp u.toTicks t φ

theorem lens_gradient (k : Strip s u t φ) (p : z.2.2 0 ≠ 0) :
    Focus z shift (gradTS s.a) (gradTSR u.aR) :=
  let a := k.focus_a p
  .pair (a.deriv (.pair .one (.pair .zero .zero))) (.pair
    (.pi fun i => a.deriv (.pair .zero (.pair (.basis i) .zero)))
    (.pi fun i => a.deriv (.pair .zero (.pair .zero (.basis i)))))

theorem lens_reach (k : Strip s u t φ) (l) :
    Focus (limb z l) shift (reachFrom s.a) (reachR u) :=
  let a := lens_gradient k (z:=limb z l) (show (-1:K) ≠ 0 by karith)
  (Focus.const (.ofNat 3)).sub (a.snd.snd.apply 1)

theorem br_scan (h : Shot s u t φ z y) :
    Brace (fun i => Fair i s.scale (z.2.1 2) (z.2.2 2)
        (scan s.pact z.1 (z.2.1 0) (z.2.1 1) (z.2.1 2) (z.2.2 2)))
      (Fair b u.scale (y.2.1 2) (y.2.2 2) (scanR u y)) :=
  let p := lens_p (lens_reach h.toStrip (z:=z) (z.2.1 2)) 2
  let r := (shot_limb h h.lat).reads
  let f := (shot_limb h .zero).grad (show (-1:K) ≠ 0 by karith)
  br_fair h.dial.scale h.lat (h.mom.apply 2) (p.reads r) ((lens_p p 2).reads r)
    (f.snd.snd.apply 2)

theorem read_round (h : Shot s u t φ z y) (c : Reads z.c y.cR) :
    Reads (s.roundRate (z.1,z.c))
      (u.freq (y.1,y.cR) + y.cR * (-fderiv ℝ u.freq (y.1,y.cR) (0,1))) :=
  let a : Focus (z.1,z.c) (t/u.m,0) s.freq u.freq :=
    focus_tile h.freq (by exact h.toPlate.time.mono fun g => ⟨g,slide_zero _⟩)
      (h.filed.mono (·.freq))
  let r : Reads (z.1,z.c) ((y.1,y.cR)-(t/u.m,0)) := ⟨h.reads.fst,tail_zero c⟩
  (a.reads r).add (c.mul ((a.deriv (.pair .zero .one)).reads r).neg)

theorem br_survey (h : Shot s u t φ z y) (p : z.2.2 0 ≠ 0)
    (j : 0 < z.I) (i : Reads z.I y.IR) (c : Reads z.c y.cR) (k : Reads v w) :
    Brace (fun b => Decent b s.scale (survey s.pact z v))
      (Decent b u.scale (surveyR u y w)) :=
  let a := lens_gradient h.toStrip p
  let d := (h.boost.models (mem_univ _) h.lat).sub (h.dial.scale.mul c)
  let dir : Reads vertical (vert 1) :=
    (Focus.pair .zero (Focus.pair .zero (Focus.basis (1 : Fin 3)))).reads h.reads
  let q := h.toStrip.focus_hi (x:=z.foot) p
  let r := h.toStrip.foot.reads h.reads
  br_decent h.dial.scale
    ((a.reads h.reads).sub (d.smul dir))
    ((a.deriv (.const k)).reads h.reads)
    ((read_round h c).sub reads_nu)
    ((((lens_r (lens_r q)).reads r).neg.div i j.ne').sub
      (reads_nu.div (.ofNat 3) (by karith)))
    ((lens_p (lens_r q) 1).reads r)
    ((i.mul ((lens_p (lens_p q 1) 1).reads r)).sub ((Reads.ofNat 3).mul reads_nu))

theorem br_pass (h : Shot s u t φ z y) (k : Reads v w)
    (m : Ev (scope false y w)) :
    Brace (fun b => Pass b s.scale s.slack z (sample s.pact z v))
      (Pass b u.scale u.slack y (sampleR u y w)) := by
  have o := (br_scope h k).loose m
  have n : |z.2.1 2| ≤ 1.55 := o.2.1
  have p : z.2.2 0 ≠ 0 :=
    ne_of_lt (lt_of_le_of_lt o.2.2.1 (by karith))
  have f : K.cos (z.2.1 2) ≠ 0 := (lat_cos_pos (by karith [n,pi_bounds.1])).ne'
  have i := (h.toStrip.focus_I p f).reads h.reads
  have c := (h.toStrip.focus_c p f).reads h.reads
  have a : Reads (angle v) (angle w) :=
    (k.fst.max (Reads.ofNat 2).neg).min (.ofNat _)
  let d := h.dial.scale
  exact .and (cut d (h.dial.slack.pow _)) <|
    .and (cut (h.boost.models (mem_univ _) a).abs ((dec ..).mul d)) <|
    .and ((br_wide d h c i).arr (br_survey h p (Strip.Ipos p f) i c k))
      ((br_strip d h.radius h.lat (h.mom.apply 2)).arr (br_scan h))

end

theorem read_bound {c : ℝ} {x : Hy ℝ} (h : Ev (|x| ≤ c)) : Reads (K.of x) x :=
  ((Moderate.const c).of_bound (.of_abs_le (h.mono fun g => g.trans (le_abs_self _)))).reads

theorem read_bounds (h : Ev (bounds false 4 w)) : ∃ v : TS K, Reads v w :=
  ⟨(_,fun j => K.of (w.2.1 j),fun j => K.of (w.2.2 j)), read_bound h.left,
    fun j => read_bound (h.mono fun g => g.2.1 j), fun j => read_bound (h.mono fun g => g.2.2 j)⟩

/-- Any real test point can be read after a translation. -/
theorem capture (h : Printed s u) (m : Ev (scope false y w)) :
    ∃ (t φ : Hy ℝ) (z : TS K), Shot s u t φ z y := by
  obtain ⟨a,t,e,i⟩ := mod_slide_scalar h.dial.period_pos h.dial.period (u.m * y.1)
  obtain ⟨p,φ,f,j⟩ := mod_slide_scalar lap_pos ((Reads.ofNat 2).mul .pi_const) (y.2.1 0)
  refine ⟨t,φ,(a/s.m,vec3 p (K.of (y.2.1 1)) (K.of (y.2.1 2)),fun k => K.of (y.2.2 k)),
    ⟨⟨h,i⟩,j⟩,?_,?_,?_⟩
  · apply (e.div h.dial.m h.good.m_pos.ne').congr
    filter_upwards [h.dial.raw] with _ g
    rw [sub_div,mul_div_cancel_left₀ _ g.m_pos.ne']
    rfl
  · intro k
    fin_cases k
    · exact f
    · exact tail_zero (read_bound m.left)
    · exact tail_zero (read_bound m.right.left)
  · exact fun k => tail_zero (read_bound (m.mono fun g => g.2.2.2.1 k))

/-- Real tests, used as an envelope of our model. -/
def Glass : Set (Seed ℝ) :=
  {u | ∀ y w, scope false y w → Pass true u.scale u.slack y (sampleR u y w)}

variable [TransferTheory]

theorem enter (h : Printed s u) (k : Tests true s.pact) : Ev (u ∈ Glass) := by
  refine ev_forall.mpr fun y => ev_forall.mpr fun w => ev_imp.mpr fun m => ?_
  obtain ⟨_,_,z,r⟩ := capture h m
  obtain ⟨v,q⟩ := read_bounds m.right.right.right.right
  exact (br_pass r q m).tight (k z v ((br_scope r q).loose m))

theorem leave (h : Printed s u) (k : Ev (u ∈ Glass)) : Tests false s.pact := by
  intro z v n
  obtain ⟨y,p⟩ := exists_reads z
  obtain ⟨w,q⟩ := exists_reads v
  have r := h.shot p
  have m := (br_scope (b:=false) r q).tight n
  exact (br_pass (b:=true) r q m).loose (ev_imp.mp (k.mono fun g => g y w) m)

theorem transfer [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [KSee] [KSeeGeometry] [FourierTheory] [Glow.Theory] [PorchTheory]
    {m : Model} (g : m.Good) (k : Tests true m.seed.pact) :
    Established m Plays := by
  refine ⟨Glass, fun _ r => enter ⟨r.toTraces,g.ticks⟩ k, 0, ?_⟩
  intro _ d gd raw _
  exact Harps.plays_of (fun a => a.score a.symphony (fun s => a.stereo s)) gd
    (leave ⟨gd.traces,gd.ticks⟩ raw)

end Tor.Vitric
end

open ZoomCalc

variable [Request] [Design] [Block] [Wave.Loom] [Wave.Pr.Dress] [Aurora] [Aria]
  [Launch.Wire] [Orb.Chart] [Tor.Actual] [Nest] [Foundry]

theorem torSea [Aurora.Sound] [Aria.Sound] [Orb.Chart.OK] [Tor.Actual.OK] [Orb.Clip]
    [Nest.OK] [Foundry.OK] [Foundry.Minted]
    [TransferTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [KmanTheory] [FourierTheory] [Glow.Theory] [PorchTheory] :
    Foundry.TorSea := by
  refine ⟨Tor.Vitric.transfer Foundry.OK.good ?_⟩
  have e : Foundry.model.seed.pact = Tor.Actual.pact := by
    rw [Foundry.Minted.eq_stoke]
    exact Nest.OK.pact
  rw [e]
  exact Tor.Vitric.tests_actual

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.torSea

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
