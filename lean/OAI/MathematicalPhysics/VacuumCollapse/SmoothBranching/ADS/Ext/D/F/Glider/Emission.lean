module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Resonance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway.WaveHymnal

/-!
# Probing the glider returns and choosing a layout

ADS demit, glider choice; F.F2, F.F5.

Trial-frequency families of detuning-only fields. In comparison with
detuning fields from a wave run, we differentiate with an extra carrier
momentum, the station song gradient at trial frequency. We build jets
and the forcing for each degree from earlier jets. We keep track also of
lift and arc properties of trial families.

We can afford to be quite rough with losses for differentiation here.
We rely instead on the high minimum price of nonzero degrees of the
detuning background.

We invert one probe row at trial frequency. We split a trial-profile
forcing into detuning bands, and use the station solution for zero
band and the ED mixer for other detuning bands. Band reassembly is
on the bench only; we can do the inversions individually on global-shaped
families, taking advantage of the support on a station spot.

Realization of `Glider.Track`. The ray pilots and threshold only need
to be obtained once; we carry them through two choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped XPay

/-! ## Trial fields and their jets -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Wave Fees Trackback

namespace Osc
open scoped DPrice

variable {f : Gateway}

local notation "k" => f.toKiosk
local notation "c" => f.c
local notation "B" => f.c.y.pos

open Echoes
local notation "ω" => f.c.ω

structure Studio (f : Gateway) : Prop extends Planted f.toKiosk where
  b : f.Benched

abbrev Pairing (f : Gateway) := f.Stop × Label

structure Sweep (f : Gateway) (i : f.Stop) (l : K → Label) : Prop where
  trial {t} : t ∈ delta → (i, l t) ∈ domain f
  arc : Arc l

abbrev spot (f : Gateway) (i : f.Stop) (x : K) :=
  Price f.c.glowWidth (x - f.xSlot i)

def Core (f : Gateway) {V : Type} [Zero V] (g : Pairing f → Cyl → V) : Prop :=
  ∀ ⦃x⦄, x ∈ domain f → ∀ ⦃z⦄, z ∈ f.onBench → g x z ≠ 0 → spot f x.1 z.2.2.2.1

section
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Module KC V] {S : Type} [Reps V S]

structure Array (f : Gateway) (n : ℕ) (p : ℝ) (g : Pairing f → Cyl → V) : Prop where
  voice {x} : x ∈ domain f → f.Detunes n (g x)
  lift : LiftsOn (Function.uncurry g) (domain f ×ˢ f.onBench)
  arc {i l} : Sweep f i l → ∀ ⦃z⦄, z ∈ f.onBench → Arc (fun t => g (i, l t) z)
  price {x} : x ∈ domain f → ∀ ⦃z⦄, z ∈ f.onBench → Price p (g x z)

structure Spark (f : Gateway) (n : ℕ) (p : ℝ) (g : Pairing f → Cyl → V) : Prop
    extends Array f n p g where
  core : Core f g

namespace Array
variable {n : ℕ} {p q : ℝ} {g : Pairing f → Cyl → V}

lemma mono (u : Array f n p g) (e : q ≤ p) : Array f n q g :=
  ⟨u.voice, u.lift, u.arc, fun x _ z => (u.price x z).mono e⟩

variable (h : Studio f)
include h

lemma line (i : Fin 4) (z : Cyl) (t : K) (a : High f.c.f t) :
    z + t • step c i ∈ disc f.brush z := by
  have one (j : Fin 4) : Price 0 ((Pi.single i 1 : KV 4) j) := by
    rw [Pi.single_apply]; split
    · exact .one
    · exact .zero
  have pr : Price (-ω) (step c i) := by
    simp only [step, eval, Chance.place, Ann.pocket, Plane.getFour, Pi.zero_apply, add_zero]
    refine ⟨.zero, ?_, ⟨?_, .zero⟩, (one _).mono (by xpay B []), (one _).mono (by xpay B [])⟩
    all_goals dsimp only
    all_goals dprice B [h.unit.val, h.red.price, one 0, one 1, one 2, one 3]
  rw [mem_disc, add_sub_cancel_left]
  exact (a.smul_price pr).mono (by xpay B [])

variable [AddCommGroup S] [Module ℝ S] [RepsCart V S] [IsScalarTower K KC V]
  [SMulCommClass K KC V]
  [FourierTheory] (w : n ≤ f.c.wall) (u : Array f n p g)
include w u

lemma filament : Filament (domain f ×ˢ f.onBench) f.brush g :=
  ⟨u.lift, fun _ _ z => (u.voice z.1).hol h.b w z.2, fun _ _ z _ y => ⟨z.1, h.b.small z.2 y⟩⟩

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
open Filter

lemma dx (i) : Array f n (p - f.c.f) (fun x => Spool.dx c i (g x)) where
  voice a := (u.voice a).dx h.b w i
  lift := ((u.filament h w).dx c i).lifts
  price a _ z := price_difZ ((u.voice a).hol h.b w z)
    (fun _ y => u.price a (h.b.small z y)) (line h i _)
  arc {j l} e z hz := arc_of_hasDifZ
    (fun _ t => (((u.voice (e.trial t)).hol h.b w hz).atZ (disc_mem_nhdsZ _)).hasDifZ _)
    (mem_of_superset (disc_mem_nhdsZ f.c.f) fun _ d =>
      u.arc e (h.b.small hz (line h i _ _ (by simpa using mem_disc.mp d))))

end Array

namespace Spark
variable {n : ℕ} {p q : ℝ} {g : Pairing f → Cyl → V}

lemma mono (u : Spark f n p g) (e : q ≤ p) : Spark f n q g :=
  ⟨u.toArray.mono e, u.core⟩

lemma small (u : Spark f n p g) (h : Studio f) {x} (a : x ∈ domain f) :
    Small f x.1 (g x) :=
  fun _ z e => h.core_halo (h.nucleus.mpr (u.core a z e))

variable [AddCommGroup S] [Module ℝ S] [RepsCart V S]

lemma add {g'} (u : Spark f n p g) (v : Spark f n p g') :
    Spark f n p (fun x z => g x z + g' x z) where
  voice a := (u.voice a).add (v.voice a)
  lift := u.lift.add v.lift
  arc e _ z := (u.arc e z).add (v.arc e z)
  price a _ z := (u.price a z).add (v.price a z)
  core _ a _ z nz := by
    by_contra w; exact nz (by dsimp only; rw [not_ne_iff.mp (mt (u.core a z) w),
      not_ne_iff.mp (mt (v.core a z) w), add_zero])

variable [IsScalarTower K KC V]

lemma pi [FourierTheory] (b : f.Benched) {ι : Type} [Fintype ι]
    {v : ι → Pairing f → Cyl → V} (u : ∀ i, Spark f n p (v i)) :
    Spark f n p (fun x z i => v i x z) where
  voice a := Gateway.Voices.pi b (fun i => (u i).voice a)
  lift := LiftsOn.pi (fun i => (u i).lift)
  arc e _ z := fun i => (u i).arc e z
  price a _ z := fun i => (u i).price a z
  core _ a _ z nz := by
    by_contra w; exact nz (funext fun i => not_ne_iff.mp (mt ((u i).core a z) w))

lemma pair {W T : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
    [Module KC W] [IsScalarTower K KC W] [Reps W T] [AddCommGroup T] [Module ℝ T]
    [RepsCart W T]
    (u : Spark f n p g) {g' : Pairing f → Cyl → W} (v : Spark f n p g') :
    Spark f n p (fun x z => (g x z, g' x z)) where
  voice a := (u.voice a).pair (v.voice a)
  lift := u.lift.pair v.lift
  arc e _ z := (u.arc e z).pair (v.arc e z)
  price a _ z := (u.price a z).pair (v.price a z)
  core _ a _ z nz := by
    by_contra w; exact nz (Prod.ext (not_ne_iff.mp (mt (u.core a z) w))
      (not_ne_iff.mp (mt (v.core a z) w)))

lemma sum [FourierTheory] (b : f.Benched) {ι : Type} {s : Finset ι}
    {v : ι → Pairing f → Cyl → V} (u : ∀ i ∈ s, Spark f n p (v i)) :
    Spark f n p (fun x z => ∑ i ∈ s, v i x z) where
  voice a := Gateway.Voices.sum b _ (fun i m => (u i m).voice a)
  lift := LiftsOn.sum (fun i m => (u i m).lift)
  arc e _ z := Arc.sum (fun i m => (u i m).arc e z)
  price a _ z := Price.sum (fun i m => (u i m).price a z)
  core _ a _ z nz := by
    obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    exact (u i m).core a z t

variable [ArcTheory] [FourierTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [SMulCommClass K KC V]
open Filter

lemma dx (h : Studio f) (w : n ≤ f.c.wall) (u : Spark f n p g) (i) :
    Spark f n (p - f.c.f) (fun x => Spool.dx c i (g x)) := by
  refine ⟨u.toArray.dx h w i, ?_⟩
  intro x a z hz nz
  by_contra m
  have eq : g x =ᶠ[nhdsZ z] fun _ => 0 :=
    mem_of_superset (disc_mem_nhdsZ f.brush) fun _ d => by
      by_contra ng
      have r := u.core a (h.b.small hz d) ng
      have t := (mem_disc.mp d).price.snd.snd.snd.fst
      simp only [Prod.snd_sub, Prod.fst_sub] at t
      unfold spot at *
      apply m
      simpa only [sub_sub_sub_cancel_left] using r.sub (t.mono (by xpay B [h.fee_bounds]))
  exact nz ((difZ_congr eq _).trans (difZ_const ..))

end Spark
end

/-! ## Extra carrier -/

def wave (f : Gateway) (i : Fin 4) (x : Pairing f) (z : Place) :=
  KC.I * (carrier f x.1 x.2 z i : KC)

namespace Studio
variable (h : Studio f)
variable [ArcTheory] [TransferTheory] [FilterTheory]
include h

lemma lift_wave (i) : Lifts (Function.uncurry (wave f i)) :=
  (LiftsOn.const _).mul (((((LiftsOn.id.fst.fst).pair
    (LiftsOn.id.fst.snd.pair (.snd (.snd .id)))).post h.lift_sound).apply i).ofK)

variable {x : Pairing f} (a : x ∈ domain f)
include a

lemma width (z) (m : Price f.c.dfee z.1) :
    Hol (f.sound x.1 x.2) (disc f.c.gleamFee z) := by
  have g := (h.sound_reg _ a).hol z m
  refine ((Hol.const (mon ω)⁻¹).smul g).congr
    (fun _ _ => inv_smul_smul₀ (mon_pos _).ne' _)

lemma mira : f.Mira x.1 (f.sound x.1 x.2) where
  deck e := by
    rintro ⟨u, v⟩
    simpa using h.sound_deck _ _ e u v
  wide z m := (h.width a z (m.mono (by xpay B []))).mono
    (fun _ e => mem_disc.mpr ((mem_disc.mp e).mono (by xpay B [])))
  price z m := (h.sound_reg _ a).price (x := z) (m.mono (by xpay B []))
  focus m := ⟨_, (show Trial k x.1 x.2 from a).ground.charge,
    (h.direction _ a m).mono (by xpay B [])⟩

lemma hol_wave (i) {p : Place} (m : p ∈ f.bench) :
    Hol (wave f i x) (f.road.hood .glow p) := by
  have t : Price f.c.flagFee p.2.1 := h.b.rock m
  have g := h.width a p.2 (t.mono (by xpay B []))
  exact (Hol.const _).mul (((g.apply i).comp Hol.id.snd
    (fun _ e => mem_disc.mpr ((mem_disc.mp (h.b.shoe _ _ m e).2).mono
      (by xpay B [])))).linear (Algebra.linearMap K KC))

lemma price_wave (i) {p : Place} (m : p ∈ f.bench) :
    Price (-f.c.f) (wave f i x p) := by
  have t : Price f.c.flagFee p.2.1 := h.b.rock m
  have g := (h.sound_reg _ a).price (x := p.2) (t.mono (by xpay B []))
  have v := (ExactPrice.mon ω).inv.price.smul g
  rw [inv_smul_smul₀ (mon_pos ω).ne'] at v
  exact (Price.I.mul (v.apply i).ofK).mono (by xpay B [])

lemma voice_wave [FourierTheory] {n} (w : n ≤ f.c.wall) {g : Cyl → KM}
    (u : f.Detunes n g) (i) :
    f.Detunes n (fun z => wave f i x z.2.2 • g z) := by
  let G p (v : Unit → KM) := wave f i x p • v ()
  have e : ∑ _ : Unit, n = n := by simp
  refine e ▸ Gateway.Voices.multilinear h.b G (m := fun _ => n) ?_ ?_ ?_ ?_ ?_
    (fun _ => u) (e.symm ▸ w)

  · exact fun p _ => ⟨MultilinearMap.ofSubsingleton KC KM KM ()
      (LinearMap.lsmul KC KM (wave f i x p)), rfl⟩
  · exact fun _ m _ v => (h.hol_wave a i m).smul' (v ())
  · exact ((LiftsOn.pair (.const x) (.fst .id)).post (h.lift_wave i)).smul
      (LiftsOn.id.snd.apply ())
  · intro p _ y m
    unfold G wave carrier
    rw [Prod.snd_add, (h.mira a).deck m]
  · intro _ p _ q d
    unfold G wave carrier; rw [d]

end Studio

def travel (f : Gateway) (i) (g : Pairing f → Cyl → KM) x z :=
  dx f.c i (g x) z + wave f i x z.2.2 • g x z

def train (f : Gateway) (g : Pairing f → Cyl → KM) (x : Pairing f) (z : Cyl) : Bare.Jet :=
  (g x z, fun i => travel f i g x z, fun i j => travel f i (travel f j g) x z)

namespace Spark

variable [ArcTheory] [FourierTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    (h : Studio f) {n : ℕ} (w : n ≤ f.c.wall) {p} {g : Pairing f → Cyl → KM}
    (u : Spark f n p g)
include h w u

lemma ride (i) : Spark f n (p - f.c.f) (travel f i g) := by
  apply (u.dx h w i).add
  exact
    { voice := fun a => h.voice_wave a w (u.voice a) i
      lift := ((LiftsOn.id.fst.pair (.snd (.snd (.snd .id)))).post (h.lift_wave i)).smul u.lift
      arc := fun e _ z => ((Arc.const _).mul
        ((Planted.sound_arc _ e.arc _).apply i).ofK).smul' (u.arc e z)
      price := fun a _ z => ((h.price_wave a i z).smul (u.price a z)).mono (by rw [sub_eq_add_neg, add_comm])
      core := fun _ a _ z m => u.core a z (fun nz => m (by dsimp only; rw [nz, smul_zero])) }

lemma rail : Spark f n (p - f.c.f - f.c.f) (train f g) :=
  (u.mono (sub_le_self _ (by xpay B []) |>.trans (sub_le_self _ (by xpay B [])))).pair
    ((pi h.b (fun i => (u.ride h w i).mono (sub_le_self _ (by xpay B [])))).pair
      (pi h.b (fun _ => pi h.b (fun _ => (u.ride h w _).ride h w _))))

variable {x : Pairing f} (a : x ∈ domain f) {δ : f.register.Label} (d : f.road.Tickets δ)
include a d

local notation "P" => plus f (carrier f (Prod.fst x) (Prod.snd x)) δ
local notation "band" => f.road.band δ

omit [TransferTheory] [FilterTheory] in
lemma leg (i) : f.bench.EqOn (band (travel f i g x)) (f.c.der P i (band (g x))) := by
  intro z hz
  have move : band (fun y => wave f i x y.2.2 • g x y) z =
      wave f i x z • band (g x) z := by
    unfold Road.band
    change _ • fourierCoeffZ (fun _ => wave f i x z • _) _ = _
    rw [fourierCoeffZ_smul, smul_comm]
  unfold travel
  rw [Road.band_add]; beta_reduce
  rw [move, ((u.voice a).wheels.differentiated (h.b.stage _) w i).2 _ d hz]
  simp only [Chance.der, wave, plus, Pi.add_apply, KC.ofK_add, mul_add, add_smul, add_assoc]

lemma timetable : f.bench.EqOn (band (train f g x)) (f.c.pack P (band (g x))) := by
  intro z hz
  have L (l : Bare.Jet →ₗ[KC] KM) :
      l (band (train f g x) z) = band (fun y => l (train f g x y)) z :=
    (congrFun (Road.band_linear l _) z).symm
  refine Prod.ext (L (LinearMap.fst ..)) (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · let p : Bare.Jet →ₗ[KC] KM := ⟨⟨fun m => m.2.1 i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact (L p).trans (u.leg h w a d i hz)
  · let p : Bare.Jet →ₗ[KC] KM := ⟨⟨fun m => m.2.2 i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact (L p).trans (((u.ride h w j).leg h w a d i hz).trans
      (f.c.der_congr (Filter.mem_of_superset
        (show NearZ z (f.road.hood .glow z) from Road.Stage.hood_near)
        (fun _ q => u.leg h w a d j ((h.b.stage _).closed _ hz q))) rfl i))

end Spark

/-! ## Detuning fields from the provisional run; budget -/

abbrev low (f : Gateway) := -(4 * f.c.f)
abbrev midPrice (f : Gateway) := charge f.c + f.c.f
abbrev high (f : Gateway) := (f.c.f * f.c.m.v 221) / 2

lemma positive : 0 ≤ high f := by xpay B []

section
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [FourierTheory]
    (h : Studio f)
include h

lemma ordinary_jet {m} (w : m ≤ f.c.wall) {g : Cyl → KM}
    (v : f.Detunes m g) (p : ∀ z ∈ f.onBench, Price ((f.c.f * f.c.m.v 221)) (g z)) :
    Array f m (high f) (fun _ => f.c.jet g) := by
  have t := v.jet h.b w
  refine ⟨fun _ => t, t.lift.comp (.snd .id) (fun _ z => z.2),
    fun _ _ _ => .const _, ?_⟩
  intro x a z b
  have base : Array f m ((f.c.f * f.c.m.v 221)) (fun _ => g) :=
    ⟨fun _ => v, v.lift.comp (.snd .id) (fun _ q => q.2),
      fun _ _ _ => .const _, fun _ _ q => p _ q⟩
  exact Price.pair ((p z b).mono (by xpay B [])) (Price.pair
    (fun i => ((base.dx h w i).price a b).mono (by xpay B []))
    (fun i j => (((base.dx h w j).dx h w i).price a b).mono (by xpay B [])))

end

/-! ## Vertex with one probe input -/

section
open Finset

def marks (f : Gateway) {n : ℕ} (j : Fin n) (i : Fin n) :=
  if i = j then low f else high f

lemma marks_bound {n} (j : Fin n) (a : 2 ≤ n) :
    low f + high f ≤ ∑ i, marks f j i := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact a)
  rw [← add_sum_erase _ _ (mem_univ j)]
  obtain ⟨i, t⟩ := exists_ne j
  exact add_le_add (by simp [marks]) (le_trans (show high f ≤ marks f j i by simp [marks, t])
    (single_le_sum (fun _ m => by rw [marks, ite_eq_right (mem_erase.mp m).1]; exact positive)
      (mem_erase.mpr ⟨t, mem_univ i⟩)))

lemma count {p} {x : Bare.Jet} (h : Price p x) : Bare.Count f.c.flagFee p x where
  zero := h.fst
  one := h.snd.fst.mono (sub_le_self _ (by xpay B []))
  two := h.snd.snd.mono (sub_le_self _ (by xpay B []))

variable {Λ : KC} (r : f.c.Rock) (b : f.Benched) (t : Price 0 Λ)
    [ArcTheory] [Bare.Theory]
    {n} (a : 2 ≤ n) (j : Fin n)
include r b t a

lemma pay_vertex {p} (hp : p ∈ f.bench) {y : Fin n → Bare.Jet}
    (u : ∀ i, Price (marks f j i) (y i)) :
    Price (midPrice f) (f.c.vertex Λ p y) := by

  have g := r.ground (b.rock hp) (t.mono (by xpay B []))
  refine (Bare.vertex_price g (fun i => count (u i))).mono ?_
  rw [mul_zero, sub_zero]
  refine le_trans ?_ (sub_le_sub (marks_bound (f := f) j a) le_rfl)
  xpay B []

lemma spark_vertex [TransferTheory] [FilterTheory] [FourierTheory]
    {m : Fin n → ℕ} {y : Fin n → Pairing f → Cyl → Bare.Jet}
    (w : ∑ i, m i ≤ f.c.wall)
    (u : ∀ i, Array f (m i) (marks f j i) (y i))
    (s : Core f (y j)) :
    Spark f (∑ i, m i) (midPrice f) (fun x => f.c.voice Λ (fun i => y i x)) where
  voice d := Gateway.voice r b Λ (fun i => (u i).voice d) w
  lift := (r.lift_vertex (n := n) Λ).comp (f := fun x : Pairing f × Cyl => (x.2.2.2, fun i => y i x.1 x.2))
    (.pair (.snd (.snd (.snd .id))) (LiftsOn.pi fun i => (u i).lift))
    (fun _ z => ⟨b.rock z.2, trivial⟩)
  arc {i l} e z hz := Bare.vertex_arc (h := fun t j => y j (i, l t) z)
    (.const Λ) (.const (f.c.volume z.2.2)) (.const (f.c.spot z.2.2)) (.const _)
    (fun i => (u i).arc e hz)
  price {x} d z hz := pay_vertex r b t a j (p := z.2.2) (y := fun i => y i x z) hz (fun i => (u i).price d hz)
  core x d z hz nz := by
    obtain ⟨G, hG⟩ := r.multilinear (n := n) Λ (p := z.2.2) (b.rock hz)
    refine s d hz (fun e => nz ?_)
    change f.c.vertex Λ z.2.2 (fun i => y i x z) = _
    rw [hG]
    exact G.map_coord_zero (m := fun i => y i x z) j e

end

variable {σ : Type} [Finite σ]

section
omit [Request] [Design] [Forecast]

lemma smooth_price {p} {x : KM} (t : Price p x) : Price p (smooth x) := by
  change Price p ((2 : KC)⁻¹ • (x + xᵀ))
  have h : Price 0 (2 : KC)⁻¹ := by dprice (show (0 : ℝ) < 1 by norm_num) []
  exact (h.smul (t.add (fun i j => t j i))).mono (by rw [zero_add])

lemma smooth_symm (x : KM) : (smooth x).IsSymm :=
  Matrix.IsSymm.smul (show (x + xᵀ).IsSymm by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]) _

end

lemma Spark.smooth_field {g : Pairing f → Cyl → KM} {m p} (u : Spark f m p g) :
    Spark f m p (fun x z => smooth (g x z)) where
  voice a := (u.voice a).linear smooth
  lift := u.lift.linear (smooth.restrictScalars K)
  arc e _ z := (u.arc e z).linear (smooth.restrictScalars K)
  price a _ z := smooth_price (u.price a z)
  core _ a _ z m := u.core a z (fun nz => m (by dsimp only; rw [nz, map_zero]))

open Finset

abbrev grade {c' : Chance} (d : Index c' σ) := payload d - 1

abbrev bill (f : Gateway) (Λ : KC) (g : Index f.c σ → Pairing f → Cyl → Bare.Jet) d x :=
  force f.c Λ (fun i => g i x) d

lemma spark_bill [ArcTheory] [Bare.Theory] [TransferTheory] [FilterTheory] [FourierTheory]
    {Λ : KC} (r : f.c.Rock) (b : f.Benched) (t : Price 0 Λ)
    {d : Index f.c σ} (p : Probe d) (w : payload d ≤ f.c.wall)
    {g : Index f.c σ → Pairing f → Cyl → Bare.Jet}
    (det : ∀ i : Index f.c σ, i.size < d.size → Det i → i ≠ 0 →
      Array f (payload i) (high f) (g i))
    (probe : ∀ i : Index f.c σ, i.size < d.size → Probe i →
      Spark f (grade i) (low f) (g i)) :
    Spark f (grade d) (midPrice f) (bill f Λ g d) := by
  unfold bill force
  refine Spark.smooth_field (Spark.sum b (fun n hn => Spark.sum b (fun u hu => ?_)))
  have a := (mem_Icc.mp hn).1
  obtain ⟨j, h⟩ := cast p a hu
  have v := probe (u j) (h.small j) h.probe
  let m i := if i = j then grade (u j) else payload (u i)
  have cost : ∑ i, m i = grade d := by
    rw [grade, ← h.load, ← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun i => payload (u i)) (mem_univ j)]

    simp only [m, ite_eq_left]
    rw [sum_congr rfl (fun i hi => ite_eq_right (mem_erase.mp hi).1)]
    have := load_pos (h.nz j)
    unfold grade; omega
  rw [← cost]
  refine spark_vertex r b t a j (y := fun i => g (u i))
    (le_trans cost.le ((Nat.sub_le ..).trans w)) (fun i => ?_) v.core
  by_cases e : i = j
  · subst i; simpa [marks, m] using v.toArray
  · simpa [marks, m, e] using det _ (h.small i) (h.det i e) (h.nz i)

/-! ## Recursive construction, modulo single-row inversion -/

structure Return (Λ : K) (d : Index f.c σ) (s y : Pairing f → Cyl → KM)
    (b : Pairing f → Cloth) (r : Pairing f → KC) : Prop where
  spark : Spark f (grade d) (-f.c.f) y
  ohmic : Ohmic (f := f) Λ d r
  mixed {x} : x ∈ domain f →
    Mixed f Λ (carrier f x.1 x.2) (payload d) (y x) (s x)
  base {x} : x ∈ domain f → ∀ z, b x z ≠ 0 → halo f x.1 z.1
  input {x} : x ∈ domain f → f.bench.EqOn (f.road.band 0 (s x)) (b x ∘ Prod.snd)
  output {x} : x ∈ domain f → f.bench.EqOn (f.road.band 0 (y x))
    (f.castNet x.1 Λ x.2 true false (b x, bit d) ∘ Prod.snd)
  ring {x} : x ∈ domain f →
    r x = f.ring x.1 Λ x.2 true (b x, bit d)

def Solvent (f : Gateway) (σ' : Type) [Finite σ'] (Λ : K) : Prop :=
  ∀ d : Index f.c σ', payload d ≤ f.c.wall → ∀ s,
    Spark f (grade d) (midPrice f) s → (∀ x z, (s x z).IsSymm) →
      ∃ y b r, Return Λ d s y b r

variable [ArcTheory] [FourierTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    {Λ : K}

abbrev Row (f : Gateway) := (Pairing f → Cyl → Bare.Jet) × (Pairing f → KC)

structure Offer (Λ : K) (d : Index f.c σ) (s : Pairing f → Cyl → KM) (q : Row f) : Prop where
  spark : Spark f (grade d) (low f) q.1
  ohmic : Ohmic (f := f) Λ d q.2
  atom {x} : x ∈ domain f → ∃ y b,
    Atom f Λ x.1 x.2 (payload d) (bit d) (s x) y (q.1 x) b (q.2 x)

lemma Return.offer {d : Index f.c σ} {s y b r} (v : Return Λ d s y b r)
    (h : Studio f) (w : payload d ≤ f.c.wall) :
    ∃ q, Offer Λ d s q := by
  have w' := (Nat.sub_le _ 1).trans w
  have sp : Spark f (grade d) (low f) (train f y) :=
    (v.spark.rail h w').mono (by xpay B [])
  exact ⟨(train f y, r), sp, v.ohmic, fun a => ⟨_, _, w, v.spark.small h a,
    ⟨_, fun _ z => v.spark.price a z⟩, v.spark.voice a, sp.voice a, sp.small h a,
    fun _ e => v.spark.timetable h w' a e.ticket,
    v.mixed a, v.base a, v.input a, v.output a, v.ring a⟩⟩

lemma construct [Bare.Theory] {s : Sheet f σ} {N a q}
    (plant : Planted k)
    (run : s.Ready N Λ q a)
    (solvent : Solvent f σ Λ) : ∃ R, Certificate Λ s N R := by
  classical
  have h : Studio f := ⟨plant, run.prepped.benched⟩
  let due (g : Index f.c σ → Row f) := bill f Λ (fun i => (g i).1)
  have stages (n : ℕ) (w : n ≤ N) :
      ∃ g : Index f.c σ → Row f,
        (∀ d, Det d → (g d).1 = fun _ => score s d) ∧
        (∀ d : Index f.c σ, d.size ≤ n → Probe d → Offer Λ d (due g d) (g d)) := by
    induction n with
    | zero =>
      exact ⟨fun d => (fun _ => score s d, 0), fun _ _ => rfl, fun _ sz p =>
        (not_lt_of_ge sz (MI.size_pos.mpr (nz p))).elim⟩
    | succ n ih =>
      obtain ⟨g, d0, o⟩ := ih (Nat.le_of_succ_le w)
      have step (d : Index f.c σ) : ∃ t,
          ((d.size ≤ n ∨ ¬Probe d) → t = g d) ∧
          (d.size ≤ n + 1 → Probe d → Offer Λ d (due g d) t) := by
        by_cases new : d.size = n + 1 ∧ Probe d
        · obtain ⟨sz, p⟩ := new
          have small (i : Index f.c σ) (lt : i.size < d.size) : i.size ≤ n := by omega
          have m := (run.row (d := d) (sz.le.trans w)).wall
          have u : Spark f (grade d) (midPrice f) (due g d) := by

            refine spark_bill run.prepped.usable.rig.rock h.b run.prepped.price p m ?_
              (fun i lt pi => (o i (small i lt) pi).spark)
            intro i lt e ne
            rw [d0 _ e]
            have v := run.row (lt.le.trans (sz.le.trans w))
            exact ordinary_jet h v.wall (v.detunes e) (v.pay.M ne)
          obtain ⟨_, _, _, v⟩ := solvent d m _ u (fun _ _ => smooth_symm _)
          obtain ⟨t, give⟩ := v.offer h m
          exact ⟨t, fun imp => (imp.elim (by omega) (fun z => (z p).elim)), fun _ _ => give⟩
        · exact ⟨_, fun _ => rfl, fun sz p =>
            o d (Nat.lt_succ_iff.mp (lt_of_le_of_ne sz (fun z => new ⟨z, p⟩))) p⟩
      choose G eq oe using step
      refine ⟨G, fun d e => by rw [eq d (.inr (fun p => nondet p e)), d0 _ e], ?_⟩
      intro d sz p
      have a : due G d = due g d :=
        funext fun _ => funext fun _ => force_congr p (fun i lt _ => by dsimp only; rw [eq i (.inl (by omega))])
      rw [a]
      exact oe d sz p
  obtain ⟨g, d0, o⟩ := stages N le_rfl
  exact ⟨fun d => (g d).2, run.cap_pos, fun sz p => (o _ sz p).ohmic, fun {i l} a =>
    ⟨fun d => (g d).1 (i, l), fun _ e _ _ => by rw [d0 _ e],
      fun sz p => (o _ sz p).atom (x := (i, l)) a⟩⟩

end Osc

end
/-! ## Trial row inversion -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

namespace Osc

open J Wave Fees Trackback ED
open Function

structure Almanac (f : Gateway) : Prop where
  deck {p : Pair} : Price (0.01 * f.c.ω) p.1 →
    ∀ {y}, f.c.DeckY y → ∀ δ, Turn (f.road.space δ (p + (0, y)) - f.road.space δ p)
  sum {G : Pairing f × Cyl → f.register.Label → KM} {U} :
    LiftsOn (uncurry G) (U ×ˢ {δ | f.road.Tickets δ}) →
    (∀ x ∈ U, HasFiniteSupport (G x)) →
    (∀ x ∈ U, ∀ δ, G x δ ≠ 0 → f.road.Tickets δ) →
    LiftsOn (fun a => ∑ᶠ δ, G a δ) U

variable {f : Gateway}

local notation "k" => f.toKiosk
local notation "c" => f.c
local notation "B" => f.c.y.pos
local notation "ω" => f.c.ω
local notation "L" => f.register.Label
local notation "Tickets" => f.road.Tickets
abbrev area (f : Gateway) := domain f ×ˢ {δ | f.road.Tickets δ}

variable (f)

structure Part (n : ℕ) (p : ℝ) (i : f.Stop) (δ : L) (g : Lane) : Prop where
  lane : f.road.LaneAt n δ .glow g
  steady : ED.Steady g
  spot {z} : g z ≠ 0 → spot f i z.2.1
  earn : Earn p g
  det : g ≠ 0 → f.Det δ

abbrev Cast := Pairing f → L → Lane

structure Program (n : ℕ) (p : ℝ) (g : Cast f) : Prop where
  part {x δ} : x ∈ domain f → Tickets δ → Part f n p x.1 δ (g x δ)
  lift : LiftsOn (uncurry (uncurry g)) (area f ×ˢ Set.univ)
  arc {i l} : Sweep f i l → ∀ δ, Tickets δ → ∀ z, Arc (fun t => g (i, l t) δ z)

variable {f}

lemma bench_iff {z z' : Place} (e : z.2 = z'.2) : z ∈ f.bench ↔ z' ∈ f.bench := by
  simp [Gateway.bench, e]

lemma bench_y (z : Place) (y : K) : z + (0, 0, y) ∈ f.bench ↔ z ∈ f.bench := by
  simp [Gateway.bench]

lemma Almanac.phase (a : Almanac f) {z : Cyl} (b : z ∈ f.onBench) {y}
    (d : f.c.DeckY y) (δ) :
    KC.phase (f.road.arg δ (z + (0, 0, 0, 0, y))) = KC.phase (f.road.arg δ z) := by
  suffices Turn (f.road.arg δ (z + (0, 0, 0, 0, y)) - f.road.arg δ z) by
    have e := IntK.wave_eq_one this
    rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'), KC.phase_sub,
      div_eq_one_iff_eq (KC.phase_ne_zero _)] at e
    exact e
  simp only [Road.arg_def, Prod.fst_add, Prod.snd_add, add_zero, add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub]
  exact a.deck (b.1.price.mono (by xpay B [])) d δ

variable {n : ℕ} {p : ℝ} {i : f.Stop} {δ : f.register.Label} {x : Pairing f}

lemma Part.same {g} (u : Part f n p i δ g) {z z' : Place} (e : z.2 = z'.2) : g z = g z' :=
  (u.steady _ z'.1 _).trans (congrArg _ (Prod.ext rfl e))

omit [Request] [Design] [Forecast] [Zoom] in
lemma slice {A R D S V T : Type} [Reps A R] [Reps D S] [Reps V T] {U : Set A} {W : Set D}
    {g : A → D → V} (h : LiftsOn (uncurry g) (U ×ˢ W)) {x} (m : x ∈ U) :
    LiftsOn (g x) W := h.comp (.pair (.const x) .id) (fun _ w => ⟨m, w⟩)

/-! ## Synthesis -/

abbrev field (g : Cast f) (x) := f.road.play (g x)

namespace Program
variable (b : f.Benched) (w : n ≤ f.c.wall) {g : Cast f} (u : Program f n p g)

include u

lemma bands (m : x ∈ domain f) : f.road.Bands f.bench .glow n (g x) :=
  ⟨fun _ _ d _ nz => (u.part m d).lane.live nz, fun _ h _ d => (u.part m d).lane.hol h.1⟩

open Classical in
def paid (g : Cast f) (x : Pairing f × Cyl) (δ : L) :=
  if Tickets δ then f.road.stage δ (g x.1 δ) x.2 else 0

include b w

lemma paid_support (m : x ∈ domain f) {z} (h : z ∈ f.onBench) :
    support (paid g (x, z)) ⊆ ↑(f.road.roll z.2.2) := by
  intro δ nz
  rw [mem_support, paid] at nz
  split at nz
  · rename_i d
    exact (b.chamber h).mem_of ((u.bands m).plays d h (fun a => nz (by simp [Road.stage_def, a]))) w
  exact (nz rfl).elim

lemma paid_field (m : x ∈ domain f) {z} (h : z ∈ f.onBench) :
    field g x z = ∑ᶠ δ, paid g (x, z) δ := by
  rw [finsum_eq_sum_of_support_subset _ (u.paid_support b w m h)]
  exact Finset.sum_congr rfl (fun _ e => (ite_eq_left ((b.chamber h).tickets e)).symm)

lemma lift_field (a : Almanac f) :
    LiftsOn (uncurry (field g)) (domain f ×ˢ f.onBench) := by
  refine (a.sum (G := paid g) ?_ (fun _ h =>
    (Finset.finite_toSet _).subset (u.paid_support b w h.1 h.2))
    (fun _ h _ nz => (b.chamber h.2).tickets (u.paid_support b w h.1 h.2 nz))).congr
    (fun _ h => (u.paid_field b w h.1 h.2).symm)
  exact (((LiftsOn.id.snd.pair (.snd (.fst .id))).post b.arg).phase.smul
    (u.lift.comp ((LiftsOn.id.fst.fst.pair (.snd .id)).pair LiftsOn.id.fst.snd.snd.snd)
      (fun _ h => ⟨⟨h.1.1, h.2⟩, trivial⟩))).congr (fun _ h => (ite_eq_left h.2).symm)

variable [FourierTheory]

lemma band (m : x ∈ domain f) (d : Tickets δ) :
    f.bench.EqOn (f.road.band δ (field g x)) (g x δ) :=
  ((u.bands m).synth (b.stage _) w (fun _ _ => rfl)).2 _ d

omit [FourierTheory] in
lemma deck (a : Almanac f) (m : x ∈ domain f) {z y} (h : z ∈ f.onBench) (r : f.c.DeckY y) :
    field g x (z + (0, 0, 0, 0, y)) = field g x z := by
    rw [u.paid_field b w m h, u.paid_field b w m (z := z + (0, 0, 0, 0, y)) ((bench_y _ y).mpr h)]
    apply finsum_congr; intro δ
    unfold paid
    split
    · rename_i d
      rw [Road.stage_def, Road.stage_def, a.phase h r, Prod.snd_add, Prod.snd_add,
        (u.part m d).lane.period (q := 0) Round.zero r]
    · rfl

lemma voice (a : Almanac f) (m : x ∈ domain f) : f.Detunes n (field g x) where
  wheels := ((u.bands m).synth (b.stage _) w (fun _ _ => rfl)).1
  lift := slice (u.lift_field b w a) m
  deck := u.deck b w a m
  solo _ :=
    { det := fun d h nz => (u.part m d).det (fun v => nz (by rw [u.band b w m d h, v]; rfl))
      still := fun d h e => by
        rw [u.band b w m d h, u.band b w m d ((bench_iff e).mp h), (u.part m d).same e] }

lemma spark (a : Almanac f) : Spark f n p (field g) where
  voice m := u.voice b w a m
  lift := u.lift_field b w a
  arc e _ h := Arc.sum (fun _ d => (Arc.const _).smul' (u.arc e _ ((b.chamber h).tickets d) _))
  price m _ h := (u.voice b w a m).wheels.price (b.stage _) w h
    (fun _ d => by
      have t := (b.chamber h).tickets d
      rw [u.band b w m t h]
      exact (u.part m t).earn _)
  core _ m _ h nz := by
    obtain ⟨_, d, r⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    exact (u.part m ((b.chamber h).tickets d)).spot (fun v => r (by simp [Road.stage_def, v]))

end Program

/-! ## Decomposition -/

open Classical in
def isolate (s : Pairing f → Cyl → KM) : Cast f :=
  fun x δ z => if z ∈ f.bench then f.road.band δ (s x) z else 0

variable {s : Pairing f → Cyl → KM} {z : Place}

lemma isolates : f.bench.EqOn (f.road.band δ (s x)) (isolate s x δ) :=
  fun _ h => (ite_eq_left h).symm

lemma present (nz : isolate s x δ z ≠ 0) :
    z ∈ f.bench ∧ f.road.band δ (s x) z ≠ 0 := by
  unfold isolate at nz
  split at nz
  · exact ⟨by assumption, nz⟩
  exact (nz rfl).elim

lemma isolate_symm (sym : ∀ x z, (s x z).IsSymm) : (isolate s x δ z).IsSymm := by
  unfold isolate
  split
  · exact (congrFun (Road.band_linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap (s x)
      (R := f.road) (ℓ := δ)) z).symm.trans
      (congrArg (fun g => f.road.band δ g z) (funext (sym x)))
  · exact Matrix.isSymm_zero

namespace Spark

variable (b : Studio f) (a : Almanac f) (w : n ≤ f.c.wall)
  (u : Spark f n p s)
include u

section
variable (m : x ∈ domain f)
include m

lemma base (nz : isolate s x δ z ≠ 0) : spot f x.1 z.2.1 := by
  obtain ⟨h, d⟩ := present nz
  by_contra v
  have t : f.road.wheel (s x) z = fun _ => 0 :=
    funext (fun _ => not_ne_iff.mp (mt (u.core m h) v))
  exact d (by rw [Road.band_sound, t, Road.sound, Road.chime, fourierCoeffZ_zero, smul_zero])

include a in
lemma y {y} (d : f.c.DeckY y) :
    isolate s x δ (z + (0, 0, y)) = isolate s x δ z := by
  unfold isolate
  by_cases h : z ∈ f.bench
  · rw [ite_eq_left h, ite_eq_left ((bench_y _ _).mpr h)]
    rw [Road.band_sound, Road.band_sound, Road.sound, Road.sound]
    have e : f.road.wheel (s x) (z + (0, 0, y)) = f.road.wheel (s x) z := by
      funext t
      unfold Road.wheel
      convert (u.voice m).deck (z := f.road.spin (origin z) t) h d using 2
      ext <;> simp [Road.spin, origin]
    have o : origin (z + (0, 0, y)) = origin z + (0, 0, 0, 0, y) := by ext <;> simp [origin]
    rw [e, o, Road.tuning, Road.tuning, KC.phase_neg, KC.phase_neg, a.phase (z := origin z) h d]
  · rw [ite_eq_right h, ite_eq_right (mt (bench_y _ _).mp h)]

variable (t : f.road.Tickets δ)
include t

lemma steady {z' : Place} (e : z.2 = z'.2) : isolate s x δ z = isolate s x δ z' := by
  unfold isolate
  by_cases h : z ∈ f.bench
  · rw [ite_eq_left h, ite_eq_left ((bench_iff e).mp h), (u.voice m).still t h e]
  rw [ite_eq_right h, ite_eq_right (mt (bench_iff e).mpr h)]

include b in
lemma holo : Hol (isolate s x δ) (f.road.hood .glow z) :=
  b.global_hood (fun _ nz => b.core_halo (b.nucleus.mpr (u.base m nz)))
    (fun z h =>
      let e := to_bench b.toPlanted (p := z) h
      ((u.voice m).wheels.hol _ e _ t).congr (fun _ y =>
        isolates ((b.b.stage _).closed _ e y))) z

include b w a
lemma part [FourierTheory] : Part f n p x.1 δ (isolate s x δ) where
  lane :=
    { bed := fun nz => (present nz).1.1
      live := fun nz =>
        let ⟨h, e⟩ := present nz
        ((u.voice m).wheels.bands (b.b.chamber h).toKeyed w).plays t h e
      hol := fun _ => u.holo b m t
      period := fun _ d _ => (u.steady m t (by simp)).trans (u.y a m d) }
  steady _ _ _ := u.steady m t rfl
  spot := u.base m
  earn z := by
    unfold isolate
    split
    · rename_i h
      exact (u.voice m).wheels.band_price h (fun _ _ => u.price m h)
    · exact .zero
  det nz := by
    obtain ⟨_, e⟩ := Function.ne_iff.mp nz
    exact (u.voice m).det t (present e).1 (present e).2

end

include b
variable [FourierTheory]

lemma decomposition_arc {l} (e : Sweep f i l) (δ z) :
    Arc (fun t => isolate s (i, l t) δ z) := by
  unfold isolate
  by_cases h : z ∈ f.bench
  · simp only [ite_eq_left h, Road.band_sound, Road.sound, Road.chime]
    have hum t (a : t ∈ delta) := (u.voice (e.trial a)).wheels.hums _ h
    exact (Arc.const _).smul'
      ((arc_iff_fourierCoeffZ (fun t a => (hum t a).lifts)
        (fun t a => (hum t a).period)).mp (fun _ => u.arc e h) _ ((b.b.chamber h).pair_int _))
  simp only [ite_eq_right h]; exact .const _

include w a
lemma decompose : Program f n p (isolate s) where
  part m t := u.part b a w m t
  arc e δ _ z := u.decomposition_arc b e δ z
  lift := by
    have t : LiftsOn (fun y : (Pairing f × L) × Place => y.2.2.1 - f.xSlot y.1.1.1)
        (area f ×ˢ Set.univ) :=
      LiftsOn.id.snd.snd.fst.sub (LiftsOn.id.fst.fst.fst.post b.good.choose_spec.lift_x)
    refine LiftsOn.glue₂ (DetectOn.high t f.c.haloWidth) (DetectOn.not_price t f.c.glowWidth)
      (fun _ _ => or_iff_not_imp_right.mpr
        (fun d => (not_not.mp d).high (by xpay B [b.fee_bounds]))) ?_
      ((LiftsOn.const 0).congr (fun _ h =>
        (not_ne_iff.mp (mt (u.base h.1.1.1) h.2)).symm))
    refine (b.b.lift_band (v := fun y => s y.1.1) LiftsOn.id.fst.snd LiftsOn.id.snd ?_).congr
      (fun _ h => isolates (to_bench b.toPlanted h.2.price))
    exact u.lift.comp
      (LiftsOn.id.fst.fst.fst.pair
        (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.pair LiftsOn.id.fst.snd)))
      (fun _ h => ⟨h.1.1.1.1, to_bench b.toPlanted h.1.2.price⟩)

end Spark

/-! ## Noncentral solve -/

structure Post (n : ℕ) (q : ℝ) (v : Pairing f → Lane) : Prop where
  part {x : Pairing f} : x ∈ domain f → Part f n q x.1 0 (v x)
  lift : LiftsOn (uncurry v) (domain f ×ˢ Set.univ)
  arc {i : f.Stop} {l} : Sweep f i l → ∀ z, Arc (fun t => v (i, l t) z)

abbrev needed (f : Gateway) (δ : f.register.Label) :=
  δ.D ≠ 0 ∧ δ.E = 0 ∧ δ.G = 0

lemma need (d : f.Det δ) (e : δ ≠ 0) : needed f δ :=
  ⟨fun r => e (Register.Label.ext r d.e d.g), d.e, d.g⟩

abbrev replay (m : Mixer) (x : Pairing f) (δ : L) :=
  m.h f (f.sound x.1 x.2) δ

open Classical in
def patch (m : Mixer) (v : Pairing f → Lane) (g : Cast f) : Cast f :=
  fun x δ => if δ = 0 then v x else if needed f δ then replay m x δ (g x δ) else 0

namespace Part

lemma zero : Part f n p i δ 0 where
  lane := ⟨fun nz => (nz rfl).elim, fun nz => (nz rfl).elim,
    fun _ => .const _, fun _ _ _ => rfl⟩
  steady _ _ _ := rfl
  spot nz := (nz rfl).elim
  earn _ := .zero
  det t := (t rfl).elim

variable {g : Lane}

lemma here (u : Part f n p i δ g) (h : Studio f) (e : g z ≠ 0) :
    halo f i z.2.1 :=
  h.core_halo (h.nucleus.mpr (u.spot e))

lemma wall (h : Studio f) (w : n ≤ f.c.wall) (u : Part f n p i δ g) :
    Part f f.c.wall p i δ g :=
  { u with
    lane := { u.lane with
      live := fun nz =>
        (u.lane.live nz).mono (h.b.chamber (to_bench h.toPlanted (u.here h nz))).braid le_rfl w } }

variable [ArcTheory] [TransferTheory] [FilterTheory]
  (h : Studio f) (w : n ≤ f.c.wall) (a : x ∈ domain f)
  (d : needed f δ) (u : Part f n p x.1 δ g)
include h w a d u

lemma input (t : f.pay.Allowed n δ) :
    MiraInput f x.1 (f.sound x.1 x.2) n δ p g :=
  ⟨h.mira a, w, t, d.1, d.2.1, d.2.2, u.lane, u.spot, u.earn⟩

lemma input_wall (t : Tickets δ) :
    MiraInput f x.1 (f.sound x.1 x.2) f.c.wall δ p g :=
  (u.wall h w).input h le_rfl a d t

lemma replayed {m : Mixer} {Λ q} (r : m.Ready f Λ) (le : q ≤ p) :
    Part f n q x.1 δ (replay m x δ g) := by
  by_cases e : g = 0
  · unfold replay Mixer.h
    rw [e, map_zero]
    exact zero
  obtain ⟨_, nz⟩ := Function.ne_iff.mp e
  have y := r.shone (u.input h w a d (u.lane.live nz).toAllowed)
  exact ⟨y.shape.lane, y.steady u.steady, y.shape.spot,
    fun z => (y.shape.earn z).mono le, fun _ => u.det e⟩

end Part

variable {g : Cast f}

namespace Program
variable [ArcTheory] [TransferTheory] [FilterTheory]
  (h : Studio f) (w : n ≤ f.c.wall)
  {m : Mixer} {Λ} (r : m.Ready f Λ)
  {v : Pairing f → Lane} {q} (y : Post n q v)
  (u : Program f n p g)
include h w r y u

lemma patched (le : q ≤ p) : Program f n q (patch m v g) where
  part {x δ} a t := by
    unfold patch
    split
    · rename_i e; subst δ; exact y.part a
    split
    · rename_i d; exact (u.part a t).replayed h w a d r le
    · exact .zero
  arc {i l} e δ t z := by
    by_cases eq : δ = 0
    · simp only [patch, ite_eq_left eq]
      exact y.arc e z
    simp only [patch, ite_eq_right eq]
    by_cases d : needed f δ
    · simp only [ite_eq_left d]
      unfold replay
      refine r.arc (i := i) (n := f.c.wall) (ℓ := δ) (p := p)
        (A := fun t => f.sound i (l t)) (b := fun t => g (i, l t) δ)
        (fun _ a => (u.part (e.trial a) t).input_wall h w (e.trial a) d t)
        (Planted.sound_arc _ e.arc) (u.arc e _ t) z
    simp only [ite_eq_right d]
    exact .const _
  lift := by
    let : DiscreteZ L :=
      (inferInstance : DiscreteZ (Word f.register.Leaf × Word f.register.Carrier × Word f.register.Glider))
    refine (LiftsOn.id.fst.snd.eq (.const 0)).split
      ((y.lift.comp (LiftsOn.id.fst.fst.pair (.snd .id))
        (fun _ a => ⟨a.1.1.1, trivial⟩)).congr (fun _ a => by simp [uncurry, patch, a.2])) ?_
    refine (LiftsOn.split (P := fun z : (Pairing f × L) × Place => needed f z.1.2)
      ((LiftsOn.id.fst.snd.labelD.ne (.const _)).and
        ((LiftsOn.id.fst.snd.labelE.eq (.const _)).and (LiftsOn.id.fst.snd.labelG.eq (.const _)))) ?_
      ((LiftsOn.const 0).congr (fun _ a => by simp [uncurry, patch, a.1.2, a.2])))

    have lt := r.family (i := fun z : Pairing f × L => z.1.1) (A := fun z => f.sound z.1.1 z.1.2)
      (ℓ := Prod.snd) (b := uncurry g) (U := {z ∈ area f | needed f z.2})
      (fun z a => (u.part a.1.1 a.1.2).input_wall h w a.1.1 a.2 a.1.2)
      ((LiftsOn.id.fst.fst.fst.pair (LiftsOn.id.fst.fst.snd.pair (.snd .id))).post h.lift_sound)
      (.snd .id) (u.lift.mono (fun _ a => ⟨a.1.1, a.2⟩))
    exact (lt.mono (fun _ a => ⟨⟨a.1.1.1, a.2⟩, trivial⟩)).congr
      (fun _ a => by simp [uncurry, patch, a.1.2, replay]; rw [ite_eq_left a.2])

end Program

lemma Program.mixed [ArcTheory] [TransferTheory] [FilterTheory] [FourierTheory]
    (h : Studio f) (w : n ≤ f.c.wall)
    {m : Mixer} {Λ} (r : m.Ready f Λ)
    (u : Program f n p (isolate s))
    {v q} (y : Program f n q (patch m v (isolate s)))
    (a : x ∈ domain f) (d) :
    Mixed f Λ (carrier f x.1 x.2) d (field (patch m v (isolate s)) x) (s x) := by
  intro δ e ne z b
  have t := need e.det ne
  have M := r.shone ((u.part a e.ticket).input_wall h w a t e.ticket)
  have E : f.bench.EqOn (f.road.band δ (field (patch m v (isolate s)) x))
      (replay m x δ (isolate s x δ)) :=
    (y.band h.b w a e.ticket).trans (fun _ _ => by rw [patch, ite_eq_right ne, ite_eq_left t])
  have near : f.bench ∈ nhdsZ z := Filter.mem_of_superset Road.Stage.hood_near
    ((h.b.stage .glow).closed _ b)
  constructor
  · rw [E b]
    exact M.slice z
  rw [Chance.lin, f.c.pack_congr (Filter.mem_of_superset near E) (by exact Filter.EventuallyEq.refl _ _),
    isolates b]
  exact M.test z

/-! ## Central solve -/

lemma free : Tickets 0 := Payee.Allowed.zero _

lemma dressed (h : Studio f) {v} (d : Draped k i 0 v) (e : Price p v) :
    Part f n p i 0 (v ∘ Prod.snd) := by
  have core : ∀ z : Place, v z.2 ≠ 0 → Price 0 (f.across i z.2.1) :=
    fun _ a => (d.core a).mono (by simp)
  have m := fun z a => h.core_halo (core z a)
  exact
    { lane :=
        { bed := fun a => (to_bench h.toPlanted (m _ a)).1
          live := fun _ => Road.LiveAt.zero
          hol := fun _ => h.global_hood m
            ((h.square_iff (w := .glow) (g := v ∘ Prod.snd) m).mp
              (fun z => (d.hol z.2.1 z.2.2).comp Hol.id.snd (fun _ z => z.2))) _
          period := fun {q _} _ t z => by
            change v (z.2.1 + 0, _) = _; rw [add_zero]; exact d.deck t _ _ }
      steady := fun _ _ _ => rfl
      spot := fun nz => h.nucleus.mp (core _ nz)
      earn := fun _ => e _
      det := fun _ => Foundry.Det.zero }

abbrev towel (g : Cast f) (x : Pairing f) : Cloth := fun z => g x 0 (0, z)

lemma Program.lift_towel (u : Program f n p g) :
    LiftsOn (uncurry (towel g)) (domain f ×ˢ Set.univ) :=
  u.lift.comp ((LiftsOn.id.fst.pair (.const 0)).pair ((LiftsOn.const 0).pair (.snd .id)))
    (fun _ h => ⟨⟨h.1, free⟩, trivial⟩)

lemma Program.draped (u : Program f n p g) (h : Studio f) (a : x ∈ domain f)
    (sym : ∀ z, (g x 0 z).IsSymm) :
    Draped k x.1 0 (towel g x) :=
  let t := u.part a free
  { lift := slice u.lift_towel a
    symm := fun _ => sym _
    core := fun nz => (h.nucleus.mpr (t.spot nz)).mono (by simp)
    deck := fun d b y => by
      simpa only [Prod.mk_add_mk, add_zero] using t.lane.period (q := 0) Round.zero d (0, b, y)
    hol := fun b y =>
      ((h.square_iff (w := .glow) (fun _ => t.here h)).mpr
        (fun z m => t.lane.hol (to_bench h.toPlanted (p := z) m).1) (0, b, y)).comp
        ((Hol.const 0).pair Hol.id) (fun _ z => ⟨mem_disc.mpr (by rw [sub_self]; exact .zero), z⟩) }

variable {σ : Type}

def panel (Λ : K) (g : Cast f) (d : Index f.c σ) (x : Pairing f) : Lane :=
  f.castNet x.1 Λ x.2 true false (towel g x, bit d) ∘ Prod.snd

def tick (Λ : K) (g : Cast f) (d : Index f.c σ) (x : Pairing f) :=
  f.ring x.1 Λ x.2 true (towel g x, bit d)

lemma price_bit (d : Index f.c σ) : Price 0 (bit d) := by
  unfold bit; split
  · exact .one
  · exact .zero

variable {Λ : K}

lemma lift_panel {v : Pairing f → Cloth}
    (h : LiftsOn (fun z => v z.1 z.2) (domain f ×ˢ Set.univ)) :
    LiftsOn (uncurry (fun x => (v x ∘ Prod.snd : Lane))) (domain f ×ˢ Set.univ) :=
  h.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ a => ⟨a.1, trivial⟩)

lemma Program.center (u : Program f n (midPrice f) g) (sym : ∀ x z, (g x 0 z).IsSymm)
    (h : Studio f) (G : Arsenal k Λ) (d : Index f.c σ) :
    Post n (-f.c.f) (panel Λ g d) ∧ Ohmic (f := f) Λ d (tick Λ g d) := by
  have dress := fun x a => u.draped h a (sym x)
  have pay (x) (a : x ∈ domain f) : Price (midPrice f) (towel g x) :=
    fun _ => (u.part a free).earn _
  have price0 := fun x a => (pay x a).mono (show 0 ≤ _ by xpay B [])
  have slot := fun x (a : x ∈ domain f) => G.trial (i := x.1) (l := x.2) a
  obtain ⟨lc, lr, -⟩ :=
    G.lift slot false dress (fun _ _ => by simp) (.fst .id) (.snd .id) u.lift_towel (.const (bit d))
  have arc := fun i l (e : Sweep f i l) => G.arc (l := l) (b := fun t => towel g (i, l t))
    (a := fun _ => bit d) (fun _ t => e.trial t) (fun _ t => dress _ (e.trial t))
    (fun _ t => ⟨price0 _ (e.trial t), price_bit d⟩) e.arc (fun _ => u.arc e _ free _) (.const _)
  have reply := fun x a b => G.reply (slot x a) false (a := b) (dress _ a) (by simp)
  have fee := fun x a => (reply x a _).price (price0 x a) (price_bit d)

  unfold panel tick
  refine ⟨⟨fun a => dressed h (reply _ a _).draped ((fee _ a).1.mono (by xpay B [])),
    lift_panel lc,
    fun e z => (arc _ _ e).1 z.2⟩,
    lr, fun {i l} t e => (arc i l ⟨fun a => t _ a, e⟩).2.1,
    fun {i l} a => (fee (i, l) a).2.mono (by xpay B []), ?_⟩
  intro i l a
  rw [← (G.held (slot (i, l) a)).scalar, ← smul_eq_mul, ← map_smul, ← map_sub]
  simpa using ((reply (i, l) a 0).price (pay _ a) .zero).2.mono
    (show charge c ≤ _ by xpay B [])

lemma solvent [ArcTheory] [FourierTheory] [TransferTheory] [FilterTheory] [Finite σ]
    (h : Studio f) (a : Almanac f) (G : Arsenal k Λ) {m} (r : Mixer.Ready m f Λ) :
    Solvent f σ Λ := by
  intro d cost s b sym
  have w := (Nat.sub_le _ 1).trans cost
  have u := b.decompose h a w
  obtain ⟨v, o⟩ := u.center (fun _ _ => isolate_symm sym) h G d
  have q := u.patched h w r v (by xpay B [])
  refine ⟨_, towel (isolate s), _, q.spark h.b w a, o,
    fun t => u.mixed h w r q t _,
    fun t _ nz => (u.part t free).here h nz,
    fun t _ e => (isolates e).trans ((u.part t free).same rfl), ?_, fun _ => rfl⟩
  intro x t z e
  rw [q.band h.b w t free e, patch, ite_eq_left rfl]
  rfl

end Osc
end
/-! ## Emission -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open Wave J

variable [Ray.Rule]

structure Supply (r : Foundry) (Λ : K) : Prop where
  setup : Setup r.toKiosk Λ
  load (D) : Guard r.toKiosk D →
    (∀ o : Folio r.toKiosk, o.Vivid → o.Tuned D → Tiny r.toKiosk Λ o) →
    ∃ g e, let f : Gateway := ⟨r, g, e⟩
      ∃ o : Folio r.toKiosk,
        Mounted f Λ o ∧ Complete f Λ (binder f Λ o) ∧ o.Tuned D

variable [ArcTheory] [PlaneTheory] [PocketTheory] [ElemTheory] [ModeTheory]
  [Geo.MeridianTheory] [TransferTheory] [FilterTheory] [FourierTheory]
  [IntegrationTheory] [GenericTheory]
  [ProfileTheory] [EE.Theory] [Cal.ZoomTheory] [Choice] [Ray.EmissionTheory]

lemma surveyed (c : Chance) (v : c.Valid) (h : Prepared c) (Λ : K) (p : Price 0 Λ) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ r : Foundry, r.c = c → r.Good H → r.Commissions → Supply r Λ := by
  obtain ⟨H, one, pick⟩ := Choice.choose c
  refine ⟨H, one, ?_⟩
  rintro r rfl good con
  have u : Planted r.toKiosk := ⟨h, v, _, good⟩
  have a := Price.one.of_le v.regular.a.pos.le v.regular.a_le
  have paid : r.Paid Λ := by
    simpa [Kiosk.Paid, sq] using (a.mul a).mul p
  have setup : Setup r.toKiosk Λ := ⟨u, u.arsenal paid u.seals⟩
  obtain ⟨A, rates, normalize⟩ := Ray.EmissionTheory.normalize _ u.emission_valid
  refine ⟨setup, ?_⟩
  intro D w tiny
  obtain ⟨o, vo, t, capture⟩ := pick _ rfl good u.court _ rates D w
  obtain ⟨e, win⟩ := con _ (u.nails vo)
  have m : Mounted ⟨r, o.needles, e⟩ Λ o := ⟨setup, vo, rfl, paid⟩
  exact ⟨_, _, o, m, ⟨win, ⟨u.emission_valid, m.tested, A, rates, capture, normalize⟩,
    m.certify (tiny _ vo t) m.checks, m.audible⟩, t⟩

variable [Bare.Theory] [ED.Theory]

theorem provide : Track where
  emit c v h Λ p := by
    obtain ⟨H, one, build⟩ := surveyed c v h Λ p
    refine ⟨H, one, ?_⟩
    intro r eq good con
    have u := build r eq good con
    have a := u.setup.toArsenal
    obtain ⟨g, e, o, -, ok, -⟩ := u.load _ a.guard
      (fun _ _ t j => (t j).mono (by xpay r.c.y.pos []))
    refine ⟨g, e, _, ok, ?_⟩
    intro σ fin s cap b run
    obtain ⟨_, m⟩ := ED.Theory.mix run.prepped.usable run.prepped.price
    obtain ⟨_, cert⟩ := Osc.construct u.setup.toPlanted run (Osc.solvent
      ⟨u.setup.toPlanted, run.prepped.benched⟩
      ⟨ok.won.space_deck, ok.won.lift_sumOn⟩ a m)
    obtain ⟨g', e', o', mount, next', t⟩ := u.load _ (cert.guard a) (fun _ => cert.tiny)
    refine ⟨g', e', _, next', ?_⟩
    intro s' b' run' accord
    exact (cert.reload run'.prepped.benched accord).tuned mount run'
      (ED.Theory.sharp run'.prepped.usable run'.prepped.price) t

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Glider.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider
