module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CenterTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall.CenterFlatJet

/-!
# Center solver: packet space and circuit

Internal calculus for qpre's flat short-units problem on punctured space.
Spatial width 1 or relative radius $d^p$, whichever is shorter, with
additional width under rotations in the radiation region. Work with
bundled packets ("wires") so operator identities can be used exactly.
See also the short-scale flat Einstein circuit section below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal use in a single solver; keep a uniform environment through
-- calculations using the same set of APIs.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Filter
open scoped Matrix

local notation "Ix" => Fin 4
local notation "V" => (Fin 4 → K)
local notation "M" => Matrix (Fin 4) (Fin 4) K

section
open scoped Ultra.Auction

open scoped FastAdd

structure Bank where
  p : ℝ
  T : BandSpec
  pos : 0 ≤ p
  small : p ≤ 2
  lo : -21 < T.l - T.r
  hi : T.h - T.r ≤ 0
  room : 21 ≤ T.β
  lower : T.lower = true

@[price_def] def Bank.w (S : Bank) (q : ℝ) := max 0 (S.p + q)

variable [Zoom]

def point (t r : K) (n : KS2) : V := ktx t (r • n.val)

def dir (y : V) := KSph.toSph (ksp y)

/-- Shell exact radius price (so necessarily off axis). -/
@[price_def] def Shell (q : ℝ) (y : V) := ExactPrice q (srad y)

variable {q v : ℝ} {S : Bank} {t r : K} {n : KS2} {y z : V}

lemma srad_eq (x : V) : srad x = krad (ksp x) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]
lemma srad_nn (x : V) : 0 ≤ srad x := srad_eq x ▸ krad_nonneg _
lemma srad_kt (u : K) (x : KV 3) : srad (ktx u x) = krad x := by rw [srad_eq, ksp_ktx]
lemma srad_pt (hr : 0 < r) : srad (point t r n) = r := by
  rw [point, srad_kt, krad_smul, KSph.krad_val, mul_one, abs_of_pos hr]
lemma punct_pt (hr : 0 < r) : point t r n ∈ punctured :=
  show 0 < srad _ from (srad_pt hr).symm ▸ hr
lemma radial_y (x : V) : srad x • (dir x).val = ksp x := by rw [srad_eq]; exact KSph.krad_smul_toSph _
lemma point_y (x : V) : point (x 0) (srad x) (dir x) = x := by rw [point, radial_y, ktx_ksp]

lemma exists_shell (hy : y ∈ punctured) : ∃ q, Shell q y :=
  exists_exact (ne_of_gt hy)

lemma Shell.rad (h : Shell q y) : ExactPrice q (srad y) := h

lemma Shell.ksp (h : Shell q y) : ExactPrice q (ksp y) := exactPrice_krad_iff.mp ((srad_eq y) ▸ h.rad)

lemma Shell.pos (h : Shell q y) : 0 < srad y :=
  lt_of_le_of_ne (srad_nn _) h.rad.ne_zero.symm

lemma Shell.p (h : Shell q y) : y ∈ punctured := h.pos

lemma Shell.near (h : Shell q y) (hz : z ∈ disc q y) : Shell q z := by
  have e : High q (ADS.ksp z - ADS.ksp y) := by rw [← ksp_sub]; exact High.ksp hz
  rw [Shell, srad_eq, exactPrice_krad_iff]
  zprice [h.ksp, e]

lemma kBall_dir (a b : KS2) : a ∈ kBall q b ↔ High q (a.val - b.val) := Iff.rfl

structure Lamp (S : Bank) (q : ℝ) (y z : V) : Prop where
  time : z 0 ∈ disc 0 (y 0)
  radius : srad z ∈ disc (S.w q) (srad y)
  space : ksp z ∈ disc (S.p + q) (ksp y)

lemma lamp_disc (hz : z ∈ disc (S.w q) y) : Lamp S q y z := by
  have e : High (S.w q) (ksp z - ksp y) := by rw [← ksp_sub]; exact High.ksp hz
  refine ⟨(High.apply hz 0).mono (le_max_left ..), ?_, e.mono (le_max_right ..)⟩
  rw [srad_eq, srad_eq]
  obtain ⟨_, a, b⟩ := e
  exact ⟨_, a, b.krad_sub⟩

abbrev light (S : Bank) (q : ℝ) (y : V) := {z | Lamp S q y z}

lemma lamp_wide : WideZ (light S q y) := by
  refine ⟨S.w q, ?_⟩
  rintro x (hx : Lamp S q y x) z hz
  have e := lamp_disc hz
  exact ⟨disc_subset hx.time e.time, disc_subset hx.radius e.radius,
    disc_subset hx.space e.space⟩

lemma Lamp.shell (h : Lamp S q y z) (hy : Shell q y) : Shell q z := by
  zprice [hy, h.radius, S.pos]

lemma Lamp.direction (h : Lamp S q y z) (hy : Shell q y) :
    dir z ∈ kBall S.p (dir y) := by
  have e : srad y • ((dir z).val - (dir y).val) =
      (srad y - srad z) • (dir z).val + (ksp z - ksp y) := by
    rw [smul_sub, sub_smul, radial_y, radial_y]
    abel
  rw [kBall_dir]
  zprice [e, hy, h.space, h.radius, KSph.exactPrice_val (dir z)]

lemma short_disc (hr : ExactPrice q r) :
    shortBall S.p r = disc (S.w q) r := by
  ext u
  rw [shortBall, kBall_eq_disc]
  change (_ ∧ High S.p ((u-r)/r)) ↔ _
  zprice [hr]

lemma pos_near (hr : ExactPrice q r) (rp : 0 < r) {u : K}
    (hu : u ∈ disc (S.w q) r) : 0 < u := by
  zprice +sign [hr, rp, hu, S.pos]

lemma lamp_radius (hr : ExactPrice q r) (rp : 0 < r) {u : K} (hu : u ∈ disc (S.w q) r) :
    Lamp S q (point t r n) (point t u n) where
  time := mem_disc_self
  radius := by rwa [srad_pt rp, srad_pt (pos_near hr rp hu)]
  space := by
    simp only [point, ksp_ktx]
    change High _ (_ - _)
    rw [← sub_smul]
    zprice [hu, KSph.exactPrice_val n]

lemma lamp_angle (hr : ExactPrice q r) (rp : 0 < r) {m} (hm : m ∈ kBall S.p n) :
    Lamp S q (point t r n) (point t r m) where
  time := mem_disc_self
  radius := by rw [srad_pt rp, srad_pt rp]; exact mem_disc_self
  space := by
    simp only [point, ksp_ktx]
    change High _ (_ - _)
    rw [← smul_sub]
    rw [kBall_dir] at hm
    zprice [hr, hm]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {RA : Type} [Reps A RA] [AddCommGroup RA] [Module ℝ RA] [RepsCart A RA]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {RB : Type} [Reps B RB] [AddCommGroup RB] [Module ℝ RB] [RepsCart B RB]

structure Roll (S : Bank) (f : V → A) : Prop where
  lifts : LiftsOn f punctured
  hol {q : ℝ} {y : V} : Shell q y → Hol f (light S q y)
  wave (x : KV 3) : 0 < krad x → S.T.string (fun t => f (ktx t x))

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [TimeTheory] [KmanTheory]

variable {f g : V → A}

lemma lamp_hol (hy : Shell q y)
    (hb : ∀ r, 0 < r → ∀ n, Hol (fun t => f (point t r n)) (disc 0 (y 0)))
    (hr : ∀ t n, Hol (fun u => f (point t u n)) (disc (S.w q) (srad y)))
    (ha : ∀ t r, 0 < r → Hol (fun m => f (point t r m)) (kBall S.p (dir y))) :
    Hol f (light S q y) := by
  have joint : Hol (fun z : K × K × KS2 => f (point z.1 z.2.1 z.2.2))
      (disc 0 (y 0) ×ˢ disc (S.w q) (srad y) ×ˢ kBall S.p (dir y)) :=
    hol_prod (fun t _ => hol_prod (fun r h => ha t r (pos_near hy hy.pos h))
        (fun n _ => hr t n)) (fun z h => hb _ (pos_near hy hy.pos h.1) z.2)
  intro z a b
  change ∀ ⦃u⦄, u ∈ delta → Lamp S q y (z u) at b
  have e := fun u (h : u ∈ delta) => ((b h).shell hy).ksp
  have sr : Arc (fun u => srad (z u)) := by
    simp_rw [srad_eq]
    exact a.ksp.krad e
  have di : Arc (fun u => dir (z u)) := a.ksp.toSph e
  simpa only [point_y] using joint ((a.apply 0).pair (sr.pair di)) (fun _ h =>
    ⟨(b h).time, (b h).radius, (b h).direction hy⟩)

namespace Roll

lemma polar (l : LiftsOn f punctured)
    (band : ∀ r, 0 < r → ∀ n, S.T.string (fun t => f (point t r n)))
    (rad : ∀ t r, 0 < r → ∀ n, Hol (fun u => f (point t u n)) (shortBall S.p r))
    (ang : ∀ t r, 0 < r → ∀ n, Hol (fun m => f (point t r m)) (kBall S.p n)) :
    Roll S f where
  lifts := l
  hol hy := lamp_hol hy
    (fun r rp n => (band r rp n).band.hol.mono S.hi _)
    (fun t n => by rw [← short_disc hy]; exact rad t _ hy.pos n)
    (fun t r rp => ang t r rp _)
  wave x xp := by
    simpa only [point, KSph.krad_smul_toSph] using band _ xp (KSph.toSph x)

lemma band (h : Roll S f) (rp : 0 < r) (n) : S.T.string (fun t => f (point t r n)) :=
  h.wave _ (by rwa [krad_smul, KSph.krad_val, mul_one, abs_of_pos rp])

lemma rad (h : Roll S f) (t) (rp : 0 < r) (n) :
    Hol (fun u => f (point t u n)) (shortBall S.p r) := by
  obtain ⟨q, e⟩ := exists_exact rp.ne'
  rw [short_disc e]
  have sh : Shell q (point t r n) := by rwa [Shell, srad_pt rp]
  exact fun _ a b => h.hol sh (.ktx (.const _) (a.smul (.const n.val)))
    (fun _ hu => lamp_radius e rp (b hu))

lemma angle (h : Roll S f) (t) (rp : 0 < r) (n) :
    Hol (fun m => f (point t r m)) (kBall S.p n) := by
  obtain ⟨q, e⟩ := exists_exact rp.ne'
  have sh : Shell q (point t r n) := by rwa [Shell, srad_pt rp]
  exact fun _ a b => h.hol sh (.ktx (.const t) (.smul (.const r) a.ksph_val))
    (fun _ hu => lamp_angle e rp (b hu))

lemma holDisc (h : Roll S f) (hy : Shell q y) : Hol f (disc (S.w q) y) :=
  (h.hol hy).mono fun _ => lamp_disc

lemma atPoint (h : Roll S f) (hy : y ∈ punctured) : HolAt f y :=
  let ⟨_, e⟩ := exists_shell hy
  (h.holDisc e).at_disc mem_disc_self

lemma congr (h : Roll S f) (e : Set.EqOn f g punctured) : Roll S g where
  lifts := h.lifts.congr e
  hol hy := (h.hol hy).congr fun _ z => e (Lamp.shell z hy).p
  wave x xp := by
    have t (u : K) : f (ktx u x) = g (ktx u x) :=
      e (show 0 < srad _ from (srad_kt u x).symm ▸ xp)
    simpa only [t] using h.wave x xp

end Roll

structure Wire (S : Bank) (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] {R : Type} [Reps A R] where
  run : V → A
  ok : Roll S run
  off : ∀ y, y ∉ punctured → run y = 0

lemma mute {T : BandSpec} {a : K → A} (h : T.string a) {x}
    (hx : ¬ Price (-T.β) x) : a x = 0 :=
  by_contra fun ne => hx (h.support _ ne)

lemma tune {T : BandSpec} {a : K → A}
    (b : TimeBand T.lower (T.l-T.r) (T.h-T.r) a)
    (m : ∀ x, ¬ Price (-T.β) x → a x = 0) : T.string a :=
  ⟨b, fun x h => by_contra fun e => h (m x e)⟩

lemma string_zero (T : BandSpec) : T.string (fun _ => (0 : A)) :=
  tune .zero fun _ _ => rfl

lemma string_add {T : BandSpec} {a b : K → A} (h : T.string a) (g : T.string b) :
    T.string (fun x => a x + b x) :=
  tune (h.band.add g.band) fun _ e => by rw [mute h e, mute g e, add_zero]

lemma string_map {T : BandSpec} {a : K → A} (h : T.string a) (L : A →ₗ[K] B) :
    T.string (fun x => L (a x)) :=
  tune (h.band.linear L) fun _ e => by rw [mute h e, map_zero]

lemma string_smul {T : BandSpec} {a : K → A} (h : T.string a) (c : K) :
    T.string (fun x => c • a x) :=
  tune (h.band.const_smul _) fun _ e => by rw [mute h e, smul_zero]

namespace Wire

instance : CoeFun (Wire S A) (fun _ => V → A) := ⟨run⟩

lemma ext {f g : Wire S A} (h : ∀ y ∈ punctured, f y = g y) : f = g := by
  have e : f.run = g.run := by
    funext x
    by_cases hx : x ∈ punctured
    · exact h x hx
    · rw [f.off x hx, g.off x hx]
  cases f
  cases g
  cases e
  rfl

instance : Zero (Wire S A) where
  zero := ⟨fun _ => 0, ⟨.const _, fun _ => .const _, fun _ _ => string_zero _⟩, fun _ _ => rfl⟩

instance : Add (Wire S A) where
  add f g := ⟨fun y => f y + g y,
    ⟨f.ok.lifts.add g.ok.lifts, fun h => (f.ok.hol h).add (g.ok.hol h),
      fun x h => string_add (f.ok.wave x h) (g.ok.wave x h)⟩,
    fun _ h => by rw [f.off _ h, g.off _ h, add_zero]⟩

instance : SMul K (Wire S A) where
  smul c f := ⟨fun y => c • f y,
    ⟨.smul (.const _) f.ok.lifts, fun h => .smul (.const _) (f.ok.hol h),
      fun x h => string_smul (f.ok.wave x h) _⟩,
    fun _ h => by rw [f.off _ h, smul_zero]⟩

instance : Neg (Wire S A) := ⟨fun f => (-1 : K) • f⟩

section

variable (f g : Wire S A) (y : V)

lemma run_zero : (0 : Wire S A) y = 0 := rfl
lemma run_add : (f + g) y = f y + g y := rfl
lemma run_smul (c : K) : (c • f) y = c • f y := rfl
lemma run_neg : (-f) y = - f y := neg_one_smul K _

end

instance : AddCommGroup (Wire S A) where
  add_assoc f g h := ext fun y _ => add_assoc (f y) (g y) (h y)
  add_comm f g := ext fun y _ => add_comm (f y) (g y)
  add_zero f := ext fun y _ => add_zero (f y)
  zero_add f := ext fun y _ => zero_add (f y)
  neg_add_cancel f := ext fun y _ => by rw [run_add, run_neg, run_zero, neg_add_cancel]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module K (Wire S A) where
  one_smul f := ext fun y _ => one_smul K (f y)
  mul_smul x c f := ext fun y _ => mul_smul x c (f y)
  smul_zero x := ext fun _ _ => smul_zero x (A := A)
  zero_smul f := ext fun y _ => zero_smul K (f y)
  smul_add x f g := ext fun y _ => smul_add x (f y) (g y)
  add_smul x c f := ext fun y _ => add_smul x c (f y)

def eval (y : V) : Wire S A →ₗ[K] A where
  toFun f := f y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma run_sub (f g : Wire S A) (y : V) :
    (f - g) y = f y - g y := map_sub (eval y) f g

lemma run_sum {ι : Type*} (s : Finset ι) (f : ι → Wire S A) (y : V) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y :=
  map_sum (eval y) f s

def map (L : A →ₗ[K] B) : Wire S A →ₗ[K] Wire S B where
  toFun f := ⟨fun y => L (f y),
    ⟨f.ok.lifts.linear L, fun h => (f.ok.hol h).linear L,
      fun x h => string_map (f.ok.wave x h) _⟩,
    fun _ h => by rw [f.off _ h, map_zero]⟩
  map_add' _ _ := ext fun _ _ => map_add L _ _
  map_smul' _ _ := ext fun _ _ => map_smul L _ _

lemma run_map (f : Wire S A) (L : A →ₗ[K] B) : map L f y = L (f y) := rfl

end Wire

open Wire

def Roll.wire (h : Roll S f) : Wire S A :=
  ⟨punctured.indicator f, h.congr (fun _ hy => (Set.indicator_of_mem hy f).symm),
    fun _ hy => Set.indicator_of_notMem hy f⟩

lemma Roll.run_wire (h : Roll S f) (hy : y ∈ punctured) : h.wire y = f y :=
  Set.indicator_of_mem hy _

lemma punct_kt {x : KV 3} (hx : 0 < krad x) : ktx t x ∈ punctured :=
  show 0 < srad _ from (srad_kt t x).symm ▸ hx

variable [TransferTheory] [FilterTheory] [KBridgeTheory]

lemma lift_sp : Lifts (ksp (n := 3)) := .pi fun i => LiftsOn.id.apply i.succ
lemma lift_rad : Lifts srad :=
  ((lifts_krad _).callC lift_sp).congr fun _ _ => (srad_eq _).symm

lemma price_unit (i : Ix) : Price 0 (unit i) := by
  apply price_pi_iff.mpr
  intro j
  rw [unit, Pi.single_apply]
  split
  · exact .one
  · exact .zero

lemma Bank.wq : q ≤ S.w q := by zprice [S.pos]
lemma Bank.wn : 0 ≤ S.w q := le_max_left ..

lemma Shell.light (h : Shell q y) (hz : z ∈ disc (S.w q) y) : Shell q z :=
  h.near (High.mono hz Bank.wq)

lemma near_punct (hy : y ∈ punctured) : ∀ᶠ z in nhdsZ y, z ∈ punctured :=
  let ⟨q, h⟩ := exists_shell hy
  ⟨q, fun _ hz => (h.near hz).p⟩

namespace Roll

lemma off (h : Roll S f) (hy : y ∈ punctured) (ht : ¬ Price (-S.T.β) (y 0)) : f y = 0 := by
  have p : 0 < krad (ksp y) := by rw [← srad_eq]; exact hy
  simpa only [ktx_ksp] using mute (h.wave _ p) ht

lemma along (h : Roll S f) {x} (xp : 0 < krad x) : Lifts (fun u => f (ktx u x)) :=
  h.lifts.comp (.ktxC .id (.const _)) fun _ _ => punct_kt xp

lemma pd_band (h : Roll S f) (i : Ix) (x) (xp : 0 < krad x) :
    TimeBand S.T.lower (S.T.l - S.T.r) (S.T.h - S.T.r) (fun u => pd i f (ktx u x)) := by
  obtain ⟨q, e⟩ := exists_exact xp.ne'
  have sh (u : K) : Shell q (ktx u x) := by rwa [Shell, srad_kt]
  let D (c u : K) := ktx u x + c • unit i
  have near (u c) (hc : c ∈ kBall (S.w q) (0:K)) : D c u ∈ disc (S.w q) (ktx u x) := by
    change High _ (_ + _ - _)
    change High _ (_ - _) at hc
    rw [sub_zero] at hc
    rw [add_sub_cancel_left]
    zprice [hc, price_unit i]
  simp only [pd, ddir, ← difZ_line (x := ktx _ x) (v := unit i)]
  apply TimeBand.param_hol (p := S.w q) (D := fun c u => f (D c u)) _ _ _ 1
  · intro c hc
    have ep := ((sh 0).light (near _ c hc)).pos
    rw [srad_eq] at ep
    have eq (u) : D c u = ktx (u + (c • unit i) 0) (ksp (D c 0)) := by
      unfold D
      rw [ksp_add, ksp_ktx, ktx_add, ktx_ksp]
    simp_rw [show (fun u => f (D c u)) = (fun u => f (ktx (u + (c • unit i) 0) (ksp (D c 0))))
      from funext fun u => congrArg f (eq u)]
    exact (h.wave _ ep).band.shift _
  · intro c hc
    exact h.lifts.comp (.add (.ktxC .id (.const _)) (.const _))
      fun u _ => ((sh u).light (near _ c hc)).p
  · exact fun u _ a b => h.holDisc (sh u) (.add (.const _) (a.smul (.const _)))
      (fun _ hc => near _ _ (b hc))

lemma pd_lifts (h : Roll S f) (i : Ix) : LiftsOn (pd i f) punctured := by
  let d y := mon S.p * min 1 (srad y)
  have pos {y} (hy : y ∈ punctured) : 0 < d y :=
    mul_pos (mon_pos _) (lt_min zero_lt_one hy)
  have p {q y} (hy : Shell q y) : Price (S.w q) (d y) := by
    have nn := le_min zero_le_one hy.pos.le
    have e1 : Price 0 (min 1 (srad y)) :=
      Price.one.of_abs_le (by rw [abs_of_nonneg nn, abs_one]; exact min_le_left ..)
    have e2 : Price q (min 1 (srad y)) :=
      hy.rad.price.of_abs_le (by rw [abs_of_nonneg nn, abs_of_pos hy.pos]; exact min_le_right ..)
    unfold d
    zprice [e1, e2, S.pos]
  have l : Lifts d := .mul (.const _) (.min (.const _) lift_rad)
  let line (y : V) (u : K) := y + u • d y • unit i
  have near {q y} (hy : Shell q y) {u} (hu : u ∈ disc 0 0) : line y u ∈ disc (S.w q) y := by
    change High _ (y + _ - y)
    rw [add_sub_cancel_left]
    zprice [p hy, price_unit i, hu]
  have ld : LiftsOn (fun y => difZ (fun u => f (line y u)) 0 1) punctured := by
    refine LiftsOn.difZ_family (r := 0) ?_ ?_ (.const _) (.const _)
    · refine h.lifts.comp (LiftsOn.id.fst.add (LiftsOn.id.snd.smul
        ((l.callC LiftsOn.id.fst).smul (.const _)))) ?_
      intro z hz
      obtain ⟨_, e⟩ := exists_shell hz.1
      exact (e.light (near e hz.2)).p
    · intro y hy
      obtain ⟨_, e⟩ := exists_shell hy
      exact fun _ a b => h.holDisc e (.add (.const _) (a.smul (.const _))) (fun _ hu => near e (b hu))
  refine (((l.mono (Set.subset_univ _)).inv (fun _ hy => (pos hy).ne')).smul ld).congr ?_
  intro y hy
  dsimp only [line]
  rw [difZ_line, (h.atPoint hy).difZ_dir_smul, inv_smul_smul₀ (pos hy).ne']
  rfl

lemma derivative (h : Roll S f) (i : Ix) : Roll S (pd i f) where
  lifts := h.pd_lifts i
  hol hy := (h.hol hy).hol_difZ_const lamp_wide _
  wave x xp := tune (h.pd_band i x xp) fun u hu => by
    obtain ⟨q, e⟩ := exists_shell (punct_kt (t := u) xp)
    have zero : f =ᶠ[nhdsZ (ktx u x)] fun _ => 0 := by
      refine ⟨S.w q, fun z hz => h.off (e.light hz).p ?_⟩
      have tu : z 0 ∈ disc 0 u := (lamp_disc hz).time
      zprice [S.room, tu, hu]
    exact (difZ_congr zero (unit i)).trans (difZ_const ..)

end Roll

namespace Wire

def D (i : Ix) : Wire S A →ₗ[K] Wire S A where
  toFun f := (f.ok.derivative i).wire
  map_add' f g := ext fun y hy => by
    rw [run_add, Roll.run_wire _ hy, Roll.run_wire _ hy, Roll.run_wire _ hy]
    exact (f.ok.atPoint hy).difZ_add (g.ok.atPoint hy) _
  map_smul' c f := ext fun y hy => by
    rw [run_smul, Roll.run_wire _ hy, Roll.run_wire _ hy]
    exact (f.ok.atPoint hy).difZ_const_smul _ _

variable {a b : Wire S A}

lemma run_D (hy : y ∈ punctured) (i : Ix) :
    D i a y = pd i a y :=
  Roll.run_wire (a.ok.derivative i) hy

lemma run_DD (hy : y ∈ punctured) (i j : Ix) :
    D i (D j a) y = pd i (pd j a) y := by
  rw [run_D hy]
  exact difZ_congr ((near_punct hy).mono (fun _ hz => run_D hz j)) _

lemma D_comm (a : Wire S A) (i j : Ix) : D i (D j a) = D j (D i a) :=
  ext fun y hy => by
    rw [run_DD hy, run_DD hy]
    exact (a.ok.atPoint hy).difZ_comm ..

lemma D_map (i : Ix) (L : A →ₗ[K] B) (a : Wire S A) :
    D i (map L a) = map L (D i a) :=
  ext fun y hy => by
    rw [run_D hy, run_map, run_D hy]
    exact (a.ok.atPoint hy).difZ_linear ..

end Wire

def past (f : V → A) (y : V) :=
  lop (-21) (fun u => f (ktx u (ksp y))) (y 0)

lemma past_kt (x : KV 3) :
    (fun u => past f (ktx u x)) = lop (-21) (fun u => f (ktx u x)) := by
  funext u
  rw [past, ksp_ktx]
  rfl

lemma past_pt :
    past f (point t r n) = lop (-21) (fun u => f (point u r n)) t :=
  congrFun (past_kt _) _

lemma sp_pos (hy : y ∈ punctured) : 0 < krad (ksp y) := by rw [← srad_eq]; exact hy
lemma pt_pos (rp : 0 < r) : 0 < krad (r • n.val) := by
  rwa [krad_smul, KSph.krad_val, abs_of_pos rp, mul_one]

lemma Roll.past_roll (h : Roll S f) : Roll S (past f) := by
  apply Roll.polar
  · exact lop_liftsOn (-21) (F := fun y t => f (ktx t (ksp y)))
      (h.lifts.comp (.ktxC LiftsOn.id.snd (lift_sp.callC LiftsOn.id.fst))
       (fun _ hz => punct_kt (sp_pos hz.1))) (LiftsOn.id.apply 0)
  · intro r rp n
    simp_rw [past_pt]
    apply tune ((h.band rp n).band.via_lop (h.along (pt_pos rp)) _)
    intro t ht
    apply lop_eq_zero
    intro u hu
    apply mute (h.band rp n)
    zprice +sign [hu, ht, S.room]
  · intro t r rp n g a b
    simp only [past_pt]
    obtain ⟨q, e⟩ := exists_exact rp.ne'
    have p u (hu : u ∈ delta) : 0 < g u := pos_near (S := S) e rp (short_disc e ▸ b hu)
    exact lop_arc _ (fun u hu => h.along (pt_pos (p u hu)))
      (fun v => h.rad v rp n a b) t
  · intro t r rp n g a b
    simp only [past_pt]
    exact lop_arc _ (fun _ _ => h.along (pt_pos rp))
      (fun v => h.angle v rp n a b) t

lemma step_time (x : KV 3) (t u : K) :
    ktx t x + u • unit 0 = ktx (t + u • (1:K)) x := by
  funext i
  cases i using Fin.cases <;> simp [unit]

namespace Wire

def I : Wire S A →ₗ[K] Wire S A where
  toFun a := a.ok.past_roll.wire
  map_add' _ _ := ext fun y hy => by
    rw [run_add, Roll.run_wire _ hy, Roll.run_wire _ hy, Roll.run_wire _ hy]
    simp only [past, run_add, lop_add, Pi.add_apply]
  map_smul' _ _ := ext fun y hy => by
    rw [run_smul, Roll.run_wire _ hy, Roll.run_wire _ hy]
    simp only [past, run_smul, lop_smul, Pi.smul_apply, RingHom.id_apply]

variable (a : Wire S A) {x : KV 3}

lemma run_I (hy : y ∈ punctured) : I a y = past a y :=
  a.ok.past_roll.run_wire hy

lemma I_time (xp : 0 < krad x) :
    (fun t => I a (ktx t x)) = lop (-21) (fun t => a (ktx t x)) :=
  (funext fun _ => a.run_I (punct_kt xp)).trans (past_kt x)

lemma D_time (xp : 0 < krad x) (t : K) :
    HasDifZ (fun u => a (ktx u x)) t 1 (D 0 a (ktx t x)) := by
  rw [run_D (punct_kt xp)]
  have d := (a.ok.atPoint (punct_kt (t := t) xp)).hasDifZ (unit 0)
  unfold HasDifZ at d
  simp_rw [step_time] at d
  exact d

lemma gap (xp : 0 < krad x) : Gap (S.T.l-S.T.r) (fun t => a (ktx t x)) :=
  (a.ok.wave _ xp).band.gap S.lower

lemma ext_time {a b : Wire S A} (h : ∀ x, 0 < krad x → ∀ t, a (ktx t x) = b (ktx t x)) : a = b :=
  ext fun y hy => ktx_ksp y ▸ h _ (sp_pos hy) _

lemma D_I : D 0 (I a) = a := ext_time fun x xp t => by
  have h := (I a).D_time xp t
  rw [I_time a xp] at h
  have d := hasDifZ_lop (-21) (a.ok.along xp) t
  rw [gap a xp _ S.lo, Pi.zero_apply, sub_zero] at d
  exact h.uniq d

lemma I_D : I (D 0 a) = a :=
  ext_time fun _ xp => congrFun ((I_time _ xp).trans
    ((a.gap xp).lop_dif (a.ok.along xp) ((D 0 a).ok.along xp) (a.D_time xp) S.lo))

lemma D0_inj : Function.Injective (D 0 : Wire S A →ₗ[K] Wire S A) :=
  Function.LeftInverse.injective I_D

lemma D_I_comm (i : Ix) : D i (I a) = I (D i a) :=
  D0_inj (by rw [D_comm, D_I, D_I])

lemma I_map (L : A →ₗ[K] B) : I (map L a) = map L (I a) :=
  D0_inj (by rw [D_I, D_map, D_I])

end Wire

/-! ## Shell-wise budgets -/

def Cheap (L : A →ₗ[K] B) := ∀ ⦃v x⦄, Price v x → Price v (L x)
def Pays (q v : ℝ) (a : Wire S A) := ∀ ⦃y⦄, Shell q y → Price v (a y)
def Quiet (q : ℝ) (a : Wire S A) := ∀ v, Pays q v a

variable {a b : Wire S A} {w : ℝ}

lemma Pays.mono (h : Pays q v a) (hw : w ≤ v) : Pays q w a :=
  fun _ hy => (h hy).mono hw
lemma Pays.zero : Pays q v (0 : Wire S A) := fun _ _ => .zero
lemma Pays.add (h : Pays q v a) (g : Pays q v b) : Pays q v (a+b) :=
  fun _ hy => (h hy).add (g hy)
lemma Pays.sub (h : Pays q v a) (g : Pays q v b) : Pays q v (a-b) := by
  intro y hy
  rw [run_sub]
  exact (h hy).sub (g hy)
lemma Pays.map (h : Pays q v a) {L : A →ₗ[K] B} (g : Cheap L) : Pays q v (map L a) :=
  fun _ hy => g (h hy)
lemma Pays.sum {ι : Type*} {s : Finset ι} {f : ι → Wire S A}
    (h : ∀ i ∈ s, Pays q v (f i)) : Pays q v (∑ i ∈ s, f i) := by
  intro y hy
  rw [run_sum]
  exact Price.sum fun i hi => h i hi hy

lemma Shell.time (hy : Shell q y) (u : K) : Shell q (ktx u (ADS.ksp y)) := by
  rwa [Shell, srad_kt, ← srad_eq]

lemma Pays.I (h : Pays q v a) : Pays q (v-21) (I a) := by
  intro y hy
  rw [run_I a hy.p, past, sub_eq_neg_add]
  exact lop_price (a.ok.along (sp_pos hy.p)) (fun u _ => h (hy.time u))

lemma Pays.D (h : Pays q v a) (i) : Pays q (v-S.w q) (D i a) := by
  intro y hy
  rw [run_D hy.p]
  simpa only [add_zero, pd, ddir] using (a.ok.holDisc hy).price_difZ_disc
    (fun _ hz => h (hy.light hz)) mem_disc_self (price_unit i)

lemma Pays.dt (h : Pays q v a) : Pays q v (Wire.D 0 a) := by
  intro y hy
  have xp := sp_pos hy.p
  rw [← ktx_ksp y, ← (a.D_time xp _).difZ]
  have t : Hol (fun u => a (ktx u (ksp y))) (disc 0 (y 0)) :=
    (a.ok.wave _ xp).band.hol.mono S.hi _
  simpa only [add_zero, sub_zero] using t.price_difZ_disc
    (fun u _ => h (hy.time u)) mem_disc_self Price.one

lemma Quiet.mk (h : ∀ y, Shell q y → a y = 0) : Quiet q a :=
  fun _ _ hy => by rw [h _ hy]; exact .zero

lemma Quiet.off (h : Quiet q a) (hy : Shell q y) : a y = 0 := by
  by_contra he
  obtain ⟨p, e⟩ := exists_exact he
  exact (not_le_of_gt (lt_add_one p)) (e.price_iff.mp (h _ hy))

/-! ## Radial cutoffs -/

variable [ElemTheory]

def shade (w : ℝ) (y : V) := 1 - outer w (srad y)
def shaded (w : ℝ) (f : V → A) (y : V) := shade w y • f y

lemma shade_on (hy : Shell q y) (hq : w < q) : shade w y = 1 := by
  rw [shade, outer_zero, sub_zero]
  zprice +sign [hy, hq]

lemma shade_zero (hy : ¬Price w (srad y)) : shade w y = 0 := by
  rw [shade, outer_one (srad_nn y) hy, sub_self]

lemma shade_off (hy : Shell q y) (hq : q < w) : shade w y = 0 :=
  shade_zero (by zprice [hy, hq])

lemma shade_price : Price 0 (shade w y) :=
  Price.one.sub (Price.one.of_abs_le (by
    rw [outer, abs_of_nonneg (K.smoothTransition.nonneg _), abs_one]
    exact K.smoothTransition.le_one _))

lemma shade_lifts : Lifts (shade w) :=
  .sub (.const _) ((lifts_outer w).callC lift_rad)

lemma shaded_time {x : KV 3} :
    (fun t => shaded w f (ktx t x)) = fun t => shade w (ktx 0 x) • f (ktx t x) := by
  simp only [shaded, shade, srad_kt]

lemma rad_hol (hy : Shell q y) : Hol srad (light S q y) := by
  intro g a b
  simp_rw [srad_eq]
  exact a.ksp.krad fun _ h => (Lamp.shell (b h) hy).ksp

lemma shade_hol (hy : Shell q y) (hw : w ≤ q) : Hol (shade w) (light S q y) := by
  intro g a b
  have d : Arc (fun t => srad (g t) / mon w - 1) := by
    simp only [div_eq_mul_inv]
    exact ((rad_hol hy a b).mul (.const _)).sub (.const _)
  refine Arc.sub (.const _) (d.smoothTransition (fun t ht => ?_))
  zprice [Lamp.shell (b ht) hy, Lamp.shell (b zero_mem_delta) hy, hw]

lemma shade_roll {j} (jw : j < w)
    (l : LiftsOn f {y | y ∈ punctured ∧ High j (srad y)})
    (h : ∀ q, w ≤ q → ∀ y, Shell q y → Hol f (light S q y))
    (b : ∀ x, 0 < krad x → Price w (krad x) → S.T.string (fun t => f (ktx t x))) :
    Roll S (shaded w f) where
  lifts := by
    have s := lift_rad.mono (Set.subset_univ punctured)
    apply LiftsOn.glue₂ (.high s j) (.not_price s w) (fun _ _ => by zprice [jw])
    · exact (shade_lifts.mono (Set.subset_univ _)).smul l
    · exact (LiftsOn.const 0).congr fun _ hy => (by rw [shaded, shade_zero hy.2, zero_smul])
  hol {q y} hy := by
    rcases le_or_gt w q with hw|hw
    · exact (shade_hol hy hw).smul (h q hw y hy)
    · exact (Hol.const 0).congr fun z hz => by
        rw [shaded, shade_off (Lamp.shell hz hy) hw, zero_smul]
  wave x xp := by
    rw [shaded_time]
    by_cases p : Price w (krad x)
    · exact string_smul (b _ xp p) _
    · have e : shade w (ktx 0 x) = 0 := shade_zero (by rwa [srad_kt])
      simp only [e, zero_smul]
      exact string_zero _

lemma Roll.shade_roll (h : Roll S f) (w : ℝ) : Roll S (shaded w f) :=
  Center.shade_roll (sub_one_lt w) (h.lifts.mono (fun _ hy => hy.1))
    (fun _ _ _ hy => h.hol hy) fun x xp _ => h.wave x xp

/-! ## Across the missing axis -/

def Hollow (w : ℝ) (a : Wire S A) := ∀ q, w < q → Quiet q a

lemma Hollow.off (h : Hollow w a) (hy : High w (srad y)) : a y = 0 := by
  by_cases p : y ∈ punctured
  · obtain ⟨q, e⟩ := exists_shell p
    exact (h q (e.rad.high_iff.mp hy)).off e
  · exact a.off y p

lemma Hollow.lifts (h : Hollow w a) : Lifts a.run := by
  apply LiftsOn.glue₂ (.high lift_rad w) (.not_price lift_rad (w+1))
    (fun _ _ => by zprice [])
  · exact (LiftsOn.const 0).congr fun _ hy => (h.off hy.2).symm
  · exact a.ok.lifts.mono fun _ hy =>
      lt_of_le_of_ne (srad_nn _) (fun e => hy.2 (e ▸ Price.zero))

lemma disk_high (hy : High w (srad y)) (hz : z ∈ disc w y) : High w (srad z) := by
  rw [srad_eq, high_krad_iff] at hy ⊢
  have e := High.ksp hz
  rw [ksp_sub] at e
  zprice [hy, e]

lemma Hollow.smooth (h : Hollow w a) : SmoothZ a.run Set.univ := by
  refine ⟨S.w w, h.lifts.mono (Set.subset_univ _), fun y _ => ?_⟩
  by_cases hy : High w (srad y)
  · exact (Hol.const 0).congr fun _ hz =>
      (h.off (disk_high hy (High.mono hz Bank.wq))).symm
  have p : y ∈ punctured := lt_of_le_of_ne (srad_nn _) (fun e => hy (e ▸ High.zero))
  obtain ⟨q, e⟩ := exists_shell p
  exact (a.ok.holDisc e).mono fun _ hz => High.mono hz (by zprice [hy, e])

lemma Quiet.der (h : Quiet q a) (i : Ix) : Quiet q (D i a) :=
  fun v => ((h (v+S.w q)).D i).mono (by rw [add_sub_cancel_right])

lemma Hollow.der (h : Hollow w a) (i) : Hollow w (D i a) :=
  fun q r => (h q r).der _

lemma Hollow.diff (h : Hollow w a) (i) : (D i a).run = pd i a := by
  funext y
  by_cases p : y ∈ punctured
  · exact run_D p i
  rw [(D i a).off y p]
  have e : srad y = 0 := le_antisymm (le_of_not_gt p) (srad_nn _)
  have hi : High w (srad y) := by rw [e]; exact .zero
  have z : a.run =ᶠ[nhdsZ y] fun _ => 0 := ⟨w, fun _ hz => h.off (disk_high hi hz)⟩
  exact ((difZ_congr z (unit i)).trans (difZ_const ..)).symm

lemma Wire.band (a : Wire S A) (x) : S.T.string (fun t => a (ktx t x)) := by
  by_cases p : 0 < krad x
  · exact a.ok.wave x p
  have h (t : K) : a (ktx t x) = 0 := a.off _ (by
    change ¬ 0 < srad _
    rwa [srad_kt])
  simp only [h]
  exact string_zero _

/-! ## First-order operators; reflection -/

def sgn (i : Ix) : K := if i = 0 then 1 else -1
lemma sgn_twice (i) : sgn i * sgn i = 1 := by unfold sgn; split <;> simp

lemma parity_apply (y : V) (i) : parity y i = sgn i * y i := by
  cases i using Fin.cases <;> simp [parity, sgn]
  rfl

def reflectV : V →ₗ[K] V where
  toFun := parity
  map_add' x y := funext fun i => by simp only [Pi.add_apply, parity_apply, mul_add]
  map_smul' c x := funext fun i => by
    simp only [Pi.smul_apply, parity_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma parity_kt (x : KV 3) : parity (ktx t x) = ktx t (-x) := by
  rw [parity, ksp_ktx]; rfl
lemma parity_unit (i : Ix) : parity (unit i) = sgn i • unit i := by
  funext j
  by_cases e : j = i <;> simp [parity_apply, unit, e]
lemma parity_rad (x) : srad (parity x) = srad x := by
  rw [parity, srad_kt, krad_neg, srad_eq]
lemma parity_punct : parity y ∈ punctured ↔ y ∈ punctured :=
  show 0 < srad _ ↔ 0 < srad y from by rw [parity_rad]

def Pairing (P : A →ₗ[K] A) (a : Wire S A) := ∀ y, a (parity y) = P (a y)

variable {P : A →ₗ[K] A} {Q : B →ₗ[K] B}

lemma Pairing.mk (h : ∀ y ∈ punctured, a (parity y) = P (a y)) : Pairing P a := by
  intro y
  by_cases p : y ∈ punctured
  · exact h y p
  · rw [a.off _ p, a.off _ (parity_punct.not.mpr p), map_zero]

lemma Pairing.add (h : Pairing P a) (g : Pairing P b) : Pairing P (a+b) :=
  fun y => by rw [run_add, run_add, h, g, map_add]
lemma Pairing.sub (h : Pairing P a) (g : Pairing P b) : Pairing P (a-b) :=
  fun y => by rw [run_sub, run_sub, h, g, map_sub]
lemma Pairing.map (h : Pairing P a) {L : A →ₗ[K] B} (e : ∀ x, L (P x) = Q (L x)) :
    Pairing Q (map L a) :=
  fun y => by rw [run_map, run_map, h, e]
lemma Pairing.sum {ι : Type*} {s : Finset ι} {f : ι → Wire S A}
    (h : ∀ i ∈ s, Pairing P (f i)) : Pairing P (∑ i ∈ s, f i) := by
  intro y
  rw [run_sum, run_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi y

lemma Pairing.integrate (h : Pairing P a) : Pairing P (I a) := by
  apply Pairing.mk
  intro y hy
  rw [run_I _ hy, run_I _ (parity_punct.mpr hy)]
  simp only [past, parity, ksp_ktx]
  simp_rw [← parity_kt, h _, lop_map]
  rfl

lemma Pairing.der (h : Pairing P a) (i) : Pairing (sgn i • P) (D i a) := by
  apply Pairing.mk
  intro y hy
  have g : HasDifZ parity y (unit i) (parity (unit i)) :=
    HasDifZ.id.linear reflectV
  have e := a.ok.atPoint (parity_punct.mpr hy)
  have r := (g.comp e).difZ
  rw [funext h, (a.ok.atPoint hy).difZ_linear, parity_unit, e.difZ_dir_smul] at r
  rw [LinearMap.smul_apply, run_D hy, run_D (parity_punct.mpr hy)]
  simp only [pd, ddir]
  rw [r, smul_smul, sgn_twice, one_smul]

-- Keep the finite sums sealed while doing operator algebra; there
-- is no reason to unfold them except in the evaluation lemmas.

opaque sealEq {α : Type} (x : α) : {y // y = x} := ⟨x, rfl⟩

lemma sealEq_val {α : Type} (x : α) : (sealEq x).val = x := (sealEq x).property
def op (L : Ix → A →ₗ[K] B) : Wire S A →ₗ[K] Wire S B :=
  (sealEq (∑ i, map (L i) ∘ₗ D i)).val

lemma op_eq (L : Ix → A →ₗ[K] B) (a : Wire S A) :
    op L a = ∑ i, map (L i) (D i a) := by
  rw [op, sealEq_val]
  exact LinearMap.sum_apply ..

def Matches (P : A →ₗ[K] A) (Q : B →ₗ[K] B) (L : Ix → A →ₗ[K] B) :=
  ∀ i x, L i (sgn i • P x) = Q (L i x)

variable {L : Ix → A →ₗ[K] B}

lemma Pairing.send (h : Pairing P a) (e : Matches P Q L) : Pairing Q (op L a) := by
  rw [op_eq]
  exact Pairing.sum fun i _ => (h.der i).map (e i)

lemma Pays.send (h : Pays q v a) (e : ∀ i, Cheap (L i)) :
    Pays q (v-S.w q) (op L a) := by
  rw [op_eq]
  exact Pays.sum fun i _ => (h.D i).map (e i)

lemma D_op (L : Ix → A →ₗ[K] B) (a : Wire S A) (i) :
    D i (op L a) = op L (D i a) := by
  rw [op_eq, map_sum, op_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [D_map, D_comm]

/-- Inverse to a first-order system with identity temporal part and
strictly off-diagonal spatial part (nilpotency index two). -/
def back (R : Ix → A →ₗ[K] A) (a : Wire S A) :=
  I a - I (op R (I a) - a)

variable {R : Ix → A →ₗ[K] A}

lemma op_back (r0 : ∀ x, R 0 x = x) (nil : ∀ i j : Fin 3, ∀ x, R i.succ (R j.succ x) = 0) :
    op R (back R a) = a := by
  have e (c : Wire S A) :
      op R (I c) = c + ∑ i : Fin 3, map (R i.succ) (D i.succ (I c)) := by
    rw [op_eq, Fin.sum_univ_succ, D_I]
    rw [show map (R 0) c = c from Wire.ext fun _ _ => r0 _]
  rw [back, map_sub, e (op R _ - a)]
  suffices (∑ i : Fin 3, map (R i.succ) (D i.succ (I (op R (I a) - a)))) = 0 by
    rw [this, add_zero]; abel
  rw [e, add_sub_cancel_left]
  simp only [map_sum, I_map, D_map]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Wire.ext fun _ _ => nil i j _

lemma Pairing.backwards (h : Pairing P a) (e : Matches P P R) : Pairing P (back R a) :=
  h.integrate.sub (((h.integrate.send e).sub h).integrate)

lemma Pays.backwards (h : Pays q v a) (e : ∀ i, Cheap (R i)) :
    Pays q (v-42-S.w q) (back R a) := by
  have p := S.wn (q := q)
  exact (h.I.mono (by linarith)).sub
    ((((h.I.send e).sub (h.mono (by linarith))).I).mono (by linarith))

end

/-!
## Short-scale flat Einstein circuit

Write `reverse` for the trace reversal + both indices raised (or both
lowered). It's an involution. On packets we use three first-order
operators:

* A (`Gauge`): vector to metric via symmetric gradient.
* B (`Div`): density to vector via ordinary divergence.
* C: B after reverse.

Thus CA = box ( = -Dal), and the density operator is
reverse ∘ (AC + Dal). We also need it expanded as
Σ Zᵢⱼ ∂ᵢ∂ⱼ.

This file also implements

* exact correction of B via the time primitive;
* putting the input of a scalar retarded solver in temporal gauge,
  also via the time primitive, to get direct control of its radiation;
* flat null symbol / TT calculation.
-/

section

open Wall Wire

variable [Zoom]

def reverse : M →ₗ[K] M where
  toFun := ein
  map_add' a b := by
    simp only [ein, mul_add, add_mul, tr_add, add_div, add_smul]
    abel
  map_smul' c a := by simp [ein, tr_smul, mul_div_assoc, smul_sub, smul_smul]

def gauge (i : Ix) : V →ₗ[K] M :=
  (symOuter (unit i)).comp (Matrix.mulVecLin η)

def row (i : Ix) : M →ₗ[K] V where
  toFun H := H i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def deDonder (i : Ix) : M →ₗ[K] V := row i ∘ₗ reverse

/-- Negative inverse background metric. -/
def d (i j : Ix) := -η i j

def Z (i j : Ix) : M →ₗ[K] M :=
  reverse ∘ₗ (gauge i ∘ₗ deDonder j + d i j • LinearMap.id)

lemma rev_rev (H : M) : reverse (reverse H) = H := ein_ein H

lemma reflect_eq (i) : sgn i = -sign i := by
  cases i using Fin.cases <;> simp [sgn, sign]
lemma sign_two (i) : sign i * sign i = 1 := by unfold sign; split <;> norm_num

def reflectM : M →ₗ[K] M where
  toFun H := η * H * η
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp

lemma reflectM_eq (H : M) : reflectM H = parityM * H * parityM := by
  rw [parityM, neg_mul, neg_mul_neg]; rfl

lemma reflectM_apply (H : M) (i j) :
    reflectM H i j = sign i * sign j * H i j := by
  change (η * H * η) i j = _
  simp [Matrix.mul_apply, eta_apply]; ring

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [TimeTheory] [KmanTheory]
  [TransferTheory] [FilterTheory] [KBridgeTheory] [ElemTheory]

variable {S : Bank}

-- Local shortcuts for instance search throughout this solver.

namespace FastCenter

@[reducible] scoped instance (priority := high) : Cart M := inferInstance
@[reducible] scoped instance (priority := high) : RepsCart M (Matrix Ix Ix ℝ) := inferInstance
@[reducible] scoped instance (priority := high) : AddCommGroup (Wire S M) := inferInstance
@[reducible] scoped instance (priority := high) : AddCommMonoid (Wire S M) := inferInstance
@[reducible] scoped instance (priority := high) : Module K (Wire S M) := inferInstance
@[reducible] scoped instance (priority := high) : Cart V := inferInstance
@[reducible] scoped instance (priority := high) : RepsCart V (Ix → ℝ) := inferInstance
@[reducible] scoped instance (priority := high) : AddCommGroup (Wire S V) := inferInstance
@[reducible] scoped instance (priority := high) : AddCommMonoid (Wire S V) := inferInstance
@[reducible] scoped instance (priority := high) : Module K (Wire S V) := inferInstance

end FastCenter

open scoped FastCenter

lemma v_apply (x : V) (i) : reflectV x i = -sign i * x i := by
  rw [← reflect_eq]; exact parity_apply x i

lemma trace_reflect (H : M) : tr (reflectM H) = tr H := by
  simp [tr_sign, reflectM_apply, sign_two]

lemma reverse_eq (H : M) : reverse H = reflectM H - (tr H / 2) • η := rfl

lemma reverse_reflect (H : M) : reverse (reflectM H) = reflectM (reverse H) := by
  have e : reflectM η = η := by
    change η * η * η = η
    rw [eta_mul, one_mul]
  rw [reverse_eq, reverse_eq, trace_reflect, map_sub, map_smul, e]

lemma row_match : Matches reflectM reflectV row := by
  intro i x
  funext j
  rw [v_apply, reflect_eq]
  change -sign i * reflectM x i j = -sign j * x i j
  rw [reflectM_apply]
  linear_combination -sign j * x i j * sign_two i

lemma gauge_apply (i) (x : V) (a b) :
    gauge i x a b = (if a = i then sign b * x b else 0) +
      (if b = i then sign a * x a else 0) := by
  change sy (unit i) (η *ᵥ x) a b = _
  simp [Matrix.vecMulVec, sy, unit, Pi.single_apply, eta_mv]

lemma gauge_match : Matches reflectV reflectM gauge := by
  intro i x
  ext a b
  rw [reflectM_apply, gauge_apply, gauge_apply, reflect_eq, mul_add]
  simp only [Pi.smul_apply, v_apply, smul_eq_mul]
  congr 1 <;> split
  all_goals subst_vars; ring

lemma cheap_row (i) : Cheap (row i) := by
  intro p x h
  exact price_pi_iff.mpr fun j => h.entry i j

lemma cheap_gauge (i) : Cheap (gauge i) := by
  intro p x h
  exact price_sy (price_unit i) (show Price p (η *ᵥ x) by zprice [price_eta, h])

lemma cheap_reverse : Cheap reverse := by
  intro p x h
  change Price p (η*x*η - (tr x/2) • η)
  zprice [price_eta, price_tr h, h]

lemma price_d (i j) : Price 0 (d i j) := (price_eta.entry i j).neg

lemma Z_eq (i j) (H : M) :
    Z i j H = reverse (gauge i (row j (reverse H)) + d i j • H) := rfl

lemma cheap_Z (i j) : Cheap (Z i j) := by
  intro p x h
  rw [Z_eq]
  exact cheap_reverse ((cheap_gauge i (cheap_row j (cheap_reverse h))).add
    (((price_d i j).smul h).mono (by rw [zero_add])))

lemma gauge_symm (i) (x) : (gauge i x).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, gauge_apply, gauge_apply, add_comm]

lemma reflect_symm {H : M} (h : H.IsSymm) : (reflectM H).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, reflectM_apply, reflectM_apply, h.apply]; ring

lemma reverse_symm {H : M} (h : H.IsSymm) : (reverse H).IsSymm :=
  (reflect_symm h).sub (eta_symm.smul _)

lemma gauge_tr (j) (x : V) : tr (gauge j x) = 2 * x j := by
  simp [tr_sign, gauge_apply, mul_add, Finset.sum_add_distrib, ← mul_assoc, sign_two]
  ring

lemma dD_apply (i) (H : M) (a) :
    sign a * deDonder i H a = sign i * H i a - if a = i then tr H / 2 else 0 := by
  change _ * reverse H i a = _
  rw [reverse_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eta_apply,
    reflectM_apply, mul_sub]
  congr 1
  · linear_combination sign i * H i a * sign_two a
  · simp only [eq_comm (a := i)]
    split
    · subst_vars; linear_combination tr H / 2 * sign_two a
    · simp

lemma ca (i j) (x : V) (a) :
    deDonder i (gauge j x) a =
      η i j * x a + η a j * x i - η i a * x j := by
  change reverse (gauge j x) i a = _
  rw [reverse_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gauge_tr,
    reflectM_apply, gauge_apply, mul_add, eta_apply i j, eta_apply a j]
  congr 1
  · congr 1
    · split
      · linear_combination sign i * x a * sign_two a
      · simp
    · split
      · linear_combination sign a * x i * sign_two i
      · simp
  · ring

lemma ga_sum (dd : DDJ) (hs : ∀ i j, (dd i j).IsSymm) (hc : ∀ i j, dd i j = dd j i) :
    ∑ i, ∑ j, gauge i (deDonder j (dd i j)) = ddiv dd + (ddiv dd)ᵀ - traceJet dd := by
  ext a b
  rw [Finset.sum_comm]
  simp [Matrix.sum_apply, gauge_apply, dD_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ddiv, traceJet]
  have e (a b : Ix) : ∑ x, sign x * dd a x x b = ∑ x, sign x * dd a x b x :=
    Finset.sum_congr rfl fun x _ => by rw [(hs a x).apply]
  rw [e a b, e b a, hc b a]
  ring
lemma Z_sum (dd : DDJ) (hs : ∀ i j, (dd i j).IsSymm) (hc : ∀ i j, dd i j = dd j i) :
    ∑ i, ∑ j, Z i j (dd i j) = reverse (ric dd) := by
  have dsum : ∑ i, ∑ j, d i j • dd i j = -Wall.box dd := by
    simp [d, eta_apply, Wall.box, ite_smul]
  simp only [Z_eq, ← map_sum reverse, Finset.sum_add_distrib, dsum]
  congr 1
  change (∑ i, ∑ j, gauge i (deDonder j (dd i j))) + _ = _
  rw [ga_sum dd hs hc, ric]
  abel

open Ext.EE in
lemma chop_alg (H : M) (d1 : DJ) (dd : DDJ)
    (hs : ∀ i j, (dd i j).IsSymm) (hc : ∀ i j, dd i j = dd j i) :
    linDensity 0 1 η η 0 0 H d1 dd = ∑ i, ∑ j, Z i j (dd i j) := by
  rw [Z_sum dd hs hc, ← ric_eq H d1 dd hs hc, map_smul]
  change _ = _ • ein _
  simp only [linDensity, density, linRaise, einstein, scalar, linEinstein, linScalar, ricci_nil,
    pair_nil, pair_eta, halfK, raise, ein, mul_sub, sub_mul, mul_one, mul_zero, sub_self,
    zero_smul, add_zero, Algebra.mul_smul_comm, keta_mul_self, Algebra.smul_mul_assoc, one_mul,
    zero_mul, smul_zero, div_eq_inv_mul]

def turnM : M →ₗ[K] M := (Matrix.transposeLinearEquiv ..).toLinearMap

lemma nearer {y : V} {P : V → Prop} (h : ∀ᶠ z in nhdsZ y, P z) :
    ∀ᶠ z in nhdsZ y, ∀ᶠ w in nhdsZ z, P w :=
  let ⟨q, e⟩ := h
  ⟨q, fun _ hz => ⟨q, fun _ hw => e (disc_subset hz hw)⟩⟩

lemma pd_symm {f : V → M} {y} (h : HolAt f y)
    (g : ∀ᶠ z in nhdsZ y, (f z).IsSymm) (i) : (pd i f y).IsSymm :=
  (h.difZ_linear turnM _).symm.trans (difZ_congr g _)

lemma vol_level (y) : EE.Spot.vol Tip.level y = 1 := by
  have e : η.det = -1 := by simp [η, keta, Matrix.det_diagonal]
  change Cal.rt η.det = 1
  rw [e]
  change K.sqrt |-1| = 1
  simp

lemma chop_local {f g : V → M} {y} (h : HolAt g y)
    (hs : ∀ᶠ z in nhdsZ y, (g z).IsSymm) (e : f =ᶠ[nhdsZ y] g) :
    Tip.chop Tip.level f y = ∑ i, ∑ j, Z i j (pd i (pd j g) y) := by
  have hp (j) : HolAt (pd j g) y := h.holAt_difZ_const _
  have d2 : EE.Spot.ddm f y = fun i j => pd i (pd j g) y :=
    funext fun i => funext fun j =>
      Wall.dm_local (hp j) ((h.eventually.and (nearer e)).mono
        fun z hz => Wall.dm_local hz.1 hz.2 j) i
  rw [Tip.chop, EE.Spot.linDensity, vol_level]
  unfold Tip.level
  rw [Wall.dm_const, Wall.ddm_const,
    eta_inv, d2]
  exact chop_alg _ _ _ (fun i j => pd_symm (hp j) ((h.eventually.and (nearer hs)).mono
    fun _ hz => pd_symm hz.1 hz.2 j) i) (fun _ _ => h.difZ_comm ..)

lemma div_local {f g : V → M} {y} (h : HolAt g y) (e : f =ᶠ[nhdsZ y] g) :
    EE.Spot.divDen Tip.level f y = ∑ i, row i (pd i g y) := by
  have dm : EE.Spot.dm f y = fun i => pd i g y := funext fun i => Wall.dm_local h e i
  rw [EE.Spot.divDen, EE.Spot.christ]
  unfold Tip.level
  rw [Wall.dm_const, christ_nil, dm]
  funext j
  simp [EE.divDen, Finset.sum_apply]
  rfl

/-! ## Circuit algebra -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {RA : Type} [Reps A RA] [AddCommGroup RA] [Module ℝ RA] [RepsCart A RA]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {RB : Type} [Reps B RB] [AddCommGroup RB] [Module ℝ RB] [RepsCart B RB]

abbrev Div : Wire S M →ₗ[K] Wire S V := op row
abbrev Gauge : Wire S V →ₗ[K] Wire S M := op gauge
abbrev Rev : Wire S M →ₗ[K] Wire S M := map reverse

def Dal : Wire S A →ₗ[K] Wire S A :=
  (sealEq (∑ i, ∑ j, d i j • (D i ∘ₗ D j))).val

def Chop : Wire S M →ₗ[K] Wire S M :=
  Rev ∘ₗ ((Gauge ∘ₗ Div ∘ₗ Rev) + Dal)

lemma Rev_Rev (a : Wire S M) : Rev (Rev a) = a := Wire.ext fun _ _ => rev_rev _

lemma Dal_eq (a : Wire S A) : Dal a = ∑ i, ∑ j, d i j • D i (D j a) := by
  simp only [Dal, sealEq_val, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

lemma Dal_comm {F : Wire S A →ₗ[K] Wire S B} (e : ∀ i a, D i (F a) = F (D i a))
    (a : Wire S A) : Dal (F a) = F (Dal a) := by
  simp only [Dal_eq, e, map_sum, map_smul]

lemma Chop_def (a : Wire S M) : Chop a = Rev (Gauge (Div (Rev a)) + Dal a) := rfl

lemma Chop_eq (a : Wire S M) : Chop a = ∑ i, ∑ j, map (Z i j) (D i (D j a)) := by
  rw [Chop_def, op_eq, op_eq, Dal_eq]
  simp only [Rev, map_sum, D_map]
  simp only [← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Wire.ext fun y _ => ?_
  rfl

lemma constraint_gauge (a : Wire S V) : Div (Rev (Gauge a)) = -Dal a := by
  rw [op_eq, op_eq, Dal_eq]
  simp only [Rev, map_sum, D_map]
  apply Wire.ext
  intro y _
  funext k
  simp only [run_sum, run_neg, run_map, run_smul, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply]
  change ∑ i, ∑ j, deDonder i (gauge j (D i (D j a) y)) k = _
  simp only [ca, Finset.sum_add_distrib, Finset.sum_sub_distrib, d, smul_eq_mul, neg_mul,
    Finset.sum_neg_distrib, neg_neg]
  rw [sub_eq_iff_eq_add, add_right_inj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [eta_symm.apply, D_comm]

lemma Dal_Rev (a : Wire S M) : Dal (Rev a) = Rev (Dal a) :=
  Dal_comm (fun _ _ => D_map ..) _

lemma ward (a : Wire S M) : Div (Chop a) = 0 := by
  have e : ∀ b : Wire S M, Dal (Div b) = Div (Dal b) :=
    Dal_comm fun _ _ => D_op ..
  rw [Chop_def, map_add, map_add, constraint_gauge, e, Dal_Rev, neg_add_cancel]

lemma Chop_gauge (a : Wire S V) : Chop (Gauge a) = 0 := by
  have e : ∀ b : Wire S V, Dal (Gauge b) = Gauge (Dal b) :=
    Dal_comm fun _ _ => D_op ..
  rw [Chop_def, constraint_gauge, e, map_neg, neg_add_cancel, map_zero]

lemma Chop_rev {a : Wire S M} (h : Div a = 0) : Chop (Rev a) = Dal a := by
  rw [Chop_def, Rev_Rev, h, map_zero, zero_add, Dal_Rev, Rev_Rev]

lemma I_Dal (a : Wire S A) : I (Dal a) = Dal (I a) :=
  (Dal_comm (fun _ _ => D_I_comm ..) _).symm

lemma I_Chop (a : Wire S M) : I (Chop a) = Chop (I a) := by
  simp only [Chop_eq, map_sum, I_map, D_I_comm]

lemma Dal_diag (a : Wire S A) : Dal a = ∑ i, -sign i • D i (D i a) := by
  rw [Dal_eq]
  simp [d, eta_apply, ite_smul]

lemma Pairing.dal {P : A →ₗ[K] A} {a : Wire S A} (h : Pairing P a) :
    Pairing P (Dal a) := by
  rw [Dal_diag]
  refine Pairing.sum fun i _ y => ?_
  rw [run_smul, run_smul, map_smul, (h.der i).der i,
    smul_smul, sgn_twice, one_smul]

lemma Hollow.dal {w : ℝ} {a : Wire S A} (h : Hollow w a) :
    (Dal a).run = dal a := by
  funext y
  rw [Dal_diag, run_sum]
  simp_rw [run_smul, (h.der _).diff, h.diff]
  rw [Fin.sum_univ_succ, Center.dal, lap]
  simp [sign, sub_eq_add_neg]

end

def Symmetric (a : Wire S M) := ∀ y, (a y).IsSymm

structure Shape (a : Wire S M) : Prop where
  symm : Symmetric a
  pair : Pairing reflectM a

variable {a b : Wire S M} {q v w : ℝ}

lemma Symmetric.eq (h : Symmetric a) : map turnM a = a :=
  Wire.ext fun _ _ => h _

lemma Symmetric.of (e : map turnM a = a) : Symmetric a :=
  fun y => congrArg (eval y) e

lemma Shape.even (h : Shape a) (y) : EvenAt a y :=
  (h.pair y).trans (reflectM_eq _)

lemma Shape.make (hs : ∀ y ∈ punctured, (a y).IsSymm)
    (he : ∀ y ∈ punctured, EvenAt a y) : Shape a where
  symm := Symmetric.of (Wire.ext hs)
  pair := Pairing.mk fun y hy => (he y hy).trans (reflectM_eq _).symm

lemma Shape.add (h : Shape a) (g : Shape b) : Shape (a+b) :=
  ⟨fun y => (h.symm y).add (g.symm y), h.pair.add g.pair⟩
lemma Shape.sub (h : Shape a) (g : Shape b) : Shape (a-b) :=
  ⟨fun y => by rw [run_sub]; exact (h.symm y).sub (g.symm y), h.pair.sub g.pair⟩

lemma Shape.reverse (h : Shape a) : Shape (Rev a) :=
  ⟨fun y => reverse_symm (h.symm y), h.pair.map reverse_reflect⟩

lemma gauge_shape {a : Wire S V} (h : Pairing reflectV a) : Shape (Gauge a) := by
  refine ⟨Symmetric.of ?_, h.send gauge_match⟩
  rw [op_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => Wire.ext fun _ _ => gauge_symm i _

lemma Shape.chop (h : Shape a) : Shape (Chop a) := by
  have e : map turnM (Dal a) = Dal a := by
    rw [← Dal_comm (fun _ _ => D_map ..), h.symm.eq]
  rw [Chop_def]
  exact Shape.reverse ((gauge_shape (h.reverse.pair.send row_match)).add
    ⟨Symmetric.of e, h.pair.dal⟩)

lemma Pays.chop (h : Pays q v a) : Pays q (v-S.w q-S.w q) (Chop a) := by
  rw [Chop_eq]
  exact Pays.sum fun i _ => Pays.sum fun j _ => ((h.D j).D i).map (cheap_Z i j)

lemma Quiet.chop (h : Quiet q a) : Quiet q (Chop a) :=
  fun v => (h (v+2*S.w q)).chop.mono (by linarith)

lemma Shape.chop_local (h : Shape a) {y} (hy : y ∈ punctured)
    {f : V → M} (e : f =ᶠ[nhdsZ y] a.run) :
    Tip.chop Tip.level f y = Chop a y := by
  rw [Chop_eq, Center.chop_local (a.ok.atPoint hy) (Eventually.of_forall h.symm) e]
  simp only [run_sum, run_map, run_DD hy]

lemma Wire.div_local (a : Wire S M) {y} (hy : y ∈ punctured)
    {f : V → M} (e : f =ᶠ[nhdsZ y] a.run) :
    EE.Spot.divDen Tip.level f y = Div a y := by
  rw [op_eq, Center.div_local (a.ok.atPoint hy) e]
  simp only [run_sum, run_map, run_D hy]

/-! ## Removing divergence, then preparing a temporal-gauge source -/

-- Completion map J injects a prescribed row 0. Gauge row 0 extract
-- divides out the diagonal of `row 0 ∘ gauge 0`.

def factor (i : Ix) : K := if i = 0 then -1/2 else 1

def adjust : V →ₗ[K] V where
  toFun x i := factor i * x i
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

lemma adjust_apply (x : V) (i) : adjust x i = factor i * x i := rfl

lemma adjust_inj : Function.Injective adjust := by
  intro x y e
  funext i
  have ne : factor i ≠ 0 := by unfold factor; split <;> norm_num
  exact mul_left_cancel₀ ne (congrFun e i)

lemma cheap_adjust : Cheap adjust := by
  intro p x h
  apply price_pi_iff.mpr
  intro i
  have c : Price 0 (factor i) := by unfold factor; split <;> zprice []
  exact (c.mul (h.apply i)).mono (zero_add p).symm.le

lemma adjust_reflect (x) : adjust (reflectV x) = reflectV (adjust x) := by
  funext i
  rw [v_apply, adjust_apply, adjust_apply, v_apply]
  ring

def inject := gauge 0 ∘ₗ adjust
def take := adjust ∘ₗ row 0

lemma Cheap.comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module K A] [Module K B] [Module K C] [Prices A] [Prices B] [Prices C]
    {L : B →ₗ[K] C} {R : A →ₗ[K] B} (h : Cheap L) (g : Cheap R) :
    Cheap (L ∘ₗ R) :=
  fun _ _ p => h (g p)

lemma cheap_inject : Cheap inject := (cheap_gauge 0).comp cheap_adjust

lemma cheap_take : Cheap take := cheap_adjust.comp (cheap_row 0)

lemma inject_reflect (x) : inject (reflectV x) = reflectM (inject x) := by
  rw [inject, LinearMap.comp_apply, adjust_reflect]
  simpa [sgn] using gauge_match 0 (adjust x)

lemma take_reflect (H) : take (reflectM H) = reflectV (take H) := by
  change adjust _ = reflectV (adjust _)
  rw [← adjust_reflect]
  congr 1
  simpa [sgn] using row_match 0 H

def rows (i : Ix) := row i ∘ₗ inject
def cols (i : Ix) := take ∘ₗ gauge i

lemma rows_match : Matches reflectV reflectV rows := by
  intro i x
  rw [rows, LinearMap.comp_apply, map_smul, inject_reflect]
  exact row_match i _

lemma cols_match : Matches reflectV reflectV cols := by
  intro i x
  rw [cols, LinearMap.comp_apply, gauge_match, take_reflect]
  rfl

lemma cheap_rows (i) : Cheap (rows i) := (cheap_row i).comp cheap_inject
lemma cheap_cols (i) : Cheap (cols i) := cheap_take.comp (cheap_gauge i)

lemma rows_eq (i x k) : rows i x k = gauge 0 (adjust x) i k := rfl
lemma cols_eq (i x k) : cols i x k = factor k * gauge i x 0 k := rfl

lemma rows0 (x) : rows 0 x = x := by
  funext k
  cases k using Fin.cases <;> simp [rows_eq, gauge_apply, adjust_apply, factor, sign]
  ring

lemma cols0 (x) : cols 0 x = x := by
  funext k
  cases k using Fin.cases <;> simp [cols_eq, gauge_apply, factor, sign]
  ring

lemma rows_nil (i j : Fin 3) (x) : rows i.succ (rows j.succ x) = 0 := by
  funext k
  simp [rows_eq, gauge_apply, adjust_apply]

lemma cols_nil (i j : Fin 3) (x) : cols i.succ (cols j.succ x) = 0 := by
  funext k
  simp [cols_eq, gauge_apply, Ne.symm (Fin.succ_ne_zero _)]

/-- Exact divergence-free projection. -/
def clear (a : Wire S M) : Wire S M :=
  a - map inject (back rows (Div a))

lemma div_inject (x : Wire S V) : Div (map inject x) = op rows x := by
  rw [op_eq, op_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_map]
  exact Wire.ext fun _ _ => rfl

lemma div_clear (a : Wire S M) : Div (clear a) = 0 := by
  rw [clear, map_sub, div_inject, op_back rows0 rows_nil, sub_self]

lemma Shape.clear (h : Shape a) : Shape (clear a) :=
  h.sub ⟨fun _ => gauge_symm 0 _, ((h.pair.send row_match).backwards rows_match).map
    inject_reflect⟩

lemma Pays.sub_clear (h : Pays q v (Div a)) :
    Pays q (v-42-S.w q) (a-clear a) := by
  rw [clear, sub_sub_cancel]
  exact (h.backwards cheap_rows).map cheap_inject

lemma Pays.clear (h : Pays q v a) : Pays q (v-42-2*S.w q) (clear a) :=
  (h.mono (by linarith [S.wn (q := q)])).sub
    ((((h.send cheap_row).backwards cheap_rows).map cheap_inject).mono (by linarith))

lemma Quiet.clear (h : Quiet q a) : Quiet q (clear a) :=
  fun v => (h (v+42+2*S.w q)).clear.mono (by linarith)

/-- Metric-side source for a temporal-gauge retarded response. -/
def aim (a : Wire S M) :=
  Rev a - Gauge (back cols (map take (Rev a)))

lemma Chop_aim (h : Div a = 0) : Chop (aim a) = Dal a := by
  rw [aim, map_sub, Chop_rev h, Chop_gauge, sub_zero]

lemma take_gauge (x : Wire S V) : map take (Gauge x) = op cols x := by
  rw [op_eq, op_eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ => Wire.ext fun _ _ => rfl

lemma aim_row (a : Wire S M) (y) : row 0 (aim a y) = 0 := by
  have e : map take (aim a) = 0 := by
    rw [aim, map_sub, take_gauge, op_back cols0 cols_nil, sub_self]
  apply adjust_inj
  rw [map_zero]
  exact congrArg (eval y) e

lemma Shape.aim (h : Shape a) : Shape (aim a) :=
  h.reverse.sub (gauge_shape ((h.reverse.pair.map take_reflect).backwards cols_match))

lemma Pays.aim (h : Pays q v a) : Pays q (v-42-2*S.w q) (aim a) :=
  have t := h.map cheap_reverse
  (t.mono (by linarith [S.wn (q := q)])).sub
    ((((t.map cheap_take).backwards cheap_cols).send cheap_gauge).mono (by linarith))

lemma Quiet.aim (h : Quiet q a) : Quiet q (aim a) :=
  fun v => (h (v+42+2*S.w q)).aim.mono (by linarith)

/-! ## Symbol -/

/-- Outgoing frequency. -/
def nullDir (n : KS2) := ktx 1 (-n.val)

variable {n : KS2} {H : M}

lemma null_eq : nullDir n = u + e n := by
  funext i
  cases i using Fin.cases <;> simp [nullDir, u, e]

def nullJet (n : KS2) (H : M) (i j) := nullDir n i • nullDir n j • H

lemma jet_plane : nullJet n H = d2 n H H H := by
  funext i j
  simp only [nullJet, null_eq, Pi.add_apply, add_smul, d2, d1]

lemma dal_null : ∑ i, ∑ j, d i j • nullJet n H i j = 0 := by
  rw [jet_plane]
  have q : Wall.box (d2 n H H H) = 0 := box_plane.trans (neg_add_cancel _)
  unfold Wall.box at q
  simp [d, eta_apply, ite_smul, q]

lemma null_Z (h : H.IsSymm) :
    (∑ i, ∑ j, Z i j (nullJet n H i j)) = 0 ↔ ric (d2 n H H H) = 0 := by
  rw [jet_plane, Z_sum _ (d2_symm h h h) d2_comm]
  constructor
  · intro e
    rw [← rev_rev (ric _), e, map_zero]
  · intro e
    rw [e, map_zero]

lemma null_TT (h : TT n H) : ∑ i, ∑ j, Z i j (nullJet n H i j) = 0 := by
  rw [null_Z h.symm, ric_plane, h.time, h.norm, h.trace]
  simp

lemma TT_null (h : H.IsSymm) (r : row 0 H = 0)
    (z : ∑ i, ∑ j, Z i j (nullJet n H i j) = 0) : TT n H := by
  have row0 (i) : H 0 i = 0 := congrFun r i
  have hu : H *ᵥ u = 0 := by
    funext i
    simp [Matrix.mulVec, dotProduct, u, Pi.single_apply]
    rw [h.apply, row0]
  have he : (H *ᵥ e n) 0 = 0 := by simp [Matrix.mulVec, dotProduct, row0]
  rw [null_Z h, ric_plane, hu] at z
  rw [add_sub_cancel_right] at z
  have ez : e n 0 = 0 := rfl
  have u0 : u 0 = 1 := by simp [u]
  have g (i) : (H *ᵥ e n) i = tr H * u i + tr H * e n i := by
    simpa only [sy, Wall.sq, Matrix.vecMulVec, Matrix.of_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Pi.zero_apply,
      u0, ez, he, zero_mul, mul_zero, one_mul, add_zero, sub_zero, sub_eq_zero] using
      congrArg (fun Y : M => Y 0 i) z
  have tr0 : tr H = 0 := by simpa [u0, ez, he] using (g 0).symm
  refine ⟨h, hu, funext fun i => ?_, tr0⟩
  rw [g, tr0, zero_mul, zero_mul, add_zero]
  rfl

/-! ## Comparing with purely stationary differentiation -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {RA : Type} [Reps A RA] [AddCommGroup RA] [Module ℝ RA] [RepsCart A RA]
def spatial (i : Ix) (a : Wire S A) := if i = 0 then 0 else D i a

def dryChop (a : Wire S M) := ∑ i, ∑ j, map (Z i j) (spatial i (spatial j a))
def dryDiv (a : Wire S M) := ∑ i, map (row i) (spatial i a)

lemma Pays.minus_dryDiv (h : Pays q v a) : Pays q v (Div a - dryDiv a) := by
  rw [op_eq, dryDiv, ← Finset.sum_sub_distrib]
  apply Pays.sum
  intro i _
  rw [spatial]
  split
  · subst i
    rw [map_zero, sub_zero]
    exact h.dt.map (cheap_row 0)
  · rw [sub_self]
    exact .zero

lemma Pays.minus_dryChop (h : Pays q v a) : Pays q (v-S.w q) (Chop a - dryChop a) := by
  rw [Chop_eq, dryChop]
  simp_rw [← Finset.sum_sub_distrib, ← map_sub]
  refine Pays.sum fun i _ => Pays.sum fun j _ => Pays.map ?_ (cheap_Z i j)
  rw [spatial]
  split
  · subst i
    rw [sub_zero]
    exact (h.D j).dt
  rw [spatial]
  split
  · subst j
    rw [map_zero, sub_zero]
    exact h.dt.D _
  · rw [sub_self]
    exact .zero

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center
