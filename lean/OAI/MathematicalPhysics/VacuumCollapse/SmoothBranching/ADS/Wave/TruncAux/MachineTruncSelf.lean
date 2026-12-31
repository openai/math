module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux.MachineTruncRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI

/-!
# Single-site flat interaction

Proves `Single.Mixed`, `Single.Covariance`, `Single.LogLaw`.

* Crop both carrier-label integrals in the cubic operator to a bounded grid,
  `drum` on label pairs, for lift and arc arguments. Coarse bandwidth
  (without asserting the annulus condition). Commuting an inner product
  through this integral.
* Expand the associated quartic form completely on the cropped grid,
  with a delta constraint. Thus pair symmetries lift from `Pack.af`:
  even at zero occupation the weight is symmetric on resonant terms.
  For the derivative, difference first one pair then the other, using a
  difference quotient extending to an arc.
* Covariance laws are summand-by-summand.
* Separated row frequencies give off-diagonal vanishing, reducing the
  log slope to just two diagonal-type terms (`bump`). This holds for cased
  packets, using here also spatial inversion symmetry.

No use yet of the station gradient comparison (for sharp width retention).
All theories here and in the sequel are lower-level interfaces,
used as instance parameters in the proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side
open Pack
open scoped ComplexConjugate

-- This proof-internal module uses a common bundle of lower-level APIs.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI]
variable [MomentTheory] [TubeTheory] [FitTheory]
variable [AFTheory] [KIPTheory]

variable {P R : Type} [Reps P R] {U : Set P}

section
variable {p : ℝ} {μ : MeasureZ P} [μ.Finite] {f : P → Rad}

theorem kip2_int {x : Rad} (hx : Lifts x)
    (hf : ∀ a ∈ μ.set, Band p (f a)) (lf : LiftPacket f μ.set) :
    kip2 x (fun z => ∫ᶻ a, f a z ∂μ) = ∫ᶻ a, kip2 x (f a) ∂μ := by
  refine kip2_integralZ hx (lf.mono fun _ h => h.1) ?_
  apply SupportFamilyZ.uncurry_of_compact _ μ.compact_set
  obtain ⟨s,hs,g⟩ := KModel.price_crop (A := Sp) (-p)
  exact ⟨s,hs,Set.subset_univ _, fun a ha z _ h => g z ((hf a ha).support z h)⟩

theorem band_int (hf : ∀ a ∈ μ.set, Band p (f a)) (lf : LiftPacket f μ.set) :
    Band p (fun z => ∫ᶻ a, f a z ∂μ) where
  lifts := by zmove [@LiftsOn.integralZ_finite, lf]; zside
  support z := by
    contrapose!
    intro hz
    exact (integralZ_congr fun a ha => not_ne_iff.mp
      (mt ((hf a ha).support z) hz)).trans (integralZ_zero μ)
  hol z := hol_integralZ (fun a ha => (hf a ha).hol z) fun _ _ =>
    LiftsOn.integrableZ (by zmove [lf]; zside)

theorem csmul_int {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module KC B] [SMulCommClass K KC B] (ν : MeasureZ P) (f : P → B) (c : KC) :
    c • integralZ ν f = ∫ᶻ a, c • f a ∂ν :=
  map_integralZ ν f (c • LinearMap.id)

theorem helic_int (hf : ∀ a ∈ μ.set, helic (f a)) : helic (fun z => ∫ᶻ a, f a z ∂μ) := by
  intro θ z j
  dsimp only
  rw [integralZ_apply, integralZ_apply, ← smul_eq_mul, csmul_int]
  exact integralZ_congr fun a ha => hf a ha θ z j

variable {x y : Rad}

theorem band_sub (hx : Band p x) (hy : Band p y) : Band p (x - y) where
  lifts := hx.lifts.sub hy.lifts
  hol z := (hx.hol z).sub (hy.hol z)
  support z := by
    contrapose!
    intro h
    rw [Pi.sub_apply, not_ne_iff.mp (mt (hx.support z) h),
      not_ne_iff.mp (mt (hy.support z) h), sub_zero]

theorem band_smul (hx : Band p x) (a : K) : Band p (a • x) where
  lifts := (LiftsOn.const a).smul hx.lifts
  hol z := (Hol.const a).smul (hx.hol z)
  support z h := hx.support z fun e => h (by simp [e])

theorem joint_ip {g : P → Rad} (hg : ∀ a ∈ U, Band p (g a))
    (lf : LiftPacket f U) (lg : LiftPacket g U) :
    LiftsOn (fun a => kip2 (f a) (g a)) U :=
  liftsOn_kip2 (lf.mono fun _ h => h.1) (lg.mono fun _ h => h.1)
    fun a ha z _ => (hg a ha).support z

end

/-! ## Grid arithmetic -/

variable {w u v r : Word}

theorem gap_small (w u v : Word) : afGap w u v ≤ 3 := by
  unfold afGap
  have := satDeg_le u
  have := satDeg_le v
  have := satDeg_le (u + v - w)
  omega

theorem gap_comm (w u v : Word) : afGap w u v = afGap w v u := by
  unfold afGap
  rw [add_comm u, add_comm (satDeg u)]

open Ultra in
theorem gap_joint :
    LiftsOn (fun p : K × Word × Word × Word =>
        p.1 ^ afGap p.2.1 p.2.2.1 p.2.2.2)
      {p | IntWord p.2.1 ∧ IntWord p.2.2.1 ∧ IntWord p.2.2.2} := by
  refine ⟨fun x => x.1 ^ ((satDegRaw x.2.2.1 + satDegRaw x.2.2.2 +
    satDegRaw (x.2.2.1 + x.2.2.2 - x.2.1) - satDegRaw x.2.1) / 2), ?_⟩
  rintro p ⟨hw,hu,hv⟩ x h
  refine reads_pow_ev h.fst ?_
  have sw := h.snd.fst
  have su := h.snd.snd.fst
  have sv := h.snd.snd.snd
  filter_upwards [satDeg_ev hw sw, satDeg_ev hu su, satDeg_ev hv sv,
    satDeg_ev ((hu.add hv).sub hw) ((su.add sv).sub sw)] with i h1 h2 h3 h4
  simp only [h1, h2, h3, h4, afGap]

def pin (u : Word) : K := if u = 0 then 1 else 0

abbrev Words := {w | IntWord w}

theorem pin_joint : LiftsOn pin Words := by
  have e : pin = fun u => ∏ j, (0 : K) ^ satDeg (fun _ => u j) := by
    funext u
    unfold pin
    split
    · next h =>
      subst u
      exact (Finset.prod_eq_one fun _ _ => show (0 : K) ^ satDeg 0 = 1 by simp).symm
    · next h =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow (mt satDeg_eq_zero.mp hj))).symm
  rw [e]
  generalize (Finset.univ : Finset Clr) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    apply LiftsOn.mul _ ih
    zmove [liftsOn_pow_satDeg]
    exact fun _ h _ => h _

/-! ## Two-word crop -/

abbrev drum := readZ.prod readZ

theorem drum_mass : Price 0 drum.mass := by
  rw [drum, MeasureZ.prod_mass]
  simpa only [add_zero] using mass_readZ.mul mass_readZ

theorem int_drum {B S : Type} [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : Word × Word → B} (lf : LiftsOn f (Words ×ˢ Words))
    (sf : ∀ u v, f (u,v) ≠ 0 → Short u ∧ Short v) :
    (∫ᶻ u, (∫ᶻ v, f (u,v) ∂gridZ) ∂gridZ) = integralZ drum f := by
  rw [drum, integralZ_prod]
  trans ∫ᶻ u, (∫ᶻ v, f (u,v) ∂readZ) ∂gridZ
  · apply integralZ_congr
    intro u hu
    exact gridZ_eq_readZ (by zmove [lf]; exact fun _ h => ⟨gridZ_word.mp hu,h⟩)
      fun v _ h => (sf u v h).2
  · apply gridZ_eq_readZ
    · exact LiftsOn.integralZ_finite (lf.mono fun _ h => ⟨h.1, int_readZ h.2⟩)
    · intro u _
      contrapose!
      intro h
      exact (integralZ_congr fun v _ => not_ne_iff.mp
        (fun he => h (sf u v he).1)).trans (integralZ_zero readZ)

/-! ## Summands -/

def germ (L lam : K) (X Y Z : Sheaf) (w : Word) (i : Word × Word) : Rad :=
  lam ^ afGap w i.1 i.2 • af L (X i.1) (Y i.2) (Z (i.1 + i.2 - w))

theorem liftPacket_smul {x : P → Rad} {f : P → K} (lf : LiftsOn f U)
    (lx : LiftPacket x U) : LiftPacket (fun a => f a • x a) U := by
  zmove [lf, lx]
  zside

theorem germ_joint {X Y Z : P → Sheaf} {w : P → Word} {i : P → Word × Word}
    {L lam : P → K}
    (hx : ∀ a ∈ U, (X a).Plain) (hy : ∀ a ∈ U, (Y a).Plain) (hz : ∀ a ∈ U, (Z a).Plain)
    (hw : ∀ a ∈ U, IntWord (w a)) (hi : ∀ a ∈ U, i a ∈ Words ×ˢ Words)
    (lL : LiftsOn L U) (ll : LiftsOn lam U)
    (lx : Sheaf.Joint X U) (ly : Sheaf.Joint Y U) (lz : Sheaf.Joint Z U)
    (lw : LiftsOn w U) (li : LiftsOn i U) :
    LiftPacket (fun a => germ (L a) (lam a) (X a) (Y a) (Z a) (w a) (i a)) U := by
  unfold germ
  apply liftPacket_smul
  · zmove [gap_joint, ll, lw, li]
    exact fun _ h => ⟨hw _ h, hi _ h⟩
  · exact af_laws.lifts (fun a h => ((hx a h).band _).band) (fun a h => ((hy a h).band _).band)
      (fun a h => ((hz a h).band _).band) lL
      (lx.atWord li.fst fun a h => (hi a h).1) (ly.atWord li.snd fun a h => (hi a h).2)
      (lz.atWord ((li.fst.add li.snd).sub lw) fun a h =>
        (IntWord.add (hi a h).1 (hi a h).2).sub (hw a h))

variable (L lam : K) {X Y Z W : Sheaf}
theorem af_scale (x y z : Rad) (a b c : K) :
    af L (a • x) (b • y) (c • z) = (a*b*c) • af L x y z := by
  rw [← algebraMap_smul KC a, ← algebraMap_smul KC b, ← algebraMap_smul KC c,
    af_smul_fst, af_smul_snd, af_smul_thd,
    show conj (algebraMap K KC c) = algebraMap K KC c from KC.conj_ofK c]
  rw [algebraMap_smul, algebraMap_smul, algebraMap_smul, mul_smul, mul_smul]

@[local simp] theorem af_zero_fst (y z : Rad) : af L 0 y z = 0 := by
  simpa using af_smul_fst L 0 0 y z

@[local simp] theorem af_zero_snd (x z : Rad) : af L x 0 z = 0 := by
  simpa using af_smul_snd L 0 x 0 z

@[local simp] theorem af_zero_thd (x y : Rad) : af L x y 0 = 0 := by
  simpa using af_smul_thd L 0 x y 0

section
variable (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain)
include hx hy hz

theorem germ_support {i : Word × Word} (hn : germ L lam X Y Z w i ≠ 0) :
    Short i.1 ∧ Short i.2 ∧ Short (i.1 + i.2 - w) ∧ Short w := by
  have sx : Short i.1 := hx.short fun e => hn (by simp [germ, e])
  have sy : Short i.2 := hy.short fun e => hn (by simp [germ, e])
  have sz : Short (i.1 + i.2 - w) := hz.short fun e => hn (by simp [germ, e])
  exact ⟨sx,sy,sz,by simpa using (sx.add sy).sub sz⟩

theorem germ_lift (w : Word) : LiftPacket (germ L lam X Y Z w) (Words ×ˢ Words) := by
  by_cases hw : Short w
  · exact germ_joint (fun _ _ => hx) (fun _ _ => hy) (fun _ _ => hz)
      (fun _ _ => hw.int) (fun _ h => h) (.const L) (.const lam)
      hx.lifts.joint hy.lifts.joint hz.lifts.joint (.const w) .id
  · have e : germ L lam X Y Z w = 0 := by
      funext i
      exact not_ne_iff.mp fun h => hw (germ_support L lam hx hy hz h).2.2.2
    rw [e]
    exact LiftsOn.const 0

theorem germ_lift_drum (w : Word) : LiftPacket (germ L lam X Y Z w) drum.set :=
  (germ_lift L lam hx hy hz w).mono fun _ h => ⟨int_readZ h.1, int_readZ h.2⟩

theorem germ_band (w : Word) (i : Word × Word) : Band (100*10) (germ L lam X Y Z w i) :=
  band_smul (af_laws.band (by norm_num) (hx.band _) (hy.band _) (hz.band _).band L) _

theorem tri_int (w : Word) :
    afTri L lam X Y Z w = fun z => ∫ᶻ i, germ L lam X Y Z w i z ∂drum := by
  funext z
  exact int_drum (f := fun i => germ L lam X Y Z w i z)
    (by zmove [germ_lift L lam hx hy hz w]; zside) fun _ _ h => by
      have s := germ_support L lam hx hy hz (fun e => h (congrFun e z))
      exact ⟨s.1, s.2.1⟩

theorem tri_support (h : ¬ Short w) : afTri L lam X Y Z w = 0 := by
  have e : germ L lam X Y Z w = 0 := by
    funext i
    exact not_ne_iff.mp fun hn => h (germ_support L lam hx hy hz hn).2.2.2
  rw [tri_int L lam hx hy hz, e]
  exact funext fun _ => integralZ_zero drum

theorem tri_band (w : Word) : Band (100*10) (afTri L lam X Y Z w) := by
  rw [tri_int L lam hx hy hz]
  exact band_int (fun i _ => germ_band L lam hx hy hz w i) (germ_lift_drum L lam hx hy hz w)

theorem tri_helic (w : Word) : helic (afTri L lam X Y Z w) := by
  rw [tri_int L lam hx hy hz]
  exact helic_int fun _ _ => (af_laws.helic (hx.band _).ess (hy.band _).ess L _).smul _

theorem tri_ip (w : Word) {b : Rad} (hb : Lifts b) :
    kip2 b (afTri L lam X Y Z w) = ∫ᶻ i, kip2 b (germ L lam X Y Z w i) ∂drum := by
  rw [tri_int L lam hx hy hz]
  exact kip2_int hb (fun i _ => germ_band L lam hx hy hz w i) (germ_lift_drum L lam hx hy hz w)

theorem tri_comm : afTri L lam X Y Z = afTri L lam Y X Z := by
  funext w z
  rw [tri_int L lam hx hy hz, tri_int L lam hy hx hz, drum]
  simp only [integralZ_prod]
  rw [integralZ_swap_finite (by zmove [germ_lift_drum L lam hx hy hz w]; exact fun _ h => h)]
  refine integralZ_congr fun v _ => integralZ_congr fun u _ => ?_
  simp only [germ]
  rw [gap_comm, af_comm, add_comm u]

end

theorem tri_price {L lam : K} (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain)
    {p a b c : ℝ} (hp : p ≤ 0) (pL : Price 0 L) (pl : Price p lam)
    (px : Price a X) (py : Price b Y) (pz : Price c Z) :
    Price (3*p + a + b + c - Single.fee) (afTri L lam X Y Z) := by
  intro w
  rw [tri_int L lam hx hy hz]
  intro z
  rw [← zero_add (3*p + a + b + c - Single.fee)]
  apply price_integralZ_finite drum_mass
  · zmove [germ_lift_drum L lam hx hy hz w]; zside
  · intro i _
    apply Price.mono
    · exact ((pl.pow _).smul (af_laws.price (by norm_num) (hx.band _).band (hy.band _).band
        (hz.band _).band (px _) (py _) (pz _) pL)) z
    · have g : (afGap w i.1 i.2 : ℝ) ≤ 3 := by exact_mod_cast gap_small ..
      unfold Single.fee
      linarith only [mul_le_mul_of_nonpos_right g hp]

theorem tri_arc {L lam : K → K} {X Y Z : K → Sheaf}
    (hx : ∀ t ∈ delta, (X t).Plain) (hy : ∀ t ∈ delta, (Y t).Plain)
    (hz : ∀ t ∈ delta, (Z t).Plain)
    (aL : Arc L) (al : Arc lam) (ax : Arc X) (ay : Arc Y) (az : Arc Z) :
    Arc (fun t => afTri (L t) (lam t) (X t) (Y t) (Z t)) := by
  intro w z
  have hh : Arc (fun t => ∫ᶻ i, germ (L t) (lam t) (X t) (Y t) (Z t) w i z ∂drum) := by
    apply arc_integralZ_finite
    · intro i _
      exact (al.pow _).smul (af_laws.arc
        (fun t h => ((hx t h).band _).band)
        (fun t h => ((hy t h).band _).band)
        (fun t h => ((hz t h).band _).band)
        aL (ax _) (ay _) (az _) z)
    · intro t h
      zmove [germ_lift_drum (L t) (lam t) (hx t h) (hy t h) (hz t h) w]
      zside
  exact hh.congr fun t h => (congrFun (tri_int (L t) (lam t) (hx t h) (hy t h) (hz t h) w) z).symm

theorem tri_joint {L lam : P → K} {X Y Z : P → Sheaf}
    (hx : ∀ t ∈ U, (X t).Plain) (hy : ∀ t ∈ U, (Y t).Plain) (hz : ∀ t ∈ U, (Z t).Plain)
    (lL : LiftsOn L U) (ll : LiftsOn lam U)
    (lx : Sheaf.Joint X U) (ly : Sheaf.Joint Y U) (lz : Sheaf.Joint Z U) :
    Sheaf.Joint (fun t => afTri (L t) (lam t) (X t) (Y t) (Z t)) U := by
  have h : Sheaf.Joint
      (fun t w z => ∫ᶻ i, germ (L t) (lam t) (X t) (Y t) (Z t) w i z ∂drum) U := by
    zmove [@LiftsOn.integralZ_finite, @germ_joint, lL, ll, lx, ly, lz] <;> try zside [hx,hy,hz]
    exact fun _ h => ⟨int_readZ h.2.1, int_readZ h.2.2⟩
  exact h.congr fun _ h =>
    (congrFun (tri_int _ _ (hx _ h.1) (hy _ h.1) (hz _ h.1) _) _).symm

theorem tri_lift (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) :
    LiftPacket (afTri L lam X Y Z) Words :=
  (tri_joint (U := Words) (fun _ _ => hx) (fun _ _ => hy) (fun _ _ => hz)
    (.const L) (.const lam) hx.lifts.joint hy.lifts.joint hz.lifts.joint).atWord
      (w := id) .id (fun _ h => h)

theorem tri_test (L lam : K) {X Y Z : Sheaf} (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain)
    {w : Word} (_hw : IntWord w) {b : Rad} (hb : Pack.RadNice b) :
    let f := fun u v => lam ^ afGap w u v • Pack.kip2 b (Pack.af L (X u) (Y v) (Z (u + v - w)))
    Pack.kip2 b (afTri L lam X Y Z w) = (∫ᶻ u, (∫ᶻ v, f u v ∂gridZ) ∂gridZ) ∧
    LiftsOn (Function.uncurry f) ({w | IntWord w} ×ˢ {w | IntWord w}) := by
  intro f
  have e : Function.uncurry f = fun i => kip2 b (germ L lam X Y Z w i) := by
    funext i
    exact (kip2_real_right ..).symm
  have h := hb.ess.1.lifts
  have g := joint_ip (fun i _ => germ_band L lam hx hy hz w i) (f := fun _ => b)
    (by zmove [h]; zside) (germ_lift L lam hx hy hz w)
  rw [e]
  refine ⟨?_,g⟩
  change _ = ∫ᶻ u, (∫ᶻ v, Function.uncurry f (u,v) ∂gridZ) ∂gridZ
  rw [e, tri_ip L lam hx hy hz w h]
  refine (int_drum g (fun u v hn => ?_)).symm
  have s := germ_support L lam hx hy hz (w := w) (i := (u,v))
    (fun e => hn (by rw [e, kip2_zero_right]))
  exact ⟨s.1,s.2.1⟩

/-! ## Quartic -/

theorem band_integrable {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Zero B] [Reps B S] [Arcs B]
    {p : ℝ} {x : A → B} (hx : Band p x) : IntegrableZ x volumeZ :=
  hx.lifts.integrable_volumeZ ⟨_,hx.support⟩

def outer (X Y Z W : Sheaf) (w : Word) : K :=
  lam ^ satDeg w * (2 * (kip2 (W w) (afTri L lam X Y Z w)).re)

theorem pow_lift (lam : K) : LiftsOn (fun w => lam ^ satDeg w) Words :=
  liftsOn_pow_satDeg.comp ((LiftsOn.const lam).pair .id) fun _ h => h

section
variable (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) (hw : W.Plain)
include hx hy hz hw

theorem outer_lift : LiftsOn (outer L lam X Y Z W) Words :=
  (pow_lift lam).mul ((LiftsOn.const 2).mul (joint_ip (U := Words) (f := W)
    (fun w _ => tri_band L lam hx hy hz w) hw.lifts (tri_lift L lam hx hy hz)).re)

theorem quart_read :
    afQuart L lam X Y Z W = integralZ readZ (outer L lam X Y Z W) := by
  rw [afQuart, budPair_comm]
  exact gridZ_eq_readZ (outer_lift L lam hx hy hz hw)
    fun w _ h => hw.short fun e => h (by simp [e])

end

theorem quart_arc {L lam : K → K} {X Y Z W : K → Sheaf}
    (hx : ∀ t ∈ delta, (X t).Plain) (hy : ∀ t ∈ delta, (Y t).Plain)
    (hz : ∀ t ∈ delta, (Z t).Plain) (hw : ∀ t ∈ delta, (W t).Plain)
    (aL : Arc L) (al : Arc lam) (ax : Arc X) (ay : Arc Y) (az : Arc Z) (aw : Arc W) :
    Arc (fun t => afQuart (L t) (lam t) (X t) (Y t) (Z t) (W t)) := by
  have h : Arc (fun t => integralZ readZ (outer (L t) (lam t) (X t) (Y t) (Z t) (W t))) := by
    apply arc_integralZ_finite _ (fun t h =>
      (outer_lift _ _ (hx t h) (hy t h) (hz t h) (hw t h)).mono (fun _ => int_readZ))
    intro w _
    exact (al.pow _).mul ((Arc.const 2).mul
      (arc_kip2 (aw w) (tri_arc hx hy hz aL al ax ay az w)
        (fun t h => band_integrable ((hw t h).band _).band)
        (fun t h => band_integrable (tri_band _ _ (hx t h) (hy t h) (hz t h) _))).re)
  exact h.congr fun t h => (quart_read _ _ (hx t h) (hy t h) (hz t h) (hw t h)).symm

/-- Expand to a quadruple integral with a delta constraint. Order bra (fourth, third),
then ket (first, second). This will give both bra symmetry and pair exchange. -/
def quad (X Y Z W : Sheaf) (j i : Word × Word) : K :=
  pin (i.1 + i.2 - (j.1 + j.2)) *
  (lam ^ satDeg j.1 * (2 * (kip2 (W j.1) (germ L lam X Y Z j.1 i)).re))

def quPower (j i : Word × Word) : ℕ :=
  (satDeg i.1 + satDeg i.2 + satDeg j.1 + satDeg j.2) / 2

theorem quad_eq (X Y Z W : Sheaf) (j i : Word × Word) :
    quad L lam X Y Z W j i =
      if i.1 + i.2 = j.1 + j.2 then
        lam ^ quPower j i * (2 * (kip2 (W j.1) (af L (X i.1) (Y i.2) (Z j.2))).re)
      else 0 := by
  simp only [quad, pin, sub_eq_zero]
  split
  · next e =>
    have g : i.1 + i.2 - j.1 = j.2 := by rw [e, add_sub_cancel_left]
    have p : quPower j i = satDeg j.1 + afGap j.1 i.1 i.2 := by
      have h := satDeg_add_sub_le i.1 i.2 j.2
      rw [show i.1 + i.2 - j.2 = j.1 by rw [e,add_sub_cancel_right]] at h
      rw [quPower, afGap, g]
      omega
    rw [germ, kip2_real_right, KC.smul_re, g, p, pow_add]
    ring
  · exact zero_mul _

section
variable (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) (hw : W.Plain)
include hx hy hz hw

theorem quad_lift : LiftsOn (Function.uncurry (quad L lam X Y Z W))
    (drum.set ×ˢ drum.set) := by
  let S := drum.set ×ˢ drum.set
  have hw₁ : ∀ k ∈ S, IntWord k.1.1 := fun _ h => int_readZ h.1.1
  have hi : ∀ k ∈ S, k.2 ∈ Words ×ˢ Words :=
    fun _ h => ⟨int_readZ h.2.1, int_readZ h.2.2⟩
  unfold Function.uncurry quad
  refine LiftsOn.mul ?_ (((pow_lift lam).comp (by zmove) (fun k h => hw₁ k h)).mul
    ((LiftsOn.const 2).mul (joint_ip (fun _ _ => germ_band L lam hx hy hz _ _) ?_ ?_).re))
  · zmove [pin_joint]
    exact fun k h => (IntWord.add (hi k h).1 (hi k h).2).sub
      ((hw₁ k h).add (int_readZ h.1.2))
  · zmove [hw.lifts]; exact fun _ h => hw₁ _ h
  · exact germ_joint (fun _ _ => hx) (fun _ _ => hy) (fun _ _ => hz)
      hw₁ hi (.const L) (.const lam) hx.lifts.joint hy.lifts.joint hz.lifts.joint
      (by zmove) (by zmove)

theorem quart_expand :
    afQuart L lam X Y Z W =
      ∫ᶻ j, (∫ᶻ i, quad L lam X Y Z W j i ∂drum) ∂drum := by
  rw [quart_read L lam hx hy hz hw, integralZ_prod]
  refine integralZ_congr fun w h => ?_
  rw [outer, tri_ip L lam hx hy hz w (hw.band _).band.lifts, re_integral,
    ← integralZ_const_mul, ← integralZ_const_mul, integralZ_swap_finite]
  · refine integralZ_congr fun i _ => ?_
    unfold quad
    dsimp only
    by_cases hg : germ L lam X Y Z w i = 0
    · simp [hg]
    rw [gridBoxZ_eq_single (germ_support L lam hx hy hz hg).2.2.1.mem_readZ]
    · simp [pin]
    · intro r _ hr
      have : i.1 + i.2 ≠ w + r := by
        exact fun e => hr (by rw [e,add_sub_cancel_left])
      simp [pin,sub_eq_zero,this]
  · zmove [quad_lift L lam hx hy hz hw]
    exact fun _ g => ⟨⟨h,g.1⟩,g.2⟩

theorem quart_last : afQuart L lam X Y Z W = afQuart L lam X Y W Z := by
  rw [quart_expand L lam hx hy hz hw, quart_expand L lam hx hy hw hz,
    integralZ_prod readZ readZ]
  conv => rhs; rw [integralZ_prod]
  rw [integralZ_swap_finite]
  · refine integralZ_congr fun r _ => integralZ_congr fun w _ => integralZ_congr fun i _ => ?_
    simp only [quad_eq, quPower]
    rw [add_comm w, add_right_comm _ (satDeg w), kip2_af_swap
      (hx.band _).ess.1 (hy.band _).ess.1 (hw.band _).ess.1 (hz.band _).ess.1]
  · exact LiftsOn.integralZ_finite (quad_lift L lam hx hy hz hw)

theorem quart_reverse : afQuart L lam X Y Z W = afQuart L lam W Z Y X := by
  rw [quart_expand L lam hx hy hz hw, quart_expand L lam hw hz hy hx,
    integralZ_swap_finite (quad_lift L lam hx hy hz hw)]
  refine integralZ_congr fun i _ => integralZ_congr fun j _ => ?_
  rw [quad_eq, quad_eq,
    show quPower j i = quPower i j by unfold quPower; omega,
    ← kip2_af_conj (hx.band _).ess.1 (hy.band _).ess.1 (hw.band _).ess.1 (hz.band _).ess.1,
    KC.conj_re]
  simp only [eq_comm]

theorem quart_pair : afQuart L lam X Y Z W = afQuart L lam Z W X Y := by
  rw [quart_last L lam hx hy hz hw, quart_reverse L lam hx hy hw hz,
    quart_last L lam hz hw hy hx]

end

theorem quart_add (X Y Z W W' : Sheaf) :
    afQuart L lam X Y (Z+W) W' = afQuart L lam X Y Z W' + afQuart L lam X Y W W' := by
  simp only [afQuart, afTri_add_thd, budPair_bilinear.add_left]

theorem quart_secant (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain)
    {H : Sheaf} {t : K} (h : t • H = Y - Z) :
    t * afQuart L lam X X (Y+Z) H = afQuart L lam X X Y Y - afQuart L lam X X Z Z := by
  calc
    _ = afQuart L lam X X (Y+Z) Y - afQuart L lam X X (Y+Z) Z := by
        rw [afQuart, ← budPair_bilinear.smul_right, h, budPair_bilinear.sub_right]; rfl
    _ = _ := by rw [quart_add, quart_add, quart_last L lam hx hx hz hy]; ring

theorem quart_grad (lam : K) {X : K → Sheaf} (hx : ∀ t ∈ delta, (X t).Plain) (ax : Arc X) :
    HasDifZ (fun t => afAction lam (X t)) 0 1
    (budPair lam (afG lam (X 0)) (difZ X 0 1)) := by
  obtain ⟨ad,hd⟩ := secant Sheaf.solid_plain ax hx
  have h0 := hx _ zero_mem_delta
  let g := fun t => (afQuart 0 lam (X t) (X t) (X t + X 0) (shiftZ X t) +
    afQuart 0 lam (X 0) (X 0) (X t + X 0) (shiftZ X t)) * 4⁻¹
  have e : g 0 = afQuart 0 lam (X 0) (X 0) (X 0) (difZ X 0 1) := by
    unfold g
    rw [quart_add, show shiftZ X 0 = difZ X 0 1 by simp [shiftZ]]
    ring
  change HasDifZ _ 0 1 (afQuart 0 lam (X 0) (X 0) (X 0) (difZ X 0 1))
  rw [← e]
  apply hasDif_of_slope
  · have h : ∀ t ∈ delta, (X t + X 0).Plain := fun t h => (hx t h).add h0
    have a : Arc (fun t => X t + X 0) := fun w z => (ax w z).add (.const _)
    exact ((quart_arc hx hx h hd (.const 0) (.const lam) ax ax a ad).add
      (quart_arc (fun _ _ => h0) (fun _ _ => h0) h hd (.const 0) (.const lam)
        (.const _) (.const _) a ad)).mul (.const _)
  · intro t ht
    have h := hx t ht
    unfold g
    rw [← mul_assoc, mul_add, quart_secant _ _ h h h0 (smul_shiftZ X t),
      quart_secant _ _ h0 h h0 (smul_shiftZ X t), quart_pair _ _ h h h0 h0,
      afAction_eq, afAction_eq]
    ring

/-! ## Spike input and satellite inflation -/

theorem tri_single (L lam : K) {u v : Word} (hu : IntWord u) (hv : IntWord v) (r : Word)
    (x y z : Rad) :
    afTri L lam (Pi.single u x) (Pi.single v y) (Pi.single r z) =
    Pi.single (u + v - r) (lam ^ afGap (u + v - r) u v • Pack.af L x y z) := by
  funext w b
  unfold afTri
  rw [gridZ_eq_single, gridZ_eq_single]
  · rw [Pi.single_eq_same, Pi.single_eq_same]
    by_cases hw : w = u + v - r
    · subst w; simp
    · rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne (show u+v-w ≠ r by
        intro e; exact hw (by rw [← e,sub_sub_cancel]))]
      simp
  · exact gridZ_word.mpr hv
  · intro _ _ h
    simp [h]
  · exact gridZ_word.mpr hu
  · intro _ _ h
    simp [h]

theorem tri_inflate (L lam a : K) {X Y Z : Sheaf} (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) :
    afTri L lam (X.inflate a) (Y.inflate a) (Z.inflate a) =
    (afTri L (lam * a ^ 2) X Y Z).inflate a := by
  funext w
  change _ = a ^ satDeg w • _
  by_cases hw : Short w
  · funext z
    rw [Pi.smul_apply, afTri, afTri, ← integralZ_smul]
    refine integralZ_congr fun u hu => ?_
    rw [← integralZ_smul]
    refine integralZ_congr fun v hv => ?_
    have i := gridZ_word.mp hu
    have j := gridZ_word.mp hv
    have e := satDeg_mul_gap a i j ((i.add j).sub hw.int)
    rw [sub_sub_cancel] at e
    unfold Sheaf.inflate
    rw [af_scale, Pi.smul_apply, smul_smul, smul_smul, mul_pow, ← e,
      mul_left_comm (a ^ satDeg w)]
    rfl
  · rw [tri_support L lam (hx.inflate a) (hy.inflate a) (hz.inflate a) hw,
      tri_support _ _ hx hy hz hw, smul_zero]

theorem mixed : Single.Mixed where
  test := tri_test
  comm := tri_comm
  last := quart_last
  pair := quart_pair
  tri_price := tri_price
  tri_arc := tri_arc
  tri_joint := tri_joint
  quart_arc := quart_arc
  grad := quart_grad
  single := tri_single
  inflate := tri_inflate

/-! ## Covariance -/

theorem log_act (r : KS3) (α : Word) (L lam : K) {X : Sheaf} (hx : X.Plain) :
    afLog L lam (X.act r α) = (afLog L lam X).act r α := by
  funext w z
  rw [Sheaf.act, Pi.smul_apply, rspin, afLog, afLog, csmul_int]
  refine integralZ_congr fun u _ => ?_
  rw [csmul_int]
  refine integralZ_congr fun v _ => ?_
  unfold Sheaf.act
  rw [af_smul_fst, af_smul_snd, af_smul_thd,
    af_laws.rspin (hx.band u).ess.1 (hx.band v).ess.1 (hx.band _).ess.1,
    ← mul_smul, ← mul_smul, KC.conj_phase, ← KC.phase_add, ← KC.phase_add,
    dotProduct_sub, dotProduct_add, neg_sub, add_sub_cancel,
    Pi.smul_apply, smul_comm (_ : K)]
  rfl

theorem log_shift {t : K} (_ht : Price 100 t) (L lam : K) {X : Sheaf} (hx : X.Plain) :
    afLog L lam (X.shift t) = (afLog L lam X).shift t := by
  funext w z
  rw [Sheaf.shift, rshift, afLog, afLog, csmul_int]
  refine integralZ_congr fun u _ => ?_
  rw [csmul_int]
  refine integralZ_congr fun v _ => ?_
  unfold Sheaf.shift
  rw [af_laws.rshift (hx.band u).ess.1 (hx.band v).ess.1 (hx.band _).ess.1, rshift,
    smul_comm (_ : K)]

theorem log_dil {a : K} (ha : Price 100 (a - 1)) (L lam : K) {X : Sheaf} (hx : X.Plain) :
    afLog L lam (X.dil a) = a⁻¹ • (afLog (L - K.log a) lam X).dil a := by
  funext w z
  have h := pos_dil ha
  rw [Pi.smul_apply, Pi.smul_apply, Sheaf.dil, Pi.smul_apply, rdil,
    smul_comm a.sqrt a, inv_smul_smul₀ h.ne', afLog, afLog, ← integralZ_smul]
  refine integralZ_congr fun u _ => ?_
  rw [← integralZ_smul]
  refine integralZ_congr fun v _ => ?_
  unfold Sheaf.dil
  rw [af_scale, af_laws.rdil (hx.band u).ess.1 (hx.band v).ess.1 (hx.band _).ess.1 _ h,
    Pi.smul_apply, Pi.smul_apply, rdil, ← sq, K.sq_sqrt h.le, smul_comm a.sqrt (_ ^ _)]
  simp only [smul_smul]
  congr 1
  field_simp

theorem covariance : Single.Covariance where
  act := log_act
  shift := log_shift
  dil := log_dil

/-! ## Log slope -/

variable [Echo.Rays.Theory]
variable {C : Canopy} {ext : Bool} {p : ℝ}

theorem tight_orth (hc : C.Firm ext p) (hne : u ≠ v)
    (hx : X.Tight C ext p) (hy : Y.Tight C ext p) :
    kip2 (X u) (Y v) = 0 := by
  by_cases ex : X u = 0
  · rw [ex, kip2_zero_left]
  by_cases ey : Y v = 0
  · rw [ey, kip2_zero_right]
  have su := hx.shot ex
  have sv := hy.shot ey
  have ru := hc.ready.rowPair su
  have rv := hc.ready.rowPair sv
  obtain ⟨b,hb,eb⟩ := hc.valid
  have d : ∀ {i j}, i ≤ b → j ≤ b → RowGood p (C.row i u) → RowGood p (C.row j v) →
      ∀ {x y}, Tube p (C.row i u) x → Tube p (C.row j v) y → kip2 x y = 0 := by
    intro i j hi hj ri rj
    refine TubeTheory.kip2_zero_of_nofreq ri rj rfl (fun φ h => ?_)
    exact Echo.Rays.Theory.row_freq hb su.1 sv.1 hne hi hj φ
      (h.high (by linarith only [hc.tier.2]))
  obtain ⟨_,_,hx,kx,x⟩ := hx.tube u
  obtain ⟨_,_,hy,ky,y⟩ := hy.tube v
  have ob := Bool.false_le b
  rw [x,y, kip2_add_left, kip2_add_right, kip2_add_right,
    d ob ob ru.fst rv.fst hx hy, d ob eb ru.fst rv.snd hx ky,
    d eb ob ru.snd rv.fst kx hy, d eb eb ru.snd rv.snd kx ky]
  simp

theorem mass_orth (hc : C.Firm ext p) (hne : u ≠ v)
    (hx : X.Tight C ext p) (hy : Y.Tight C ext p) :
    kip2 (X u) (mADens 1 (Y v)) = 0 := by
  rw [← apply_one]
  simpa only [Trio.bend] using tight_orth hc hne hx (bends.tight hc (one_good p) hy)

theorem mass_real {x : Rad} (hx : RadNice x) :
    kip2 x (mADens 1 x) = waveMass x := by
  have e : conj (kip2 x (mADens 1 x)) = kip2 x (mADens 1 x) := by
    rw [kip2_conj_symm]
    exact (by simpa using (dens_laws.adj (w := 1) (SmoothZ.const _) hx hx).symm)
  refine KC.ext (by rw [KC.ofK_re]; rfl) ?_
  have h := congrArg KC.im e
  rw [KC.conj_im] at h
  rw [KC.ofK_im]
  linarith

section
variable (hc : C.Firm ext p) (hx : X.Tight C ext p)
include hc hx

def bump (X : Sheaf) (w u v : Word) : Rad :=
  if u = w then (lam ^ satDeg v * waveMass (X v)) • mADens 1 (X w) else 0

theorem bump_eq :
    lam ^ afGap w u v • (kip2 (X (u+v-w)) (mADens 1 (X v)) • mADens 1 (X u)) =
      bump lam X w u v := by
  unfold bump
  split
  · next h =>
    subst u
    have g : afGap w w v = satDeg v := by rw [afGap, add_sub_cancel_left]; omega
    rw [g, add_sub_cancel_left, mass_real ((hx.plain hc.ready).band _).nice, mul_smul]
    exact congrArg (_ • ·) (algebraMap_smul KC _ _)
  · next h =>
    have hn : u+v-w ≠ v := fun e => h (add_right_cancel (by
      rw [sub_eq_iff_eq_add.mp e, add_comm v]))
    rw [mass_orth hc hn hx hx, zero_smul, smul_zero]

theorem germ_log (w u v : Word) :
    germ L lam X X X w (u,v) = germ 0 lam X X X w (u,v) +
      (L/2) • (bump lam X w u v + bump lam X w v u) := by
  dsimp only [germ]
  have s := fun w => ((hx.plain hc.ready).band w).ess.1
  have e := af_addL_even (s u) (s v) (s (u+v-w)) (hx.flip _) (hx.flip _) (hx.flip _) 0 L
  rw [zero_add] at e
  rw [e, smul_add, smul_comm (lam ^ _) (L/2), smul_add (lam ^ _), bump_eq lam hc hx,
    gap_comm w u v, add_comm u, bump_eq lam hc hx]

end

section
variable (X) (hw : IntWord w)
include hw

theorem bump_int (z : Sp) :
    (∫ᶻ u, (∫ᶻ v, bump lam X w u v z ∂gridZ) ∂gridZ) =
      budMass lam X • mADens 1 (X w) z := by
  rw [gridZ_eq_single (gridZ_word.mpr hw)]
  · simp only [bump, ite_true, Pi.smul_apply, integralZ_smul_const]
    rfl
  · intro u _ h; simp [bump,h]

theorem bump_int' (z : Sp) :
    (∫ᶻ u, (∫ᶻ v, bump lam X w v u z ∂gridZ) ∂gridZ) =
      budMass lam X • mADens 1 (X w) z := by
  rw [budMass, ← integralZ_smul_const]
  refine integralZ_congr fun u _ => ?_
  rw [gridZ_eq_single (gridZ_word.mpr hw)]
  · rw [bump, ite_eq_left rfl, Pi.smul_apply]
  · intro v _ h; simp [bump,h]

end

theorem tri_grid (X Y Z : Sheaf) (w : Word) (z : Sp) :
    afTri L lam X Y Z w z =
      ∫ᶻ u, (∫ᶻ v, germ L lam X Y Z w (u,v) z ∂gridZ) ∂gridZ := rfl

theorem logs : Single.LogLaw where
  orth hc _ _ hne _ _ hx hy := mass_orth hc hne hx hy
  slope L lam X h := by
    obtain ⟨_,_,hc,hx⟩ := h
    have s := hx.plain hc.ready
    funext w
    rw [afG, ← afTri_diag, ← afTri_diag, Pi.add_apply, Pi.smul_apply, Trio.bend, apply_one]
    by_cases hw : Short w
    · funext z
      rw [Pi.add_apply, Pi.smul_apply, tri_grid, tri_grid]
      simp only [germ_log L lam hc hx, Pi.add_apply, Pi.smul_apply, integralZ_add,
        integralZ_smul, bump_int lam X hw.int, bump_int' lam X hw.int]
      rw [← two_smul K, smul_smul, div_mul_cancel₀ _ (by norm_num), smul_smul]
    · have : X w = 0 := not_ne_iff.mp fun e => hw (s.short e)
      rw [tri_support L lam s s s hw, tri_support 0 lam s s s hw, this]
      funext z
      simp [mADens]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux
