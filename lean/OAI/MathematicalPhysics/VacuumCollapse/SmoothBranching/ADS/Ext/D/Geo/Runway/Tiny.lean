module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.RayShort
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Tiny flows and local inversion; the Flyer

Proves the short-flight result `Short` in preparation for optical
charts in the annulus (ADS `dann`, `bchirp`). Works over the Zoom
field.

* Generic **tiny IVP**, `Tick`. Autonomous field fair at positive
  fee r (or r = 0), time fee q > 2r. The field has size price -r
  and is analytic throughout the r-disc. Thus the path stays in the
  disc (velocity cost fits), with tiny exponent in Gronwall (the
  spatial Lipschitz norm has price -2r up to slack). We get uniqueness,
  holomorphicity on the full indicated space and time discs, and
  a renderer, by the flow API.
* Generic **IFT** at a center, `Pad`. Both the derivative and a
  proposed inverse cost nothing on prices. We can identify a disc on
  which we have a bijection, given a wider size bound. Holomorphic
  both ways; `Strip` thus controls differences and derivatives. For
  the local K proof the seed can be any point in that disc; we require
  a seed as a function of the target to help spell out a renderer.
* Basic geometry of the pocket metric on the `Hall` (depth narrow).
  No T,Z,Y bounds needed. `Airport` names the regularity and the choice
  of a positive width together.
* `Flight`: apply the tiny IVP directly to geodesics in the pocket on
  the given annulus. We then prove the first-variation identities by
  differentiation in K.
* `providesShort`: package with renderer.

For use here by the Ray construction. Clients who need just short
flight can import the interface `Short` instead.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
open scoped RealArith
open Ultra ZoomCalc Set
open scoped Matrix

section
variable [Zoom] {r q : ℝ}

/-! ## Flow -/

def spanT (q : ℝ) : Set K := {s | High q s}

theorem spanT_disc : spanT q = disc q (0 : K) :=
  Set.ext fun _ => by rw [mem_disc, sub_zero]; rfl

theorem spanT_near {s : K} (hs : s ∈ spanT q) : NearZ s (spanT q) := by
  rw [spanT_disc] at *
  exact ⟨q, disc_subset hs⟩

theorem spanT_connected : (spanT q).OrdConnected where
  out' a ha b hb x hx := by
    rcases le_total x 0 with h | h
    · exact High.of_abs_le ha (by rw [abs_of_nonpos h]; exact (neg_le_neg hx.1).trans (neg_le_abs _))
    · exact High.of_abs_le hb (by rw [abs_of_nonneg h]; exact hx.2.trans (le_abs_self _))

section Tick
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

structure Tick (r q : ℝ) (F : A → A) (x : A) : Prop where
  fair : FairZ r x F
  tiny : 2 * r < q

def march (F : A → A) (p : A × K) : A := flowZ (fun _ => F) 0 p.1 p.2

def marchReal (f : R → R) (p : R × ℝ) : R := Render.flow (fun _ => f) 0 p.1 p.2

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem march_zero (F : A → A) (x : A) : march F (x, 0) = x := flowZ_self _ _ _

namespace Tick
variable {F : A → A} {x : A} (h : Tick r q F x)
include h

omit [Module K A] [Cart A] in
theorem le : r ≤ q := by rarith [h.tiny, h.fair.nonneg]

variable [ArcTheory] [GenericTheory]

private theorem soft :
    FlowSoftZ (fun _ => F) (spanT q) (fun _ => disc r x) (fun _ => mon (-q)) := by
  apply FlowSoftZ.of_limited
  · exact h.fair.hol.lifts_disc.comp LiftsOn.id.snd (fun _ hz => hz.2)
  · exact fun _ _ => (h.fair.hol.priceLip_disc h.fair.bound).sizeLip
      (by rarith [h.tiny]) (mon_pos _).le (ExactPrice.mon _).low
  · exact .const _
  · exact fun _ _ => (mon_pos _).le
  · intro a b hab
    use 1
    rw [integralZ_const, boxZ_mass_k, map_one]
    have ht : High q (b - a) := High.sub (hab right_mem_uIcc) (hab left_mem_uIcc)
    simpa using (ht.smul_price (Price.mon (-q))).abs_lt_mon.le

variable [SolveTheory]

theorem ivp {y} (hy : y ∈ disc r x) :
    FlowZ (fun _ => F) (fun t => march F (y, t)) (spanT q) ∧
    MapsTo (fun t => march F (y, t)) (spanT q) (disc r x) := by
  refine h.soft.ivp_disc spanT_connected High.zero (.const _) ?_
  intro t ht
  rw [defectZ, integralZ_const, boxZ_mass_k, sub_zero]
  exact (mem_disc.mp hy).sub_symm.sub
    ((High.smul_price ht (h.fair.bound _ mem_disc_self)).mono (by rarith [h.tiny]))

theorem change {s : K} (hs : High q s) : High r (march F (x, s) - x) :=
  (h.ivp mem_disc_self).2 hs

theorem hol : Hol (march F) (disc r x ×ˢ spanT q) := by
  intro a ha ma
  have sub : ∀ s ∈ delta, uIcc (0 : K) (a s).2 ⊆ spanT q :=
    fun s hs => spanT_connected.uIcc_subset High.zero (ma hs).2
  exact arc_solution_moving (F := fun _ _ => F) (a := fun _ => 0) (d := r)
    (y := fun s t => march F ((a s).1, t)) (b := fun s => (a s).2) (c := fun _ _ => x)
    (fun s hs => (h.ivp (ma hs).1).1.toSolvesZ.mono (sub s hs))
    (fun s hs => ⟨_, h.soft.restrict_time (sub s hs)⟩)
    (fun _ _ => .const _)
    (fun s hs _ ht => (h.ivp (ma hs).1).2 (sub s hs ht))
    (fun _ _ => .const _)
    (fun _ _ _ hz mz => (ha.snd.sub (.const _)).smul (h.fair.hol hz mz))
    (by simpa only [march_zero] using ha.fst)

theorem discHol {s : K} (hs : High q s) :
    Hol (march F) (disc q (x, s)) := by
  apply h.hol.mono
  rw [disc_prod]
  exact Set.prod_mono (disc_anti h.le)
    (fun y hy => by simpa [spanT] using (mem_disc.mp hy).add hs)

theorem ode {s : K} (hs : High q s) :
    difZ (march F) (x, s) (0, 1) = F (march F (x, s)) := by
  have hpath := (h.ivp mem_disc_self).1.toSolvesZ.hasDifZ (spanT_near hs)
  have chain := (((HasDifZ.const x).pair HasDifZ.id (x := s) (v := 1)).comp
    ((h.discHol hs).at_disc mem_disc_self)).difZ
  exact chain.symm.trans hpath.difZ

/-- Equivariance under a translation of the state; only need check the
field identity near the launched state. -/
theorem slide {s : K} (hs : High q s) (e : A) (g : Tick r q F (x + e))
    (he : ∀ y ∈ disc r x, F (y + e) = F y) :
    march F (x + e, s) = march F (x, s) + e := by
  obtain ⟨path, track⟩ := h.ivp mem_disc_self
  have shift : SolvesZ (fun _ => F) (fun t => march F (x, t) + e) (spanT q) := by
    apply SolvesZ.of_hasDifZ
    · exact path.lifts.add (.const _)
    · exact path.lifts_rhs.congr fun t ht => (he _ (track ht)).symm
    · intro t ht
      simpa only [he _ (track ht.mem), add_zero] using (path.hasDifZ ht).add (.const e)
  have hs' := spanT_connected.uIcc_subset High.zero hs
  exact ((g.ivp mem_disc_self).1.unique hs' (shift.mono hs') (by rw [march_zero, march_zero])).symm

theorem reads {s : K} (hs : High q s)
    {f : Hy (R → R)} (m : ModelsOn F f (disc r x))
    {p : Hy (R × ℝ)} (hp : Reads (x, s) p) :
    Reads (march F (x, s)) (marchReal f p) := by
  have hs' := spanT_connected.uIcc_subset High.zero hs
  obtain ⟨path, track⟩ := h.ivp mem_disc_self
  apply (path.mono hs').reads (g := fun _ => f) (D := fun _ => disc r x)
  · exact fun _ hz _ hu => m hz.2 hu.snd
  · exact .room_disc (fun _ ht => track (hs' ht))
  · exact .zero
  · rw [march_zero]
    exact hp.fst
  · exact hp.snd

end Tick
end Tick

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] {F : A → B} {x : A}

/-! ## Inversion -/

/-- Local isofee map. No control on the value at center. -/
structure Strip (r : ℝ) (x : A) (F : A → B) : Prop where
  hol : Hol F (disc r x)
  maps : MapsTo F (disc r x) (disc r (F x))

namespace Strip
variable [ArcTheory]

theorem price (h : Strip r x F) {y z} (hy : y ∈ disc r x) (hz : z ∈ disc r x)
    (hd : Price q (y - z)) : Price q (F y - F z) := by
  have a := (h.hol.sub (.const (F x))).price_sub_disc
    (fun _ hu => (mem_disc.mp (h.maps hu)).price) hy hz hd
  rwa [sub_sub_sub_cancel_right, add_sub_cancel_left] at a

theorem dif (h : Strip r x F) {y v} (hy : y ∈ disc r x) (hv : Price q v) :
    Price q (difZ F y v) := by
  have a := (h.hol.sub (.const (F x))).price_difZ_disc
    (fun _ hu => (mem_disc.mp (h.maps hu)).price) hy hv
  rwa [(h.hol.at_disc hy).difZ_sub (.const _), difZ_const, sub_zero, add_sub_cancel_left] at a

end Strip

def spin {A B : Type} [Sub A] [Sub B] (F : A → B) (M : B → A) (y : B) (z : A) : A :=
  z - M (F z - y)

def brake (r : ℝ) (F : A → B) (M seed : B → A) (y : B) : A :=
  fixedZ (spin F M y) (disc r (seed y))

def brakeReal {R S : Type} [AddCommGroup R] [Module ℝ R] [Sub S]
    (f : R → S) (m seed : S → R) (y : S) : R :=
  Render.fixed (spin f m y) (seed y)

/-- Geometry for a local analytic bijection on a disc.
`M` is the explicit inverse to the central linearization; both lossless on prices.
One way to check the remainder hypothesis is to have a size bound
on a wider disc; see `Pad.of_wide`. -/
structure Pad (r : ℝ) (x : A) (F : A → B) (M seed : B → A) : Prop where
  hol : Hol F (disc r x)
  remainder : ∃ q, r < q ∧ ∀ z ∈ disc r x, Price q (F z - F x - difZ F x (z - x))
  left : Function.LeftInverse M (difZ F x)
  right : Function.RightInverse M (difZ F x)
  price {q : ℝ} {v} : Price q v → Price q (difZ F x v)
  price_inv {q : ℝ} {u} : Price q u → Price q (M u)
  seed_maps : MapsTo seed (disc r (F x)) (disc r x)

namespace Pad
variable {M seed : B → A}

variable [ArcTheory]

theorem of_wide {w : ℝ} (hw : w ≤ r) (hwr : 2 * w < r) (hf : Hol F (disc w x))
    (hb : ∀ z ∈ disc w x, Price 0 (F z - F x))
    (hl : Function.LeftInverse M (difZ F x)) (hr : Function.RightInverse M (difZ F x))
    (hp : ∀ {q : ℝ} {v}, Price q v → Price q (difZ F x v))
    (hm : ∀ {q : ℝ} {u}, Price q u → Price q (M u))
    (hs : MapsTo seed (disc r (F x)) (disc r x)) :
    Pad r x F M seed := by
  refine ⟨hf.mono (disc_anti hw), ⟨0 + 2 * (r - w), by rarith [hwr], fun z hz => ?_⟩, hl, hr, hp, hm, hs⟩
  have t := (hf.sub (.const (F x))).price_sub_difZ_disc hb
    (disc_anti hw hz) (mem_disc.mp hz).price
  rwa [sub_self, sub_zero, (hf.at_disc mem_disc_self).difZ_sub (.const _),
    difZ_const, sub_zero] at t

variable (h : Pad r x F M seed)
include h

omit [ArcTheory] [Cart A] in
theorem strip : Strip r x F := by
  obtain ⟨p, hp, e⟩ := h.remainder
  refine ⟨h.hol, fun z hz => ?_⟩
  obtain ⟨q, hq, v⟩ := mem_disc.mp hz
  simpa only [mem_disc, sub_add_cancel] using ((e z hz).high hp).add ((h.price v).high hq)

@[no_expose] private def lin : B →ₗ[K] A :=
  let e : A ≃ₗ[K] B :=
    { (h.hol.at_disc mem_disc_self).difZLinear with
      invFun := M
      left_inv := h.left
      right_inv := h.right }
  e.symm.toLinearMap

private theorem spun :
    Hol (fun p : B × A => spin F M p.1 p.2) (disc r (F x) ×ˢ disc r x) :=
  Hol.id.snd.sub (((h.hol.comp Hol.id.snd (fun _ hp => hp.2)).sub Hol.id.fst).linear h.lin)

/-- Freezing the linear part in Picard iteration leaves only a small
analytic remainder. The image therefore has a better-than-width price,
giving a basin by Schwarz. -/
private theorem basin {y : B} (hy : y ∈ disc r (F x)) :
    BasinZ (spin F M y) (disc r x) := by
  obtain ⟨p, hp, e⟩ := h.remainder
  obtain ⟨q, hq, d⟩ := mem_disc.mp hy
  refine .of_hol (h.spun.comp ((Hol.const y).pair Hol.id)
    (fun _ hz => ⟨hy, hz⟩)) (fun z hz => ?_) (lt_min hp hq)
  have g : Price (min p q) (difZ F x (z - x) - (F z - y)) := by
    rw [show _ - (F z - y) = y - F x - (F z - F x - difZ F x (z - x)) by abel]
    exact (d.mono (min_le_right ..)).sub ((e _ hz).mono (min_le_left ..))
  rw [spin, sub_right_comm]
  nth_rw 1 [← h.left (z - x)]
  change Price _ (h.lin _ - h.lin _)
  rw [← map_sub]
  exact h.price_inv g

omit [ArcTheory] [Cart B] in
private theorem unfold_brake {y} (hy : y ∈ disc r (F x)) :
    brake r F M seed y = fixedZ (spin F M y) (disc r x) := by
  rw [brake, disc_eq (h.seed_maps hy)]

private theorem spun_eq {z y} : spin F M y z = z ↔ F z = y := by
  rw [spin, sub_eq_self]
  rw [← show M 0 = 0 from map_zero h.lin, h.right.injective.eq_iff, sub_eq_zero]

theorem into {y} (hy : y ∈ disc r (F x)) :
    brake r F M seed y ∈ disc r x := by
  rw [h.unfold_brake hy]
  exact (h.basin hy).mem

theorem right_inv {y} (hy : y ∈ disc r (F x)) : F (brake r F M seed y) = y := by
  rw [h.unfold_brake hy]
  exact h.spun_eq.mp (h.basin hy).fixed

theorem left_inv {z} (hz : z ∈ disc r x) : brake r F M seed (F z) = z := by
  have hy := h.strip.maps hz
  rw [h.unfold_brake hy]
  exact (h.basin hy).eq hz (h.spun_eq.mpr rfl)

theorem strip_inv : Strip r (F x) (brake r F M seed) where
  hol := (hol_fixedZ_prod (fun _ => h.basin) h.spun).congr (fun _ hy => (h.unfold_brake hy).symm)
  maps := by
    rw [h.left_inv mem_disc_self]
    exact fun _ => h.into

theorem reads {R S : Type}
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [GenericTheory]
    {f : Hy (R → S)} (hf : ModelsOn F f (disc r x))
    {m : Hy (S → R)} (hm : ModelsOn M m univ)
    {y} (hy : y ∈ disc r (F x)) {t : Hy S} (ht : Reads y t)
    {s : Hy (S → R)} (hs : Reads (seed y) (s t)) :
    Reads (brake r F M seed y) (brakeReal f m s t) := by
  rw [h.unfold_brake hy]
  exact (h.basin hy).render (g := spin f m t)
    (fun _ hz _ hu => hu.sub (hm trivial ((hf hz hu).sub ht)))
    (h.seed_maps hy) hs

end Pad

/-! ## Auxiliary calculus -/

/-- An analytic invariant, stationary in the last coordinate,
equals its value on launch. -/
theorem holds [ArcTheory] {F : A × K → B} (h : Hol F (disc r (x, 0)))
    (he : ∀ z ∈ disc r (x, 0), difZ F z (0, 1) = 0) {s : K} (hs : High r s) :
    F (x, s) = F (x, 0) := by
  have hn : (x, s) ∈ disc r (x, (0 : K)) := by
    rw [disc_prod]
    exact ⟨mem_disc_self, by simpa [mem_disc] using hs⟩
  refine eq_of_price fun _ => h.price_sub_disc_of_dir ?_ hn mem_disc_self
  intro z hz
  rw [show (x, s) - (x, (0 : K)) = s • ((0 : A), (1 : K)) by ext <;> simp,
    (h.at_disc hz).difZ_dir_smul, he z hz, smul_zero]
  exact .zero

open Filter in
theorem dif_shift (u : A)
    (he : (fun z => F (z + u)) =ᶠ[nhdsZ x] F) (v) :
    difZ F (x + u) v = difZ F x v := by
  refine Eq.trans (difZ_congr_line ?_) (difZ_congr he v)
  exact Eventually.of_forall fun t => congrArg F (add_right_comm ..)

end

/-! ## Geometry of the short-flight region -/

open T.Glide Flyer

section
variable [Zoom]

/-- Corridor within metric chart. -/
def Hall (w : ℝ) (x : Vec K) : Prop := High (100 * w) (x 2)

structure Airport (b : Ann K) (w : ℝ) : Prop where
  regular : b.Regular w
  pos : 0 < w

variable {w : ℝ} {b : Ann K} {x : Vec K}

theorem Hall.disc (hx : Hall w x) {y} (hy : y ∈ disc (100 * w) x) : Hall w y := by
  unfold Hall at *
  simpa using ((mem_disc.mp hy).apply 2).add hx

namespace Airport
variable (h : Airport b w)
include h

theorem hall {p} (hp : Ready w p) : Hall w p.1 :=
  hp.1.mono (by linarith only [h.pos])

theorem band (hx : Hall w x) : x ∈ b.pocketBand := by
  let g := h.regular
  have small : High w (x 2 / b.a) := by
    rw [div_eq_mul_inv]
    exact (High.mul_price hx g.a.inv).mono (by rarith [h.pos])
  have q : Low w (b.quiet / 2) := by zprice [g.quiet.inv, g.quiet.pos.ne']
  have t := small.abs_lt q
  rw [abs_of_pos (half_pos g.quiet.pos)] at t
  apply g.near_wide
  apply g.quiet_near
  change |b.pdag + x 2 / b.a - b.p₀| < _
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt (by linarith only [g.pdag, t, g.quiet.pos])

theorem close (hx : Hall w x) : Meridian.Close (b.gPocket x) where
  symm := h.regular.pocket_symm (h.band hx)
  bound i j := by
    rw [show Meridian.mink = keta 4 by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    exact (h.regular.close (h.band hx) i j).trans (by norm_num)

theorem det [MeridianTheory] (hx : Hall w x) : (b.gPocket x).det ≠ 0 :=
  (MeridianTheory.isFrame (h.close hx) false).g_det

theorem g (hx : Hall w x) : FairZ w x b.gPocket :=
  ⟨h.pos.le, h.regular.pocket_reg.hol _ (h.band hx), h.regular.pocket_reg.val _ (h.band hx)⟩

theorem inv (hx : Hall w x) : FairZ w x (fun z => (b.gPocket z)⁻¹) :=
  ⟨h.pos.le, h.regular.pocket_inv_reg.hol _ (h.band hx), h.regular.pocket_inv_reg.val _ (h.band hx)⟩

theorem lifts : LiftsOn b.gPocket {x | Hall w x} :=
  h.regular.pocket_reg.lifts.mono (fun _ => h.band)

theorem hol_momentum {p : State} (hx : Hall w p.1) :
    Hol (momentum b) (disc w p) :=
  ((h.g hx).hol.comp Hol.id.fst (fun y (hy : y ∈ disc w p) => (mem_disc.mp hy).fst)).mulVecZ Hol.id.snd

theorem hol_kinetic {p : State} (hx : Hall w p.1) :
    Hol (kinetic b) (disc w p) := by
  unfold kinetic
  simp only [div_eq_mul_inv]
  exact ((h.hol_momentum hx).dotZ Hol.id.snd).mul (.const _)

variable [PocketTheory]

theorem shift (hx : Hall w x) (t z) : b.gPocket (slide t z x) = b.gPocket x :=
  h.regular.pocket_slide (h.band hx) t z

theorem shift_dif (hx : Hall w x) (t z v) :
    difZ b.gPocket (slide t z x) v = difZ b.gPocket x v :=
  dif_shift _ ⟨100 * w, fun _ hy => h.shift (hx.disc hy) t z⟩ v

theorem shift_conn (hx : Hall w x) (t z v) :
    connection b.gPocket (slide t z x) v = connection b.gPocket x v := by
  simp only [connection, h.shift hx, h.shift_dif hx]

end Airport

theorem price_axis {ι : Type} [DecidableEq ι] (i : ι) :
    Price 0 (Pi.single i (1 : K) : ι → K) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

def spray (b : Ann K) (p : State) : State :=
  (p.2, -connection b.gPocket p.1 p.2)

theorem Airport.fair_spray [ArcTheory] (h : Airport b w) {p : State}
    (hp : Ready w p) : FairZ (3 * w) p (spray b) := by
  have g := h.g (h.hall hp)
  have n := h.inv (h.hall hp)
  have m : MapsTo Prod.fst (disc (3 * w) p) (disc w p.1) :=
    fun _ hy => (mem_disc.mp hy).fst.mono (by rarith [h.pos])
  refine ⟨by rarith [h.pos], ?_, fun z hz => ?_⟩
  · have dg := g.hol.hol_difZ (.disc ..)
    have field : Hol (fun z : State => difZ b.gPocket z.1 z.2) (disc (3 * w) p) :=
      dg.mono (fun _ hz => ⟨m hz, trivial⟩)
    unfold spray connection pair
    simp only [div_eq_mul_inv]
    refine Hol.id.snd.pair ((n.hol.comp Hol.id.fst m).mulVecZ
      ((field.mulVecZ Hol.id.snd).sub (hol_pi_iff.mpr (fun i => ?_)))).neg
    exact (Hol.id.snd.dotZ (((g.hol.hol_difZ_const (.disc ..) _).comp
      Hol.id.fst m).mulVecZ Hol.id.snd)).mul (.const _)
  · have v : Price 0 z.2 := by
      simpa using (((mem_disc.mp hz).snd.price.mono (by rarith [h.pos])).add hp.2)
    have term {d} (hd : Price 0 d) :
        Price (-2 * w) (difZ b.gPocket z.1 d *ᵥ z.2) :=
      ((g.hol.price_difZ_disc g.bound (m hz) hd).mulVec v).mono (by rarith)
    unfold spray connection
    refine Price.pair (v.mono (by rarith [h.pos]))
      (((n.bound _ (m hz)).mulVec ((term v).sub ?_)).mono (by rarith)).neg
    intro i
    exact ((v.dotZ (term (price_axis i))).div (show Low 0 (2 : K) by zprice [])).mono (by rarith)

/-! ## Flyer construction -/

namespace Flight

/-- Basic solution, before conservation laws. -/
structure Built (b : Ann K) (w : ℝ) (f : Flyer K) : Prop extends Airport b w where
  adapt : Adapted (1e6 * w) (routes w) f.run
  launch (p) : f.run (p, 0) = p
  change {a} : a ∈ routes w → High (1e3 * w) (f.run a - a.1)
  ode {a} : a ∈ routes w → difZ f.run a (0, 1) = spray b (f.run a)
  equiv {a} : a ∈ routes w → ∀ t z, f.run (translate t z a.1, a.2) = translate t z (f.run a)

def fleet (b : Ann K) : Flyer K := ⟨march (spray b)⟩

def sprayReal (g : Vec ℝ → Mat ℝ) (s : ℝ) (p : Vec ℝ × Vec ℝ) : Vec ℝ × Vec ℝ :=
  let d := Render.difZ s g p.1
  (p.2, -((g p.1)⁻¹ *ᵥ (d p.2 *ᵥ p.2 - fun i => p.2 ⬝ᵥ (d (Pi.single i 1) *ᵥ p.2) / 2)))

def renderer : FlyRenderer where
  raw g s := ⟨marchReal (sprayReal g s)⟩

section
open scoped ZoomCalc.ZRead
variable (h : Airport b w)
include h

theorem tick [ArcTheory] {p} (hp : Ready w p) : Tick (1e3 * w) (1e6 * w) (spray b) p :=
  ⟨(h.fair_spray hp).mono (by linarith only [h.pos]), by linarith only [h.pos]⟩

variable [MeridianTheory] [TransferTheory] [FilterTheory]

private theorem model_spray
    {g : Hy (Vec ℝ → Mat ℝ)} (m : ModelsOn b.gPocket g {x | Hall w x})
    {σ : K} {d : ℝ} {s : Hy ℝ} (hs : Reads σ s) (he : ExactPrice d σ) (hd : 1e6 * w ≤ d) :
    ModelsOn (spray b) (sprayReal g s) {p | Ready w p} := by
  intro p hp y hy
  have hx := h.hall hp
  have gi := (m hx hy.fst).inv_mat (h.det hx)
  have dg {v} {r : Hy (Vec ℝ)} (hv : Reads v r) :
      Reads (difZ b.gPocket p.1 v) (Render.difZ s g y.1 r) :=
    (m.mono (fun _ => hx.disc)).render_difZ ((h.g hx).hol.mono (disc_anti (by rarith [h.pos])))
      hs he (by linarith only [hd, h.pos]) (by linarith only [hd, h.pos]) hy.fst hv
  unfold spray connection pair sprayReal
  zread [hy, gi, @dg]
  · intro i j
    simp only [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  · intros; norm_num

variable [ArcTheory] [GenericTheory] [SolveTheory]

private theorem model
    {g : Hy (Vec ℝ → Mat ℝ)} (m : ModelsOn b.gPocket g {x | Hall w x})
    {σ : K} {d : ℝ} {s : Hy ℝ} (hs : Reads σ s) (he : ExactPrice d σ) (hd : 1e6 * w ≤ d) :
    ModelsOn (fleet b).run (renderer.raw g s).run (routes w) := by
  intro a ha y hy
  exact (tick h ha.1).reads ha.2 ((model_spray h m hs he hd).mono
    (fun _ => ha.1.disc h.pos)) hy

private theorem built [PocketTheory] : Built b w (fleet b) where
  toAirport := h
  adapt := by
    obtain ⟨g, hg⟩ := h.lifts
    exact ⟨⟨_, model h hg (Reads.rep _) (ExactPrice.mon _) le_rfl⟩,
      fun _ ha => (tick h ha.1).discHol ha.2⟩
  launch := march_zero _
  change ha := (tick h ha.1).change ha.2
  ode ha := (tick h ha.1).ode ha.2
  equiv {a} ha t z := by
    let e : State := (![t, z, 0, 0], 0)
    have tr (p) : translate t z p = p + e := Prod.ext rfl (add_zero _).symm
    rw [tr, tr]
    apply (tick h ha.1).slide ha.2
    · rw [← tr]
      exact tick h (ha.1.translate ..)
    · intro y hy
      rw [← tr]
      simp only [spray, translate, h.shift_conn (h.hall (ha.1.disc h.pos hy))]

end

end Flight

open Matrix in
theorem dot_dual {ι : Type} [Fintype ι] {g : Matrix ι ι K} (h : gᵀ = g) (x y) :
    x ⬝ᵥ (g *ᵥ y) = (g *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

variable [ArcTheory]

theorem dif_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : (ι → K) → A} {x} (h : HolAt f x) (v) :
    difZ f x v = ∑ i, v i • difZ f x (Pi.single i 1) := by
  have e : ∑ i, v i • (Pi.single i 1 : ι → K) = v := by
    ext
    simp [Pi.single_apply]
  change h.difZLinear v = _
  nth_rw 1 [← e]
  simp only [map_sum, map_smul]
  rfl

namespace Airport

/-! ### Euler–Lagrange

`kick` is the row of spatial (i.e., base-point) partials of the kinetic
energy at fixed velocity. Then

* varying a state: δH = kick ⋅ δX + P ⋅ δV,
* along a flight: P' = kick.

Taking the variation to be the flow direction gives H'=0 (compare
with the product derivative of P ⋅ V = 2H).
-/

def kick (b : Ann K) (p : State) (i : Fin 4) : K :=
  pair (difZ b.gPocket p.1 (Pi.single i 1)) p.2 p.2 / 2

variable (h : Airport b w) {p : State}
include h

theorem kick_dot (hp : Hall w p.1) (d) :
    kick b p ⬝ᵥ d = pair (difZ b.gPocket p.1 d) p.2 p.2 / 2 := by
  rw [dotProduct_comm, dotProduct, pair, dif_basis (h.g hp).holAt d,
    Matrix.sum_mulVec, dotProduct_sum, Finset.sum_div]
  simp only [Matrix.smul_mulVec, dotProduct_smul, kick, pair, smul_eq_mul, mul_div_assoc]

theorem has_momentum (hp : Hall w p.1) (d) :
    HasDifZ (momentum b) p d
      (difZ b.gPocket p.1 d.1 *ᵥ p.2 + b.gPocket p.1 *ᵥ d.2) := by
  have e := HasDifZ.id (x := p) (v := d)
  have g : HasDifZ (fun z : State => b.gPocket z.1) p d (difZ b.gPocket p.1 d.1) :=
    e.fst.comp (h.g hp).holAt
  exact g.mulVecZ e.snd

private theorem dif_kinetic' (hp : Hall w p.1) (d) :
    difZ (kinetic b) p d =
      ((difZ (momentum b) p d ⬝ᵥ p.2) + (momentum b p ⬝ᵥ d.2)) / 2 := by
  have m := ((h.hol_momentum hp).at_disc mem_disc_self).hasDifZ d
  unfold kinetic
  simp only [div_eq_mul_inv]
  have e := m.dotZ (HasDifZ.id (x := p) (v := d)).snd
  refine (e.mul (.const _)).difZ.trans ?_
  rw [mul_zero, add_zero]

theorem dif_kinetic (hp : Hall w p.1) (d) :
    difZ (kinetic b) p d = kick b p ⬝ᵥ d.1 + momentum b p ⬝ᵥ d.2 := by
  rw [h.dif_kinetic' hp, (h.has_momentum hp d).difZ, h.kick_dot hp,
    momentum, pair, dotProduct_comm _ p.2, dotProduct_add,
    dot_dual (h.close hp).symm p.2 d.2]
  ring

variable [MeridianTheory]

theorem el (hp : Hall w p.1) :
    difZ (momentum b) p (spray b p) = kick b p := by
  rw [(h.has_momentum hp _).difZ]
  simp only [spray, connection, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (h.det hp).isUnit, Matrix.one_mulVec]
  rw [← sub_eq_add_neg, sub_sub_cancel]; rfl

theorem kinetic_ode (hp : Hall w p.1) :
    difZ (kinetic b) p (spray b p) = 0 := by
  have t := h.dif_kinetic' hp (spray b p)
  rw [h.el hp, ← show (spray b p).1 = p.2 from rfl, ← h.dif_kinetic hp] at t
  linear_combination 2 * t

end Airport

/-! ## Conservation laws and endpoint variation -/

namespace Flight.Built
variable {f : Flyer K} {a : Trip} (h : Built b w f)
include h

omit [ArcTheory] in
theorem ready (ha : a ∈ routes w) : Ready w (f.run a) :=
  ha.1.disc h.pos (h.change ha)

omit [ArcTheory] in
theorem cabin (ha : a ∈ routes w) : Hall w (f.run a).1 :=
  h.hall (h.ready ha)

omit [ArcTheory] in
theorem hol (ha : a ∈ routes w) : HolAt f.run a :=
  ⟨_, h.adapt.hol _ ha⟩

theorem has (ha : a ∈ routes w) :
    HasDifZ f.run a (0, 1) (spray b (f.run a)) :=
  h.ode ha ▸ (h.hol ha).hasDifZ _

theorem mixed (ha : a ∈ routes w) (d) :
    HasDifZ (fun z => (difZ f.run z d).1) a (0, 1) (difZ f.run a d).2 := by
  have u := h.hol ha
  have m := ((u.holAt_difZ_const d).hasDifZ (0, 1)).fst
  rw [u.difZ_comm] at m
  have g := ((u.holAt_difZ_const (0, 1)).hasDifZ d).fst
  have g' := (u.hasDifZ d).snd
  have e := g.uniq (g'.congr ⟨_, fun _ hz =>
    congrArg Prod.fst (h.ode (disc_routes h.pos ha hz)).symm⟩)
  rwa [e] at m

omit [ArcTheory] in
private theorem pi' (y : State) {z : Trip} (hz : z ∈ disc (1e6 * w) (y, (0 : K))) :
    z.1 ∈ disc w y :=
  (mem_disc.mp hz).fst.mono (by linarith only [h.pos])

omit [ArcTheory] in
private theorem maps {y} (hy : Ready w y) :
    MapsTo f.run (disc (1e6 * w) (y, 0)) (disc w y) :=
  fun _ hz => disc_subset (h.pi' y hz)
    ((h.change (disc_routes h.pos hy.launch hz)).mono (by linarith only [h.pos]))

variable [MeridianTheory]

theorem conserve (ha : a ∈ routes w) : kinetic b (f.run a) = kinetic b a.1 := by
  have hol := (h.hol_kinetic (h.hall ha.1)).comp (h.adapt.hol _ ha.1.launch) (h.maps ha.1)
  nth_rw 1 [show kinetic b a.1 = kinetic b (f.run (a.1, 0)) by rw [h.launch]]
  refine holds hol ?_ ha.2
  intro z hz
  have hr := disc_routes h.pos ha.1.launch hz
  exact ((h.has hr).comp ((h.hol_kinetic (h.cabin hr)).at_disc mem_disc_self)).difZ.trans
    (h.kinetic_ode (h.cabin hr))

theorem varEnergy (ha : a ∈ routes w) (d) :
    difZ (kinetic b) (f.run a) (difZ f.run a d) = difZ (kinetic b) a.1 d.1 := by
  refine ((((h.hol ha).hasDifZ d).comp
      ((h.hol_kinetic (h.cabin ha)).at_disc mem_disc_self)).congr ?_).uniq
    ((HasDifZ.id (x := a)).fst.comp
      ((h.hol_kinetic (h.hall ha.1)).at_disc mem_disc_self))
  exact ⟨_, fun _ hz => h.conserve (disc_routes h.pos ha hz)⟩

theorem along_momentum (ha : a ∈ routes w) :
    HasDifZ (fun z => momentum b (f.run z)) a (0, 1) (Airport.kick b (f.run a)) := by
  rw [← h.el (h.cabin ha)]
  exact (h.has ha).comp ((h.hol_momentum (h.cabin ha)).at_disc mem_disc_self)

/-- Along the flight P ⋅ δX has constant derivative, the energy variation.
Mixed derivatives commute, so (δX)' = δV. -/
theorem action (ha : a ∈ routes w) (d) :
    HasDifZ (fun z => momentum b (f.run z) ⬝ᵥ (difZ f.run z d).1) a (0, 1)
      (difZ (kinetic b) a.1 d.1) := by
  rw [← h.varEnergy ha d, h.dif_kinetic (h.cabin ha)]
  exact (h.along_momentum ha).dotZ (h.mixed ha d)

omit [MeridianTheory] in
private theorem kick_start {y} (hy : Ready w y) (d) :
    (difZ f.run (y, 0) d).1 = d.1.1 + d.2 • y.2 := by
  have u := h.hol hy.launch
  have eq : difZ f.run (y, 0) (d.1, 0) = d.1 := by
    refine Eq.trans (difZ_congr_line ?_) (difZ_id y d.1)
    apply Filter.Eventually.of_forall
    intro t
    change f.run (y + t • d.1, 0 + t • 0) = _
    rw [smul_zero, add_zero, h.launch]
  nth_rw 1 [show d = (d.1, 0) + d.2 • ((0, 1) : Trip) by apply Prod.ext <;> simp]
  rw [u.difZ_dir_add, eq, u.difZ_dir_smul, h.ode hy.launch, h.launch, Prod.fst_add, Prod.smul_fst]
  rfl

theorem cartan (ha : a ∈ routes w) (d) :
    momentum b (f.run a) ⬝ᵥ (difZ f.run a d).1 =
      momentum b a.1 ⬝ᵥ d.1.1 + a.2 * difZ (kinetic b) a.1 d.1 + 2 * kinetic b a.1 * d.2 := by
  have hk := (h.hol_kinetic (h.hall ha.1)).hol_difZ_const (.disc ..) d.1
  have hu := h.adapt.hol _ ha.1.launch
  have hm := (h.hol_momentum (h.hall ha.1)).comp hu (h.maps ha.1)
  have g := (hm.dotZ (hu.hol_difZ_const (.disc ..) d).fst).sub
    (Hol.id.snd.mul (hk.comp Hol.id.fst (fun _ => h.pi' _)))
  have t := holds g ?_ ha.2
  · rw [h.kick_start ha.1, h.launch, dotProduct_add, dotProduct_smul, smul_eq_mul] at t
    rw [show kinetic b a.1 = momentum b a.1 ⬝ᵥ a.1.2 / 2 from rfl]
    simp only [zero_mul, sub_zero] at t
    rw [mul_div_cancel₀ _ (by norm_num : (2 : K) ≠ 0), mul_comm _ d.2, add_right_comm]
    exact sub_eq_iff_eq_add.mp t
  · intro z hz
    have hr := disc_routes h.pos ha.1.launch hz
    have e := HasDifZ.id (x := z) (v := (0, 1))
    have k := e.fst.comp (hk.at_disc (h.pi' _ hz))
    refine ((h.action hr d).sub (e.snd.mul k)).difZ.trans ?_
    simp [difZ_dir_zero]

variable [PocketTheory]

theorem constant_momentum (ha : a ∈ routes w) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    momentum b (f.run a) i = momentum b a.1 i := by
  have hu := h.adapt.hol _ ha.1.launch
  have hm := (h.hol_momentum (h.hall ha.1)).comp hu (h.maps ha.1)
  refine (holds (hm.apply i) ?_ ha.2).trans (by rw [h.launch])
  intro z hz
  have hr := disc_routes h.pos ha.1.launch hz
  let x := (f.run z).1
  have e : difZ b.gPocket x (Pi.single i 1) = 0 := by
    refine Eq.trans (difZ_congr_line ?_) (difZ_const (b.gPocket x) (0 : K) 1)
    apply Filter.Eventually.of_forall
    intro t
    have hx : Hall w x := h.cabin hr
    rcases hi with rfl | rfl
    · rw [show t • (Pi.single 0 1 : Vec K) = ![t, 0, 0, 0] by ext i; fin_cases i <;> simp]
      exact h.shift hx _ _
    · rw [show t • (Pi.single 1 1 : Vec K) = ![0, t, 0, 0] by ext i; fin_cases i <;> simp]
      exact h.shift hx _ _
  rw [((h.along_momentum hr).apply i).difZ, Airport.kick, e]
  simp [pair]

theorem safe : f.Safe b w where
  regular := h.adapt
  launch _ := h.launch _
  ready := h.ready
  change := h.change
  ode := h.ode
  kinetic_eq := h.conserve
  cartan := h.cartan
  time hr := h.constant_momentum hr (.inl rfl)
  axial hr := h.constant_momentum hr (.inr rfl)
  equiv := h.equiv

end Flight.Built

end

theorem providesShort
    [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory] [SolveTheory]
    [PocketTheory] [MeridianTheory] : Short where
  renderer := by
    refine ⟨Flight.renderer, ?_⟩
    intro _ b w hb hw
    have h : Airport b w := ⟨hb, hw⟩
    exact ⟨Flight.fleet b, (Flight.built h).safe, fun m => Flight.model h m⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Runway.providesShort

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway
