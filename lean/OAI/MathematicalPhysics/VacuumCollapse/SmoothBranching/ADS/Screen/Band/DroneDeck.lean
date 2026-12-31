module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band.SweepStand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PictureTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Bow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinCov
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The model on a band

ADS qscreen. Local analysis on an inner disc, through the screen.
First we do value comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo Hear Kin
open scoped Matrix
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory] [Kin.BridgeTheory]
variable [SS.ToolsTheory] [Tip.TiltTheory]
variable {q : Pilot} {R : Range} {j D : ℝ} {b : Baton}
variable {x y : KV 4} {a c : KV 2} {α β : K → KV 2}
variable {v : ℝ}

/-- Working around x in band D. -/
structure Deck (q : Pilot) (R : Range) (j D : ℝ) (b : Baton) (x : KV 4) : Prop
    extends Setup q R j D b where
  center : x ∈ innerBand D

abbrev pad (R : Range) (x : KV 4) := disc R.w x

lemma pad_mem : x ∈ pad R x := mem_disc_self

namespace Setup
variable (S : Setup q R j D b)
include S

lemma world : World R j D := ⟨S.budget,S.valid⟩
lemma width0 : 0 ≤ R.w := S.width.symm ▸ S.worthy.toShape.width

lemma deck (hx : x ∈ innerBand D) : Deck q R j D b x := ⟨S,hx⟩

lemma facts : SS.Facts q R.w := by
  rw [S.width]
  exact SS.ToolsTheory.facts ⟨S.worthy.toGood,le_rfl⟩

lemma gimbal : Tip.Gimbal q := Tip.gimbal S.worthy.toGood

end Setup

namespace Deck
variable (S : Deck q R j D b x)
include S

lemma inside : x ∈ extAF R.w := .inl S.center.1

lemma covered : ∃ d ≤ D, Bridge.Roof R j d x := by
  obtain ⟨d,_,h⟩ := exists_cost S.width0 S.inside
  have hi := S.center.2.le h.low
  exact ⟨d, by rarith [hi], S.valid,S.inside,h, by price [S.world.k2,S.budget.high,hi]⟩

lemma pad_af : pad R x ⊆ discAF R.w x := by
  obtain ⟨d,d0,h⟩ := exists_cost S.width0 S.inside
  rw [discAF_eq h]
  exact fun _ hy => (mem_disc.mp hy).mono (by rarith [d0])

lemma roof (hy : y ∈ pad R x) : ∃ d ≤ D, Bridge.Roof R j d y :=
  S.covered.imp fun _ h => ⟨h.1,h.2.move (h.2.disc_room (S.pad_af hy))⟩

lemma apron (hy : y ∈ pad R x) : y ∈ extAF R.w := by
  obtain ⟨_,_,r⟩ := S.roof hy; exact r.ext

lemma pilot (hy : y ∈ pad R x) : y ∈ extAF q.width :=
  S.width ▸ S.apron hy

lemma radius (hy : y ∈ pad R x) : Price (-D) (srad y) := by
  obtain ⟨_,le,r⟩ := S.roof hy
  exact r.rad.price.mono (neg_le_neg le)

lemma tick (hy : y ∈ pad R x) : High 0 (y 0 - x 0) :=
  ((mem_disc.mp hy).mono S.width0).apply _

lemma short (hy : y ∈ pad R x) : Price 0 (y 0 - x 0) := (S.tick hy).price

lemma test {H : Inn} (reg : Hol H (pad R x))
    (price : ∀ z ∈ pad R x, z ∈ innerBand D → Price v (H z)) :
    ∀ y ∈ pad R x, Price v (H y) := by
  intro y hy
  have h := S.apron hy
  rcases h with ge | close
  · exact price _ hy ⟨ge,S.radius hy⟩
  have rc : ExactPrice (-0) (srad y) := by zprice [close,S.width0]
  have e : discAF R.w y = pad R x := by rw [discAF_eq rc, sub_zero, disc_eq hy]
  apply Bridge.clip S.width0 (S.apron hy) (e.symm ▸ reg)
  rw [e]
  exact fun z hz ge => price z hz ⟨ge,S.radius hz⟩

lemma reg {H : Inn} (h : RegAF R.w H) : Hol H (pad R x) :=
  (h.hol _ S.inside).mono S.pad_af

lemma base : Hol q.g (pad R x) := S.reg S.facts.reg

lemma base_symm (hy : y ∈ pad R x) : (q.g y).IsSymm := S.worthy.symm _ (S.pilot hy)

lemma base_price (hy : y ∈ pad R x) : Price 0 (q.g y) := by
  obtain ⟨_,_,r⟩ := S.roof hy
  simpa only [zero_mul, add_zero] using S.facts.g.val r.ext r.rad

variable {g : LabTen} (full : R.Full j v g)
include full

lemma lab : Hol (fromLab R g) (pad R x) := by
  obtain ⟨_,_,r⟩ := S.covered
  exact (r.hol full).mono (S.pad_af.trans r.disc_room)

lemma load : Hol (fromLoad R g) (pad R x) := by
  obtain ⟨_,_,r⟩ := S.covered
  have h := S.pad_af.trans r.disc_room
  simp only [show fromLoad _ _ = _ from funext (fromLoad_apply R g)]
  refine Hol.smul (.mul (.const _) (.pow ?_ 2))
    (Bridge.dye_hol (.const _) ((r.sample_hol full).mono h))
  exact (Bridge.z_hol (U := {z | High 0 (srad z)}) (fun _ hz => hz)).comp
    (Bridge.Roof.lab_hol R) (fun _ hy => (r.move (h hy)).tiny)

variable (sym : ∀ θ z, z ∈ fieldSet ftn → (g θ z).IsSymm)
include sym

lemma calm (ν : Phase) : Calm ν (toLab ftn R.Q x) g := by
  obtain ⟨_,_,r⟩ := S.covered
  exact r.calm full (fun z hz => sym 0 z (by rw [field_shell]; exact hz)) ν

lemma lab_symm (hy : y ∈ pad R x) : (fromLab R g y).IsSymm := by
  obtain ⟨_,_,r⟩ := S.roof hy
  exact r.symm full (fun z hz => sym 0 z (by rw [field_shell]; exact hz))

lemma load_symm (hy : y ∈ pad R x) : (fromLoad R g y).IsSymm := by
  obtain ⟨_,_,r⟩ := S.roof hy
  rw [fromLoad_apply]
  exact (wrap_symm _ (r.sample_sym full
    (fun z hz => sym 0 z (by rw [field_shell]; exact hz)))).smul _

end Deck

/-! ## Model on a disc -/

variable [BellTheory] [Cal.ZoomTheory]

namespace Setup
variable (S : Setup q R j D b)
include S

lemma slow {t u : K} (h : Price 0 (t-u)) : ftn*t ∈ disc (2*R.k) (ftn*u) := by
  rw [mem_disc, ← mul_sub]
  zprice [h, S.world.k2, S.budget.high]

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] {f : K → A}

lemma time_hol (hf : Bell R.P v f) (t : K) :
    Hol (fun u => f (ftn*u)) (disc 0 t) :=
  ((hf.regularZ S.valid.plan).hol _ (Set.mem_univ _)).comp ((Hol.const _).mul .id)
    (fun _ hu => S.slow (mem_disc.mp hu).price)

lemma time_price {p} (hf : Bell R.P v f) (hp : ∀ t u, Price p (f t - f u))
    {t u} (h : Price 0 (t-u)) :
    Price (p + life - D) (f (ftn*t) - f (ftn*u)) := by
  have g := ((hf.regularZ S.valid.plan).hol (ftn*u) (Set.mem_univ _)).sub
    (Hol.const (f (ftn*u)))
  have m : Price life (ftn*t - ftn*u) := by rw [← mul_sub]; zprice [h]
  have r := (g.price_sub_disc (fun _ _ => hp _ _) (S.slow h) mem_disc_self m).mono
    (show p + life - D ≤ _ by price [S.world.k2])
  simpa only [sub_self, sub_zero] using r

end Setup

lemma spokes_hol {X : Type} [Arcs X] {l : X → K} {z : X → KV 4} {U}
    (hl : Hol l U) (spin) (hz : Hol z U) :
    Hol (fun u => spokes (l u) spin (z u)) U := by
  simp only [spokes, axis_eq]
  exact (Hol.const _).add ((((hl.sub (.const _)).smul (.const _)).add
    ((Hol.const _).smul ((show Hol (fun u => ksp (z u)) U from
      fun _ ah mh => (hz ah mh).ksp).linear _))).linear _)

lemma wrap_hol {X : Type} [Arcs X] {A g : X → Ten} {U}
    (h : Hol A U) (k : Hol g U) : Hol (fun x => wrap (A x) (g x)) U :=
  Bridge.dye_hol h k

lemma wrap_near {A g : Ten} (hp : 0 ≤ v)
    (h : Price v (A - 1)) (k : Price 0 g) : Price v (wrap A g - g) := by
  conv => rhs; rhs; rw [← wrap_id g]
  exact Bridge.dye_err hp .one k h (sub_self g ▸ Price.zero)

lemma sigma_lip (hq : q.Worthy) (hy : y ∈ extAF 0)
    (ha : Price 0 a) (hc : Price 0 c) (h : Price v (a-c)) :
    Price v (Tip.sigma q a y - Tip.sigma q c y) := by
  obtain ⟨d,d0,hd⟩ := exists_cost le_rfl hy
  exact (((Tip.gimbal hq.toGood).bound ha hc h 0).val hy hd).mono (by rarith [d0])

/-- A little room for varying the angle parameter analytically. -/
structure Loose (R : Range) (α : K → KV 2) : Prop where
  bell : Bell R.P 0 α
  size (t) : Price (4/5*life) (α t)

lemma Angle.loose (h : Angle R α) : Loose R α :=
  ⟨h.bell,fun t => (h.size t).mono (by price [])⟩

lemma Loose.high (h : Loose R α) (t) : High 0 (α t) := (h.size t).high (by price [])

lemma Loose.zero : Loose R 0 := ⟨.const .zero,fun _ => Price.zero⟩

namespace Deck

variable (S : Deck q R j D b x)
include S

lemma time {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] {f : K → A} (hf : Bell R.P v f) :
    Hol (fun y => f (ftn*y 0)) (pad R x) :=
  (S.time_hol hf (x 0)).comp (Hol.id.apply 0) (fun _ hy => S.tick hy)

lemma coframe : Hol b.coframe (pad R x) := spokes_hol (S.time S.lapse) _ .id

lemma spoke (t) (hy : y ∈ pad R x) :
    Price (lumen/4) (Band.spokes (b.lapse t) (ftn*b.omega) y - 1) :=
  spokes_price (S.lap t) (by zprice [S.omega])
    ((S.radius hy).mono (by price [S.budget.high]))

lemma frame (hy : y ∈ pad R x) : Price (lumen/4) (b.coframe y - 1) := S.spoke _ hy

lemma bounded (hy : y ∈ pad R x) : Price 0 (b.coframe y) := by zprice [S.frame hy]

lemma front (hy : y ∈ pad R x) : y ∈ extAF 0 := extAF_mono S.width0 (S.apron hy)

lemma shift (hy : y ∈ pad R x) (hv : 0 ≤ v) (ha : Price v a) :
    Price v (Tip.sigma q a y - q.g y) := by
  rw [← S.gimbal.zero]
  exact sigma_lip S.worthy (S.front hy) (ha.mono hv) Price.zero (by rwa [sub_zero])

omit S in
lemma combine {X : Type} [Arcs X] {a : X → KV 2} {z : X → KV 4} {U V} {f : KV 2 → Inn}
    (hf : Hol (Function.uncurry f) V) (ha : Hol a U) (hz : Hol z U)
    (m : Set.MapsTo (fun u => (a u,z u)) U V) :
    Hol (fun u => f (a u) (z u)) U := hf.comp (ha.pair hz) m

lemma sigma {X : Type} [Arcs X] {a : X → KV 2} {z : X → KV 4} {U}
    (ha : Hol a U) (hz : Hol z U)
    (ma : ∀ u ∈ U, High 0 (a u)) (mz : Set.MapsTo z U (pad R x)) :
    Hol (fun u => Tip.sigma q (a u) (z u)) U :=
  combine (S.gimbal.hol Price.zero x (S.pilot pad_mem)) ha hz (by
    intro u hu
    change a u ∈ disc 0 0 ∧ z u ∈ discAF q.width x
    rw [mem_disc, sub_zero, ← S.width]
    exact ⟨ma u hu,S.pad_af (mz hu)⟩)

lemma sigma_symm (hy : y ∈ pad R x) (ha : Price 0 a) :
    (Tip.sigma q a y).IsSymm := (S.gimbal.metric ha _ (S.pilot hy)).isSymm

lemma model_hol (h : Loose R α) : Hol (model q b α) (pad R x) :=
  wrap_hol S.coframe (S.sigma (S.time h.bell) .id (fun _ _ => h.high _) (fun _ => id))

lemma model_symm (h : Loose R α) (hy : y ∈ pad R x) :
    (model q b α y).IsSymm := wrap_symm _ (S.sigma_symm hy (h.high _).price)

lemma model_close (h : Loose R α) (hy : y ∈ pad R x) :
    Price (lumen/4) (model q b α y - q.g y) := by
  conv => rhs; rhs; rw [← Bridge.dye_one (q.g y)]
  exact Bridge.dye_err (by price []) .one (S.base_price hy) (S.frame hy)
    ((S.shift hy (by price []) (h.size _)).mono (by price []))

variable {g : LabTen} (h : WellTempered q R j D b g α)
include h

lemma cover : ∀ y ∈ pad R x,
    Price (9/5*life) (fromLab R g y - model q b α y) :=
  S.test ((S.lab h.full).sub (S.model_hol h.angle.loose)) (fun _ _ hy => h.near _ hy)

lemma close (hy : y ∈ pad R x) : Price (lumen/4) (fromLab R g y - q.g y) :=
  ((S.cover h _ hy).mono (by price [])).sub_trans (S.model_close h.angle.loose hy)

end Deck

/-! ## Picture and pilot -/

section
variable {g₀ : LabTen} {c : Act}

lemma picture_setup (hq : q.Worthy) (h : Picture q R j g₀ b c)
    (hl : Price (lumen/4) (lapse g₀ - 1)) (ho : Price 0 b.omega)
    (B : Budget R.k D) : Setup q R j D b := by
  refine ⟨hq,h.valid,h.axes,h.width,B,ho,h.lap,fun t => ?_,fun t u => ?_⟩
  · exact (((h.bands _ B).lap t).mono (by unfold margin; price [B.high])).sub_trans hl
  · exact (((h.bands _ B).lap t).sub_trans ((h.bands _ B).lap u).sub_symm).mono
      (by unfold margin; price [B.high])

lemma picture_well (h : Picture q R j g₀ b c) (B : Budget R.k D) :
    WellTempered q R j D b c.sound.1 c.alpha where
  full := h.full
  symm := by rw [field_shell]; exact h.symm
  angle := ⟨h.tilt,fun t => ((h.bands _ B).tilt t).mono (by unfold margin; price [B.high])⟩
  near := by
    intro x hx
    rw [Pi.sub_apply, fromLab, h.axes]
    exact ((h.bands _ B).inner _ hx).mono (by unfold margin; price [B.high])

lemma Setup.setting (S : Setup q R j D b) (t n) :
    Price (lumen/4) (Knob.point n (b.setting t - stand)) := by
  refine ⟨?_,S.lap _,?_⟩
  · change Price _ ((0:K)-0)
    rw [sub_self]; exact Price.zero
  · change Price _ (ftn*b.omega - 0)
    zprice [S.omega]

end

theorem makePictureTheory : PictureTheory where
  budget h := max_budget h.ceiling
  pilot {_ _ _ _ b a} hq h hl ho := by
    have B := max_budget h.valid.ceiling
    have S := picture_setup hq h hl ho B
    constructor
    · intro x hx
      rw [← h.axes]
      exact (S.deck hx).close (picture_well h B) pad_mem
    · intro t n
      change Price (lumen/4) (Knob.point n (a.sound.2 t) - Knob.point n stand)
      refine Price.sub_trans (b := Knob.point n (b.setting t)) ?_ (S.setting t n)
      exact ((h.bands _ B).knob t n).mono (by unfold margin; price [])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Band.makePictureTheory

/-! ## Value bounds on the turned metric -/

lemma model_wrap (q b α y) :
    model q b α y = wrap (b.coframe y) (Tip.sigma q (α (ftn*y 0)) y) := rfl

namespace Setup
variable (S : Setup q R j D b)
include S

lemma model_zero (x) : model q b 0 x = wrap (b.coframe x) (q.g x) := by
  rw [model_wrap, Pi.zero_apply, S.gimbal.zero]

lemma model_lip (ha : Angle R α) (hb : Angle R β) (h : ∀ t, Price v (β t - α t)) :
    IP D v (model q b β - model q b α) := by
  intro x hx
  rw [Pi.sub_apply, model_wrap, model_wrap, ← map_sub]
  exact wrap_price ((S.deck hx).bounded pad_mem)
    (sigma_lip S.worthy (.inl hx.1) (hb.bell.price _) (ha.bell.price _) (h _))

lemma model_near (ha : Bell R.P 0 α) (hb : Bell R.P 0 β)
    (hx : x ∈ extAF 0) (hi : srad x ≤ 7) :
    model q b α x = model q b β x := by
  rw [model_wrap, model_wrap, S.gimbal.near (ha.price _) x hx hi,
    S.gimbal.near (hb.price _) x hx hi]

lemma model_cabin (ha : Angle R α) (hb : Angle R β) : ∀ x ∈ cabin, model q b α x = model q b β x :=
  fun _ hx => S.model_near ha.bell hb.bell (.inl hx.1) (hx.2.trans (by norm_num))

lemma wall (α β θ x) (hx : 1 ≤ rhoDisk x) :
    turn q R.P.s j b α β θ x = 0 := by
  simp only [turn, HearWork.mask_one (Band.wall S.valid hx), sub_self, zero_mul, zero_smul]

lemma lower_turn (α β) :
    turn q R.P.s j b α β =
      lower R.P.s j R.Q (fun _ z =>
        model q b β (toCabin ftn R.Q z) - model q b α (toCabin ftn R.Q z)) := by
  rw [S.axes]
  rfl

lemma here [HearTheory] (α β x) (hx : x ∈ innerBand D) :
    fromLab R (turn q R.P.s j b α β) x = model q b β x - model q b α x := by
  rw [S.lower_turn, S.world.inner_lower _ hx, S.world.ship.cabin_lab]

end Setup

lemma turn_price (hq : q.Worthy) (w : World R j D) (axes : R.Q = b.Q)
    (hl : Bell R.P 0 b.lapse) (ho : Price 0 b.omega)
    (ha : Bell R.P 0 α) (hb : Bell R.P 0 β) (h : ∀ t, Price v (β t - α t))
    {d} (θ) (hx : x ∈ fieldSet ftn) (e : ExactPrice (-d) (rhoDisk x / ftn)) :
    Price (v+2*d) (turn q R.P.s j b α β θ x) := by
  let y := toCabin ftn R.Q x
  have hy : y ∈ extAF 0 := .inl (w.back_screen hx.2.1)
  have fr : Price 0 (b.coframe y) :=
    price_coframe (hl.price _) ho (by
      unfold y
      rw [w.srad_cabin]
      zprice [rho_price hx.2.2])
  have inner : Price (v+2*d) (model q b β y - model q b α y) := by
    rw [model_wrap, model_wrap, ← map_sub]
    apply wrap_price fr
    exact ((Tip.gimbal hq.toGood).bound (hb.price _) (ha.price _) (h _) 0).val hy
      (by rwa [show srad y = _ from w.srad_cabin x])
  have z : Price 0 (kZ x) := by rw [Bridge.kZ_eq]; kgrow []
  have cost : Price 0 ((1-mask R.P.s j x)*kZ x^2) := by zprice [z,HearWork.mask_price R.P.s j x]
  simp only [turn, ← axes]
  simpa only [wrap_apply, zero_add] using cost.smul (wrap_price w.ship.cabin_price.2 inner)

lemma radius_price (w : World R j D) (hx : x ∈ fieldSet ftn) :
    ∃ d ≥ 0, ExactPrice (-d) (rhoDisk x / ftn) := by
  rw [← w.srad_cabin x]
  exact exists_cost le_rfl (.inl (w.back_screen hx.2.1))

lemma Setup.outer (S : Setup q R j D b)
    (ha : Angle R α) (hb : Angle R β) (h : ∀ t, Price v (β t - α t))
    (θ) (x) (hx : x ∈ outerBand D) :
    Price (v + 2 * life - fee D) (turn q R.P.s j b α β θ x) := by
  obtain ⟨d,_,e⟩ := radius_price S.world (S.world.out hx)
  have low : Low (D-life) (rhoDisk x / ftn) := by zprice [hx.2.1,hx.2.2]
  exact (turn_price S.worthy S.world S.axes S.lapse S.omega ha.bell hb.bell h θ
    (S.world.out hx) e).mono (by unfold fee; rarith [e.price.le low,S.world.pos])

/-! ## Determinant and causal character of the screen

We compare first after a constant change to the cabin basis.
-/

namespace Radial

def diag (a : K) : Ten := Matrix.diagonal (fun i => if i = 0 then a else 1)

lemma diag_det (a) : (diag a).det = a := by
  simp [diag, Matrix.det_diagonal]

def unit (x) := ktx 0 (sdir x)

lemma dot (h : 3 ≤ srad x) : unit x ⬝ᵥ unit x = 1 := by
  have hp : srad x ≠ 0 := (lt_of_lt_of_le (by norm_num) h).ne'
  rw [unit, sdir, ktx_dotProduct, zero_mul, zero_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← krad_sq, ← Bridge.srad_krad]
  field_simp

lemma cheap (h : 3 ≤ srad x) : Price 0 (unit x) := by
  obtain ⟨_,_,hx⟩ := exists_cost le_rfl (.inl h)
  apply Price.ktx .zero
  rw [sdir]
  zprice [hx, price_srad_iff.mp hx.price]

lemma diag_act (a) : diag a *ᵥ unit x = unit x := by
  ext i
  rw [diag, Matrix.mulVec_diagonal]
  split
  · subst i; exact mul_zero _
  · rw [one_mul]

lemma dt_add (a : K) : keta 4 + a • KerrK.square dt = diag (a - 1) := by
  have e : dt = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
  ext i j
  simp [diag, keta, e, Pi.single_apply, KerrK.square, Matrix.vecMulVec,
    Matrix.diagonal_apply, Fin.val_eq_zero_iff]
  by_cases h : i = j
  · subst j; by_cases hi : i = 0 <;> simp [hi, sub_eq_neg_add]
  by_cases hj : j = 0
  · subst j; simp [h]
  simp [hj,h]

lemma det_rank (u v : KV 4) : (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  have e : Matrix.vecMulVec u v = Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext; simp [Matrix.mul_apply, Matrix.vecMulVec]
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow]

lemma schwarz_det (h : 3 ≤ srad x) : (schwarz 1 x).det = -1 := by
  rw [schwarz, schwarzFar, dt_add, mul_one]
  let a := 2 * (srad x)⁻¹
  have hp : 0 < srad x := lt_of_lt_of_le (by norm_num) h
  have ha : a < 1 := by
    rw [show a = 2 / srad x from (div_eq_mul_inv _ _).symm, div_lt_one hp]
    exact lt_of_lt_of_le (by norm_num) h
  change (diag (a-1) + (a/(1-a)) • Matrix.vecMulVec (unit x) (unit x)).det = _
  have e (v) : diag (a-1) + Matrix.vecMulVec (unit x) v =
      diag (a-1) * (1 + Matrix.vecMulVec (unit x) v) := by
    rw [mul_add, mul_one, Matrix.mul_vecMulVec, diag_act]
  rw [← Matrix.vecMulVec_smul, e, Matrix.det_mul, diag_det, det_rank, smul_dotProduct,
    dot h, smul_eq_mul]
  field_simp [(sub_pos.mpr ha).ne']; ring

lemma schwarz_act (h : srad x = 3) : schwarz 1 x *ᵥ unit x = (3:K) • unit x := by
  rw [schwarz, schwarzFar, dt_add, h, Matrix.add_mulVec, diag_act,
    Matrix.smul_mulVec, KerrK.square, Matrix.vecMulVec_mulVec, ← unit, dot h.ge,
    MulOpposite.op_one, one_smul]
  rw [show (3:K) = 1 + 2 by norm_num]
  rw [add_smul, one_smul]; norm_num

lemma space (h : srad x = 3) {G : Ten} (hv : 0 < v)
    (p : Price 0 G) (gap : Price v (G - schwarz 1 x)) :
    0 < unit x ⬝ᵥ G⁻¹ *ᵥ unit x := by
  have d := (Bridge.det_gap hv p gap.sub_symm).sub_symm
  rw [schwarz_det h.ge] at d
  have det : ExactPrice 0 G.det := by zprice [d,hv]
  have i : Price 0 G⁻¹ := by simpa using p.matrix_invZ det.low
  have err : Price v (unit x ⬝ᵥ G⁻¹ *ᵥ ((G - schwarz 1 x) *ᵥ unit x)) := by
    zprice [cheap h.ge,gap,i]
  rw [Matrix.sub_mulVec, schwarz_act h, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det.ne_zero),
      Matrix.one_mulVec, dotProduct_sub, dot h.ge, dotProduct_smul, smul_eq_mul] at err
  have pos := (abs_lt.mp ((err.high hv).abs_lt ExactPrice.one.low)).2
  rw [abs_one, sub_lt_self_iff] at pos
  exact pos_of_mul_pos_right pos (by norm_num)

lemma space_wrap (h : srad x = 3) {G C : Ten} {n : KV 4} (hv : 0 < v)
    (p : Price 0 (wrap C G)) (gap : Price v (wrap C G - schwarz 1 x))
    (cn : Cᵀ *ᵥ n = (-2⁻¹:K) • unit x) (det : IsUnit C.det) :
    0 < n ⬝ᵥ G⁻¹ *ᵥ n := by
  have e : G⁻¹ = C * (wrap C G)⁻¹ * Cᵀ := by
    rw [wrap_apply, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc C,
      Matrix.mul_nonsing_inv _ det, one_mul, mul_assoc,
      Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), mul_one]
  rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, cn, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  exact mul_pos (by norm_num) (space h hv p gap)

end Radial

lemma mat_normal (Q : KMat 3 3) (v : KV 3) :
    (cabinMat Q)ᵀ *ᵥ ktx 0 v = ktx 0 ((2⁻¹:K) • (Qᵀ *ᵥ v)) := by
  ext i
  cases i using Fin.cases <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ktx, cabinMat,
      mul_add, mul_assoc]

lemma schwarz_size (h : q.Worthy) :
    ∃ v, 0 < v ∧ v ≤ lumen/4 ∧ ∀ x, 3 ≤ srad x → Price v (q.g x - schwarz 1 x) := by
  obtain ⟨p,hp,bound⟩ := h.close
  refine ⟨min p (lumen/4), lt_min hp (by price []), min_le_right .., fun x hx => ?_⟩
  obtain ⟨_,d,hd⟩ := exists_cost h.width (.inl hx)
  exact (bound.val (.inl hx) hd).mono ((min_le_left ..).trans (by rarith [d]))

lemma Deck.compare (S : Deck q R j D b x) {g : LabTen}
    (h : WellTempered q R j D b g α) (θ)
    (hv : v ≤ lumen/4) (hc : Price v (q.g x - schwarz 1 x)) :
    let G := wrap (cabinMat R.Q) (g θ (toLab ftn R.Q x))
    Price 0 G ∧ Price v (G - schwarz 1 x) := by
  rw [S.world.neutral h.full S.center θ, show wrap _ _ =
    kZ (toLab ftn R.Q x)^2 • fromLab R g x by
      rw [fromLab_apply, smul_inv_smul₀ (pow_ne_zero _ (S.world.z_exact S.center).ne_zero)]]
  have c := S.close h pad_mem
  have p : Price 0 (fromLab R g x) := by zprice [c,S.base_price pad_mem]
  refine ⟨by zprice [p,S.world.z_exact S.center], Price.sub_trans ?_ ((c.mono hv).sub_trans hc)⟩
  have e (z : K) (M : Ten) : z^2 • M - M = ((z+1)*(z-1)) • M := by
    rw [show (z+1)*(z-1) = z^2-1 by ring, sub_smul, one_smul]
  rw [e]
  zprice [S.world.in_z S.center,p,hv,S.budget.high]

lemma Setup.timelike (S : Setup q R j D b) {g : LabTen}
    (h : WellTempered q R j D b g α) : Lab.timelike gate g := by
  obtain ⟨v,hv,lo,hc⟩ := schwarz_size S.worthy
  intro _ θ z hz
  have e : krad (space z) = gate := le_antisymm hz.2 hz.1
  have rad : srad (toCabin ftn R.Q z) = 3 := by
    rw [S.world.srad_cabin, rhoDisk, e, gate]
    field_simp [pm.ne']
  have hy : toCabin ftn R.Q z ∈ innerBand D := ⟨rad.ge,by rw [rad]; zprice [S.world.pos]⟩
  obtain ⟨p,gap⟩ := (S.deck hy).compare h θ lo (hc _ rad.ge)
  rw [S.world.ship.lab_cabin] at p gap
  apply Radial.space_wrap rad hv p gap _ S.world.det
  rw [Lab.conormal, mat_normal, e, gate, Radial.unit, sdir, rad, S.world.ship.toCabin_eq,
      ← ktx_smul, ksp_ktx, mul_zero, Matrix.mulVec_smul, smul_smul, smul_smul, smul_smul]
  congr 2
  ring

lemma bg_det (x) : (kBg x).det = -(kZ x+1)^6 := by
  rw [kBg, Matrix.det_diagonal, kZ, sub_add_cancel]
  simp [Fin.prod_univ_succ]
  ring

lemma bg_lip {z : K} (hv : 0 < v) (hz : Price v (z-1)) :
    Price v (-64 - -((z+1)^6)) := by
  have h : Hol (fun z : K => -((z+1)^6)) (disc 0 1) := ((Hol.id.add (.const _)).pow _).neg
  rw [show (-64:K) = -((1+1)^6) by norm_num]
  exact ((h.price_sub_disc (p := 0) (fun _ hy => by zprice [mem_disc.mp hy])
    (hz.high hv) mem_disc_self hz).mono (by rarith)).sub_symm

lemma det (hq : q.Worthy) :
    ∃ p > 0, ∀ {R j D b g α},
      Setup q R j D b → WellTempered q R j D b g α →
        ∀ θ, ∀ y ∈ innerBand D,
          let x := toLab ftn R.Q y
          Price p ((g θ x).det - (kBg x).det) := by
  obtain ⟨v,hv,lo,hc⟩ := schwarz_size hq
  refine ⟨v,hv,?_⟩
  intro R j D b g α S h θ y hy
  obtain ⟨p,gap⟩ := (S.deck hy).compare h θ lo (hc _ hy.1)
  have d := (Bridge.det_gap hv p gap.sub_symm).sub_symm
  rw [Radial.schwarz_det hy.1, wrap_apply, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, S.world.ship.cabin_det] at d
  dsimp only
  rw [bg_det]
  refine Price.sub_trans ?_ (bg_lip hv ((S.world.in_z hy).mono (by price [lo,S.budget.high])))
  rw [show ∀ a : K, a - -64 = 64 * (1/8*a*(1/8) - -1) by intro; ring]
  zprice [d]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band
