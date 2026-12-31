module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Tune

/-!
# Direct insertion, counterterm, lifting, and speed

The direct insertion couples a test field to a quadratic density.
On a reed this density is itself holomorphic on our price disc
(the carrier cancels, without having to shrink the disc for large
space-time coordinates). Thus we can take its slope -- including
inside the pairing -- with analogous price, support, and symmetry
laws. This supplies in particular the counterterm in the impedance
variation (ADS jfabric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped XPay KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]
variable [EnergyTheory]

section
variable [Request] [Design] [Forecast] {s : Stage}

section
variable {w e : ℝ} {t t' : Piano s} {r v : Reed} {z z' : K}

variable {H : MF}

/-! ## A shape for densities -/

structure Foil (t : Piano s) (u : MF) : Prop where
  profile : Profile 0 u
  hol (X) : Hol u (disc s.bandR X)
  small : Small s u
  real : bar u = u
  rev : t.G.Reversible → revF u = u

namespace Foil

variable {u v : MF}

theorem uniform (h : Foil t u) : UniformZ s.bandR u :=
  ⟨h.profile.reg.lifts,h.hol⟩

theorem still (h : Foil t u) : Still u := h.profile.flo.still

theorem sub (h : Foil t u) (k : Foil t v) : Foil t (u-v) :=
  ⟨h.profile.sub k.profile, fun X => (h.hol X).sub (k.hol X), h.small.sub k.small,
   by rw [bar_sub,h.real,k.real],
   fun g => by rw [revF_sub,h.rev g,k.rev g]⟩

theorem scale (h : Foil t u) (a : K) : Foil t (a • u) :=
  ⟨h.profile.const_smul a, fun X => (Hol.const a).smul (h.hol X), h.small.scale _,
   by rw [bar_smul_K,h.real], fun g => by rw [revF_smul,h.rev g]⟩

theorem closed (a : ∀ p, ∃ v, Foil t v ∧ Price p (u-v)) : Foil t u := by
  have uni : UniformZ s.bandR u :=
    .of_approx fun p =>
      let ⟨_,h,k⟩ := a p
      ⟨_,h.uniform,k.sub_symm⟩
  have small : Small s u := by
    refine .of_outside fun X hx => eq_of_price fun p => ?_
    obtain ⟨v,h,k⟩ := a p
    rw [← h.small.outside hx]
    exact k.apply X
  have still : Still u := by
    intro X y b i hi
    refine eq_of_price fun p => ?_
    obtain ⟨v,h,k⟩ := a p
    have j := k.apply (X+shift4 y b i)
    rw [Pi.sub_apply,h.still X y b i hi] at j
    exact j.sub_trans (k.sub_symm.apply X)
  refine ⟨⟨⟨_,uni⟩,small.short,still.flo⟩,uni.hol,small,
    eq_of_price (fun p => ?_),fun g => eq_of_price fun p => ?_⟩
  · obtain ⟨v,h,k⟩ := a p
    have j := price_bar_iff.mpr k
    rw [bar_sub,h.real] at j
    exact j.sub_trans k.sub_symm
  · obtain ⟨v,h,k⟩ := a p
    have j := price_revF _ k
    rw [revF_sub,h.rev g] at j
    exact j.sub_trans k.sub_symm

theorem star (h : Foil t u) (H) :
    couple (bar H) u = conj (couple H u) := by rw [conj_couple,h.real]

end Foil

theorem pair_zero (a : KM) : EE.pair a 0 = 0 := by simp [EE.pair]

theorem Small.pair {u} (m : Small s u) (H : MF) (X) (ne : EE.pair (H X) (u X) ≠ 0) :
    Price (-s.pitchR) (X 2) :=
  m X (fun e => ne (by rw [e,pair_zero]))

theorem Foil.reverse {u} (h : Foil t u) (g : t.G.Reversible)
    (reg : Reg H) (still : Still H) :
    couple (revF H) u = couple H u := by
  have k : Still (fun X => EE.pair (H X) (u X)) :=
    fun X y b i hi => by dsimp only; rw [still X y b i hi,h.still X y b i hi]
  have q := couple_revF ⟨reg.eePair h.profile.reg,⟨_,h.small.pair H⟩,k.flo⟩
  rw [h.rev g] at q
  exact q

theorem Small.couple_price {u} (m : Small s u) (hu : Reg u)
    (reg : Reg H) {p q} (core : CorePrice s p H) (cost : Price q u) :
    Price (p+q+ -s.pitchR) (couple H u) := by
  refine price_pave ((reg.eePair hu).lifts) ?_ (m.pair H)
  intro X
  by_cases hx : Price (-s.pitchR) (X 2)
  · exact price_pair (core X hx) (cost.apply X)
  · dsimp only; rw [m.outside hx,pair_zero]; exact .zero

/-! ## Slopes in a field family -/

def tilt (f : K → MF) (z : K) : MF :=
  fun X => slopeZ (fun v => f v X) z

/-- Difference quotient across a monomial increment. -/
def sample {A : Type} [Sub A] [SMul K A] (f : K → A) (z : K) (q : ℝ) :=
  (mon q)⁻¹ • (f (z+mon q)-f z)

theorem couple_scale (H u : MF) (c : K) : couple H (c • u) = c • couple H u := by
  rw [← cast_smul,couple_smul_right,KC.smul_def]

namespace Scale

variable {R p q : ℝ}

theorem next_z (hz : Price R z) (hq : R ≤ q) : Price R (z+mon q) :=
  hz.add ((Price.mon q).mono hq)

theorem sample_slope {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] {f : K → A} (h : Scale R p f)
    (hz : Price R z) (hq : R ≤ q) :
    Price (p+q-2*R) (slopeZ f z - sample f z q) := by
  have i := h.taylor (next_z hz hq) hz (e:=q) (by rw [add_sub_cancel_left]; exact .mon q)
  have k := (ExactPrice.mon q).low.inv.smul i
  rw [add_sub_cancel_left,smul_sub,inv_smul_smul₀ (mon_pos q).ne'] at k
  exact k.sub_symm.mono (by karith)

variable {f : K → MF} (h : Scale R p f)
include h

theorem tilt_price (hz : Price R z) :
    Price (p-R) (tilt f z) :=
  fun X => (h.coord X).slope.price hz

theorem sample_tilt (hz : Price R z) (hq : R ≤ q) :
    Price (p+q-2*R) (tilt f z - sample f z q) :=
  fun X => (h.coord X).sample_slope hz hq

variable (a : ∀ x, Price R x → Foil t (f x))
include a

omit h in
theorem foil_sample (hz : Price R z) (hq : R ≤ q) :
    Foil t (sample f z q) :=
  ((a _ (next_z hz hq)).sub (a _ hz)).scale _

theorem foil_tilt (hz : Price R z) :
    Foil t (tilt f z) := by
  refine Foil.closed (fun b => ?_)
  obtain ⟨q,g,k⟩ : ∃ q, R ≤ q ∧ b ≤ p+q-2*R :=
    ⟨max R (b-p+2*R),le_max_left ..,by karith [le_max_right R (b-p+2*R)]⟩
  exact ⟨_,foil_sample a hz g,(h.sample_tilt hz g).mono k⟩

variable (reg : Reg H) {d : ℝ} (core : CorePrice s d H)
include reg core

theorem test_couple : Scale R (d+p+ -s.pitchR) (fun z => couple H (f z)) := by
  refine ⟨hol_pave ?_ (fun _ hz => (reg.eePair (a _ hz).profile.reg).lifts)
    (fun _ hz => ⟨_,(a _ hz).small.pair H⟩),
    fun hz => (a _ hz).small.couple_price (a _ hz).profile.reg reg core (h.price hz)⟩
  intro X
  refine Hol.sum fun i _ => Hol.sum fun j _ => (Hol.const _).mul ?_
  exact fun _ hg d => ((h.coord X).hol hg d).entry i j

theorem tilt_couple (hz : Price R z) :
    couple H (tilt f z) = slopeZ (fun x => couple H (f x)) z := by
  refine eq_of_price fun b => ?_
  obtain ⟨q,g,k⟩ : ∃ q, R ≤ q ∧ b ≤ d+p+ -s.pitchR+q-2*R := by
    let c := b-(d+p+ -s.pitchR)+2*R
    exact ⟨max R c,le_max_left ..,by
      have := le_max_right R c
      unfold c at *
      karith [this]⟩
  have r := (h.foil_tilt a hz).sub (foil_sample a hz g)
  have i := r.small.couple_price r.profile.reg reg core (h.sample_tilt hz g)
  rw [couple_sub_right,sample,couple_scale,couple_sub_right] at i
  exact (i.mono (by karith [k])).sub_trans
    (((h.test_couple a reg core).sample_slope hz g).sub_symm.mono k)

end Scale

private theorem compactIcc {a b : K} (le : a ≤ b) : CompactZ (Set.Icc a b) := by
  rw [← Set.uIcc_of_le le,← boxZ_set_k]; exact MeasureZ.compact_set _

theorem exists_core (s : Stage) (reg : Reg H) (still : Still H) :
    ∃ p, CorePrice s p H := by
  obtain ⟨q,hq⟩ := exists_lt (-s.pitchR)
  have u := (mon_pos q).le
  obtain ⟨p,b⟩ := ((compactIcc ((neg_nonpos.mpr u).trans u)).prod
    (compactIcc (mul_pos zero_lt_two K.pi_pos).le)).exists_price_image
      ((liftsOn_section (.fst .id) (.snd .id)).post reg.lifts)
  exact ⟨p, fun X hx => still.flo.price_of_section X fun y hy =>
    b (X 2,y) ⟨abs_le.mp (hx.high hq).abs_lt_mon.le, hy⟩⟩

/-! ## Direct density and insertion -/

namespace Piano

variable (t : Piano s)

def density (r : Reed) (z : K) := t.keys.directDensity (t.tap r z)

def direct (H : MF) (r : Reed) (z : K) := t.keys.direct H (t.tap r z)

theorem direct_eq (H r z) : t.direct H r z = couple H (t.density r z) := rfl

end Piano

theorem D2_scale {G : Rest} (g : G.Valid) {u v : MF}
    (hu : Reg u) (hv : Reg v) (a : K) :
    G.D2 (a • u) (a • v) = a^2 • G.D2 u v := by
  rw [← cast_smul,← cast_smul a v,g.field.D2_smul hu,g.field.D2_comm,
    g.field.D2_smul hv,g.field.D2_comm,cast_smul,cast_smul,sq,mul_smul]

namespace Hit

variable (h : Hit t w r z)
include h

private theorem B_holX (X) : Hol (t.B r z) (disc s.bandR X) := by
  have base := h.close.right.toCoat.field.base.uniform
  rw [max_eq_right h.nonneg] at base
  have g := h.tapTone
  have jet := (h.C_wide.jet4 g.charge).uniform le_rfl le_rfl g.b_cost g.top
  intro x hx dx
  refine arc_matrix_iff.mpr fun i j => ?_
  simp only [Piano.B,Rest.expand_D2]
  apply Arc.sum
  intro a _
  apply Arc.sum
  intro b _
  have c := (Invoice.kernel_B a b i j).recipe.hol
  have jx := jet.hol X hx dx
  refine ((c (base.hol X hx dx) (fun _ _ => trivial)).mul (jx.apply a)).mul ?_
  exact ((jx.apply b).linear (starLinearEquiv K).toLinearMap).congr fun _ _ =>
    (jet4_bar (h.C_wide.reg.holAt _) b).symm

theorem density_eq :
    t.density r z = (t.keys.r₀ r)^2 • t.B r z := by
  rw [Piano.density,Keyboard.directDensity,h.X_eq,bar_smul_K]
  exact D2_scale h.valid h.C_wide.reg h.C_wide.reg.bar _

theorem foil : Foil t (t.density r z) := by
  rw [h.density_eq]
  exact Foil.scale ⟨h.B_profile,h.B_holX,h.B_small,h.B_real,h.rev_B⟩ _

theorem density_opp :
    t.density r.opp (-z) = t.density r z := by
  rw [h.opp.density_eq,h.density_eq,h.r₀_opp,h.B_opp]

end Hit

namespace Stand

variable (h : Stand t w r)
include h

theorem scale_density : Scale (range s) (-253*s.bandR) (t.density r) := by
  constructor
  · intro x hx dx
    refine arc_pi_iff.mpr fun X => ?_
    exact ((Arc.const ((t.keys.r₀ r)^2)).smul ((h.scale_B.hol hx dx).apply X)).congr
      (fun _ p => congrFun (h.hit (dx p)).density_eq.symm X)
  · intro x p
    rw [(h.hit p).density_eq]
    exact (h.r_sq_price.smul (h.scale_B.price p)).mono (by karith)

theorem shape : ∀ z, Price (range s) z → Foil t (t.density r z) :=
  fun _ p => (h.hit p).foil

theorem P (H) : t.keys.P H r = t.direct H r (t.loc r) := by
  rw [Keyboard.P,h.center]; rfl

theorem scale_direct (reg : Reg H) {p} (core : CorePrice s p H) :
    Scale (range s) (p-s.overhead) (t.direct H r) :=
  (h.scale_density.test_couple h.shape reg core).mono (by eprice [s.weight_pos])

theorem counter :
    t.keys.counter r = half r • tilt (t.density r) (t.loc r) := by
  funext X
  simp only [Keyboard.counter,h.center,h.slide_tap,h.sign,Pi.smul_apply]
  exact congrArg ((half r) • ·)
    (has_shift ((h.scale_density.coord X).holAt h.target.price)).difZ

theorem counter_shape : Foil t (t.keys.counter r) := by
  rw [h.counter]
  exact (h.scale_density.foil_tilt h.shape h.target.price).scale _

theorem counter_price : Price (-2*range s) (t.keys.counter r) := by
  rw [h.counter]
  exact (h.half_price.smul (h.scale_density.tilt_price h.target.price)).mono
    (by xpay s.weight_pos [])

theorem counter_opp : t.keys.counter r.opp = t.keys.counter r := by
  have e : tilt (t.density r.opp) (t.loc r.opp) = -(tilt (t.density r) (t.loc r)) := by
    funext X
    exact slope_flip (R:=range s) ((h.opp.scale_density.coord X).holAt h.opp.target.price)
      ((h.scale_density.coord X).holAt h.target.price) fun δ p => by
        rw [h.loc_opp, ← neg_add,(h.target.plus p).density_opp]
  rw [h.opp.counter,h.counter,e,half_opp,neg_smul,smul_neg,neg_neg]

theorem counterLaw : CounterLaw s t.keys r :=
  ⟨h.counter_shape.profile,h.counter_shape.small,
    h.counter_price.mono (by xpay s.weight_pos []),h.counter_opp,h.counter_shape.real,
    h.counter_shape.rev⟩

variable (reg : Reg H) (still : Still H)
include reg still

theorem hol_direct : Hol (t.direct H r) (scopeK s) :=
  let ⟨_,c⟩ := exists_core s reg still
  (h.scale_direct reg c).hol

theorem a :
    t.keys.a H r = half r • slopeZ (t.direct H r) (t.loc r) := by
  have e : difZ (fun δ => t.keys.direct H (t.keys.slide δ (t.keys.center r))) 0 1 =
      slopeZ (t.direct H r) (t.loc r) := by
    simp only [h.center,h.slide_tap]
    exact (has_shift (hol_zone (h.hol_direct reg still) h.target.price)).difZ
  rw [Keyboard.a,e,h.sign,half,KC.smul_def,KC.ofK_neg,KC.ofK_inv,div_eq_mul_inv,
    neg_mul,neg_mul,mul_comm]

theorem via_counter : t.keys.a H r = couple H (t.keys.counter r) := by
  obtain ⟨_,c⟩ := exists_core s reg still
  rw [h.a reg still,h.counter,couple_scale,h.scale_density.tilt_couple h.shape reg c
    h.target.price]
  rfl

theorem a_price {p} (core : CorePrice s p H) : Price (p-2*range s) (t.keys.a H r) := by
  rw [h.a reg still]
  exact (h.half_price.smul ((h.scale_direct reg core).slope.price h.target.price)).mono
    (by eprice [s.weight_pos])

theorem atReed : AtReed s t.keys H r where
  price core := (h.a_price reg still core).mono (by eprice [s.weight_pos])
  via_counter := h.via_counter reg still
  opp := by rw [h.opp.via_counter reg still,h.via_counter reg still,h.counter_opp]
  star := by
    rw [h.via_counter reg.bar still.bar,h.via_counter reg still,h.counter_shape.star]
  reversal g := by
    rw [h.via_counter reg.revF still.revF,h.via_counter reg still,
      h.counter_shape.reverse g reg still]

end Stand

namespace Hit
open scoped ZoomCalc.KRing

variable (h : Hit t w r z) (reg : Reg H) (still : Still H)
include h reg still

theorem cancel :
    2*t.keys.a H r * (polarity r : KC) = -slopeZ (t.direct H r) (t.loc r) := by
  rw [h.a reg still,KC.smul_def]
  kring [h.half_id]

theorem variation :
    t.keys.dVar H (t.tap r z) - t.keys.P H r =
      ((t.direct H r z - t.direct H r (t.loc r)) -
        (z-t.loc r) • slopeZ (t.direct H r) (t.loc r)) +
      2*t.keys.a H r * ((t.d r z - polarity r*(z-t.loc r) : K) : KC) := by
  rw [Keyboard.dVar,t.reed_tap,h.P]
  change t.direct H r z + _*(t.d r z : KC) - _ = _
  rw [KC.smul_def,KC.ofK_sub (t.d r z),KC.ofK_mul]
  karith [(h.cancel reg still) * ((z-t.loc r : K) : KC)]

theorem variation_price {p b} (hb : Price b (t.keys.bias (t.tap r z)))
    (core : CorePrice s p H) :
    Price (p+2*b-s.pinLoss) (t.keys.dVar H (t.tap r z)-t.keys.P H r) := by
  have e := h.d_linear hb
  rw [h.bias] at hb e
  rw [h.variation reg still]
  have two : Price 0 (2:KC) := by zprice []
  exact (((h.scale_direct reg core).taylor h.price h.target.price hb).mono
    (by eprice [s.weight_pos])).add
      (((two.mul (h.a_price reg still core)).mul e.ofK).mono (by eprice [s.weight_pos]))

theorem atNote : AtNote s t.keys H (t.tap r z) where
  direct core := (h.scale_direct reg core).price h.price
  taylor hb core := by rw [t.reed_tap]; exact h.variation_price reg still hb core
  hol := by
    simp only [h.slide_tap]
    exact (hol_shift (h.hol_direct reg still) h.price).mono slideScope
  hol_price core _ p := by
    rw [h.slide_tap]
    exact (h.scale_direct reg core).price (h.price.add (slideScope p))
  opp := by
    rw [← t.tap_opp]
    change couple H (t.density _ _) = couple H (t.density _ _)
    rw [h.density_opp]
  star := h.foil.star H
  reversal g := h.foil.reverse g reg still

end Hit

theorem Setup.insertions (h : Setup t w) : Insertions s t.keys where
  counter hr := (h.stand hr).counterLaw
  note {H} reg still {n} hn := by rw [← h.tap_off n]; exact (h.note hn).atNote reg still
  reed reg still _ hr := (h.stand hr).atReed reg still

/-! ## Completing comparisons -/

namespace Chord

variable (m : Chord t t' w e r v z z')
include m

theorem density :
    Price (e-6*range s) (t.density r z - t'.density v z') := by
  rw [m.one.density_eq,m.two.density_eq]
  exact (m.r_along.sq.smul ⟨m.one.B_price,m.two.B_price,m.B_diff.mono
    (by eprice [s.weight_pos])⟩).diff.mono (by eprice [s.weight_pos])

theorem direct (reg : Reg H) {p} (core : CorePrice s p H) :
    Price (p+e-7*range s) (t.direct H r z - t'.direct H v z') := by
  rw [t.direct_eq,t'.direct_eq, ← couple_sub_right]
  have a := m.one.foil
  have b := m.two.foil
  exact ((a.small.sub b.small).couple_price (a.profile.reg.sub b.profile.reg) reg core
    m.density).mono (by eprice [s.weight_pos])

end Chord

theorem Couple.insert (m : Couple t t' w e r v)
    (reg : Reg H) (still : Still H) {p} (core : CorePrice s p H) :
    Price (p+e-9*range s) (t.keys.P H r - t'.keys.P H v) ∧
      Price (p+e-9*range s) (t.keys.a H r - t'.keys.a H v) := by
  rw [m.fst.P,m.snd.P,m.fst.a reg still,m.snd.a reg still,m.twin.half_eq, ← smul_sub]
  have h := m.target
  have k := slope_compare (m.fst.scale_direct reg core).hol (m.snd.scale_direct reg core).hol
    h.price h.price' (fun _ p => (h.plus p).direct reg core)
  exact ⟨(h.direct reg core).mono (by eprice [s.weight_pos]),
   (m.fst.half_price.smul k).mono (by eprice [s.weight_pos])⟩

theorem Duet.comparison (m : Duet t t' w e) {d} (le : d ≤ e-10*range s) :
    Comparison s t.keys t'.keys d := by
  have a : 0 ≤ s.bandR := m.left.nonneg
  have b : 3*s.bandR ≤ fee s := by xpay s.weight_pos []
  have c : fee s ≤ range s := by xpay s.weight_pos []
  have k : d ≤ e-3*s.bandR-6*range s := by karith [le,a,b,c]
  constructor
  · exact fun h => (m.same h).root.mono (by karith [le,a,b,c])
  · exact fun h => (m.same h).slope.mono (by karith [le,a,b,c])
  · exact fun h => (m.same h).r_diff.mono (by karith [le,a,b,c])
  · intro n hn
    have p := (m.note hn).bias
    rw [m.left.tap_off,m.right.tap_off] at p
    exact p.mono (by karith [k,a,b,c])
  · intro n hn
    have p := (m.note hn).pin
    rw [m.left.tap_off,m.right.tap_off,sub_self,neg_zero,zero_carry] at p
    exact p.mono k
  · intro n hn
    have p := (m.note hn).X
    rw [m.left.tap_off,m.right.tap_off,sub_self,neg_zero,zero_carry] at p
    exact p.mono k
  · intro n hn
    have p := (m.note hn).d
    rw [m.left.tap_off,m.right.tap_off] at p
    exact p.mono k
  · intro r hr _ reg still p core
    have q := (m.same hr).insert reg still core
    have i : p+d ≤ p+e-9*range s := by karith [le,a,b,c]
    exact ⟨q.1.mono i,q.2.mono i⟩
  · intro n hn _ reg still p core
    have q := (m.reed_note hn).insert reg still core
    have i : p+d ≤ p+(e-s.bandR)-9*range s := by karith [le,a,b,c]
    exact ⟨q.1.mono i,q.2.mono i⟩

/-! ## Differentiating at the ideal reed

For the exact ideal counterterm formula we differentiate the
density at fixed field point. Mixed derivatives commute by joint
holomorphy, so this calculation only needs the actual first-order
phase rotation at that point.
-/

structure Bend (u : K → K4 → KC) (v : K4 → KC) : Prop where
  joint (X) : HolAt (fun y => u y.1 y.2) ((0,X) : K × K4)
  slope (X) : HasDifZ (fun z => u z X) 0 1 (v X)

namespace Bend

private theorem fst (f : K × K4 → KC) (X : K4) :
    difZ f (0,X) (1,0) = difZ (fun z => f (z,X)) 0 1 := by
  rw [← difZ_line]
  simp

private theorem snd (f : K × K4 → KC) (z X W) :
    difZ f (z,X) (0,W) = difZ (fun Y => f (z,Y)) X W := by
  rw [← difZ_line, ← difZ_line (f:=fun Y => f (z,Y))]
  simp

variable {u : K → K4 → KC} {v : K4 → KC} (h : Bend u v)
include h

theorem D (i) : Bend (fun z => Cal.D i (u z)) (Cal.D i v) := by
  let f (y : K × K4) := u y.1 y.2
  let W : K4 := Pi.single i 1
  let g (y : K × K4) := difZ f y (0,W)
  have j X : HolAt g (0,X) := (h.joint X).holAt_difZ_const _
  have eq z X : Cal.D i (u z) X = g (z,X) := (snd f z X W).symm
  constructor
  · intro X
    simp only [eq]; exact j X
  · intro X
    simp only [eq]
    have a (X) : difZ f (0,X) (1,0) = v X := (fst f X).trans (h.slope X).difZ
    have b : difZ (fun z => g (z,X)) 0 1 = Cal.D i v X := by
      rw [← fst]
      calc
        _ = difZ (fun y => difZ f y (1,0)) (0,X) (0,W) := (h.joint X).difZ_comm _ _
        _ = Cal.D i v X := by rw [snd, funext a]; rfl
    rw [← b]
    exact ((j X).comp (f:=fun z => (z,X)) (HolAt.id.pair (.const X))).hasDifZ _

theorem star : Bend (fun z X => conj (u z X)) (fun X => conj (v X)) :=
  let f := (starLinearEquiv K (A:=KC)).toLinearMap
  ⟨fun X => (h.joint X).linear f, fun X => (h.slope X).linear f⟩

end Bend

def Bends (u : K → MF) (v : MF) :=
  ∀ i j, Bend (fun z X => u z X i j) (fun X => v X i j)

namespace Bends

variable {u : K → MF} {v : MF} (h : Bends u v)
include h

theorem conjugate : Bends (fun z => bar (u z)) (bar v) :=
  fun i j => (h i j).star

theorem jet (X a) :
    HasDifZ (fun z => jet4 (u z) X a) 0 1 (jet4 v X a) := by
  cases a with
  | v i j => exact (h i j).slope X
  | d k i j => exact ((h i j).D k).slope X
  | dd k l i j => exact (((h i j).D l).D k).slope X

theorem density (G : Rest) (X i j) :
    HasDifZ (fun z => G.D2 (u z) (bar (u z)) X i j) 0 1
      ((G.D2 v (bar (u 0)) + G.D2 (u 0) (bar v)) X i j) := by
  simp only [Pi.add_apply,Matrix.add_apply,Rest.expand_D2, ← Finset.sum_add_distrib]
  apply HasDifZ.sum
  intro a _
  apply HasDifZ.sum
  intro b _
  let c := bc G X a b i j
  have k := (HasDifZ.const c).mul (h.jet X a)
  rw [zero_mul,zero_add] at k
  exact k.mul (h.conjugate.jet X b)

end Bends

theorem Stand.U_joint (h : Stand t w r) (X) :
    HolAt (fun y => t.U r y.1 y.2) ((0,X) : K × K4) := by
  have g : Hol (fun y => t.U r y.1 y.2) (scopeK s ×ˢ disc s.bandR X) :=
    hol_prod (fun _ p => (h.tone.uniform (h.hit p).U_wide).hol X)
      (fun Y _ => h.U_hol.apply Y)
  have n : NearZ (0:K) (scopeK s) := ⟨_,zone .zero⟩
  obtain ⟨_,a⟩ := n.prod (show NearZ X (disc s.bandR X) from ⟨_,fun _ p => p⟩)
  exact ⟨_,g.mono a⟩

def pulse (s : Stage) (u : MF) : MF :=
  fun Z => ((s.τ*s.θ (Z 3)) • KC.I) • u Z

namespace Stand

-- Convenient globally modulated family agreeing everywhere in scope.

private def family (t : Piano s) (r : Reed) (z : K) : MF := t.keys.r₀ r • t.C r z

variable (h : Stand (ideal s) w r)
include h

private theorem C_joint (i j X) :
    HolAt (fun y => (ideal s).C r y.1 y.2 i j) ((0,X) : K × K4) := by
  let p (y : K × K4) := s.τ*y.1*y.2 3
  have a : HolAt (fun y => KC.phase (p y)) (0,X) :=
    HolAt.comp (f:=p) (g:=KC.phase) ⟨_,hol_phase _⟩
      (((HolAt.const s.τ).mul HolAt.id.fst).mul (HolAt.id.snd.apply 3))
  refine (a.mul ((h.U_joint X).linear (Matrix.entryLinearMap K KC i j))).congr
    (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← (ideal s).carry_U,carry,Piano.shift,ideal_skew,zero_mul]
  change _ = KC.phase (0*_ + 0*_ + _) * _
  rw [zero_mul,zero_mul,zero_add,zero_add]
  rfl

private theorem family_zero :
    family (ideal s) r 0 = (ideal s).keys.X (s.baseNote r) := by
  simpa only [Piano.ideal_tap_zero] using! h.zero.X_eq.symm

private theorem bends :
    Bends (family (ideal s) r) (pulse s ((ideal s).keys.X (s.baseNote r))) := by
  let c := (ideal s).keys.r₀ r
  intro i j
  refine ⟨fun X => (HolAt.const c).smul (h.C_joint i j X), fun X => ?_⟩
  rw [h.pure_X,pulse,Pi.smul_apply,smul_comm _ ((ideal s).keys.r₀ r)]
  exact ((h.pure_C X).2.const_smul c).linear (Matrix.entryLinearMap K KC i j)

private theorem tilt_formula :
    let u := (ideal s).keys.X (s.baseNote r)
    tilt ((ideal s).density r) 0 = s.rest.D2 (pulse s u) (bar u) + s.rest.D2 u (bar (pulse s u)) := by
  intro u
  funext X
  apply Matrix.ext
  intro i j
  have k := h.bends.density s.rest X i j
  rw [h.family_zero] at k
  have a : HasDifZ (fun z => (ideal s).density r z X i j) 0 1
      (tilt ((ideal s).density r) 0 X i j) :=
    ((h.scale_density.coord X).has (z:=0) .zero).linear (Matrix.entryLinearMap K KC i j)
  unfold u
  apply a.uniq
  refine k.congr (germ_zone (R:=range s) fun z p => ?_)
  rw [family, ← (h.hit p).X_eq]; rfl

theorem pure_counter :
    let u := (ideal s).keys.X (s.baseNote r)
    (ideal s).keys.counter r =
      half r • (s.rest.D2 (pulse s u) (bar u) + s.rest.D2 u (bar (pulse s u))) := by
  rw [h.counter,h.pure_loc,h.tilt_formula]

theorem pure_derivative (Z) :
    difZ (fun δ => (ideal s).keys.modulate (-δ)
        ((ideal s).keys.X ((ideal s).keys.slide δ (s.baseNote r))) Z) 0 1 =
      ((s.τ*(s.θ (Z 3)-Z 3)) • KC.I) • (ideal s).keys.X (s.baseNote r) Z := by
  let c := (ideal s).keys.r₀ r
  rw [h.pure_X,Pi.smul_apply,smul_comm _ c]
  apply HasDifZ.difZ
  refine ((h.pure_U Z).const_smul c).congr (germ_zone (R:=range s) fun δ p => ?_)
  rw [← Piano.ideal_tap_zero,h.zero.demod p,Piano.ideal_shift_zero,zero_carry,zero_add]
  rfl

end Stand

end

/-!
# Liftable slots across frequencies

The regularity estimates and price losses are uniform on the frequency
domains, so the canonical inversions lift intrinsically (the joint lifting
lemma for slot answers). Carry this through tuning, by uniform convergence
in the oscillator iterations. Finally the impedance differentiation lemma
applies along each reed.
-/

open Function Set

variable {t : Piano s} {w : ℝ}
variable {A R : Type} [Reps A R] {S : Set A}

/-! ## Joint lifts of fields -/

abbrev Joint {B T : Type} [Reps B T] (S : Set A) (u : A → K4 → B) :=
  LiftsOn (uncurry u) (S ×ˢ univ)

theorem dropX {B T : Type} [Reps B T] {f : A → B} (h : LiftsOn f S) :
    LiftsOn (fun z : A × K4 => f z.1) (S ×ˢ univ) :=
  h.comp (.fst .id) (fun _ e => e.1)

namespace Joint

theorem scale {a : A → K} {u : A → MF} (h : Joint S u) (l : LiftsOn a S) :
    Joint S (fun x => a x • u x) :=
  (dropX l).smul h

theorem eq {B T : Type} [Reps B T] {u v : A → K4 → B} (h : Joint S u) (e : EqOn u v S) :
    Joint S v :=
  h.congr fun _ d => congrFun (e d.1) _

theorem D {u : A → K4 → KC} (h : Joint S u) (reg : ∀ x ∈ S, UniformZ w (u x)) (i) :
    Joint S (fun x => Cal.D i (u x)) :=
  LiftsOn.difZ_family (f:=fun z : A × K4 => u z.1)
    (a:=Prod.snd) (v:=fun _ => Pi.single i 1) (U:=S ×ˢ univ) (r:=w)
    (h.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ e => ⟨e.1.1,trivial⟩))
    (fun _ e => (reg _ e.1).hol _) (.snd .id) (.const _)

theorem jet {u : A → MF} (h : Joint S u) (reg : ∀ x ∈ S, UniformZ w (u x)) (a) :
    Joint S (fun x X => jet4 (u x) X a) := by
  have l i j : Joint S (fun x X => u x X i j) := h.entry i j
  have d i j x hx := (reg x hx).entry i j
  cases a with
  | v i j => exact l i j
  | d k i j => exact (l i j).D (d i j) k
  | dd k b i j =>
    exact ((l i j).D (d i j) b).D (fun _ hx => (d i j _ hx).difZ_dir _) k

theorem D2 {G : Rest} {p} (g : G.Coat 0 p)
    {u : A → MF} (h : Joint S u) (reg : ∀ x ∈ S, UniformZ w (u x)) :
    Joint S (fun x => G.D2 (u x) (bar (u x))) := by
  refine LiftsOn.matrix fun i j => ?_
  simp only [uncurry,Rest.expand_D2]
  refine LiftsOn.sum fun a _ => LiftsOn.sum fun b _ => ?_
  have bc := ((Invoice.kernel_B a b i j).recipe.sleeve g.field.base).uniform.lifts
  refine (((LiftsOn.id.snd.post bc).mul (h.jet reg a)).mul ?_)
  exact (h.jet reg b).conj.congr fun _ hx =>
    (jet4_bar ((show Reg _ from ⟨_,reg _ hx.1⟩).holAt _) b).symm

theorem pave {p} {u : A → K4 → KC} (h : Joint S u)
    (support : ∀ x ∈ S, ∀ X, u x X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun x => pave (u x)) S := by
  apply LiftsOn.integralZ_finite
  refine LiftsOn.integralZ (μ:=volumeZ) (f:=fun (z : A × K) y => u z.1 (section4 y (2*K.pi*z.2))) ?_ ?_
  · exact h.comp (.pair (.fst (.fst .id))
      (liftsOn_section (.snd .id) (.mul (.const _) (.snd (.fst .id)))))
      fun _ hx => ⟨hx.1.1,trivial⟩
  · obtain ⟨q,hq⟩ := exists_lt p
    refine ⟨_, (boxZ (-(mon q)) (mon q)).compact_set, subset_univ _, fun z hz y _ ne => ?_⟩
    rw [boxZ_set_k, uIcc_of_le ((neg_nonpos.mpr (mon_pos _).le).trans (mon_pos _).le)]
    exact abs_le.mp (price_mon_all_iff.mp (support _ hz.1 _ ne) q hq).le

theorem test {u : A → MF} (h : Joint S u) (m : ∀ x ∈ S, Small s (u x))
    {H} (reg : Reg H) :
    LiftsOn (fun x => couple H (u x)) S := by
  refine Joint.pave (u:=fun x X => EE.pair (H X) (u x X)) ?_ (fun _ hx => (m _ hx).pair H)
  simp only [Joint,EE.pair]
  refine LiftsOn.sum fun i _ => LiftsOn.sum fun j _ => ?_
  exact ((LiftsOn.id.snd.post reg.lifts).entry i j).mul (h.entry i j)

end Joint

/-! ## Sweep across reeds -/

/-- A family of test reeds. -/
structure Sweep (t : Piano s) (w : ℝ) (S : Set A) (r : A → Reed) : Prop
    extends Setup t w where
  reed : LiftsOn r S
  test : ∀ x ∈ S, s.TestReed (r x)

/-- A family with temporal offsets. -/
structure Stride (t : Piano s) (w : ℝ) (S : Set A) (r : A → Reed) (z : A → K) : Prop
    extends Sweep t w S r where
  offset : LiftsOn z S
  price : ∀ x ∈ S, Price (range s) (z x)

section

variable {r : A → Reed} {z : A → K}

namespace Sweep
variable (h : Sweep t w S r)
include h

theorem stride (l : LiftsOn z S) (p : ∀ x ∈ S, Price (range s) (z x)) :
    Stride t w S r z :=
  ⟨h,l,p⟩

theorem atReed {x} (hx : x ∈ S) : Stand t w (r x) :=
  h.stand (h.test _ hx)

theorem B : LiftsOn (fun x => (r x).B) S := h.reed.fst.fst

theorem q : LiftsOn (fun x => (r x).q) S := h.reed.fst.snd

theorem ne : ∀ x ∈ S, (r x).q ≠ 0 :=
  fun _ hx => (h.atReed hx).low_q.ne_zero

theorem spin : LiftsOn (fun x => (r x).spin) S := h.reed.snd.fst

theorem level : LiftsOn (fun x => (r x).level) S := h.reed.snd.snd

theorem polarity : LiftsOn (fun x => polarity (r x)) S :=
  h.q.div h.q.abs fun _ hx => abs_ne_zero.mpr (h.ne _ hx)

theorem half : LiftsOn (fun x => half (r x)) S :=
  (((LiftsOn.const 2).mul h.polarity).inv fun _ hx =>
    mul_ne_zero (by norm_num) (h.atReed hx).pol_ne).neg

theorem base : LiftsOn (fun x => s.baseKey (r x)) S :=
  (((((LiftsOn.const _).mul (h.B.pow 2)).div h.q h.ne).add
    (h.spin.mul (.const _))).add
    (((h.q.abs.div h.q h.ne).mul (.const _)).mul (h.level.add (.const _)))).neg

theorem baseNote : LiftsOn (fun x => s.baseNote (r x)) S :=
  h.reed.fst.pair (h.spin.pair (h.level.pair h.base))

theorem dual : Joint S (fun x => s.dual (s.baseNote (r x))) :=
  (LightTheory.spectral h.plane).lifts_dual.comp ((dropX h.baseNote).pair (.snd .id))
    fun _ hx => ⟨h.ne _ hx.1,(h.atReed hx.1).tone.mem.valid⟩

end Sweep

namespace Stride
variable (h : Stride t w S r z)
include h

theorem hit {x} (hx : x ∈ S) : Hit t w (r x) (z x) :=
  (h.atReed hx).hit (h.price _ hx)

theorem key : LiftsOn (fun x => key s (r x) (z x)) S :=
  h.base.add ((LiftsOn.const _).mul h.offset)

theorem label : LiftsOn (fun x => (t.tap (r x) (z x)).lab) S :=
  ((h.B.add ((LiftsOn.const _).mul h.key)).pair h.q).pair h.key

theorem shift : LiftsOn (fun x => t.shift (r x) (z x)) S :=
  (((LiftsOn.const _).mul h.key).pair (.const _)).pair ((LiftsOn.const _).mul h.offset)

theorem Y : Joint S (fun x => t.Y (r x) (z x)) := by
  simp only [Piano.Y_eq]
  have a := dropX h.shift
  have b : LiftsOn (fun x : A × K4 => x.2) (S ×ˢ univ) := .snd .id
  exact (((a.fst.fst.mul (b.apply 0)).add (a.fst.snd.mul (b.apply 1))).add
    (a.snd.mul (b.apply 3))).phase.smul h.dual

private theorem raw : Joint S (fun x => t.C (r x) (z x)) ∧
    LiftsOn (fun x => t.D (r x) (z x)) S := by
  have boxed x hx : Rest.Boxed (-s.bandR) s.bandR (Wide s.bandR (t.tap (r x) (z x)).lab) :=
    ⟨Window.zero,fun u => (h.hit hx).tapTone.support u.within,fun u => (h.hit hx).tapTone.uniform u⟩
  obtain ⟨c,d⟩ := h.valid.field.liftsOn_answer
    (f:=fun _ => 0) (a:=fun _ => 1) boxed (fun _ hx => (h.hit hx).route.toPass)
    h.label h.Y (.const 0) (.const 1)
    (fun _ _ => Window.zero) (fun _ _ => SymF.zero) (fun _ hx e => ((h.hit hx).Y_ne e).elim)
  exact ⟨c,d.re⟩

theorem C : Joint S (fun x => t.C (r x) (z x)) := h.raw.1

theorem D : LiftsOn (fun x => t.D (r x) (z x)) S := h.raw.2

theorem next {p} (hp : range s ≤ p) : Stride t w S r (fun x => z x + mon p) :=
  h.stride (h.offset.add (.const _)) (fun _ hx => Scale.next_z (h.price _ hx) hp)

theorem rawSlope : LiftsOn (fun x => slopeZ (t.D (r x)) (z x)) S := by
  refine LiftsOn.limit fun p => ?_
  let q := max (range s) (p+2*range s)
  have le : range s ≤ q := le_max_left _ _
  refine ⟨fun x => sample (t.D (r x)) (z x) q,
    (LiftsOn.const _).smul ((h.next le).D.sub h.D),fun x hx => ?_⟩
  rw [← neg_sub]
  exact ((h.atReed hx).scale_D.sample_slope (h.price _ hx) le).neg.mono (by
    karith [show p+2*range s ≤ q from le_max_right _ _])

theorem step : LiftsOn (fun x => t.step (r x) (z x)) S :=
  h.offset.sub (h.D.div (((LiftsOn.const _).mul h.q).mul (.const _))
    (fun _ hx => (h.atReed hx).model.2.ne_zero))

end Stride

/-! ## Tuning and normalization -/

namespace Sweep
variable (h : Sweep t w S r)
include h

private theorem iter (n : ℕ) : LiftsOn (fun x => (t.step (r x))^[n] 0) S := by
  induction n with
  | zero => exact .const 0
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (h.stride ih fun x hx =>
      let k := h.atReed hx
      (k.inner (k.scale_step.iter (hull_lt _) _)).price).step

theorem loc : LiftsOn (fun x => t.loc (r x)) S := by
  refine LiftsOn.limit fun p => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ((p-hull s)/(s.fy 0.48-hull s))
  replace hn := (div_lt_iff₀ (sub_pos.mpr (hull_lt _))).mp hn
  refine ⟨_,h.iter n,fun x hx => ?_⟩
  rw [← neg_sub]
  have k := h.atReed hx
  exact (k.scale_step.iter_bound (hull_lt _) k.loc_hull k.fixed n).neg.mono (by karith [hn])

theorem target : Stride t w S r (fun x => t.loc (r x)) :=
  h.stride h.loc fun _ hx => (h.atReed hx).target.price

theorem root : LiftsOn (fun x => t.keys.root (r x)) S :=
  h.target.key.congr fun _ hx => (h.atReed hx).root.symm

theorem slope : LiftsOn (fun x => t.keys.slope (r x)) S :=
  h.target.rawSlope.congr fun _ hx => (h.atReed hx).slope.symm

theorem inv : LiftsOn (fun x => (t.keys.r₀ (r x))⁻¹) S :=
  h.slope.abs.sqrt.congr fun _ hx => (h.atReed hx).r_inv_eq.symm

theorem factor : LiftsOn (fun x => t.keys.r₀ (r x)) S :=
  (h.inv.inv fun _ hx => inv_ne_zero (h.atReed hx).r_ne).congr fun _ _ => inv_inv _

end Sweep

namespace Stride
variable (h : Stride t w S r z)
include h

theorem X : Joint S (fun x => t.keys.X (t.tap (r x) (z x))) :=
  (h.C.scale h.factor).eq fun _ hx => (h.hit hx).X_eq.symm

theorem pin : Joint S (fun x => t.keys.pin (t.tap (r x) (z x))) :=
  (h.Y.scale h.inv).eq fun _ _ => (t.pin ..).symm

theorem d : LiftsOn (fun x => t.keys.d (t.tap (r x) (z x))) S :=
  ((h.factor.pow 2).mul h.D).congr fun _ hx => (h.hit hx).d_eq.symm

theorem density : Joint S (fun x => t.density (r x) (z x)) :=
  h.X.D2 h.close.right.toCoat fun _ hx => (h.hit hx).tapTone.uniform (h.hit hx).X_wide

theorem direct {H} (reg : Reg H) : LiftsOn (fun x => t.direct H (r x) (z x)) S :=
  h.density.test (fun _ hx => (h.hit hx).foil.small) reg

theorem tilt : Joint S (fun x => tilt (t.density (r x)) (z x)) := by
  refine LiftsOn.limit fun p => ?_
  let d := p + 2*range s + 253*s.bandR
  let q := max (range s) d
  have le : range s ≤ q := le_max_left _ _
  refine ⟨fun x => sample (t.density (r x.1)) (z x.1) q x.2,
    (LiftsOn.const (mon q)⁻¹).smul ((h.next le).density.sub h.density),fun x hx => ?_⟩
  have up := (h.atReed hx.1).scale_density.sample_tilt (h.price _ hx.1) le
  rw [← neg_sub]
  refine (up.apply x.2).neg.mono ?_
  karith [show p + 2*range s + 253*s.bandR ≤ q from le_max_right _ _]

end Stride

theorem Sweep.counter (h : Sweep t w S r) :
    Joint S (fun x => t.keys.counter (r x)) :=
  (h.target.tilt.scale h.half).eq fun _ hx => (h.atReed hx).counter.symm

theorem Sweep.a (h : Sweep t w S r) {H} (reg : Reg H) (still : Still H) :
    LiftsOn (fun x => t.keys.a H (r x)) S :=
  (h.counter.test (fun _ hx => (h.atReed hx).counter_shape.small) reg).congr
    fun _ hx => ((h.atReed hx).via_counter reg still).symm

end

theorem Joint.to_lifts {u : A → MF} (h : Joint S u) :
    LiftsOn (fun z : A × K4 => u z.1 z.2) {z | z.1 ∈ S} :=
  h.mono fun _ hx => ⟨hx,trivial⟩

theorem Setup.stride (h : Setup t w) :
    Stride t w {n | s.Tuned n} t.keys.reed t.off := by
  have l : LiftsOn (fun n => n) {n | s.Tuned n} := .id
  have k := l.snd.snd.snd
  have b : Sweep t w {n | s.Tuned n} t.keys.reed :=
    ⟨h,((l.fst.fst.sub ((LiftsOn.const _).mul k)).pair l.fst.snd).pair
        (l.snd.fst.pair l.snd.snd.fst),fun _ hn => (h.note hn).test⟩
  exact b.stride ((k.sub b.base).div (.const _) fun _ _ => h.τ_ne)
    fun _ hn => (h.note hn).price

theorem Setup.liftable (h : Setup t w) : Liftable s t.keys := by
  have g : Sweep t w {r | s.TestReed r} (fun r => r) := ⟨h,.id,fun _ hr => hr⟩
  have k := h.stride
  refine ⟨g.root,g.slope,?_,?_,?_,?_,g.counter.to_lifts,?_,g.a⟩
  · simpa only [h.tap_off] using k.d
  · simpa only [h.tap_off] using! k.pin.to_lifts
  · simpa only [h.tap_off] using! k.X.to_lifts
  · simpa only [Piano.density,h.tap_off] using! k.density.to_lifts
  · intro H reg _
    simpa only [Piano.direct,h.tap_off] using k.direct reg

/-! ## Speed -/

namespace Hit

variable {r : Reed} {z : K} (h : Hit t w r z)
include h

theorem stride :
    Stride t w (disc (range s) 0) (fun _ => r) (fun δ => z+δ) :=
  ⟨⟨h.toSetup,.const _,fun _ _ => h.test⟩,(LiftsOn.const _).add .id,
    fun _ hd => h.price.add (zone .zero hd)⟩

private theorem dif {u : K → MF} {d : K → K} {Y : MF} {p}
    (a : Scale (range s) p d)
    (l : Joint (disc (range s) 0) (fun δ => u (z+δ)))
    (sol : ∀ δ, Price (range s) δ →
      t.G.Solution (t.tap r (z+δ)).lab (t.keys.modulate δ Y) 0 1 (u (z+δ)) (d (z+δ) : KC)) :
    listen (u z) (t.G.strike t.keys.t (u z)) = ((slopeZ d z : K) : KC) := by
  have k := h.valid.field.impedance_dif t.keys.toFrame (l:=(t.tap r z).lab) (Y:=Y)
    (fun δ hd => by rw [← h.lab_slide,h.slide_tap]; exact sol δ (zone .zero hd))
    ((a.shift h.price).holAt .zero) l
  rw [add_zero,(has_shift (a.holAt h.price)).difZ] at k
  exact k.symm

theorem speed_raw :
    listen (t.C r z) (t.G.strike t.keys.t (t.C r z)) = ((slopeZ (t.D r) z : K) : KC) := by
  refine h.dif (Y:=t.Y r z) h.scale_D h.stride.C fun δ p => ?_
  rw [modulate_eq,← h.Y_add]
  exact (h.plus p).plays.toSolution

theorem speed : Speed t (t.tap r z) := by
  unfold Speed
  rw [h.d']
  refine h.dif (Y:=t.keys.pin (t.tap r z)) (u:=fun x => t.keys.X (t.tap r x))
    h.scale_d h.stride.X fun δ p => ?_
  rw [← h.pin_slide,h.slide_tap]
  exact (h.plus p).X_clean.toSolution

end Hit

theorem Setup.playing (h : Setup t w) {n} (hn : s.Tuned n) : Playing s t.keys n := by
  have a := h.note hn
  rw [← h.tap_off n]
  exact a.playing (by rwa [h.tap_off]) a.speed

end

/-!
# Sharp plane counterterm and commutator identities

For the plane zero, we have computed the counterterm using a phase
and a quadratic density. The phase itself drops out by sesquilinearity:
only commutators occur, gaining an order. At top charge and moderate
pitch we can use the balanced energy estimates to see that the
normalization pays for the remaining order: testing with a stationary
perturbation retains its full price.

We also record another commutator calculation used in building
polynomial approximations: the speed can be computed with a central
difference.
-/

open Invoice (Spot)

variable {u : MF} {φ : K4 → KC} {G : Rest}

/-! ## The Leibniz defect -/

def defect (φ : K4 → KC) (u : MF) (a : Spot) (X : K4) :=
  jet4 (fun x => φ x • u x) X a - φ X * jet4 u X a

theorem defect_v (φ u i j) : defect φ u (.v i j) = 0 :=
  funext fun _ => sub_self _

theorem defect_d (reg : Reg φ) (hu : Reg u) (k i j X) :
    defect φ u (.d k i j) X = Cal.D k φ X * jet4 u X (.v i j) := by
  change Cal.D k (fun x => φ x * u x i j) X - _ = _
  rw [D_mul reg (hu.entry i j)]
  exact add_sub_cancel_right ..

theorem defect_dd (reg : Reg φ) (hu : Reg u) (k l i j X) :
    defect φ u (.dd k l i j) X =
      Cal.D k φ X * jet4 u X (.d l i j) + Cal.D l φ X * jet4 u X (.d k i j) +
        Cal.D k (Cal.D l φ) X * jet4 u X (.v i j) := by
  let f x := u x i j
  have h : Reg f := hu.entry i j
  change Cal.D k (Cal.D l (fun x => φ x * f x)) X - φ X * Cal.D k (Cal.D l f) X =
    Cal.D k φ X * Cal.D l f X + Cal.D l φ X * Cal.D k f X + Cal.D k (Cal.D l φ) X * f X
  rw [funext (D_mul reg h l)]
  rw [D_plus (f:=fun x => Cal.D l φ x * f x) (g:=fun x => φ x * Cal.D l f x)
    ((reg.D l).mul h) (reg.mul (h.D l))]
  simp only [D_mul (reg.D l) h,D_mul reg (h.D l)]
  karith

/-! ## Central differences -/

def iT (f : Frame) (X : K4) := KC.I * f.t X

theorem DiT (f : Frame) (i) :
    Cal.D i (iT f) = fun _ => KC.I * cov (f.lab (1,0)) i := by
  have e : f.tLin (Pi.single i 1) = cov (f.lab (1,0)) i := by
    change f.t (Pi.single i 1) = _
    fin_cases i <;> simp [Frame.t,cov,Frame.lab_delta]
  let L := KC.I • Algebra.linearMap K KC
  funext X
  rw [← e]
  exact (((HasDifZ.id (x:=X)).linear f.tLin).linear L).difZ

private theorem cov_neg (ξ : Label) (i) : cov (-ξ) i = -cov ξ i := by
  fin_cases i
  · rfl
  · rfl
  · exact (neg_zero (G:=K)).symm
  · rfl

theorem central_jet (f : Frame) (hu : Reg u) (X a) :
    boost (f.lab (1,0)) u X a - boost (-(f.lab (1,0))) u X a =
      2 * defect (iT f) u a X := by
  have reg : Reg (iT f) := (Reg.const _).mul f.reg_t.ofK
  cases a <;> simp only [boost,boosted,cov_neg,KC.ofK_neg,
      defect_v, Pi.zero_apply, defect_d reg hu, defect_dd reg hu, DiT,D_const] <;>
    karith

theorem central_push (f : Frame) (g : G.Valid) (hu : Reg u) :
    push G (f.lab (1,0)) u - push G (-(f.lab (1,0))) u =
      G.strike f.t u + G.strike f.t u := by
  let v X := iT f X • u X
  funext X
  ext i j : 1
  let y := G.L v X i j - iT f X * G.L u X i j
  change push _ _ u X i j - push _ _ u X i j = y + y
  rw [push_apply g _ hu,push_apply g _ hu,← two_mul]
  simp only [y, g.expand_L, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_sub,central_jet f hu]
  change _ * (2 * (jet4 v X a - _)) = 2 * (lc _ _ _ _ _ * _ - _ * (lc _ _ _ _ _ * _))
  karith

theorem carry_push_add (G : Rest) (ξ η u) :
    carry ξ (push G (η+ξ) u) = push G η (carry ξ u) := by
  rw [push,push,carry_carry,carry_carry,neg_add_rev,← add_assoc,add_neg_cancel,zero_add]

theorem Hit.central [Request] [Design] [Forecast]
    {s : Stage} {t : Piano s} {w r z} (h : Hit t w r z) :
    (listen (t.U r z)
      (feed s.rest t.G (t.shift r (z+1)) (t.U r z) -
       feed s.rest t.G (t.shift r (z-1)) (t.U r z))).re / 2 =
      slopeZ (t.D r) z := by
  rw [feed,feed,sub_sub_sub_cancel_right,sub_eq_add_neg z, h.shift_add,h.shift_add]
  have e : ((-1,0) : Freq) = -(1,0) := Prod.ext rfl (neg_zero.symm)
  rw [e,Frame.lab_neg,← listen_carry (t.shift r z),carry_sub,
    carry_push_add,carry_push_add,t.carry_U,central_push _ h.valid h.C_wide.reg,
    listen_add_right,h.speed_raw,KC.add_re,KC.ofK_re]
  karith

/-! ## Energy at unit extent -/

structure Sounding (l : Label) (r : ℝ) (u : K4 → KC) : Prop where
  profile : Profile l u
  energy : Energy r u
  support (X) : u X ≠ 0 → Price 0 (X 2)

/-- A periodic multiplier. -/
structure Pedal (p : ℝ) (g : K4 → KC) : Prop where
  reg : Reg g
  still : Still g
  price : Price p g

/-- A phase with controlled derivatives. -/
structure Action (R b : ℝ) (φ : K4 → KC) : Prop where
  reg : Reg φ
  skew (X) : conj (φ X) = -φ X
  d (i) : Pedal b (Cal.D i φ)
  dd (i j) : Pedal (b-R) (Cal.D i (Cal.D j φ))

namespace Sounding
variable {l l' : Label} {r s p : ℝ} {u v g : K4 → KC}

theorem zero : Sounding l r 0 :=
  ⟨Profile.zero, Energy.zero,fun _ ne => (ne rfl).elim⟩

theorem mono (h : Sounding l r u) (le : s ≤ r) : Sounding l s u :=
  ⟨h.profile,h.energy.mono le,h.support⟩

theorem star (h : Sounding l r u) : Sounding (-l) r (fun X => conj (u X)) :=
  ⟨h.profile.conjKC,LightTheory.energy.star h.profile h.energy,
   fun _ ne => h.support _ fun e => ne (by rw [e,map_zero])⟩

theorem add (h : Sounding l r u) (k : Sounding l r v) :
    Sounding l r (fun X => u X + v X) := by
  refine ⟨h.profile.add k.profile,
    LightTheory.energy.add h.profile k.profile h.energy k.energy,fun X ne => ?_⟩
  by_cases e : u X = 0
  · exact k.support _ fun e' => ne (by rw [e,e',add_zero])
  exact h.support _ e

theorem mul (h : Sounding l r u) (k : Pedal p g) :
    Sounding l (r+p) (fun X => g X * u X) :=
  ⟨h.profile.still_mul k.still k.reg,
   LightTheory.energy.mul h.profile k.reg (fun _ _ => k.price.apply _) h.energy,
   fun _ ne => h.support _ fun e => ne (by rw [e,mul_zero])⟩

theorem pairing (h : Sounding l r u) (k : Sounding l' s v)
    (reg : Reg g) (hp : ∀ X, Price 0 (X 2) → Price p (g X)) :
    Price (r+s+p) (pave fun X => g X * u X * v X) :=
  LightTheory.energy.pairing h.profile k.profile reg
    (fun X ne => hp X (h.support _ ne)) h.energy k.energy

end Sounding

structure Sonar (l : Label) (R r : ℝ) (u : MF) : Prop where
  reg : Reg u
  jet (a : Spot) : Sounding l (r-a.weight*R) (fun X => jet4 u X a)

variable {l : Label} {R r w b : ℝ}
namespace Sonar

theorem of_balance (h : Balanced w R R l) (hu : Wide R l u) (e : Energies r u) :
    Sonar l R r u := by
  refine ⟨hu.reg,fun a => ?_⟩
  have j : Wide R l (fun X => jet4 u X a) := by
    cases a with
    | v i k => exact hu.entry i k
    | d k i j => exact (hu.entry i j).D h.charge k
    | dd k b i j => exact ((hu.entry i j).D h.charge b).D h.charge k
  exact ⟨j.toProfile,h.power.jet hu a e,
    fun _ hx => (Roc.price_of_energy h.scale.low (j.within _ hx)).mono (by karith)⟩

variable (h : Sonar l R r u) (f : Action R b φ)
include h f

theorem gain (a : Spot) : Sounding l (r-a.weight*R + b + R) (defect φ u a) := by
  cases a with
  | v => rw [defect_v]; exact .zero
  | d k i j =>
    rw [funext (defect_d f.reg h.reg k i j)]
    exact ((h.jet (.v i j)).mul (f.d k)).mono (by
      simp only [Invoice.Spot.weight]; push_cast; karith)
  | dd k l i j =>
    rw [funext (defect_dd f.reg h.reg k l i j)]
    refine ((((h.jet (.d l i j)).mul (f.d k)).mono ?_).add
      (((h.jet (.d k i j)).mul (f.d l)).mono ?_)).add
      (((h.jet (.v i j)).mul (f.dd k l)).mono ?_)
    all_goals simp only [Invoice.Spot.weight]; push_cast; karith

/-! ## Cancellation in the quadratic density -/

def buzz (φ : K4 → KC) (u : MF) : MF := fun X => φ X • u X

def click (G : Rest) (φ : K4 → KC) (u : MF) :=
  G.D2 (buzz φ u) (bar u) + G.D2 u (bar (buzz φ u))

theorem cancel (G : Rest) (X i j) :
    click G φ u X i j =
      ∑ a, ∑ c, bc G X a c i j *
        (defect φ u a X * conj (jet4 u X c) + jet4 u X a * conj (defect φ u c X)) := by
  have v : Reg (buzz φ u) := f.reg.smul h.reg
  simp only [click,Pi.add_apply,Matrix.add_apply,G.expand_D2,
    jet4_bar (h.reg.holAt X),jet4_bar (v.holAt X),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  unfold buzz
  simp only [defect,map_sub,map_mul,f.skew,bc]
  karith

theorem test (nonneg : 0 ≤ R) (coat : G.Coat 0 w)
    (base : ∀ X, Price 0 (X 2) → Price 0 (G.base X))
    {H : MF} (reg : Reg H) {p} (hp : ∀ X, Price 0 (X 2) → Price p (H X)) :
    Price (p + 2*r + b - R) (couple H (click G φ u)) := by
  simp only [couple,EE.pair,h.cancel f,Finset.mul_sum,pave_sum]
  refine Price.sum fun i _ => Price.sum fun j _ => Price.sum fun a _ => Price.sum fun c _ => ?_
  have k := Invoice.kernel_B (R:=KC) a c i j
  rcases lt_or_ge 2 (a.weight + c.weight) with lt|le
  · simp only [bc,k.zero_of_lt lt,zero_mul,mul_zero,pave_zero]
    exact .zero
  have d : ((a.weight:ℝ) + c.weight)*R ≤ 2*R :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le) nonneg
  let g X := H X i j * bc G X a c i j
  have gr : Reg g := (reg.entry i j).mul (k.recipe.sleeve coat.field.base).reg
  have gp : ∀ X, Price 0 (X 2) → Price p (g X) := fun X hx =>
    (((hp X hx).entry i j).mul (k.recipe.price le_rfl (base X hx))).mono (by karith)
  simp only [← mul_assoc,mul_add,pave_add]
  exact (((h.gain f a).pairing (h.jet c).star gr gp).mono (by karith [d])).add
    (((h.jet a).pairing (h.gain f c).star gr gp).mono (by karith [d]))

end Sonar

/-! ## The plane clock phase -/

def echo (p : Plane) (t : K) (X : K4) := (t * p.θ (X 3)) • KC.I

private theorem single0 (i : Fin 4) : Price 0 (Pi.single i 1 : K4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  exact .zero

theorem echo_action {p : Plane} (hp : p.Valid w) (hw : w ≤ R)
    {t : K} (ht : Price b t) :
    Action R b (echo p t) := by
  let g (X : K4) := p.θ (X 3)
  have hg : UniformZ w g :=
    hp.calculus.θ_uniform.comp (UniformZ.id.apply 3) (fun _ _ h => High.apply h 3)
  have hwg := (UniformZ.const t).mul' hg
  have u : UniformZ w (echo p t) := hwg.smul (.const _)
  have dg (X) (v : K4) :
      difZ g X v = v 3 * (1 / p.ρ (X 3)^2 / p.Φ) := by
    have c := hp.calculus.θ_uniform.holAt (X 3)
    have a : HolAt (fun x : K4 => x 3) X := (Reg.id.apply 3).holAt X
    unfold g
    have d : difZ (fun x : K4 => x 3) X v = v 3 :=
      ((HasDifZ.id (x:=X) (v:=v)).linear (LinearMap.proj 3 : K4 →ₗ[K] K)).difZ
    rw [c.difZ_comp (f:=fun x : K4 => x 3) a,d, ← hp.calculus.θ_dif]
    exact (by simpa only [smul_eq_mul,mul_one] using c.difZ_dir_smul (v 3) 1)
  have d (i) (X) : Cal.D i (echo p t) X =
      (t * ((Pi.single i 1 : K4) 3 * (1 / p.ρ (X 3)^2 / p.Φ))) • KC.I := by
    change difZ (fun Y => (t * g Y) • KC.I) X (Pi.single i 1) = _
    rw [(hwg.holAt X).difZ_smul (.const _), difZ_const, smul_zero, add_zero,
      (HolAt.const _).difZ_mul (hg.holAt X),difZ_const,zero_mul,zero_add,dg]
  have ud (i) : UniformZ w (Cal.D i (echo p t)) := u.difZ_dir _
  have first (i) : Pedal b (Cal.D i (echo p t)) := by
    refine ⟨⟨_,ud i⟩,fun X y z k hk => ?_,fun X => ?_⟩
    · have e : (X + shift4 y z k) 3 = X 3 + k*(2*K.pi) := by rw [mul_comm k]; rfl
      rw [d,d,e,hp.ρ_reg.periodic _ _ hk]
    · rw [d]
      zprice [ht,(single0 i).apply 3,(hp.bounds.ρ_unit (X 3)).exactPrice,hp.bounds.Φ.exactPrice]
  refine ⟨⟨_,u⟩,fun X => ?_,first,fun i j => ?_⟩
  · rw [echo,KC.smul_def,map_mul,KC.conj_ofK,KC.conj_I,mul_neg]
  · refine ⟨(first j).reg.D i,(first j).still.D i,fun X => ?_⟩
    exact (((ud j).hol X).price_difZ_disc (fun _ _ => (first j).price.apply _)
      mem_disc_self (single0 i)).mono (by karith [hw])

private theorem scale_energy (hu : Profile l u) {a : K} (ha : Price r a) (e : Energies 0 u) :
    Energies r (a • u) := by
  rw [← cast_smul]
  intro i j
  have m := LightTheory.energy.mul (hu.entry i j) (.const (a : KC)) (fun _ _ => ha.ofK) (e i j)
  exact m.mono (by karith)

/-! ## Sharp counterterm -/

variable [Request] [Design] [Forecast] {s : Stage}

namespace Stand
open scoped DPrice
variable {q : Reed} (h : Stand (ideal s) w q)
variable (top : ExactPrice (-s.bandN) q.q) (pitch : Price 0 (q.B / q.q))
include h

theorem geomN : w ≤ s.bandN := h.narrow.trans (by xpay s.weight_pos [])

theorem nn : 0 ≤ s.bandN := by xpay s.weight_pos []

include top pitch

theorem B : Price (-s.bandN) q.B := by
  rw [← div_mul_cancel₀ q.B top.ne_zero]
  exact (pitch.mul top.price).mono (by karith)

theorem banded : Balanced w s.bandN s.bandN (s.baseNote q).lab := by
  refine ⟨⟨h.geomN,h.nn,le_rfl, top.ne_zero,?_⟩,top⟩
  exact (((h.B top pitch).pow 2).div top.low).mono (by push_cast; karith)

theorem member : Member s.bandN s.bandN (s.baseNote q) := by
  have lev : Price (-s.bandN) q.level := h.test.level
  refine ⟨h.test.valid,lev,?_⟩
  change Price _ (s.baseKey q)
  have spin : Price 0 q.spin := price_spin h.test.valid.spin
  unfold Plane.baseKey
  dprice s.weight_pos [top, h.B top pitch, lev, spin,
    h.plane.bounds.c.exactPrice,h.plane.bounds.Ω.price,h.plane.bounds.Φ.exactPrice]

theorem pure_sonar (τ : ExactPrice b s.τ) :
    Sonar (s.baseNote q).lab s.bandN (-((-s.bandN+b)/2))
      ((ideal s).keys.X (s.baseNote q)) := by
  have factor : Price (-((-s.bandN+b)/2)) ((ideal s).keys.r₀ q) := by
    rw [h.pure_r]
    have two : ExactPrice 0 (2 : K) := by zprice []
    exact (((((two.mul top).mul τ).abs.sqrt (abs_nonneg _)).inv).price).mono (by karith)
  have bal := h.banded top pitch
  have k := ((LightTheory.plane h.plane).balance bal).member h.tone.voice (h.member top pitch)
  rw [h.pure_X]
  exact Sonar.of_balance bal (k.wave.const_smul _) (scale_energy k.wave.toProfile factor k.wave_energy)

theorem sharp {H : MF} (reg : Reg H) (still : Still H) {p}
    (hp : ∀ X, Price 0 (X 2) → Price p (H X)) :
    Price p ((ideal s).keys.a H q) := by
  obtain ⟨v,τ⟩ := exists_exact h.τ_ne
  have tape := h.plane.fieldTape
  have base : ∀ X, Price 0 (X 2) → Price 0 (s.rest.base X) := fun X hx =>
    (tape.tape le_rfl (hx.mono (by karith)) 0).base.center.mono (by karith)
  have k := (h.pure_sonar top pitch τ).test (echo_action h.plane h.geomN τ.price)
    h.nn (tape.coat 0) base reg hp
  rw [h.via_counter reg still,h.pure_counter,couple_scale]
  exact (h.half_price.smul k).mono (by karith)

omit top pitch in
theorem idealLaw : IdealLaw s q :=
  ⟨h.pure_root,h.pure_center,h.pure_slope,h.pure_X,pure_pin,
   h.pure_derivative,h.pure_counter,h.sharp⟩

end Stand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
