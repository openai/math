module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Flight.Fleet.ChargeSlip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Atoms for two-point profiles

Closing the chirp payments. We will use a Hull, which allows many
decompositions in this calculus with no cost for the decomposition.
The atoms have two charge parameters:

* μ as in the paired grammar, the missing Legendre phase;
* k, the multiplicity for the full two-point phase H.

We use analytic motion tests after demodulation, and also a
vertical width test **before** demodulation.

Path:

* Pass to the `Class`, the Hull allowing atoms with arbitrary k,
  using a local width uniform in these charges (also enables
  differentiation).
* `localize`: dyadic decomposition of the atoms by separation
  price (for the child separation constraint).
* `Hook`: our auxiliary kernel for the hop argument. One gap price;
  air and touch assumptions. If the raw vertical test is preserved,
  it sends a localized atom to a new atom (`Armed.atom_step`,
  applying `Armed.cancel` from `Slip` after aligning); no localization
  required on output. Use normality to conclude on `Class`.
* Recover the two edge rules in the grammar. For the dummy edge,
  use dyadic decomposition also in the kernel gap. Vertical test:
  when points are close translate the child, otherwise hold the child
  fixed.
* The same kind of dummy kernel argument with a plateau gives
  averaging from the diagonal case.
* Thus the interpretation is closed under all grammar operations
  and has the claimed properties.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Flight
open Classical ChirpPair ZoomCalc

variable [Zoom]

namespace Fleet
variable {σ β X R : Type} {F : Fleet β X} {q : ChirpPair.Request σ β X}
variable [ArcTheory] [ElemTheory] [OscTheory] [IntegrationTheory] [GenericTheory] [HullTheory]
variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]

open Filter

-- Keep the common setup in signatures.

set_option linter.unusedSectionVars false

lemma compact_price (d : ℝ) : ∃ s : Set X, CompactZ s ∧ ∀ x, Price d x → x ∈ s := by
  let f (x : X) : ℕ := if Price d x then 1 else 0
  have h : BoundSupportZ f := ⟨d, by simp [f]⟩
  obtain ⟨s,hs,_,hm⟩ := hasCompactSupportZ_iff_bound.mpr h
  exact ⟨s,hs, fun x hx => hm x trivial (by simp [f,hx])⟩

lemma hull_arc {P} {f : FieldOn β X} (h : Hull P f)
    (i : β) {x : K → X} (hx : Arc x)
    (hp : ∀ g, P g → Arc (fun t => g i (x t))) :
    Arc (fun t => f i (x t)) :=
  (h.elim (Hull.stable_arc i hx) (fun g p good => ⟨good,hp g p⟩)).2

lemma weather_stable : Hull.Stable F.Weather :=
  (Hull.stable (P := F.Weather)).congr fun _ =>
    ⟨fun h =>
      { lifts := h.good
        air := fun t w => hull_arc h _ (w.launch.arc.pair w.arc) fun _ p => p.air t w },
      fun h => Hull.mem h h.lifts⟩

lemma Weather.mul {f g} (h : F.Weather f) (k : F.Weather g) : F.Weather (f * g) where
  lifts i := (h.lifts i).mul (k.lifts i)
  air t w := (h.air t w).mul (k.air t w)

lemma Armed.alg (W : F.Armed q) : DSL.Alg q.D q.Ret where
  down := W.down
  stable ha := weather_stable.congr (fun _ => (W.ret ha).symm)
  one := (W.ret W.down.zero).mpr
    { lifts := fun _ => .const 1
      air := fun _ _ => .const 1 }
  mul hab h k := (W.ret hab).mpr
    (((W.ret (W.down.mem hab le_self_add)).mp h).mul
     ((W.ret (W.down.mem hab le_add_self)).mp k))

/-! ## Motion test saturation -/

/-- Passed all pose tests. -/
def Through {Y : Type} [Arcs Y] (F : Fleet β X) (a : β → TwoPt X → Y) : Prop :=
  ∀ ⦃j : Trip F⦄ ⦃P p⦄, j.Pose P p →
    Arc (fun t => a j.i (pair (j.x t) (p t)))

def hands (z : TwoPt X) := (z.1.2,z.2)

namespace Through

variable {Y : Type} [Arcs Y] {a : β → TwoPt X → Y}

/-- Uniform crude joint width. -/
lemma frost (h : F.Through a) (W : F.Armed q) (i z) :
    Hol (a i) (disc F.frost z) := by
  intro y ay m
  let l : (F.glacial z.1.1).Launch (fun _ => 0) (fun t => (y t).1.1) :=
    { arcTime := .const _
      time := fun _ _ => zero_mem_delta
      arc := ay.fst.fst
      near := fun _ ht => (mem_disc.mp (m ht)).fst.fst }
  let j := W.trip (i := i) (Or.inr ⟨_,rfl⟩) l
  obtain ⟨d,hd⟩ := F.sep_exists (hands z)
  let P : Seat := ⟨hands z, d⟩
  have t : j.r.T = F.mist - F.slack := rfl
  have depth (u) : j.r.depth u = 0 := rfl
  have bill (k) : F.slack + j.bill P k = F.mist := by
    cases k
    · rw [j.w_bill,t,depth]; ring
    · by_cases hg : j.grass
      · rw [j.v_grass hg,t,depth]; ring
      · rw [j.v_air hg,t,depth,min_eq_left (le_max_right ..)]; ring
  have hi (k : Hand) : ∀ t ∈ delta, High F.frost
      (k.get (hands (y t)) - k.get P.p) := by
    intro t ht
    cases k
    · exact (mem_disc.mp (m ht)).fst.snd
    · exact (mem_disc.mp (m ht)).snd
  suffices j.Pose P (fun t => hands (y t)) from h this
  refine ⟨trivial,hd,ay.fst.snd.pair ay.snd, ?_, ?_⟩
  · intro k t ht
    rw [bill, Trip.res, j.drift_land trivial]
    change High F.mist (_ - (1 * _ + 0 - _))
    rw [one_mul, add_zero, sub_self, sub_zero]
    exact (hi _ _ ht).mono W.frost
  · intro k t ht
    rw [Hand.gap,Hand.gap,sub_sub_sub_comm]
    exact ((hi k t ht).sub (hi _ _ ht)).mono (by
      change F.slack + d ≤ _
      price [hd.le,W.bounds])

lemma holAt (h : F.Through a) (W : F.Armed q) (i z) :
    HolAt (a i) z := ⟨_,h.frost W i z⟩

end Through

lemma eventually_high_smul (v : X) (d : ℝ) :
    ∀ᶠ s in nhdsZ (0 : K), High d (s • v) := by
  obtain ⟨p,hp⟩ := exists_price v
  filter_upwards [eventually_high_nhdsZ (x := (0:K)) (d-p)] with s hs
  rw [sub_zero] at hs
  simpa using hs.smul_price hp

/-- Poses persist under small constant shifts. -/
lemma Through.dif {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {a : β → TwoPt X → Y} (h : F.Through a) (W : F.Armed q) (v : TwoPt X) :
    F.Through (fun i z => difZ (a i) z v) := by
  intro j P p hp
  refine arc_of_hasDifZ (fun _ _ => (h.holAt W _ _).hasDifZ v) ?_
  filter_upwards [eventually_high_smul v j.r.eta,
    eventually_high_smul v (F.slack + max P.d (j.bill P .w)),
    eventually_high_smul v (F.slack + max P.d (j.bill P .v))] with s hx hw hv
  let z := s • v
  let l : j.r.Launch j.τ (fun t => j.x t + z.1.1) :=
    { j.launch with
      arc := j.launch.arc.add (.const _)
      near := by
        intro t ht
        rw [add_sub_right_comm]
        exact (j.launch.near t ht).add hx.fst.fst }
  exact h ((hp.near (hp.arc.add (.const (hands z))) (by
    intro k t _
    cases k
    · change High _ ((p t).1 + _ - (p t).1)
      rw [add_sub_cancel_left]
      exact hw.fst.snd
    · change High _ ((p t).2 + _ - (p t).2)
      rw [add_sub_cancel_left]
      exact hv.snd)).reroute l)

lemma Lit.dif {f : FieldOn β (TwoPt X)} (h : F.Lit f) (W : F.Armed q)
    (hh : ∀ i z, HolAt (f i) z) (v : TwoPt X) :
    F.Lit (fun i z => difZ (f i) z v) := by
  intro i z y hz hy a ha hm
  refine arc_of_hasDifZ (fun _ _ => (hh _ _).hasDifZ v) ?_
  filter_upwards [eventually_high_smul v F.W] with s high
  exact h i (z + (s • v).1) y (hz.add
    (high.fst.snd.price.mono (by price [W.bounds]))) hy
    (ha.add (.const (s • v).2)) (fun _ ht =>
      disc_subset (hm ht) (add_mem_disc high.snd))

/-! ## Atoms -/

structure Atom (F : Fleet β X) (q : ChirpPair.Request σ β X) (μ k : ℤ)
    (f : FieldOn β (TwoPt X)) : Prop where
  good : Hull.Good f
  lit : F.Lit f
  through : F.Through (demo q μ k f)

/-- Our actual class is the Hull allowing arbitrary second charge. -/
abbrev Class (F : Fleet β X) (q : ChirpPair.Request σ β X) (μ : ℤ) :=
  Hull (fun f => ∃ k, F.Atom q μ k f)

variable {μ k : ℤ} {f : FieldOn β (TwoPt X)}

lemma Atom.mem (h : F.Atom q μ k f) : F.Class q μ f :=
  Hull.mem ⟨_,h⟩ h.good

lemma demo_zero (f : FieldOn β (TwoPt X)) :
    demo q 0 0 f = f := by
  funext i z
  simp [demo,billow]

lemma Atom.of_through (good : Hull.Good f) (lit : F.Lit f) (h : F.Through f) :
    F.Atom q 0 0 f :=
  ⟨good,lit, by rw [demo_zero]; exact h⟩

lemma Atom.mul {ν n : ℤ} {g} (h : F.Atom q μ k f) (l : F.Atom q ν n g) :
    F.Atom q (μ+ν) (k+n) (f*g) where
  good i := (h.good i).mul (l.good i)
  lit i z v a b := (h.lit i z v a b).mul (l.lit i z v a b)
  through := by
    intro _ _ _ hp
    refine ((h.through hp).mul (l.through hp)).congr fun _ _ => ?_
    dsimp only [demo, Pi.mul_apply]
    rw [mul_mul_mul_comm, ← KC.phase_add]
    congr 2
    unfold billow
    push_cast
    ring

lemma Weather.atW {g} (h : F.Weather g) :
    F.Atom q 0 0 (ChirpPair.Request.atW g) :=
  .of_through
    (fun i => LiftsOn.id.fst.post (h.lifts i))
    (fun i z _ _ _ => .const (g i z))
    (fun {j _ _} hp => h.air j.test hp.ride)

namespace Armed
variable (W : F.Armed q)
include W

lemma shape {χ : K → KC} (h : UniformZ q.U χ) :
    F.Atom q 0 0 (fun _ p => χ p.2) := by
  apply Atom.of_through
  · exact fun _ => LiftsOn.id.snd.post h.lifts
  · exact fun _ _ _ _ _ => (h.hol _).mono (disc_anti (by price [W.bounds,W.slack]))
  · intro j P p hp
    exact h.hol P.p.2 hp.arc.snd fun _ ht =>
      (hp.absolute .v ht).mono (by price [j.fee,W.slack])

lemma P_lifts (i) : Lifts (q.P i) :=
  ((LiftsOn.id.fst.snd.sub LiftsOn.id.snd).mul (LiftsOn.id.fst.post (W.warp.g i))).sub
    (LiftsOn.id.fst.post (W.warp.leg i))

lemma LH_lifts (i) :
    Lifts (fun z => (q.H i z, q.L i (z.1.1,z.2))) := by
  have l : Lifts (fun z : TwoPt X => q.L i (z.1.1,z.2)) :=
    (LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post (W.warp.leg i)
  exact ((W.P_lifts i).add l).pair l

lemma billow_through (μ k) : F.Through (billow q μ k) :=
  fun {_ _ _} hp => hp.billow_arc W.warp μ k

lemma pay (μ) : F.Atom q μ μ (q.payment μ) where
  good i := ((LiftsOn.const _).mul (W.P_lifts i)).phase
  lit := W.payment_lit μ
  through := by
    intro _ _ _ _
    unfold demo billow ChirpPair.Request.payment ChirpPair.Request.H
    simp only [mul_add, add_sub_cancel_right, ← KC.phase_add, neg_add_cancel, KC.phase_zero]
    exact .const _

lemma signal {g} (h : F.Signal g) (μ) :
    F.Atom q μ 0 (ChirpPair.Request.atV (q.factor μ * g)) where
  good i := (LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post
    (((LiftsOn.const (- (μ : K) * q.B)).mul (W.warp.leg i)).phase.mul (h.lifts i))
  lit i z v _ hv := (W.vertical_factor μ i z.1 hv).mul (h.vertical i z.1 v hv)
  through := by
    intro j _ _ hp
    refine (h.air j.test j.launch hp.arc.snd hp.dummy).congr fun _ _ => ?_
    dsimp only [demo,billow,ChirpPair.Request.atV,Pi.mul_apply,ChirpPair.Request.factor]
    rw [← mul_assoc, ← KC.phase_add, Int.cast_zero, zero_mul, zero_mul, zero_sub, neg_neg,
      neg_mul, neg_mul, add_neg_cancel, KC.phase_zero, one_mul]
    rfl

/-! ## Uniformity in the atom -/

/-- Width for fixed snapshot and price ball, independent of charges
(both integer). Use uniform continuity from liftability on
compacts, and glacial poses. -/
lemma common (i p) :
    ∃ w, ∀ ⦃μ f⦄, F.Class q μ f →
      ∀ z, Price p z → Hol (f i) (disc w z) := by
  obtain ⟨s,c,hs⟩ := compact_price (X := TwoPt X) p
  obtain ⟨r,u⟩ := c.uniform ((W.LH_lifts i).mono (Set.subset_univ _)) (F.chirp+1)
  let w := max F.frost (max p r)
  have fee : F.frost ≤ w ∧ p ≤ w ∧ r ≤ w := by unfold w; price []
  refine ⟨w, ?_⟩
  intro μ f h z hz y hy m
  apply hull_arc h i hy
  rintro g ⟨k,hg⟩
  have mf := m.mono_right (disc_anti fee.1)
  have a := (W.billow_through μ k).frost W i z hy mf
  have mv : Set.MapsTo (fun t => billow q μ k i (y t)) delta (disc 0 (billow q μ k i z)) := by
    intro t ht
    have d := (mem_disc.mp (m ht)).price
    have yt : Price p (y t) := by simpa using (d.mono fee.2.1).add hz
    have hi := u _ (hs _ yt) _ (hs _ hz) (d.mono fee.2.2)
    have h₁ := hi.fst
    have h₂ := hi.snd
    simp only [Prod.fst_sub,Prod.snd_sub] at h₁ h₂
    dsimp only
    rw [mem_disc,billow,billow,sub_sub_sub_comm,← mul_sub,← mul_sub]
    zprice [h₁,h₂,W.chirp,(Price.intCast μ : Price 0 (_ : K)),
      (Price.intCast k : Price 0 (_ : K))]
  exact ((hol_phase _ a mv).mul (hg.through.frost W i z hy mf)).congr
    fun _ _ => restore q μ k g _ _

lemma regular (h : F.Class q μ f) (i z) : HolAt (f i) z := by
  obtain ⟨p,hz⟩ := exists_price z
  obtain ⟨w,u⟩ := W.common i p
  exact ⟨_,u h z hz⟩

lemma normal_dif (μ v) :
    Hull.NormalOn (F.Class q μ) (fun f i z => difZ (f i) z v) := by
  apply Hull.normalOn_difZ _ (fun _ => Hull.good)
  intro i p
  obtain ⟨w,u⟩ := W.common i p
  exact ⟨w,fun _ h => u h⟩

/-- Differentiation under the demodulation. -/
lemma demo_dif (h : F.Atom q μ k f) (i z v) :
    demo q μ k (fun i z => difZ (f i) z v) i z =
      KC.I * difZ (billow q μ k i) z v * demo q μ k f i z +
        difZ (demo q μ k f i) z v := by
  have a := ((W.billow_through μ k).holAt W i z).hasDifZ v
  have b := (h.through.holAt W i z).hasDifZ v
  have p := (a.phase.mul b).difZ
  simp only [restore] at p
  rw [demo]
  rw [p,mul_add]
  simp only [← mul_assoc, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]

lemma atom_dif (h : F.Atom q μ k f) (v) :
    F.Atom q μ k (fun i z => difZ (f i) z v) where
  good := (W.normal_dif μ v).good h.mem
  lit := h.lit.dif W (W.regular h.mem) v
  through := by
    intro _ _ _ hp
    simp only [W.demo_dif h]
    exact (((Arc.const _).mul (((W.billow_through μ k).dif W v hp).ofK)).mul
      (h.through hp)).add (h.through.dif W v hp)

lemma dif (h : F.Class q μ f) (v) :
    F.Class q μ (fun i z => difZ (f i) z v) :=
  Hull.mapOn h (W.normal_dif μ v) (by rintro _ ⟨_,h⟩ _; exact (W.atom_dif h _).mem)

end Armed

lemma Class.mul (h : F.Class q μ f) {ν g} (l : F.Class q ν g) :
    F.Class q (μ+ν) (f*g) :=
  Hull.mul h l (by rintro _ _ ⟨_,h⟩ ⟨_,l⟩ _ _; exact (h.mul l).mem)

lemma Class.lit (h : F.Class q μ f) : F.Lit f := by
  intro i z v hz hv _ ha d
  exact hull_arc h i ((Arc.const z).pair ha) (by rintro _ ⟨_,h⟩; exact h.lit i z v hz hv ha d)

def diag (f : FieldOn β (TwoPt X)) : FieldOn β (OnePt X) :=
  fun i z => f i (z,z.2)

namespace Armed
variable (W : F.Armed q)
include W

lemma lands (h : F.Class q μ f) : F.Lands q f := by
  intro j hj u w r fee v hv ml
  apply hull_arc h _ ((r.launch.arc.pair r.arc).pair (.const v))
  rintro _ ⟨_,h⟩
  exact W.land h.lit h.through j hj u w r fee v hv ml

lemma diagonal (h : F.Class q 0 f) : F.Weather (diag f) where
  lifts i := (LiftsOn.id.pair LiftsOn.id.snd).post (Hull.good h i)
  air := by
    intro i _ _ _ _ _ t r
    apply hull_arc h _ ((r.launch.arc.pair r.arc).pair r.arc)
    rintro g ⟨k,h⟩
    apply (h.through (r.diagonal (j := W.trip t r.launch))).congr
    intro _ _
    simp [demo,billow,pair,ChirpPair.Request.H,ChirpPair.Request.P]
    rfl

lemma weather_dif {g} (h : F.Weather g) (v) :
    F.Weather (fun i z => difZ (g i) z v) := by
  have := W.diagonal (W.dif (h.atW (q := q)).mem (v,0))
  convert this using 1
  funext i z
  rw [diag, ← difZ_line, ← difZ_line (x := (z,z.2))]
  rfl

end Armed

/-! ## Localization to separation price -/

variable [Hull.SepTheory]

def yard (F : Fleet β X) (x : K) := x * x + mon (2*F.b)

lemma yard_pos (F : Fleet β X) (x : K) : 0 < F.yard x :=
  add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mon_pos _)

lemma yard_price {x d} (h : F.At d x) : ExactPrice (2*d) (F.yard x) := by
  rcases h.1.eq_or_lt with e | l
  · subst d
    refine ⟨?_, (ExactPrice.mon _).2.of_abs_le ?_⟩
    · unfold yard; zprice [h.2.1, ExactPrice.mon (2*F.b)]
    · rw [abs_of_pos (mon_pos _), abs_of_pos (F.yard_pos x)]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
  · unfold yard
    zprice [h.2.1,h.2.2 l,l,ExactPrice.mon (2*F.b)]

lemma ringlet_price {χ} (h : Hull.Ringlet χ) {x} (hx : χ x ≠ 0) : ExactPrice 0 x := by
  have l := (h.support hx).1
  have h0 : 0 < (1/2 : K) := by positivity
  refine ⟨Price.one.of_le (h0.le.trans l) (h.support hx).2, ?_⟩
  have h2 : ExactPrice 0 (1/2 : K) := by
    simpa only [map_div₀,map_one,map_ofNat] using ExactPrice.real (c := 1/2) (by norm_num)
  exact h2.2.of_abs_le ((abs_of_pos h0).le.trans (l.trans (le_abs_self x)))

namespace Yard

variable {χ : K → KC} {p : ℝ} {c : K} (hc : ExactPrice p c) (h : Hull.Ringlet χ)
include hc h

lemma support {x} (hx : χ (F.yard x / c) ≠ 0) : F.At (p/2) x := by
  obtain ⟨d,hd⟩ := F.at_exists x
  have : p/2 = d := by zprice [ringlet_price h hx,hc,yard_price hd]
  exact this.symm ▸ hd

lemma motion {x : K → K} (a : Arc x)
    (m : ∀ d s, s ∈ delta → F.At d (x s) → ∀ t ∈ delta, High d (x t - x s)) :
    Arc (fun t => χ (F.yard (x t) / c)) := by
  apply arc_of_active
  intro s hs hne
  have hd := support hc h hne
  refine h.uniform.hol (F.yard (x s) / c) ?_ ?_
  · simpa only [yard, div_eq_mul_inv] using
      ((a.mul a).add (.const (mon (2*F.b)))).mul (.const c⁻¹)
  · intro t ht
    rw [mem_disc]
    dsimp only [yard]
    rw [← sub_div, add_sub_add_right_eq_sub]
    rw [show x t * x t - x s * x s = (x t - x s)*(x t + x s) by ring]
    zprice [m _ s hs hd t ht,hd.2.1,hc]

end Yard

def ruler (F : Fleet β X) (z : TwoPt X) := F.yard (z.1.2 - z.2)

lemma ruler_lifts : Lifts F.ruler :=
  let l : Lifts (fun z : TwoPt X => z.1.2 - z.2) :=
    LiftsOn.id.fst.snd.sub LiftsOn.id.snd
  (l.mul l).add (.const _)

def Located (F : Fleet β X) (d : ℝ) (f : FieldOn β (TwoPt X)) :=
  ∀ i z, f i z ≠ 0 → F.Sep d (hands z)

/-- Pieces available for the edge argument. -/
def Piece (F : Fleet β X) (q : ChirpPair.Request σ β X) (μ : ℤ)
    (f : FieldOn β (TwoPt X)) :=
  ∃ k d, F.Atom q μ k f ∧ F.Located d f

namespace Armed
variable (W : F.Armed q)
include W

lemma ringlet {p c χ} (hc : ExactPrice p c) (h : Hull.Ringlet χ) :
    F.Atom q 0 0 (fun _ z => χ (F.ruler z / c)) := by
  apply Atom.of_through
  · intro i
    simp only [div_eq_mul_inv]
    exact (ruler_lifts.mul (.const _)).post h.uniform.lifts
  · intro _ z v _ _ a ha ham
    apply Yard.motion hc h ((Arc.const z.2).sub ha)
    intro d s hs hd t ht
    simp only [sub_sub_sub_cancel_left]
    have := ((mem_disc.mp (ham hs)).sub (mem_disc.mp (ham ht))).mono
      (show d ≤ _ by price [hd.1,W.bounds])
    rwa [sub_sub_sub_cancel_right] at this
  · intro j P p hp
    apply Yard.motion hc h (hp.arc.fst.sub hp.arc.snd)
    intro d s hs hd t ht
    have eq := (hp.sep_at hs).unique hd
    subst d
    have := ((hp.gap .w t ht).sub (hp.gap .w s hs)).mono
      (show P.d ≤ _ by price [j.slack])
    rw [sub_sub_sub_cancel_right] at this
    exact this

lemma localize (hf : F.Class q μ f) : Hull (F.Piece q μ) f := by
  apply Hull.bind hf
  rintro g ⟨k,hg⟩ _
  apply Hull.stable.dyad hg.good (fun _ => ruler_lifts (F := F))
    (fun _ _ _ => (yard_pos _ _).ne')
  intro e he χ h
  obtain ⟨p,hp⟩ := exists_exact he
  have cut : F.Atom q μ k (fun i z => g i z * χ (F.ruler z / e)) := by
    simpa only [add_zero] using! hg.mul (W.ringlet hp h)
  refine Hull.mem ⟨k,p/2,cut, ?_⟩ cut.good
  exact fun _ _ hne => Yard.support hp h (right_ne_zero_of_mul hne)

end Armed

/-! ## Edge rule for a localized operator

A `Hook` has one hand, a kernel including any guard, and a
gap price. `Throws` contains elementary assumptions, including a
one-vertical-coordinate width preservation property.
-/

lemma Hand.price {d z} (h : Hand) (hz : Price d (z : TwoPt X)) :
    Price d (h.get (hands z)) := by
  cases h
  · exact hz.fst.snd
  · exact hz.snd

structure Hook (β X : Type) where
  h : Hand
  weight : β → TwoPt X → K → KC
  gap : ℝ

namespace Hook
variable (c : Hook β X)

def bait (f : FieldOn β (TwoPt X)) (i : β) (z : TwoPt X) (y : K) :=
  c.weight i z y * f i (nextPt c.h z y)

def step (f : FieldOn β (TwoPt X)) : FieldOn β (TwoPt X) :=
  fun i z => ∫ᶻ y, c.bait f i z y

def hop (d : ℝ) : Hop := ⟨c.h,c.gap,d⟩

structure Close : Prop where
  lifts (i) : Lifts (Function.uncurry (c.weight i))
  near {i z y} : c.weight i z y ≠ 0 → Price c.gap (y - c.h.get (hands z))

structure Throws (F : Fleet β X) : Prop extends c.Close where
  air (d) : F.Air (c.hop d) c.weight
  touch {d} {j : Trip F} {P p} : j.Pose P p → ∀ t ∈ delta, ∀ y,
    F.Sep d (c.h.set (p t) y) → c.weight j.i (pair (j.x t) (p t)) y ≠ 0 →
      j.Touch (c.hop d) P t (p t) y
  vertical {f : _} : Hull.Good f → F.Lit f → F.Lit (c.step f)

namespace Close
variable {c} (h : c.Close)
include h

lemma range {f i z y p} (hz : Price p z) (hne : c.bait f i z y ≠ 0) :
    Price (min c.gap p) y := by
  have := h.near (left_ne_zero_of_mul hne)
  zprice [this,c.h.price hz]

def mat (c : Hook β X) (f : FieldOn β (TwoPt X)) (i : β) :=
  Function.uncurry (c.bait f i)

lemma mat_normal : Hull.IsNormal (mat c) := by
  have pt (k : Hand) : Lifts (fun z : TwoPt X × K => nextPt k z.1 z.2) := by
    cases k
    · exact (LiftsOn.id.fst.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd
    · exact LiftsOn.id.fst.fst.pair LiftsOn.id.snd
  have := Hull.IsNormal.seq (Hull.normal_mul h.lifts)
    (Hull.normal_pull id (fun _ => pt c.h))
  exact this

lemma joint (good : Hull.Good f) (i) : Lifts (Function.uncurry (c.bait f i)) :=
  h.mat_normal.good good i

lemma support (f : FieldOn β (TwoPt X)) (i p) :
    ∃ r, ∀ z, Price p z → ∀ y, c.bait f i z y ≠ 0 → Price r y :=
  ⟨_,fun _ hz _ => h.range hz⟩

lemma int (good : Hull.Good f) (i z) : IntegrableZ (c.bait f i z) volumeZ := by
  obtain ⟨p,hz⟩ := exists_price z
  exact integrableZ_volumeZ.mpr
    ⟨((LiftsOn.const z).pair .id).post (h.joint good i), _, fun _ => h.range hz⟩

lemma normal : Hull.IsNormal c.step := by
  let P (g) := ∃ f, Hull.Good f ∧ g = mat c f
  have n : Hull.NormalOn P (fun g i z => ∫ᶻ y, g i (z,y)) := by
    apply Hull.normalOn_localIntegral
    · rintro _ ⟨_,good,rfl⟩
      exact h.mat_normal.good good
    · intro i p
      obtain ⟨s,hs,m⟩ := compact_price (X := K) (min c.gap p)
      refine ⟨s,hs,?_,?_⟩
      · exact Set.subset_univ _
      · rintro _ ⟨_,_,rfl⟩ z hz y _ hy
        exact m _ (h.range hz hy)
  have := n.comp h.mat_normal (fun _ g => ⟨_,g,rfl⟩)
  exact this

end Close
end Hook

namespace Armed
variable (W : F.Armed q)

/-- The factorization giving the exact slip. -/
lemma slip_factor {c : Hook β X} (charge : c.h = .v → μ = 0) (d k i z y) :
    KC.phase (-billow q μ ((c.hop d).carry k) i z) * c.bait f i z y =
      KC.phase (spin q (c.hop d) k i z y) * c.bait (demo q μ k f) i z y := by
  rw [spin_eq charge, sub_eq_neg_add, KC.phase_add, mul_assoc]
  congr 1
  rw [Hook.bait,Hook.bait,show (c.hop d).h = c.h from rfl,
    mul_left_comm (KC.phase _),restore]

include W

lemma atom_step {c : Hook β X} (hc : c.Throws F)
    (charge : c.h = .v → μ = 0) {d}
    (hf : F.Atom q μ k f) (hd : F.Located d f) :
    F.Atom q μ ((c.hop d).carry k) (c.step f) where
  good := hc.toClose.normal.good hf.good
  lit := hc.vertical hf.good hf.lit
  through := by
    have air : F.Air (c.hop d) (c.bait (demo q μ k f)) :=
      fun {_ _ _ _ _} l => (hc.air d l).mul (hf.through l.child)
    intro j P p hp
    simp only [demo,Hook.step,← integralZ_const_mul_c]
    refine W.cancel air hp k ?_ ?_ ?_
    · exact fun _ _ => (hc.toClose.int hf.good _ _).mul_left (.const _)
    · intro t ht y hy
      have b := right_ne_zero_of_mul hy
      exact hc.touch hp t ht y (hd _ _ (right_ne_zero_of_mul b)) (left_ne_zero_of_mul b)
    · exact fun _ _ _ => slip_factor charge ..

theorem step {c : Hook β X} (hc : c.Throws F) (charge : c.h = .v → μ = 0)
    (hf : F.Class q μ f) : F.Class q μ (c.step f) :=
  Hull.map (W.localize hf) hc.toClose.normal (by
    rintro _ ⟨_,_,h,g⟩ _
    exact (W.atom_step hc charge h g).mem)

end Armed

/-! ## Real and dummy kernels -/

section Prices

lemma two_exact : ExactPrice 0 (2:K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)

lemma ann_gap {s : Side} {χ d g u v y p}
    (a : Ann u s χ) (pos : 0 < d) (hd : ExactPrice p d)
    (h : kernel g χ d v y ≠ 0) :
    ExactPrice p (y - v) := by
  constructor
  · have hp : Price p (2*d) := by zprice [two_exact,hd]
    exact hp.of_abs_le ((a.bound pos h).trans (le_abs_self _))
  · have hp : Low p (d/2) := by zprice [two_exact,hd]
    apply hp.of_abs_le
    rw [abs_of_pos (by positivity)]
    apply (a.lower pos h).trans
    calc
      _ ≤ |s.sign * (y - v)| := le_abs_self _
      _ = _ := by rw [abs_mul,s.abs_sign,one_mul]

end Prices

def gate (q : ChirpPair.Request σ β X) (χ : K × K → KC) (d : K) (p : ℝ)
    (r : FieldOn β (OnePt X)) : Hook β X where
  h := .w
  gap := p
  weight i z y := kernel (q.ray i z.1.1) χ d z.1.2 y * r i (z.1.1,y)

lemma gate_step (χ d p r) :
    (gate q χ d p r).step f =
      ChirpPair.Request.edgeW q.g χ d (ChirpPair.Request.atW r * f) := by
  funext i z
  unfold Hook.step Hook.bait gate
  simp only [mul_assoc]
  rfl

section Gate

variable {χ : K × K → KC} {s : Side} {d : K} {g : ℝ} {r : FieldOn β (OnePt X)}
variable (W : F.Armed q) (a : Ann q.U s χ) (hr : q.Guard s r)
include W a

lemma Armed.span_kernel {j : Trip F} {v y} (av : Arc v) (ay : Arc y)
    (span : j.Span g g y v) (hd : ExactPrice g d) :
    Arc (fun t => kernel (q.ray j.i (j.x t)) χ d (v t) (y t)) := by
  refine a.uniform.hol
    (gap (q.ray j.i (j.x 0)) d (v 0) (y 0)) ?_ ?_
  · exact (Arc.const _).smul ((ay.pair (Trip.warp_arc W.warp ay span.left).1).sub
      (av.pair (Trip.warp_arc W.warp av span.right).1))
  · intro t ht
    have hi : High (F.slack + g)
        ((sig (q.ray j.i (j.x t)) (y t) - sig (q.ray j.i (j.x t)) (v t)) -
         (sig (q.ray j.i (j.x 0)) (y 0) - sig (q.ray j.i (j.x 0)) (v 0))) :=
      (span.range.slow t ht).pair ((span.warp W.warp).slow t ht)
    dsimp only [gap]
    rw [mem_disc,← smul_sub]
    exact (hd.2.inv.smul_high hi).mono (by price [W.slack])

include hr

lemma Armed.gate_close (pos : 0 < d) (hd : ExactPrice g d) :
    (gate q χ d g r).Close where
  lifts i := by
    have l : Lifts (fun z : TwoPt X × K => (z.1.1.1,z.2)) :=
      LiftsOn.id.fst.fst.fst.pair LiftsOn.id.snd
    have y : Lifts (fun z : TwoPt X × K => sig (q.ray i z.1.1.1) z.2) :=
      LiftsOn.id.snd.pair (l.post (W.warp.g i))
    have v : Lifts (fun z : TwoPt X × K => sig (q.ray i z.1.1.1) z.1.1.2) :=
      LiftsOn.id.fst.fst.snd.pair (LiftsOn.id.fst.fst.post (W.warp.g i))
    exact (((LiftsOn.const d⁻¹).smul (y.sub v)).post a.uniform.lifts).mul
      (l.post ((W.guard hr).lifts i))
  near ne := (ann_gap a pos hd (left_ne_zero_of_mul ne)).price

lemma Armed.gate_throws (pos : 0 < d) (hd : ExactPrice g d) :
    (gate q χ d g r).Throws F where
  toClose := W.gate_close a hr pos hd
  air _ := by
    intro j _ _ _ _ l
    exact (W.span_kernel a l.parent.arc.fst l.arc l.span hd).mul
      ((W.guard hr).air j.test l.child.ride)
  touch := by
    intro _ j P p hp t ht y sep ne
    have ker : kernel (q.ray j.i (j.x t)) χ d (p t).1 y ≠ 0 := left_ne_zero_of_mul ne
    have rp : r j.i (j.x t,y) ≠ 0 := right_ne_zero_of_mul ne
    have hg := ann_gap a pos hd ker
    refine ⟨hg, sep, fun _ => W.support hr _ _ rp, ?_⟩
    intro _ u hi
    rcases j.test with hj | ⟨_,e⟩
    · exact W.child hj hp.ride hr t ht y g rp
        ((half_pos pos).trans_le (a.lower pos ker)) hg u hi
    · unfold Trip.cut
      rw [← e]
      exact ⟨trivial,(min_eq_left (le_max_right ..)).symm⟩
  vertical good lit := by
    intro i z v _ pv v' av m
    refine arc_integralZ ?_ (fun _ _ => (W.gate_close a hr pos hd).int good i _)
    intro y _
    refine arc_of_active fun _ _ ne => ?_
    have py : Price 0 y := W.support hr i (z.1,y)
      (right_ne_zero_of_mul (left_ne_zero_of_mul ne))
    exact (Arc.const (kernel (q.ray i z.1) χ d z.2 y * r i (z.1,y))).mul
      (lit i (z.1,y) _ py pv av m)

theorem Armed.edgeW (pos : 0 < d) (hf : F.Class q μ f) :
    F.Class q μ (ChirpPair.Request.edgeW q.g χ d (ChirpPair.Request.atW r * f)) := by
  obtain ⟨g,hd⟩ := exists_exact pos.ne'
  rw [← gate_step χ d g]
  exact W.step (W.gate_throws a hr pos hd) (by intro e; cases e) hf

end Gate

/-- Dummy kernel, already split into an annulus. -/
def flyer (u : K → KC) (g : ℝ) : Hook β X where
  h := .v
  gap := g
  weight _ z y := u (y - z.2)

lemma flyer_close {u : K → KC} {g} (l : Lifts u)
    (support : ∀ x, u x ≠ 0 → Price g x) :
    (flyer u g : Hook β X).Close where
  lifts _ := (LiftsOn.id.snd.sub LiftsOn.id.fst.snd).post l
  near ne := support _ ne

structure Pass (F : Fleet β X) (g : ℝ) (u : K → KC) : Prop where
  lifts : Lifts u
  support (x) : u x ≠ 0 → ExactPrice g x
  hol (x) : u x ≠ 0 → Hol u (disc (F.slack + g) x)

namespace Pass
variable {u : K → KC} {g : ℝ} (h : F.Pass g u)
include h

lemma arc {x : K → K} (a : Arc x)
    (m : ∀ t ∈ delta, High (F.slack + g) (x t - x 0)) :
    Arc (fun t => u (x t)) :=
  arc_of_active fun _ hs ne => h.hol _ ne a fun _ ht =>
    by simpa [mem_disc] using (m _ ht).sub (m _ hs)

lemma close : (flyer u g : Hook β X).Close :=
  flyer_close h.lifts (fun _ ne => (h.support _ ne).price)

lemma throws (W : F.Armed q) : (flyer u g).Throws F where
  toClose := h.close
  air _ := by
    intro _ _ _ _ _ l
    exact h.arc (l.arc.sub l.parent.arc.snd) l.span.range.slow
  touch _ _ _ _ sep ne :=
    ⟨h.support _ ne,sep, (by intro e; cases e), by intro e; cases e⟩
  vertical := by
    intro f good lit i z v pz pv b ab m
    unfold Hook.step
    have hf : ∀ t ∈ delta, IntegrableZ ((flyer u g).bait f i (z,b t)) volumeZ :=
      fun _ _ => h.close.int good i _
    rcases le_total g 0 with g0 | g0
    · refine arc_integralZ ?_ hf
      intro y _
      refine (h.arc ((Arc.const y).sub ab) ?_).mul (.const (f i (z,y)))
      intro t ht
      simp only [sub_sub_sub_cancel_left]
      have := (mem_disc.mp (m zero_mem_delta)).sub (mem_disc.mp (m ht))
      rw [sub_sub_sub_cancel_right] at this
      exact this.mono (by price [W.bounds,g0])
    · refine arc_translate hf b fun y => ?_
      change Arc (fun t => u (y + b t - b t) * f i (z,y+b t))
      simp only [add_sub_cancel_right]
      refine arc_of_active fun _ _ ne => ?_
      have py := (h.support y (left_ne_zero_of_mul ne)).price.mono g0
      exact (Arc.const _).mul
        (lit i z (y+v) pz (py.add pv) ((Arc.const y).add ab) (fun _ ht =>
          by simpa only [mem_disc,add_sub_add_left_eq_sub] using m ht))

end Pass

namespace Armed
variable (W : F.Armed q)
include W

lemma pass {u : K → KC} {p} (hu : UniformZ (F.slack+p) u)
    (hs : ∀ x, u x ≠ 0 → Price p x)
    {χ e g} (h : Hull.Ringlet χ) (he : ExactPrice g e) :
    F.Pass g (fun x => u x * χ (x/e)) := by
  have hg {x} (hne : χ (x/e) ≠ 0) : ExactPrice g x := by
    zprice [ringlet_price h hne,he]
  refine ⟨?_,fun _ hn => hg (right_ne_zero_of_mul hn),?_⟩
  · simp only [div_eq_mul_inv]
    exact hu.lifts.mul ((LiftsOn.id.mul (.const _)).post h.uniform.lifts)
  · intro x hn
    have p' : p ≤ g := by
      zprice [hs x (left_ne_zero_of_mul hn),hg (right_ne_zero_of_mul hn)]
    refine ((hu.hol x).mono (disc_anti (by price [p']))).mul
      ((h.uniform.hol (x/e)).comp ?_ ?_)
    · simp only [div_eq_mul_inv]
      exact Hol.id.mul (.const _)
    · intro y hy
      dsimp
      rw [mem_disc,← sub_div]
      zprice [mem_disc.mp hy,he,W.bounds]

theorem fly {u : K → KC} {p} (hu : UniformZ (F.slack+p) u)
    (hs : ∀ x, u x ≠ 0 → Price p x) (hf : F.Class q 0 f) :
    F.Class q 0 ((flyer u p).step f) := by
  have h : (flyer u p : Hook β X).Close := flyer_close hu.lifts hs
  refine Hull.stable.dyad_line (h.joint (Hull.good hf)) (h.support f)
    (fun _ => LiftsOn.id.snd) ?_
  intro e he χ hχ
  obtain ⟨g,hg⟩ := exists_exact he
  convert W.step ((W.pass hu hs hχ hg).throws W) (fun _ => rfl) hf using 1
  funext i z
  apply integralZ_congr'
  intro y _
  dsimp only [Hook.bait, flyer]
  rw [mul_right_comm]

theorem edgeV (hf : F.Class q 0 f)
    {χ : K × K → KC} (a : Disk q.U χ) {d : K} (pos : 0 < d) :
    F.Class q 0 (ChirpPair.Request.edgeV 0 χ d f) := by
  obtain ⟨p,hd⟩ := exists_exact pos.ne'
  let b (x : K) := (d⁻¹ * x, (0:K))
  let u x := χ (b x)
  have hu : UniformZ (F.slack+p) u :=
    { lifts := (((LiftsOn.const _).mul .id).pair (.const 0)).post a.uniform.lifts
      hol := fun x =>
        (a.uniform.hol (b x)).comp (((Hol.const _).mul .id).pair (.const _)) (by
          intro y hy
          refine High.pair ?_ (show High _ ((0:K)-0) by rw [sub_self]; exact .zero)
          show High _ (d⁻¹*y - d⁻¹*x)
          rw [← mul_sub]
          zprice [hd,W.slack,mem_disc.mp hy]) }
  have hs (x) (hx : u x ≠ 0) : Price p x := by
    have : Price 0 (d⁻¹ * x) :=
      two_exact.price.of_abs_le ((a.support hx).trans (le_abs_self _))
    zprice [this,hd]
  convert W.fly hu hs hf using 1
  funext i z
  unfold ChirpPair.Request.edgeV Hook.step ChirpPair.edge
  apply integralZ_congr'
  intro y _
  change kernel (fun _ => 0) χ d z.2 y * f i (z.1,y) = u (y-z.2) * f i (z.1,y)
  have eq : gap (fun _ => 0) d z.2 y = b (y-z.2) :=
    Prod.ext rfl (by rw [gap_snd,sub_self,zero_div])
  rw [kernel,eq]

/-- Factorization for averages, using a broad plateau
and testing on the diagonal. -/
theorem average (hf : F.Class q 0 f)
    (support : ∀ i z, f i z ≠ 0 → Price 0 z.2) :
    F.Weather (ChirpPair.Request.averageV f) := by
  apply weather_stable.approx
  intro _ _ p
  obtain ⟨r,hr⟩ := exists_lt (min p 0)
  let u (y : K) : KC := radialCutZ r y
  have hu : UniformZ (F.slack + r) u :=
    { lifts := (lifts_radialCutZ r).ofK
      hol := fun y _ a m => ((hol_radialCutZ r y).mono
        (disc_anti (by price [W.slack_nonneg])) a m).ofK }
  have hs (x) (hx : u x ≠ 0) : Price r x :=
    radialCutZ_support fun h => hx (by simp [u,h])
  refine ⟨_,W.diagonal (W.fly hu hs hf),?_⟩
  intro i _ x hx
  suffices eq : diag ((flyer u r).step f) i x = ChirpPair.Request.averageV f i x by
    rw [eq, sub_self]
    exact .zero
  apply integralZ_congr'
  intro y _
  show (radialCutZ r (y - x.2) : KC) * f i (x,y) = f i (x,y)
  by_cases hn : f i (x,y) = 0
  · rw [hn,mul_zero]
  · have sy : Price 0 y := support i _ hn
    rw [radialCutZ_one (by zprice [hx.snd,hr,sy]), KC.ofK_one, one_mul]

/-! ## Interpreting the grammar -/

lemma closed : q.Closed (fun _ => F.Class q) where
  stable _ := Hull.stable
  atW ha h := ((W.ret ha).mp h).atW.mem
  shape h := (W.shape h).mem
  payment μ _ := (W.pay μ).mem
  program ha pay _ h := (W.signal (W.program ha pay h) _).mem
  mul _ h l := h.mul l
  dif _ h _ := W.dif h _
  w _ h a pos hr := W.edgeW a hr pos h
  v _ h a := W.edgeV h a

lemma paired {a} (h : q.Paired a μ f) : F.Class q μ f :=
  h (fun _ => F.Class q) W.closed

lemma works : q.Works F.W where
  closed := q.paired_closed_of_closed W.closed
  average ha h s := (W.ret ha).mpr (W.average (W.paired h) s)
  common i p := by
    obtain ⟨w,u⟩ := W.common i p
    exact ⟨w,fun {_ _ _} _ h => u (W.paired h)⟩
  widthV _ h := (W.paired h).lit

theorem cleared : F.Cleared q where
  toAlg := W.alg
  works := W.works
  edge ha h a pos hr := (W.ret ha).mpr
    (W.diagonal (W.edgeW a hr pos ((W.ret ha).mp h).atW.mem))
  dif v ha h := (W.ret ha).mpr (W.weather_dif ((W.ret ha).mp h) v)
  landing := by
    intro _ _ _ _ h _ _ _ _ _ _ t r
    let j := W.trip (.inl t) r.launch
    exact W.lands (W.paired h) j t _ _ r

end Armed
end Fleet
end Flight
end

section
open ZoomCalc

theorem chargeProof
    [ArcTheory] [ElemTheory] [OscTheory] [IntegrationTheory]
    [GenericTheory] [HullTheory] [Hull.SepTheory] : Charge where
  clear h := h.cleared

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.chargeProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
