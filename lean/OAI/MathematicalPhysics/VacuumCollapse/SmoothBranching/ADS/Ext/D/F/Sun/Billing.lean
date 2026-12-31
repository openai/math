module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Twilight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Eclipse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveJukebox

/-!
# Optical envelopes at stations

The station box occupies a depth interval within which we have fine
spectra (including nontrivial station harmonics). Analyze texture there:

* Earnings of a divisor and target multiplier against the drift velocity,
  as a function of ticket. This uses the chirp geometry, with the sharp
  glider earnings relying also on the chambers in angular phase space.
* Scroll spectra at a point as in Wave.Jukebox; envelopes with station
  momenta. The texture laws. Calculus: in particular, differentiated
  texture by moving derivatives into the pocket, and commuting the
  transport through the envelopes up to errors allowed by the earnings.
* Division has one price invoice across tickets; propagate estimates via
  texture. This matters since we are budgeting holomorphic width of
  envelopes, not pointwise inequalities on holomorphic extensions.
* Filter operations and retention of lifting. Multipliers used for
  division.
* Construction of the station divider (second half).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra T.Glide Yard RoadRates
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-- Data for the optical norm: extractor for East and usable station for
West, with matching harmonic calibration on inherited carriers. -/
structure Daylight (f : Gateway) where
  lens : Lens f
  badge : Badge f.c
  usable : f.Usable
  tuned (i : f.outside.Voice) {u a M v} :
    u ∈ f.c.box → (f.outside.front i).Outer f.c (f.c.slot a u) →
    E.Place.Lamp.Triad (f.c.b.gPocket u) M → Price 0 v →
    Price (0.3*f.c.db)
      (Fan.Card.pitch badge.lamp f.c.b M / (f.outside.front i).freq *
        difZ ((f.outside.front i).phase f.c 0) u (M *ᵥ v) - (v 0 - v 3))

variable {c : Chance} {z : Pt} {f : Gateway}

abbrev invoice (c : Chance) (z : Pt) :=
  max (radial c - looks c z) (range c (z.1 2)) + 50*g c + raise c

theorem invoice_nonneg : 0 ≤ invoice c z := by
  price [clock_ranks c, crest_le_range c (z.1 2),
    le_max_right (radial c - looks c z) (range c (z.1 2))]

theorem Pair.invoice_eq {y} (p : Pair c z y) : invoice c y = invoice c z := by
  rw [invoice,p.level,range_eq p.depth]

namespace Clock
variable [ArcTheory] [Silo.Warden.LowTheory] (h : Clock c) (hz : Place c z)
include h hz

theorem invoice_le : invoice c z ≤ 0.7*c.ω := by
  rcases max_choice (radial c - looks c z) (range c (z.1 2)) with e|e <;>
    price [e,clock_ranks c,(h.faces hz).nonneg,range_le c (z.1 2)]

theorem drift_paid [TransferTheory] [FilterTheory] {U : Pt → KC} {p}
    (w : Hol U (room c z)) (s : ∀ y ∈ room c z, Price (p + invoice c y) (U y)) :
    Price (p + raise c) (difZ U z (drift c.b z.1 z.2)) := by
  apply h.envelope_drift hz (a := p + invoice c z) w (fun y hy => Pair.invoice_eq hy ▸ s y hy)
  · price [le_max_left (radial c - looks c z) (range c (z.1 2)),cheap c]
  · price [le_max_right (radial c - looks c z) (range c (z.1 2)),cheap c]
end Clock

def cutInv (x : K) := x / max (x*x) (mon 1)

section
omit [Request] [Design] [Forecast]

theorem cutInv_eq {x} (h : Low 0 x) : cutInv x = x⁻¹ := by
  rw [cutInv,max_eq_left,div_mul_eq_div_div,div_self h.ne_zero,one_div]
  zprice +sign [h,mul_self_nonneg x]

theorem cutInv_lifts : Lifts cutInv :=
  LiftsOn.id.div ((LiftsOn.id.mul .id).max (.const _))
    (fun _ _ => ((mon_pos _).trans_le (le_max_right ..)).ne')

end

open Register.Label Coin

section
variable (f : Gateway)

/-- Glider frequency for the leading phase comparison. -/
abbrev power (ℓ : f.register.Label) := ℓ.G.dot f.charge
abbrev pitch (ℓ) := (f.road.chirp ℓ).tempo f.c

open Classical in
def bandpass (ℓ : f.register.Label) (z : Pt) :=
  if ℓ.D = 0 ∧ ℓ.E = 0 then aperture.pay f.c z - shadow.pay f.c z else 0

open Classical in
def glass (ℓ : f.register.Label) (z : Pt) :=
  if ℓ.D ≠ 0 then (meridian true).pay f.c z * cutInv (pitch f ℓ)
  else if ℓ.E ≠ 0 then (meridian false).pay f.c z * cutInv (pitch f ℓ)
  else glider.pay f.c z * (mon f.c.ω * cutInv (power f ℓ))

abbrev speed (a : Sky) (z : Pt) (ℓ) :=
  f.road.momentum ℓ (f.c.place a z.1) ⬝ᵥ (drift f.c.b z.1 z.2).1

structure Pays (a : Sky) (z : Pt) (ℓ) (k x : K) : Prop where
  gain : Price (invoice f.c z) x
  leads : Price (raise f.c) (stop (view f.c z).1 z.2 - k - x * speed f a z ℓ)

end

namespace Daylight
variable (d : Daylight f)

def inherited (ℓ) (z) := royaltyRate d.badge z * (f.road.freq ℓ)⁻¹

abbrev clock := d.lens.toClock
abbrev won := d.usable.won
abbrev v := d.usable.valid

variable {a : Sky} {ℓ : f.register.Label} (hz : Place f.c z)

local notation "c₀" => f.c
local notation "w" => f.c.ω
local notation "p" => f.c.place a (Prod.fst z)
local notation "P" => f.road.momentum ℓ
local notation "Y" => d.clock.yard

include hz

theorem rock (a) : f.c.place a z.1 ∈ f.c.rock :=
  hz.watch.price.mono (by ezprice [f.c.y.pos])

theorem stage (t : f.road.Active f.c.wall ℓ a z.1) :
    f.RigStage ℓ p :=
  ⟨hz.watch.price.mono (by price [clock_ranks c₀]),t⟩

include d
open Geo

section

variable [MeridianTheory]

/-- Change the price normalization from meridian gain to time frequency. -/
private theorem tune {neg q} (b : f.c.RigBase neg P q p) :
    ExactPrice q (pitch f ℓ) ∧
    Price (0.3*f.c.db) ((pitch f ℓ)⁻¹ • P p - Geo.heading (f.c.b.gPocket z.1) neg 0) := by
  let H := b.headed
  have s := H 0
  let k := f.c.gain neg P p
  have i := MeridianTheory.isDirection (d.usable.rig.rock.close (rock hz a)) neg
    (q := 0) (by norm_num)
  change Price _ (k⁻¹ * pitch f ℓ - _) at s
  rw [i.leading] at s

  have g : ExactPrice q k := b.gain
  have e := J.Eye.exact_disc ExactPrice.one
    (s.high (by price [clock_ranks c₀]))
  have j := g.mul e
  rw [←mul_assoc,mul_inv_cancel₀ g.ne_zero,one_mul,add_zero] at j
  refine ⟨j, ?_⟩
  have u := Price.smul s (j.inv.price.smul b.price)
  rw [sub_smul,mul_smul,smul_inv_smul₀ j.ne_zero,one_smul,neg_add_cancel,add_zero] at u
  rw [← d.usable.rig.rock.pocket (rock hz a) rfl,
    ← sub_add_sub_cancel _ (k⁻¹ • P p)]
  exact u.sub_symm.add H

variable [StaffTheory] [ArcTheory] [Silo.Warden.LowTheory] [TransferTheory] [FilterTheory]

private theorem billed {neg q} (b : f.c.RigBase neg P q p) (key : q ≤ -0.9*w) :
    Pays f a z ℓ 0 ((meridian neg).pay c₀ (view c₀ z) * cutInv (pitch f ℓ)) := by
  obtain ⟨g,h⟩ := d.tune hz b
  have su := d.clock.site hz.watch
  have G := (Y).merGain_price su hz.band.ne_zero neg
  rw [view,d.clock.pay_eq _ su,localPay,
    cutInv_eq (g.low.mono (by price [key,clock_ranks c₀]))]
  refine ⟨(G.mul g.inv.price).mono (by price [key,d.clock.invoice_le hz,clock_ranks c₀]),?_⟩
  rw [sub_zero,mul_assoc,speed,←smul_eq_mul (pitch f ℓ)⁻¹,←smul_dotProduct,view]
  dsimp only
  rw [←(Y).merGain_eq su hz.band.ne_zero neg, ←mul_sub, ←sub_dotProduct]
  obtain ⟨_,l⟩ := (Y).advected su
  have t : Price (-(14*Sun.g c₀)) (drift f.c.b z.1 z.2).1 :=
    l.price_velocity hz.band.ne_zero
  zprice [t,G,h.sub_symm,clock_ranks c₀]

theorem mixed (t : f.road.Active f.c.wall ℓ a z.1) (m : ℓ.D ≠ 0 ∨ ℓ.E ≠ 0) :
    Pays f a z ℓ (bandpass f ℓ (view c₀ z)) (glass f ℓ (view c₀ z)) := by
  rw [bandpass,ite_eq_right (by tauto),glass]
  have k := d.usable.rig.here (stage hz t)
  by_cases e : ℓ.D ≠ 0
  · obtain ⟨q,j,_,b⟩ := (k.d e).base
    rw [ite_eq_left e]
    exact d.billed hz (b _ rfl _ Road.hood_self) (j.2.trans (by ezprice [f.c.y.pos]))
  · obtain ⟨q,j,b⟩ := k.e (not_ne_iff.mp e) (m.resolve_left e)
    rw [ite_eq_right e,ite_eq_left (m.resolve_left e)]
    exact d.billed hz (b _ Road.hood_self) (j.2.trans (by price [clock_ranks c₀]))
end

section

open Register Classical

omit hz in
/-- Tickets with no stamp harmonic are empty or a harmonic of a
single inherited carrier. -/
theorem unstamped (t : f.road.Tickets ℓ) (e : f.road.hash ℓ = 0) (ne : ℓ ≠ 0) :
    ∃ (i : f.outside.Voice) (n : ℤ), n ≠ 0 ∧ ℓ = .note (.inl i) n := by
  have t₀ : f.road.Tickets 0 := Payee.Allowed.zero _
  have k := d.won.keyed.key
  have s : f.pay.stamp ℓ = 0 :=
    (k.stamp_eq t.cost t₀.cost (e.trans (k.hash_zero _).symm)).trans (Payee.stamp_zero _)
  have u := congrArg Label.D s
  change (f.pay.code ℓ).D = 0 at u
  have r : f.pay.code ℓ = ℓ := by
    have h := f.pay.see_eq (clear_of_D u)
    rw [Payee.see_code,f.pay.see_eq t.clear] at h
    exact h.symm
  have v := congrArg Label.G s
  change (f.pay.code ℓ).G = 0 at v
  rw [r] at u v
  obtain ⟨i,n⟩ : ∃ i, ℓ.E i ≠ 0 := by
    by_contra! z
    exact ne (Label.ext u (Finsupp.ext z) v)
  obtain ⟨j,rfl⟩ : ∃ j : f.outside.Voice, i = Sum.inl j := by
    cases i with
    | inl j => exact ⟨_,rfl⟩
    | inr j =>
      have h : f.pay.internal (.inr j) := by exact trivial
      have w' := congrArg (fun l => l.E (.inr j)) s
      simp [Payee.stamp,r,h] at w'
      contradiction

  refine ⟨j,_,n,Label.ext u ?_ v⟩
  ext i'
  rw [E_note,Finsupp.single_apply]
  split
  · next e => rw [e]
  · by_contra k'
    have h := t.unique (r.symm ▸ n) (r.symm ▸ k')
    contradiction

variable [OrthoTheory] [StaffTheory] [Silo.Warden.LowTheory] [ArcTheory]

theorem external (t : f.road.Active f.c.wall ℓ a z.1) (e : f.road.hash ℓ = 0)
    (ne : ℓ ≠ 0) :
    Pays f a z ℓ 0 (d.inherited ℓ (view c₀ z)) := by
  obtain ⟨i,n,h,rfl⟩ := d.unstamped t.toAllowed e ne
  let j : f.Carrier := .inl i
  let l : f.register.Label := .note j n
  let N := f.road.e j
  have ou : N.Outer c₀ (f.c.slot a z.1) :=
    t.outer (i := j) (by simpa [j] using h)
  have snd : N.Sound c₀ := d.won.orchestra.valid j
  have pt : f.NoteStage j p := snd.footprint ou (rock hz a)
  obtain ⟨q,key,r⟩ := d.usable.rig.solo.note j
  have ra := r p pt
  let F := f.road.freq l
  have fr : Low (-0.8*w) F := by
    have x : ExactPrice _ (F * f.c.b.pocketUnit / 3) := (ra.note h).axial
    zprice [key.2,x,(Y).pu.val, clock_ranks c₀]
  constructor
  · exact ((d.clock.royalty (d.clock.ribbon_place hz)).mul fr.inv).mono
      (by price [d.clock.invoice_le hz,clock_ranks c₀])

  · let b := f.c.b
    let v₀ := projection b z.1 z.2
    let M := squareFrame b z.1
    let u := (drift b z.1 z.2).1
    let h₀ := leapShare b z.1 z.2
    let k := Fan.Card.pitch d.badge.lamp b M
    have box := west_box d.v hz.watch.pos hz.watch.west
    have s := d.clock.site hz.watch
    have ep := hz.band.ne_zero
    have tp : Price (0.3*f.c.db) (k / N.freq *
        difZ (N.chirp.phase c₀ 0) z.1 (M *ᵥ v₀) - (v₀ 0 - v₀ 3)) :=
      d.tuned i box ou ((Y).triad s) ((Y).projection_price s ep)
    rw [← Chirp.momentum_dot (snd.space_at pt), (Y).drift_projection s ep,
      dotProduct_smul,smul_eq_mul] at tp
    have si : speed f a z l = ↑n * (N.chirp.momentum c₀ z.1 ⬝ᵥ u) := by
      rw [speed,ra.bridge n (u := z.1) rfl, ←Int.cast_smul_eq_zsmul K,
        smul_dotProduct,smul_eq_mul]
    have ry : royaltyRate d.badge (view c₀ z) = h₀ * k * b.pocketUnit := by
      rw [royaltyRate, view, d.clock.pay_eq _ s]
      exact (Y).royalty_eq _
    have id : F⁻¹ * ↑n = N.freq⁻¹ := by
      have ep : F = ↑n * N.freq := f.road.freq_note j n
      have n0 : (↑n : K) ≠ 0 := Int.cast_ne_zero.mpr h
      rw [ep,mul_inv_rev, mul_assoc, inv_mul_cancel₀ n0, mul_one]

    have e' : d.inherited l (view c₀ z) * speed f a z l =
        h₀ * (k * N.freq⁻¹ * (b.pocketUnit * (N.chirp.momentum c₀ z.1 ⬝ᵥ u))) := by
      rw [si, inherited, ry, ←id]
      dsimp only [F]
      ring
    rw [e', sub_zero, ← (Y).leapShare_eq s ep, ←mul_sub, ←div_eq_mul_inv]
    exact (((Y).leapShare_price s ep).mul tp.sub_symm).mono (by price [clock_ranks c₀])
end

theorem space_at (t : f.road.Active f.c.wall ℓ a z.1) :
    HolAt (f.road.chirp ℓ).space (z.1 2,z.1 3) :=
  (d.usable.rig.here (stage hz t)).space.atZ (Road.Stage.wideXY.near Road.cell_self)

theorem momentum_phase [ArcTheory] (t : f.road.Active f.c.wall ℓ a z.1) (v₀) :
    P p ⬝ᵥ v₀ = difZ (f.road.phase ℓ a) z.1 v₀ := by
  have h := d.space_at hz t
  rw [Road.momentum, ← Chirp.momentum_eq _ _ _ _ h,
    Chirp.momentum_dot h _ _ a,funext (Road.chirp_phase _ _ _)]

section

variable (t : f.road.Active f.c.wall ℓ a z.1) (gl : ℓ.Gliding)
include t gl
open Glider

omit hz in
theorem close_word :
    ∃ i, f.c.Halo (f.xSlot i) (z.1 2) ∧ LocalWord f.toKiosk i ℓ.G := by
  obtain ⟨j,hj⟩ : ∃ j, ℓ.G j ≠ 0 := by
    by_contra! x; exact gl.hasG (Finsupp.ext x)
  exact ⟨j.1,t.halo hj,fun _ hk => d.lens.tent_unique
    (d.lens.tent_halo (t.halo hk)) (d.lens.tent_halo (t.halo hj))⟩

omit hz in
theorem gl_core : Core c₀ (z.1 2) :=
  let ⟨_,h,_⟩ := d.close_word t gl
  d.lens.halo_core h

omit hz in
theorem power_low : Low 0 (power f ℓ) := by
  obtain ⟨_,_,loc⟩ := d.close_word t gl
  have size : ℓ.G.len ≤ f.c.m.v 242.1 :=
    ℓ.size_G.trans ((show ℓ.size = f.road.pay.cost ℓ from
      (Payee.cost_of_D _ gl.noD).symm).le.trans (t.cost.trans (by ezprice [])))
  exact fun h => (d.usable.geometry.clear loc size gl.hasG).1.2 h.shadows

variable [ArcTheory]

local notation "v₁" => (Prod.fst (drift f.c.b (Prod.fst z) (Prod.snd z)))

theorem gl_speed :
    speed f a z ℓ = ∑ j ∈ ℓ.G.support, (ℓ.G j : K) * ((f.g j).momentum c₀ z.1 ⬝ᵥ v₁) := by
  rw [speed,d.momentum_phase hz t]
  have e : f.road.phase ℓ a = fun u => ∑ j ∈ ℓ.G.support,
      (ℓ.G j : K) • (f.g j).phase c₀ a u := by
    funext u
    simp only [Road.phase,Score.read,gl.noD, gl.noE,J.Word.zero_dot,zero_add,Int.cast_smul_eq_zsmul]
    rfl
  rw [e]
  refine (HasDifZ.sum ?_).difZ
  intro j _
  have s := (d.won.nails.hol j _ (z.1 3) (hz.watch.price.mono
    (by price [clock_ranks c₀]))).at_disc mem_disc_self
  rw [Chirp.momentum_dot s _ _ a]
  exact ((Chirp.phase_at s _ _).hasDifZ _).const_smul _

variable [Silo.Warden.LowTheory] [TransferTheory] [FilterTheory]

local notation "V" => vane f.c.b (Prod.fst z) ⬝ᵥ v₁
local notation "loss" => (2 * looks f.c z + 3*g f.c)

theorem gl_leads :
    Price (raise c₀ + loss) (mon w * speed f a z ℓ - power f ℓ * (V)) := by
  have e : power f ℓ = ∑ j ∈ ℓ.G.support, (ℓ.G j : K) * f.charge j := by
    simp [power,J.Word.dot,Finsupp.sum,zsmul_eq_mul]
  rw [d.gl_speed hz t gl,e,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Price.sum fun j hj => ?_
  have hu := d.clock.site hz.watch
  have tan : north f.c.b z.1 = f.c.tangent z.1 := (Y).north_eq hu
  have ap : vane f.c.b z.1 = f.c.apex z.1 := by rw [vane,tan]; rfl
  have s := d.usable.geometry.focus (t.halo (Finsupp.mem_support_iff.mp hj))
  have a₁ := s.direction
  have a₂ := s.tangent
  rw [←ap] at a₁
  rw [←tan,←smul_eq_mul (mon w),←smul_dotProduct] at a₂
  have fac := d.clock.faces hz
  rw [mul_left_comm,mul_assoc,←mul_sub]
  rw [←smul_eq_mul (mon w), ←smul_dotProduct, ←smul_eq_mul (f.charge j), ←smul_dotProduct,
    ←sub_dotProduct,←zero_add (raise c₀ + loss)]
  exact (Price.intCast _).mul ((Y).project_price hu fac hz.band a₁ a₂
    (by price [fac.bound,clock_ranks c₀]) (by price [fac.bound,clock_ranks c₀]))

variable [StaffTheory] [OrthoTheory]

theorem gl_paid :
    Pays f a z ℓ (bandpass f ℓ (view c₀ z)) (glass f ℓ (view c₀ z)) := by
  let G := glider.pay c₀ (view c₀ z)
  have pG : Price (-loss) G := d.clock.pay_here glider hz
  have hu := d.clock.site hz.watch
  have low := d.power_low t gl
  have e :
      stop (view c₀ z).1 z.2 - bandpass f ℓ (view c₀ z) = G * (V) := by
    unfold G
    rw [bandpass,ite_eq_left ⟨gl.noD,gl.noE⟩,view,
      d.clock.pay_eq _ hu,d.clock.pay_eq _ hu,d.clock.pay_eq _ hu]
    simp [localPay,mul_assoc,(Y).glGain_eq hu hz.band.ne_zero]
  rw [glass,ite_eq_right (not_not_intro gl.noD),ite_eq_right (not_not_intro gl.noE),cutInv_eq low]
  constructor
  · refine (pG.mul ((Price.mon _).mul low.inv)).mono ?_
    have c₁ := d.gl_core t gl
    rw [invoice, range, ite_eq_left c₁]
    rcases max_choice (radial c₀ - looks c₀ z) (crest c₀) with r|r <;>
      price [r, (d.clock.faces hz).bound, clock_ranks c₀]
  · rw [e]
    have x := pG.mul (low.inv.mul (d.gl_leads hz t gl).sub_symm)
    rw [mul_sub (power f ℓ)⁻¹,inv_mul_cancel_left₀ low.ne_zero,mul_sub,
      ← mul_assoc (power f ℓ)⁻¹,mul_comm (power f ℓ)⁻¹,←mul_assoc G] at x
    exact x.mono (by linarith only)
end

section

omit d hz in
private theorem gliding (ne : ℓ ≠ 0) (m : ℓ.D = 0 ∧ ℓ.E = 0) : ℓ.Gliding :=
  ⟨m.1,m.2,fun e => ne (Register.Label.ext m.1 m.2 e)⟩

variable [ArcTheory] [StaffTheory] [Silo.Warden.LowTheory]

theorem band_window (ne : ℓ ≠ 0) (x : bandpass f ℓ (view c₀ z) ≠ 0) :
    ℓ.Gliding ∧ looks c₀ z = angular c₀ := by
  unfold bandpass at x
  split at x
  · have s := d.clock.site hz.watch
    have face := d.clock.faces hz
    refine ⟨gliding ne (by assumption),face.bound.eq_or_lt.resolve_right fun e => x ?_⟩
    rw [view,d.clock.pay_eq _ s,d.clock.pay_eq _ s,localPay,localPay]
    rw [Shell.shade,face.sunlit e,mul_one,sub_self]
  · contradiction

variable [OrthoTheory]

theorem band_price : Price 0 (bandpass f ℓ (view c₀ z)) := by
  unfold bandpass
  split
  · exact (d.clock.pay_here .aperture hz).sub (d.clock.pay_here .shadow hz)
      |>.mono (by simp [cost])
  · exact Price.zero

theorem fallback [MeridianTheory] [TransferTheory] [FilterTheory]
    (t : f.road.Active f.c.wall ℓ a z.1) (ne : ℓ ≠ 0) :
    Pays f a z ℓ (bandpass f ℓ (view c₀ z)) (glass f ℓ (view c₀ z)) := by
  by_cases m : ℓ.D = 0 ∧ ℓ.E = 0
  · exact d.gl_paid hz t (gliding ne m)
  · exact d.mixed hz t (by tauto)

end

end Daylight

/-! ## The spectral screen multipliers -/

namespace Screen
open scoped ZoomCalc.Tablet

variable (f)

def catchLight : Screen f.road := fun ℓ z => ↑(bandpass f ℓ z)

def advance : Screen f.road := fun ℓ z => -KC.I * ↑(glass f ℓ z)

structure OK (s : Screen f.road) : Prop where
  lifts : LiftsOn (Function.uncurry s) (Set.univ ×ˢ ribbon f.c)
  wide (ℓ) {z : Pt} : z ∈ ribbon f.c → Hol (s ℓ) (disc (baud f.c) z)
  room (ℓ) {z : Pt} : Place f.c z → Hol (s ℓ ∘ view f.c) (room f.c z)
  copy (z y) : Copies f.c z y → ∀ ℓ, s ℓ z = s ℓ y

end Screen

namespace Daylight

open Geo Screen
open scoped ZoomCalc.Tablet
open ZoomCalc.LiftsOn renaming id → lid

variable (d : Daylight f)
include d

private theorem lift_power : Lifts (power f) :=
  lid.labelG.word_dot (lid.snd.post d.usable.geometry.charges)

private theorem lift_pitch : Lifts (pitch f) :=
  let h := d.won
  have l : Lifts f.road.tone :=
    Score.Portable.read (s := f.road.toneS) ⟨h.travel.tone,h.orchestra.tone,h.nails.tone⟩
  (l.mul (.const _)).mul (.const _)

omit d in
private theorem catch_arc {u : K → Pt}
    (h : ∀ j : Coin, Arc fun t => j.pay f.c (u t)) (ℓ) :
    Arc fun t => catchLight f ℓ (u t) := by
  apply Arc.ofK
  unfold bandpass
  split
  · exact (h _).sub (h _)
  · exact .const _

omit d in
private theorem advance_arc {u : K → Pt}
    (h : ∀ j : Coin, Arc fun t => j.pay f.c (u t)) (ℓ) :
    Arc fun t => advance f ℓ (u t) := by
  unfold advance
  apply Arc.mul (.const _)
  apply Arc.ofK
  unfold glass
  split
  · exact (h _).mul (.const _)
  split
  · exact (h _).mul (.const _)
  · exact (h _).mul (.const _)

variable [ArcTheory] [StaffTheory] [Silo.Warden.LowTheory] [OrthoTheory]
variable [TransferTheory] [FilterTheory]

private theorem coin_lift [Locate] (j : Coin) :
    LiftsOn (fun x : f.register.Label × Pt => j.pay f.c x.2) (Set.univ ×ˢ ribbon f.c) :=
  (d.clock.pay_lifts _).comp lid.snd (fun _ hz => ⟨d.clock.turf hz.2.1,hz.2.2.ne_zero⟩)

variable [ElemTheory]

private theorem coin_wide (j : Coin) (hz : z ∈ ribbon f.c) :
    Hol (j.pay f.c) (disc (baud f.c) z) :=
  (d.clock.pay_hol _ (d.clock.turf hz.1) hz.2).mono (disc_anti (by
    price [j.radius_le (w := g f.c) (angular_nonneg f.c), clock_ranks f.c]))

variable [Locate]

open Classical
theorem catch_ok : OK f (catchLight f) where
  lifts :=
    (((lid.fst.labelD.eq (.const _)).and (lid.fst.labelE.eq (.const _))).if_then_else
      ((d.coin_lift _).sub (d.coin_lift _)) (.const _)).ofK
  wide ℓ _ hz _ h m := catch_arc (fun _ => d.coin_wide _ hz h m) ℓ
  room ℓ _ hz _ h m := catch_arc
    (fun _ => d.clock.pay_room _ hz h m) ℓ
  copy _ _ e _ := by simp only [catchLight,bandpass,e.2]

theorem advance_ok : OK f (advance f) where
  lifts := by
    classical
    refine .mul (.const _) ?_
    apply LiftsOn.ofK
    unfold glass
    have q : LiftsOn (fun x => cutInv (pitch f x.1)) (Set.univ ×ˢ ribbon f.c) :=
      lid.fst.post d.lift_pitch |>.post cutInv_lifts
    refine LiftsOn.if_then_else ?_ ((d.coin_lift _).mul q)
      (.if_then_else ?_ ((d.coin_lift _).mul q) ?_)
    · exact (lid.fst.labelD.eq (.const _)).not
    · exact (lid.fst.labelE.eq (.const _)).not
    · exact (d.coin_lift _).mul (.mul (.const _) ((lid.fst.post d.lift_power).post cutInv_lifts))
  wide ℓ _ hz _ h m := advance_arc (fun _ => d.coin_wide _ hz h m) ℓ
  room ℓ _ hz _ h m := advance_arc (fun _ => d.clock.pay_room _ hz h m) ℓ
  copy _ _ e _ := by simp only [advance, glass,e.2]

end Daylight

/-! ## Texture over a station -/

variable (f)

/-- Sky and pocket phase space. -/
abbrev Cabin := Sky × Pt

/-- Chamber around a point in a station. -/
def cabin (c : Chance) (a : Sky) (z : Pt) := disc c.η a ×ˢ room c z

abbrev dial := f.road.key.period

abbrev booth (a) (z : Pt) := f.c.place a z.1

abbrev clef (p : Cabin) := f.road.pitch p.1 p.2.1

abbrev tone (g : Color) (θ : K) (p : Cabin) :=
  ray (dial f) g (θ,p.1) (view f.c p.2)

def env (g : Color) (ℓ) (θ) (p) :=
  f.road.sound (clef f p) (tone f g θ p) ℓ

structure Texture (n : ℕ) (g : Color) : Prop where
  wall : n ≤ f.c.wall
  hums {z : Pt} : Place f.c z → ∀ θ a, f.road.Hums n (booth f a z) (tone f g θ (a,z))
  hol {z : Pt} {ℓ} : Place f.c z → f.road.Tickets ℓ → ∀ θ a,
    Hol (env f g ℓ θ) (cabin f.c a z)
  deck {z : Pt} {ℓ s} : Place f.c z → f.road.Tickets ℓ → f.road.Deck s → ∀ θ a,
    env f g ℓ θ (a+s,z) = env f g ℓ θ (a,z)

variable {f} {a : Sky} {ℓ : f.register.Label} {p : Cabin}

open Road

theorem cabin_self : (a,z) ∈ cabin c a z := ⟨mem_disc_self,room_self⟩

theorem Clock.cabin_wide [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]
    (h : Clock c) (hz : Place c z) (a) :
    WideZ (cabin c a z) :=
  (WideZ.disc ..).prod (h.wide_room hz)

namespace Daylight

variable (d : Daylight f) (hz : Place f.c z)
include hz

theorem arena (a) : booth f a z ∈ f.arena :=
  hz.watch.price.mono (by price [cheap f.c])

include d

theorem slab (hp : p ∈ cabin f.c a z) :
    (p.1,p.2.1) ∈ (f.road.width .regular z.1).slab a z.1 :=
  ⟨hp.1,d.clock.wave_width hz hp.2⟩

theorem hood (hp : p ∈ cabin f.c a z) :
    booth f p.1 p.2 ∈ f.road.hood .regular (booth f a z) := by
  have s : Pair _ _ _ := hp.2
  have k := d.clock.yard.out_high s.wide
  have b : High f.c.η (p.1 - a) := hp.1
  refine ⟨high_prod_iff.mpr ⟨?_,b.apply 2⟩,
    s.depth.mono (d.clock.normal_width _),(d.slab hz hp).2.2.2.2⟩
  change High _ (_ + _ - (_+_))
  rw [add_sub_add_comm]
  exact ((k.apply 0).mono (by price [cheap f.c,crest_le_range f.c (z.1 2)])).add (b.apply 0)

variable [ElemTheory]

theorem plays (hp : p ∈ cabin f.c a z) {n} (hn : n ≤ f.c.wall) :
    f.road.Plays n (booth f p.1 p.2) ℓ ↔ f.road.Plays n (booth f a z) ℓ :=
  ((d.usable.stage_arena _).stable (arena hz a) (d.hood hz hp) hn).symm

end Daylight

theorem momentum_eq {r : Road} (l) {u v : Spool.Place} (e : u.2 = v.2) :
    r.momentum l u = r.momentum l v := by simp only [Road.momentum, Chance.momentum,e]

namespace Daylight

theorem cabin_mom (d : Daylight f) (hz : Place f.c z)
    (t : f.road.Plays f.c.wall (booth f a z) ℓ) :
    Hol (fun p => f.road.momentum ℓ (booth f p.1 p.2)) (cabin f.c a z) := by
  let b (p : Cabin) := ((booth f a z).1,p.2.1 2,p.2.1 3)
  have k : Hol b (cabin f.c a z) :=
    (Hol.const _).pair ((Hol.id.snd.fst.apply 2).pair (Hol.id.snd.fst.apply 3))
  have u : Hol (f.road.momentum ℓ) (f.road.hood .regular (booth f a z)) :=
    (d.usable.rig.here (stage hz t)).hol.mono hood_anti
  have v : Hol ((f.road.momentum ℓ) ∘ b) (cabin f.c a z) :=
    u.comp k (fun _ hp => ⟨mem_disc_self,(d.hood hz hp).2⟩)
  exact v.congr fun p _ => momentum_eq (r:=f.road) ℓ (u:=b p) (v:=booth f p.1 p.2) rfl

end Daylight

variable {m n : ℕ} {g h : Color}

theorem tone_congr
    (e : ∀ τ, g τ (view f.c p.2) = h τ (view f.c p.2))
    (θ) : tone f g θ p = tone f h θ p :=
  funext fun _ => e _

theorem env_congr
    (e : ∀ τ, g τ (view f.c p.2) = h τ (view f.c p.2))
    (ℓ θ) : env f g ℓ θ p = env f h ℓ θ p :=
  congrArg (fun u => f.road.sound _ u _) (tone_congr e θ)

theorem Texture.congr (s : Texture f n g)
    (e : ∀ z, Place f.c z → ∀ τ, g τ (view f.c z) = h τ (view f.c z)) :
    Texture f n h where
  wall := s.wall
  hums hz θ a := tone_congr (p:=(a,_)) (e _ hz) θ ▸ s.hums hz θ a
  hol hz t θ a := (s.hol hz t θ a).congr fun _ hp =>
    env_congr (e _ (hz.move hp.2)) _ _
  deck hz t k θ a := by rw [←env_congr (e _ hz),←env_congr (e _ hz),s.deck hz t k]

theorem env_add (g h ℓ θ p) :
    env f (g+h) ℓ θ p = env f g ℓ θ p + env f h ℓ θ p := by
  have e : tone f (g+h) θ p = fun x => tone f g θ p x + tone f h θ p x := rfl
  simp only [env,e,sound,chime_add,smul_add]

theorem Texture.add (s : Texture f n g) (t : Texture f n h) :
    Texture f n (g+h) where
  wall := s.wall
  hums hz θ a := (s.hums hz θ a).add (t.hums hz θ a)
  hol hz k θ a := by
    rw [funext (env_add g h _ θ)]
    exact (s.hol hz k θ a).add (t.hol hz k θ a)
  deck hz k v θ a := by rw [env_add,env_add,s.deck hz k v,t.deck hz k v]

theorem env_plain_mul (u : Pt → KC) (g ℓ θ p) :
    env f (plain u * g) ℓ θ p = u (view f.c p.2) * env f g ℓ θ p := by
  unfold env sound chime
  have e : tone f (plain u*g) θ p = fun x => u (view f.c p.2) • tone f g θ p x := rfl
  rw [e,fourierCoeffZ_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem env_sub (g h ℓ θ p) :
    env f (g-h) ℓ θ p = env f g ℓ θ p - env f h ℓ θ p :=
  eq_sub_of_add_eq (by rw [←env_add,sub_add_cancel])

namespace Texture

variable (d : Daylight f) (s : Texture f m g)
include d s

theorem mono (mn : m ≤ n) (cap : n ≤ f.c.wall) : Texture f n g :=
  { s with wall := cap
           hums := fun hz θ a => (s.hums hz θ a).mono (d.won.chamber _) cap mn }

theorem play (hz : Place f.c z) (t : f.road.Tickets ℓ) {θ}
    (k : env f g ℓ θ (a,z) ≠ 0) :
    f.road.Plays m (booth f a z) ℓ :=
  (s.hums hz θ a).plays d.won.keyed s.wall t
    (fun e => k (Road.sound_eq_zero.mpr e))

theorem active (hz : Place f.c z) (t : f.road.Tickets ℓ) {θ}
    (k : env f g ℓ θ (a,z) ≠ 0) :
    f.road.Plays f.c.wall (booth f a z) ℓ :=
  (s.mono d s.wall le_rfl).play d hz t k

open scoped ComplexConjugate

omit s in
theorem env_flip (g ℓ θ p) :
    env f (flip g) ℓ θ p = conj (env f g (-ℓ) θ p) := by
  simp only [env,sound,clef,Road.pitch,smul_eq_mul,map_mul,KC.conj_phase,neg_neg]
  rw [Road.phase_neg, ←chime_conj d.won.keyed]
  rfl

theorem flip : Texture f m (flip g) where
  wall := s.wall
  hums hz θ a := (s.hums hz θ a).conjugate d.won.keyed
  hol hz k θ a := by
    rw [funext (env_flip d g _ _)]
    exact (s.hol hz k.neg θ a).linear (starLinearEquiv K).toLinearMap
  deck hz k v θ a := by rw [env_flip d,env_flip d,s.deck hz k.neg v]

theorem deck_hums (hz : Place f.c z) (θ a) {v} (k : f.road.Deck v) :
    f.road.Hums m (booth f a z) (tone f g θ (a+v,z)) :=
  let t := s.hums hz θ (a+v)
  { lifts := t.lifts
    period := t.period
    spectrum := by
      intro _ i x
      obtain ⟨l,h,rfl⟩ := t.spectrum i x
      have tk := h.toAllowed.mono s.wall
      refine ⟨l,s.play d hz tk (θ := θ) ?_,rfl⟩
      rw [← s.deck hz tk k]
      exact fun e => x (Road.sound_eq_zero.mp e) }

section
variable [ElemTheory]

theorem envelopes (hz : Place f.c z) (θ a) :
    f.road.Envelopes m (booth f a z) (Sun.cabin f.c a z) (clef f) (tone f g θ) where
  hums _ hp :=
    let t := s.hums (hz.move hp.2) θ _
    { lifts := t.lifts
      period := t.period
      spectrum := fun _ i x =>
        let ⟨l,k,e⟩ := t.spectrum i x
        ⟨l,(d.plays hz hp s.wall).mp k,e⟩ }
  hol _ k := s.hol hz k θ a

omit s in
theorem beat (hz : Place f.c z) (cap : m+n ≤ f.c.wall)
    {i j} (hi : f.road.Plays m (booth f a z) i) (hj : f.road.Plays n (booth f a z) j) :
    Hol (fun p => f.road.beat (clef f p) i j) (cabin f.c a z) := by
  have b := d.won.pitch_beat d.v cap hi hj

  let u (p : Cabin) := (p.1,p.2.1)
  have l : Hol u (cabin f.c a z) := Hol.id.fst.pair Hol.id.snd.fst
  have e := b.comp l (fun _ => d.slab hz)
  exact e

theorem mul [FourierTheory] (t : Texture f n h) (cap : m+n ≤ f.c.wall) :
    Texture f (m+n) (g*h) where
  wall := cap
  hums hz θ a := (s.hums hz θ a).product (LinearMap.mul KC KC)
    (t.hums hz θ a) (d.won.chamber _) cap
  hol hz k θ a := by
    refine ((s.envelopes d hz θ a).product (LinearMap.mul KC KC)
      (t.envelopes d hz θ a) (d.won.chamber _) cap ?_).hol _ k
    intro i j hi hj
    exact beat d hz cap hi hj
  deck hz k v θ a := by
    refine (s.deck_hums d hz θ a v).sound_product_eq (LinearMap.mul KC KC)
      (t.deck_hums d hz θ a v) (d.won.chamber _) cap k
      (s.hums hz θ a) (t.hums hz θ a)
      (fun _ k => s.deck hz k v θ a) (fun _ k => t.deck hz k v θ a) ?_
    intro i j hi hj
    refine Tuning.beat_eq (f.road.pitch_additive _ _) (f.road.pitch_additive _ _) hi hj ?_
    intro _ _
    simp only [clef,d.won.pitch_change]

end

section
omit s
variable [FourierTheory]

open Classical in
theorem env_plain {u} (t : f.road.Tickets ℓ) (θ p) :
    env f (plain u) ℓ θ p = if 0 = ℓ then u (view f.c p.2) else 0 := by
  change f.road.sound _ (fun _ => u (view f.c p.2)) ℓ = _
  rw [sound,chime_const d.won.keyed t]
  split
  · next h => subst ℓ; simp [clef,Road.pitch]
  · simp

open Classical in
theorem plain {u} (w : ∀ z, Place f.c z → Hol (u ∘ view f.c) (room f.c z)) :
    Texture f 0 (plain u) where
  wall := Nat.zero_le _
  hums _ _ _ := .const d.won.keyed _
  deck _ k _ θ a := by rw [env_plain d k,env_plain d k]
  hol {z ℓ} hz k θ a := by
    rw [funext (env_plain d (u:=u) k θ)]
    split
    · exact (w z hz).comp Hol.id.snd (fun _ hp => hp.2)
    · exact .const _
end

/-! ## Texture after differentiation

On envelopes this is a connection, preserving the deck law since
its coefficients (the momenta) don't see the sky. -/

variable [ArcTheory] [FilterTheory] [TransferTheory] [Silo.Warden.LowTheory]
variable [ElemTheory] [IntegrationTheory] [FourierTheory]

variable {j : ℕ} (w : Wear d.badge j g) (hz : Place f.c z)
include w hz

theorem hums_diff (v θ a) :
    f.road.Hums m (booth f a z) (tone f (diff g v) θ (a,z)) := by
  refine w.diff_hums d.clock (d.clock.ribbon_place hz) ?_ v
  intro X hx
  obtain ⟨y,hy,rfl⟩ := d.clock.room_onto hz hx
  exact (s.envelopes d hz θ a).hums (a,y) ⟨mem_disc_self,hy⟩

local notation "Active" => f.road.Plays f.c.wall (booth f a z) ℓ

variable (t : f.road.Tickets ℓ)
include t

theorem would_be {v θ} (k : env f (diff g v) ℓ θ (a,z) ≠ 0) : Active :=
  ((s.hums_diff d w hz v θ a).mono (d.won.chamber _) le_rfl s.wall).plays
    d.won.keyed le_rfl t (fun e => k (Road.sound_eq_zero.mpr e))

theorem connection (v θ) :
    env f (diff g v) ℓ θ (a,z) =
      difZ (fun y => env f g ℓ θ (a,y)) z (peel f.c z v) +
        KC.I * ↑(f.road.momentum ℓ (booth f a z) ⬝ᵥ (peel f.c z v).1) * env f g ℓ θ (a,z) := by
  by_cases u : Active
  · have ph : HolAt (f.road.phase ℓ a) z.1 := by
      rw [←funext (Road.chirp_phase _ _ _)]
      exact Chirp.phase_at (d.space_at hz u) _ _
    let r := peel f.c z v
    have q := ((((HasDifZ.id (x := z) (v := r)).fst.comp ph).neg.phase).mul
      (w.shell_peek (q := dial f) (τ := (θ,a)) d.clock hz (f.road.pairFreq ℓ) v)).difZ
    rw [KC.ofK_neg,mul_neg,neg_mul, mul_assoc (KC.phase _) KC.I _,
      mul_comm (KC.phase _) (KC.I * _),mul_assoc (KC.I * _)] at q
    rw [booth,d.momentum_phase hz u]
    have help {x y z : KC} (h : x = -y + z) : z = x+y := by rw [h]; abel
    exact help q
  · have nil (y) (hy : y ∈ room f.c z) : env f g ℓ θ (a,y) = 0 := by
      by_contra k
      apply u
      exact (d.plays hz (p:=(a,y)) ⟨mem_disc_self,hy⟩ le_rfl).mp
        (s.active d (hz.move hy) t k)
    rw [nil _ room_self,mul_zero,add_zero,difZ_congr _,difZ_const 0]
    · by_contra k; exact u (s.would_be d w hz t k)
    · exact Filter.eventuallyEq_of_mem
        (mem_nhdsZ.mpr ((d.clock.wide_room hz).near room_self)) nil

theorem deck_diff {b} (k : f.road.Deck b) (v θ a) :
    env f (diff g v) ℓ θ (a+b,z) = env f (diff g v) ℓ θ (a,z) := by
  rw [s.connection d w hz t,s.connection d w hz t,s.deck hz t k,
    momentum_eq (v:=booth f a z) _ rfl]
  congr 1
  exact difZ_congr (Filter.eventuallyEq_of_mem
    (mem_nhdsZ.mpr ((d.clock.wide_room hz).near room_self))
    (fun y hy => s.deck (hz.move hy) t k θ a)) _

omit d s w hz t [Request] [Design] [Forecast] [FourierTheory] [IntegrationTheory]
  [ElemTheory] [FilterTheory] [TransferTheory] [Silo.Warden.LowTheory] in
private theorem derivative {S : Set Cabin} (wide : WideZ S)
    {v : Cabin → Pt} {U : Cabin → KC} {P : Cabin → Posn}
    (hv : Hol v S) (u : Hol U S) (b : Hol P S) :
    Hol (fun p => difZ (fun y => U (p.1,y)) p.2 (v p) +
      KC.I * ↑(P p ⬝ᵥ (v p).1) * U p) S := by
  refine Hol.add ?_ (Hol.mul (.mul (.const _) ?_) u)
  · exact ((u.hol_difZ wide).comp
      (Hol.id.pair ((Hol.const 0).pair hv))
      (fun _ hp => ⟨hp,trivial⟩)).congr fun p hp =>
        (((HasDifZ.const (x:=p.2) (v:=v p) p.1).pair .id).comp (u.atZ (wide.near hp))).difZ.symm
  · have h : Hol (fun p => P p ⬝ᵥ (v p).1) S :=
      .sum fun _ _ => (b.apply _).mul (hv.fst.apply _)
    exact h.linear (Algebra.linearMap K KC)

theorem cabin_diff (v θ) :
    Hol (env f (diff g v) ℓ θ) (cabin f.c a z) := by
  by_cases u : Active
  · have k := derivative (d.clock.cabin_wide hz a)
      ((d.clock.peel_hol hz v).comp Hol.id.snd (fun _ hp => hp.2))
      (s.hol hz t θ a) (d.cabin_mom hz u)
    exact k.congr fun _ hp => (s.connection d w (hz.move hp.2) t v θ).symm
  · exact (Hol.const 0).congr fun _ hp => Eq.symm (by
      by_contra k
      exact u ((d.plays hz hp le_rfl).mp (s.would_be d w (hz.move hp.2) t k)))

omit hz t in
theorem diff (v) : Texture f m (diff g v) where
  wall := s.wall
  hums hz := s.hums_diff d w hz v
  hol hz t θ _ := s.cabin_diff d w hz t v θ
  deck hz t k := s.deck_diff d w hz t k v
end Texture

/-! ## Texture and transport earnings -/

namespace Texture
variable [FourierTheory]
variable (d : Daylight f) (s : Texture f m g) (hz : Place f.c z)
include d s hz

theorem expand (θ a) :
    g (θ,a) (view f.c z) =
      ∑ ℓ ∈ f.road.roll (booth f a z), KC.phase (clef f (a,z) ℓ) * env f g ℓ θ (a,z) := by
  rw [←ray_zero (dial f) g]
  exact (s.hums hz θ a).sound_expand (d.won.chamber _) s.wall _

theorem price {θ a u}
    (p : ∀ ℓ, f.road.Plays f.c.wall (booth f a z) ℓ → Price u (env f g ℓ θ (a,z))) :
    Price u (g (θ,a) (view f.c z)) := by
  rw [s.expand d hz]
  exact Price.sum fun _ i =>
    ((Price.phase _).mul (p _ ((d.won.chamber _).mem.mp i))).mono (le_of_eq (zero_add _).symm)

omit d in
theorem env_price {u} (p : ∀ τ, Price u (g τ (view f.c z))) (ℓ θ a) :
    Price u (env f g ℓ θ (a,z)) := by
  rw [←zero_add u]
  exact (Price.phase _).mul (price_fourierCoeffZ
    ((s.hums hz θ a).lifts.mono (Set.subset_univ _)) (fun _ _ => p _) _)

variable [ArcTheory] [ElemTheory] [FilterTheory] [TransferTheory] [IntegrationTheory]
  [Silo.Warden.LowTheory]

theorem commute (r : Texture f n h) {j} (w : Wear d.badge j g)
    {u : ℝ} {θ a}
    (store : ∀ y, Place f.c y →
      ∀ ℓ, f.road.Plays f.c.wall (booth f a y) ℓ →
        Price (u + invoice f.c y) (env f g ℓ θ (a,y)))
    (err : ∀ ℓ, f.road.Plays f.c.wall (booth f a z) ℓ →
        Price (u + raise f.c)
          (env f h ℓ θ (a,z) - KC.I * ↑(speed f a z ℓ) * env f g ℓ θ (a,z))) :
    Price (u + raise f.c)
      (h (θ,a) (view f.c z) - swish f.c g (θ,a) (view f.c z)) := by
  let v := vector f.c (view f.c z)
  change Price _ (_ - Sun.diff g v (θ,a) (view f.c z))
  rw [r.expand d hz,(s.diff d w v).expand d hz, ←Finset.sum_sub_distrib]
  refine Price.sum fun ℓ i => ?_
  let b := d.won.chamber (booth f a z)
  have t := b.mem.mp i
  rw [←mul_sub,s.connection d w hz (b.tickets i),sub_add_eq_sub_sub_swap]

  have hol : Hol (fun y => env f g ℓ θ (a,y)) (room f.c z) :=
    (s.hol hz (b.tickets i) θ a).comp ((Hol.const _).pair .id)
      (fun _ hy => ⟨mem_disc_self,hy⟩)
  have der := d.clock.drift_paid hz hol (fun y hy =>
    store y (hz.move hy) ℓ
      ((d.plays hz (p:=(a,y)) ⟨mem_disc_self,hy⟩ le_rfl).mpr t))
  rw [←zero_add (u + _)]
  exact (Price.phase _).mul ((err ℓ t).sub der)

end Texture

/-! ## Filters on texture -/

namespace Texture

variable (d : Daylight f) (s : Texture f m g)
include d s

variable [FourierTheory]

section
variable [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem env_swivel (hz : Place f.c z) (A k ℓ θ a) :
    env f (swivel (dial f) A k g) ℓ θ (a,z) =
      k.tone (A.read (f.road.pairFreq ℓ)) * env f g ℓ θ (a,z) := by
  have t := s.hums hz θ a
  simp only [env,sound,chime,tone,smul_eq_mul]
  rw [coeff_swivel A k t.lifts t.period (d.won.keyed.pair_int ℓ), mul_left_comm]

theorem swivel (A k) : Texture f m (swivel (dial f) A k g) where
  wall := s.wall
  hums hz θ a := hums_swivel A k (s.hums hz θ a)
  hol hz t θ a :=
    ((Hol.const _).mul (s.hol hz t θ a)).congr
      fun _ hp => (s.env_swivel d (hz.move hp.2) ..).symm
  deck hz t v θ a := by rw [s.env_swivel d hz,s.env_swivel d hz,s.deck hz t v]

end

variable {S : Screen f.road}

theorem env_run (hz : Place f.c z) (t : f.road.Tickets ℓ) (θ a) :
    env f (S.run (dial f) g) ℓ θ (a,z) =
      S ℓ (view f.c z) * env f g ℓ θ (a,z) := by
  simp only [env,sound,tone,smul_eq_mul]
  rw [S.chime_run (d.won.chamber _) s.wall (s.hums hz θ a) t,mul_left_comm]

theorem run (ok : Screen.OK f S) : Texture f m (S.run (dial f) g) where
  wall := s.wall
  hums hz θ a := S.run_hums (d.won.chamber _) s.wall (s.hums hz θ a)
  hol hz t θ a :=
    (((ok.room _ hz).comp Hol.id.snd (fun _ hp => hp.2)).mul (s.hol hz t θ a)).congr
      fun _ hp => (s.env_run d (hz.move hp.2) t θ _).symm
  deck hz t v θ a := by rw [s.env_run d hz t,s.env_run d hz t,s.deck hz t v]

end Texture

/-- Zero off the station. -/
def Shut (c : Chance) (g : Color) :=
  ∀ z ∈ ribbon c, East c (depth c z.1) ∨ Dark c (depth c z.1) → ∀ τ, g τ z = 0

theorem Clock.tri (d : Clock c) (hz : z ∈ ribbon c) :
    (∃ y, Place c y ∧ z = view c y) ∨ East c (depth c z.1) ∨ Dark c (depth c z.1) := by
  rcases Strip.tri hz.1 with e|w|k
  · exact .inr (.inl e)
  · obtain ⟨y,h,u⟩ := d.as_place w hz.2
    exact .inl ⟨y,h,u.symm⟩
  · exact .inr (.inr k)

namespace Screen

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]

variable (d : Daylight f) (s : Texture f m g) (sh : Shut f.c g)
include d s sh

theorem whole_disc (hz : z ∈ ribbon f.c) (τ) :
    ∃ b, ∀ X ∈ disc (baud f.c) z, f.road.Hums m b (ray (dial f) g τ X) := by
  rcases d.clock.tri hz with ⟨y,hy,rfl⟩ | t
  · refine ⟨booth f τ.2 y,fun _ hx => ?_⟩
    obtain ⟨u,hu,rfl⟩ := d.clock.room_onto hy hx
    exact (s.envelopes d hy τ.1 τ.2).hums (τ.2,u) ⟨mem_disc_self,hu⟩
  · refine ⟨0,fun X hx => ?_⟩
    have k := d.clock.step_baud' hz hx
    unfold ray
    simp only [sh X (d.clock.disc_ribbon hz hx) (t.imp k.east k.dark)]
    exact .zero

open scoped ZoomCalc.Tablet
open ZoomCalc.LiftsOn renaming id → lid

variable [IntegrationTheory] [GenericTheory] {j : ℕ}
variable (w : Wear d.badge j g) {S : Screen f.road} (ok : OK f S)
include w ok

theorem run_lifts : Raises (S.run (dial f) g) (ribbon f.c) := by
  let u := (Set.univ : Set Param) ×ˢ ribbon f.c
  let k (x : Param × Pt) ℓ := S.chip (dial f) g ℓ x.1 x.2
  refine d.won.lift_sumOn (U := u) (G := k) ?_ ?_ (fun _ _ _ e => (S.tickets e).1)
  · have l : LiftsOn
        (fun x => S x.2 x.1.2 *
          shell (dial f) g x.1.1 (f.road.pairFreq x.2) x.1.2)
        (u ×ˢ {ℓ | f.road.Tickets ℓ}) :=
      (ok.lifts.comp (lid.snd.pair lid.fst.snd) (fun _ hx => ⟨trivial,hx.1.2⟩)).mul
        (w.lifts.shell.comp (lid.fst.pair (lid.snd.post d.won.pairs))
          (fun _ hx => ⟨hx.1,trivial⟩))
    exact l.congr fun _ hx => Eq.symm (ite_eq_left hx.2)
  · intro x hx
    obtain ⟨b,r⟩ := whole_disc d s sh hx.2 x.1
    exact S.finite (d.won.chamber b) s.wall (r _ mem_disc_self)

theorem run_wear : Wear d.badge j (S.run (dial f) g) where
  lifts := run_lifts d s sh w ok
  wide {z} hz τ := by
    obtain ⟨b,r⟩ := whole_disc d s sh hz τ
    have hol : Hol (fun x =>
        ∑ ℓ ∈ f.road.roll b, S ℓ x * f.road.chime (ray (dial f) g τ x) ℓ)
        (disc (baud f.c) z) :=
      .sum fun _ _ => (ok.wide _ hz).mul (w.shell_hol d.clock hz _)
    exact hol.congr fun _ hx => (S.run_sum (d.won.chamber b) s.wall (r _ hx)).symm
  rest hz k := (S.pattern _ _ ok.copy).shift (w.rest hz k)
  paint hz p :=
    (w.paint hz p).congr fun _ hy =>
      let h := d.clock.hot hz hy
      let nil := sh _ h.1 (.inl h.2)
      funext fun _ => (nil _).trans ((S.pattern _ _ ok.copy).nil nil _).symm

end Screen

/-! ## Pieces

Combining base strip wear and station texture. One degree counter:
we always allow a larger multiple of the degree as budget for the
wave station labels. -/

abbrev count (c : Chance) (m : ℕ) := m * c.m.v 241.45
abbrev limit (c : Chance) := Fan.Card.allowance c.y

theorem count_le (le : m ≤ limit c) : count c m ≤ c.wall :=
  (Nat.mul_le_mul_right _ le).trans (by ezprice [])

structure Piece (d : Daylight f) (m : ℕ) (g : Color) : Prop where
  wear : Wear d.badge m g
  texture : Texture f (count f.c m) g
  le : m ≤ limit f.c

variable {d : Daylight f}

namespace Piece

variable (s : Piece d m g)
include s

theorem add (t : Piece d m h) : Piece d m (g+h) :=
  ⟨s.wear.add t.wear,s.texture.add t.texture,s.le⟩

theorem mono (mn : m ≤ n) (cap : n ≤ limit f.c) : Piece d n g :=
  ⟨s.wear.mono mn,s.texture.mono d (Nat.mul_le_mul_right _ mn) (count_le cap),cap⟩

theorem congr (e : ∀ τ, ∀ z ∈ ribbon f.c, g τ z = h τ z) : Piece d m h :=
  ⟨s.wear.congr d.clock e,s.texture.congr (fun _ hz _ => e _ _ (d.clock.ribbon_place hz)),s.le⟩

theorem flip : Piece d m (flip g) :=
  ⟨s.wear.flip,s.texture.flip d,s.le⟩

variable [FourierTheory]

omit s in
theorem wash {u} (w : Still f.c u) : Piece d 0 (wash u) :=
  ⟨w.wear d.badge 0, by
    rw [count,zero_mul]
    exact Texture.plain d (u := fun z => ↑(u z))
      (fun _ hz => (w.station hz).linear (Algebra.linearMap K KC)), Nat.zero_le _⟩

omit s in
theorem const (a : K) : Piece d 0 (Sun.wash (fun _ => a)) :=
  wash ⟨.const _,fun _ => .const _,fun _ => .const _,fun _ => .const _⟩

variable [IntegrationTheory] [ElemTheory]

theorem mul (t : Piece d n h) (cap : m+n ≤ limit f.c) :
    Piece d (m+n) (g*h) := by
  have v := count_le cap
  refine ⟨s.wear.mul t.wear cap,?_,cap⟩
  rw [count,add_mul] at v ⊢
  exact s.texture.mul d t.texture v

theorem scale (t : Piece d 0 h) : Piece d m (h*g) := by
  rw [← Nat.zero_add m]
  exact t.mul s (by simpa using s.le)

theorem sub (t : Piece d m h) : Piece d m (g-h) :=
  (s.add (t.scale (const (-1)))).congr (fun _ _ _ => by simp [Sun.wash,sub_eq_add_neg])

open scoped ComplexConjugate
omit s [Request] [Design] [Forecast] [FourierTheory] [ElemTheory] [IntegrationTheory] in
theorem dye_read (g : Color) :
    dye (read g) = Sun.wash (fun _ => 1/2) * (g + Sun.flip g) := by
  have e (a : K) (x : KC) : (a : KC) * (x + conj x) = ↑(a*(x.re + x.re)) := by
    ext <;> simp [KC.mul_re, KC.mul_im]
  funext τ z
  simp only [dye,read,Pi.mul_apply,Sun.wash,Pi.add_apply,Sun.flip,e]
  congr 1
  ring

theorem read : Piece d m (dye (read g)) := by
  rw [dye_read]; exact (s.add s.flip).scale (const _)

section
variable [GenericTheory]

theorem stamp : Piece d m (swivel (dial f) .stamp .average g) :=
  ⟨s.wear.stamp d.clock _,s.texture.swivel d _ _,s.le⟩

theorem axial (k) : Piece d m (swivel (dial f) .axial k g) :=
  ⟨s.wear.axial d.clock _ _,s.texture.swivel d _ _,s.le⟩
end

variable [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]

theorem diff (v) : Piece d m (diff g v) :=
  ⟨s.wear.diff d.clock _,s.texture.diff d s.wear _,s.le⟩

omit s in
theorem dye_diff {u} (s : Piece d m (dye u)) (v) :
    Piece d m (dye (fun τ z => difZ (u τ) z v)) := by
  refine (s.diff v).read.congr fun τ z hz => ?_
  have h := (s.wear.wide hz τ).at_disc mem_disc_self
  have e := h.difZ_linear KC.reₗ v
  rw [show (fun x => KC.reₗ (dye u τ x)) = u τ from funext fun _ => KC.ofK_re _] at e
  exact congrArg KC.ofK e.symm

theorem run [GenericTheory] {S : Screen f.road} (ok : Screen.OK f S) (sh : Shut f.c g) :
    Piece d m (S.run (dial f) g) :=
  ⟨Screen.run_wear d s.texture sh s.wear ok,s.texture.run d ok,s.le⟩

end Piece
end

/-!
# The station divider

The optical phase space is banded on a strip and supplied with
a fan catalog and a gateway (oscillatory layout). Divide modulo
one step of price gain, producing a new retained term and a generator
step.

Build this on the complexified space. The division step decomposes
into a keeper supported in the quieter region and a three-part
division:

* mean;
* axial primitive part;
* two screen outputs.

The screen actions vanish identically in the region where we use the
fan (so we need no control there on the effects of the station filters
on near-cancelling high axial frequencies).

Feed the resulting divider into the optical Newton contract.
-/

open ZoomCalc Geo Yard Screen

variable [Request] [Design] [Forecast] [Zoom]
variable (f : Gateway)

/-- Retention conditions for the ray analysis. -/
structure Kept (g : Color) : Prop where
  rest {z} : z ∈ ribbon f.c → ¬Here f.c (depth f.c z.1) → ∀ τ ζ, g (τ+ink ζ) z = g τ z
  center {z ℓ θ a} : Place f.c z → Here f.c (z.1 2) →
    f.road.Tickets ℓ → ℓ ≠ 0 → env f g ℓ θ (a,z) ≠ 0 →
    ℓ.Gliding ∧ looks f.c z = angular f.c

variable {f} {m n : ℕ} {d : Daylight f}

theorem env_zero (ℓ θ p) : env f 0 ℓ θ p = 0 := by
  rw [← sub_self (0:Color),env_sub,sub_self]

theorem env_wash (u g ℓ θ p) :
    env f (wash u * g) ℓ θ p = ↑(u (view f.c p.2)) * env f g ℓ θ p :=
  env_plain_mul (fun _ => _) g ℓ θ p

namespace Kept

variable {g h : Color}

theorem zero : Kept f 0 :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ e => (e (env_zero ..)).elim⟩

theorem add (s : Kept f g) (t : Kept f h) : Kept f (g+h) where
  rest hz l τ ζ := congrArg₂ (· + ·) (s.rest hz l τ ζ) (t.rest hz l τ ζ)
  center hz l tk ne := by
    contrapose
    intro b
    rw [env_add]
    rw [not_ne_iff.mp (mt (s.center hz l tk ne) b),
        not_ne_iff.mp (mt (t.center hz l tk ne) b),add_zero]

theorem flip (s : Kept f g) (d : Daylight f) : Kept f (flip g) where
  rest hz l τ ζ := congrArg _ (s.rest hz l τ ζ)
  center hz l tk ne e := by
    rw [Texture.env_flip d] at e
    obtain ⟨k,v⟩ := s.center hz l tk.neg (neg_ne_zero.mpr ne) (fun h => e (by rw [h,map_zero]))
    exact ⟨⟨by simpa using k.noD,by simpa using k.noE,by simpa using k.hasG⟩,v⟩

theorem wash (s : Kept f g) (u) : Kept f (wash u * g) where
  rest hz l τ ζ := congrArg (_ * ·) (s.rest hz l τ ζ)
  center hz l tk ne e := by
    rw [env_wash] at e
    exact s.center hz l tk ne (right_ne_zero_of_mul e)

theorem read (s : Kept f g) (d : Daylight f) : Kept f (dye (read g)) := by
  rw [Piece.dye_read]
  exact (s.add (s.flip d)).wash _

theorem axis {u} (s : Kept f (dye u)) (p : Pose f.c u)
    {z} (hz : z ∈ ribbon f.c) (l : ¬ Here f.c (depth f.c z.1)) :
    Plate.AxialAt (u 0) z := by
  intro ζ
  let a : Sky := Pi.single 1 ζ
  have e : still a = a := by ext i; fin_cases i <;> simp [still,a]
  have h := s.rest hz l 0 ζ
  rw [show 0 + ink ζ = act a 0 by simp [ink,act,e,a]] at h
  unfold dye at h
  rw [p.yaw 0 hz] at h
  have : u 0 (J.Eye.yaw a z) = u 0 z := by simpa using congrArg KC.re h
  simpa [J.Eye.yaw,a,Plate.shift] using this

end Kept

/-! ## Daylight division -/

namespace Daylight

variable (d : Daylight f) (u : Color)
local notation "c" => f.c
local notation "q" => dial f

/- We let Lean omit d in the tools depending on the gateway alone;
use explicit f. -/

section
variable (f)
abbrev band := wash (fun z => dawn c (depth c z.1))
abbrev light := band f * u
abbrev shade := u - light f u

abbrev fan := swivel q .stamp .average (light f u)
abbrev hold := swivel q .axial .average (fan f u)
abbrev sharp := light f u - fan f u
abbrev clear := light f u - hold f u

abbrev cone := wash (Coin.aperture.pay c)

abbrev flash := (catchLight f).run q (sharp f u)
abbrev target := cone f * clear f u - flash f u

/-- Retained. -/
def keep := shade f u + hold f u + flash f u

/-- Discarded (outside the cone). -/
def dim := clear f u - cone f * clear f u

theorem left : u - (keep f u + dim f u) = target f u := by
  unfold keep dim target clear shade
  abel
end

/-- Homological generator. -/
def strike :=
  swivel q .axial .primitive (bonus d.badge (fan f u)) +
    (advance f).run q (sharp f u)

theorem bonus_eq : bonus d.badge u = wash (royaltyRate d.badge) * u := by
  funext τ z; exact KC.smul_def ..

variable {u}
variable {z : Pt}

structure Handled (d : Daylight f) (n : ℕ) (u g : Color) : Prop where
  piece : Piece d n g
  pat : Pattern c q u g

namespace Handled

variable {d} {g h : Color}

theorem add (a : Handled d n u g) (b : Handled d n u h) : Handled d n u (g+h) :=
  ⟨a.piece.add b.piece,a.pat.add b.pat⟩

variable [IntegrationTheory] [ElemTheory] [FourierTheory]

theorem sub (a : Handled d n u g) (b : Handled d n u h) : Handled d n u (g-h) :=
  ⟨a.piece.sub b.piece,a.pat.sub b.pat⟩

theorem wash (a : Handled d n u g) {v} (s : Still c v)
    (e : ∀ z y, Copies c z y → v z = v y) :
    Handled d n u (wash v * g) :=
  ⟨a.piece.scale (Piece.wash s),a.pat.wash e⟩

theorem axial [GenericTheory] (a : Handled d n u g) (j) :
    Handled d n u (swivel q .axial j g) :=
  ⟨a.piece.axial _,a.pat.swivel _ _⟩

theorem screen [GenericTheory] [ArcTheory] [Silo.Warden.LowTheory] [TransferTheory]
    [FilterTheory] (a : Handled d n u g) (sh : Shut c g)
    {S : Screen f.road} (ok : OK f S) : Handled d n u (S.run q g) :=
  ⟨a.piece.run ok sh,a.pat.trans (S.pattern q g ok.copy)⟩

end Handled

theorem dark_light (hz : z ∈ ribbon c) (l : Dark c (depth c z.1)) (τ) :
    light f u τ z = 0 := by
  simp [light,band,wash,dawn_zero l (Strip.pos hz.1).ne']

theorem dark_fan (hz : z ∈ ribbon c) (l : Dark c (depth c z.1)) (τ) :
    fan f u τ z = 0 :=
  (Pattern.refl («c» :=c) |>.swivel _ _).nil (dark_light hz l) τ

theorem dark_hold (hz : z ∈ ribbon c) (l : Dark c (depth c z.1)) (τ) :
    hold f u τ z = 0 :=
  (Pattern.refl («c» :=c) |>.swivel _ _).nil (dark_fan hz l) τ

theorem shade_zero (hz : z ∈ ribbon c) (w : ¬ Calm c (depth c z.1)) (τ) :
    shade f u τ z = 0 := by
  simp [shade,light,band,wash,dawn_one (Strip.pos hz.1) w]

variable (s : Piece d n u)
include s

theorem shade_kept : Kept f (shade f u) where
  rest {z} hz _ τ ζ := by
    by_cases w : Calm c (depth c z.1)
    · simp only [shade,light,band,wash,Pi.sub_apply,Pi.mul_apply,s.wear.rest hz (.calm ζ w)]
    · rw [shade_zero hz w,shade_zero hz w]
  center {z ℓ θ a} hz l _ _ e :=
    (e ((env_congr
      (shade_zero (d.clock.ribbon_place hz)
        (by rw [d.clock.depth_view hz]; exact l.loud)) _ _).trans (env_zero ..))).elim

theorem direct : Handled d n u u := ⟨s,.refl⟩

variable [IntegrationTheory] [ElemTheory] [FourierTheory]

theorem light_hand : Handled d n u (light f u) :=
  (direct d s).wash (d.clock.still_profile (dawn_profile _))
    fun _ _ e => congrArg _ e.1

theorem shut : Shut c (sharp f u) := by
  rintro z hz (l|l) τ
  · exact sub_eq_zero.mpr (((light_hand d s).piece.wear.flat ⟨hz,l⟩).average.symm)
  · exact sub_eq_zero.mpr ((dark_light hz l τ).trans (dark_fan hz l τ).symm)

variable [GenericTheory]

theorem fan_hand : Handled d n u (fan f u) :=
  let a := light_hand d s
  ⟨a.piece.stamp,a.pat.swivel _ _⟩

theorem hold_hand : Handled d n u (hold f u) := (d.fan_hand s).axial _
theorem sharp_hand : Handled d n u (sharp f u) := (d.light_hand s).sub (d.fan_hand s)
theorem clear_hand : Handled d n u (clear f u) := (d.light_hand s).sub (d.hold_hand s)

variable {ℓ : f.register.Label}

open Classical
local notation "E[" u "]" => env f u

set_option backward.isDefEq.respectTransparency.types false in
theorem fan_env (hz : Place c z) (ℓ θ a) :
    E[fan f u] ℓ θ (a,z) = if f.road.hash ℓ = 0 then E[light f u] ℓ θ (a,z) else 0 := by
  unfold fan
  rw [(d.light_hand s).piece.texture.env_swivel d hz]
  simp [DialOp.tone,Axis.read,Road.pairFreq]

set_option backward.isDefEq.respectTransparency.types false in
theorem hold_env (hz : Place c z) (tk : f.road.Tickets ℓ) (θ a) :
    E[hold f u] ℓ θ (a,z) = if ℓ = 0 then E[light f u] ℓ θ (a,z) else 0 := by
  unfold hold
  rw [(d.fan_hand s).piece.texture.env_swivel d hz,d.fan_env s hz]
  have k : f.road.freq ℓ = 0 ∧ f.road.hash ℓ = 0 ↔ ℓ = 0 :=
    ⟨fun ⟨a,b⟩ => d.won.keyed.inj tk (.zero _) (by rw [d.won.keyed.pair_zero]; exact Prod.ext a b),
      by rintro rfl; exact Prod.mk.inj d.won.keyed.pair_zero⟩
  simp only [DialOp.tone,Axis.read,Road.pairFreq,ite_mul,one_mul,zero_mul,←ite_and]
  split
  · next e => rw [ite_eq_left (k.mp e)]
  · next e => rw [ite_eq_right (k.not.mp e)]

theorem hold_kept : Kept f (hold f u) where
  rest hz _ τ ζ := (d.fan_hand s).piece.wear.hold d.v hz _ _
  center hz _ tk ne e := (e (by rw [d.hold_env s hz tk,ite_eq_right ne])).elim

variable [ArcTheory] [Silo.Warden.LowTheory] [TransferTheory] [FilterTheory]
  [StaffTheory] [OrthoTheory] [Locate]

theorem flash_hand : Handled d n u (flash f u) :=
  (d.sharp_hand s).screen (d.shut s) d.catch_ok

theorem cone_hand : Handled d n u (cone f * clear f u) :=
  (d.clear_hand s).wash (d.clock.still_coin rfl) (fun _ _ e => e.2 _)

theorem keep_hand : Handled d n u (keep f u) :=
  (((d.direct s).sub (d.light_hand s)).add (d.hold_hand s)).add (d.flash_hand s)

theorem dim_hand : Handled d n u (dim f u) :=
  (d.clear_hand s).sub (d.cone_hand s)

theorem bonus_hand : Handled d n u (bonus d.badge (fan f u)) := by
  rw [d.bonus_eq]
  exact (d.fan_hand s).wash d.clock.still_rate fun _ _ e => congrArg (_ * ·) (e.2 _)

theorem strike_hand : Handled d n u (d.strike u) :=
  ((d.bonus_hand s).axial _).add ((d.sharp_hand s).screen (d.shut s) d.advance_ok)

theorem target_hand : Handled d n u (target f u) :=
  (d.cone_hand s).sub (d.flash_hand s)

variable (hz : Place f.c z) (tk : f.road.Tickets ℓ)
include hz tk

omit [ArcTheory] [Silo.Warden.LowTheory] [TransferTheory] [FilterTheory]
  [StaffTheory] [OrthoTheory] [Locate] in
theorem flash_env (θ a) :
    E[flash f u] ℓ θ (a,z) =
      if f.road.hash ℓ = 0 then 0
      else ↑(bandpass f ℓ (view c z)) * E[light f u] ℓ θ (a,z) := by
  rw [flash,(d.sharp_hand s).piece.texture.env_run d hz tk,
    sharp,env_sub,d.fan_env s hz]
  split
  · rw [sub_self,mul_zero]
  · rw [sub_zero]; rfl

theorem flash_on {θ a} (e : E[flash f u] ℓ θ (a,z) ≠ 0) :
    ℓ.Gliding ∧ looks c z = angular c ∧ Here c (z.1 2) := by
  have t := (d.flash_hand s).piece.texture.active d hz tk e
  rw [d.flash_env s hz tk] at e
  split at e
  · contradiction
  rename_i b
  have ne : ℓ ≠ 0 := by
    rintro rfl
    exact b (congrArg Prod.snd d.won.keyed.pair_zero)
  obtain ⟨g,l⟩ := d.band_window hz ne (fun h => e (by simp [h]))
  exact ⟨g,l,(d.gl_core t g).here⟩

omit hz tk

omit [GenericTheory] in
theorem flash_shut : Shut c (flash f u) :=
  fun _ hx l => ((catchLight f).pattern _ _ d.catch_ok.copy).nil (d.shut s _ hx l)

theorem flash_dark (hx : z ∈ ribbon c) (l : ¬Here c (depth c z.1)) (τ) :
    flash f u τ z = 0 := by
  rcases d.clock.tri hx with ⟨y,hy,rfl⟩ | t
  · rw [d.clock.depth_view hy] at l
    obtain ⟨θ,a⟩ := τ
    rw [(d.flash_hand s).piece.texture.expand d hy]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [not_ne_iff.mp (fun e => l (d.flash_on s hy ((d.won.chamber _).tickets hi) e).2.2),mul_zero]
  · exact d.flash_shut s _ hx t _

theorem flash_kept : Kept f (flash f u) :=
  ⟨fun hz l _ _ => (d.flash_dark s hz l _).trans (d.flash_dark s hz l _).symm,
   fun hz _ tk _ e => let ⟨k,l,_⟩ := d.flash_on s hz tk e; ⟨k,l⟩⟩

theorem keep_kept : Kept f (keep f u) :=
  ((d.shade_kept s).add (d.hold_kept s)).add (d.flash_kept s)

section
omit [GenericTheory]
theorem strike_quiet (hx : z ∈ ribbon c) (l : East c (depth c z.1) ∨ Dark c (depth c z.1)) (τ) :
    strike d u τ z = swivel q .axial .primitive (bonus d.badge (fan f u)) τ z :=
  add_eq_left.mpr (((advance f).pattern _ _ d.advance_ok.copy).nil (d.shut s _ hx l) τ)

theorem strike_dark (hx : z ∈ ribbon c) (l : Dark c (depth c z.1)) (τ) :
    strike d u τ z = 0 := by
  rw [d.strike_quiet s hx (.inr l)]
  exact (Pattern.refl («c» := c) |>.swivel _ _).nil
    (fun _ => by rw [bonus,dark_fan hx l,smul_zero]) τ

theorem target_dark (hx : z ∈ ribbon c) (l : Dark c (depth c z.1)) (τ) :
    target f u τ z = 0 :=
  sub_eq_zero.mpr (by
    rw [d.flash_shut s _ hx (.inr l)]
    exact mul_eq_zero_of_right _
      (sub_eq_zero.mpr ((dark_light hx l τ).trans (dark_hold hx l τ).symm)))

omit [IntegrationTheory] [ElemTheory] [FourierTheory] [Silo.Warden.LowTheory]
  [TransferTheory] [FilterTheory] [OrthoTheory] [Locate]
include d
omit s in
theorem aperture (hx : z ∈ ribbon c) :
    Coin.aperture.pay c z = stop z.1 z.2 :=
  d.clock.pay_aperture (d.clock.turf hx.1)

omit s in
theorem dim_off : Off c (read (dim f u)) :=
  fun _ _ hx e => by simp [dim,read,cone,wash,d.aperture hx,e]

end

/-! ## Envelope earnings -/

section
include hz tk
local notation "I" => KC.I

theorem strike_env (θ a) :
    E[d.strike u] ℓ θ (a,z) =
      -I * ↑(if f.road.hash ℓ = 0 then d.inherited ℓ (view c z)
        else glass f ℓ (view c z)) * E[light f u] ℓ θ (a,z) := by
  rw [strike,env_add,
    (d.bonus_hand s).piece.texture.env_swivel d hz,
    (d.sharp_hand s).piece.texture.env_run d hz tk,
    bonus_eq,env_wash,sharp,env_sub,d.fan_env s hz]
  simp only [DialOp.tone,Axis.read,Road.pairFreq,advance]
  split
  · simp [inherited,mul_inv_rev]
    rw [show I⁻¹ = -I from inv_eq_of_mul_eq_one_right (by simp [KC.I_mul_I])]
    ring
  · simp

omit tk
variable [MeridianTheory]
local notation "ap" => stop (Prod.fst (view f.c z)) (Prod.snd (view f.c z))

theorem receipt (θ) {a}
    (t : f.road.Plays f.c.wall (booth f a z) ℓ) :
    ∃ b k : K, Pays f a z ℓ b k ∧
      E[d.strike u] ℓ θ (a,z) = -I * ↑k * E[clear f u] ℓ θ (a,z) ∧
      E[target f u] ℓ θ (a,z) = ↑(ap - b) * E[clear f u] ℓ θ (a,z) := by
  have r := t.toAllowed
  rw [d.strike_env s hz r,target,env_sub _ (flash f u),cone,
    env_wash _ (clear f u),d.flash_env s hz r,
    d.aperture (d.clock.ribbon_place hz),clear,env_sub,d.hold_env s hz r]
  by_cases ne : ℓ = 0
  · subst ℓ
    obtain ⟨f0,h0⟩ := Prod.mk.inj d.won.keyed.pair_zero
    refine ⟨ap,0,⟨Price.zero, by simp⟩,?_⟩
    simp [h0,inherited,f0]
  rw [ite_eq_right ne,sub_zero]
  split
  · rename_i e
    exact ⟨0,_,d.external hz t e ne,rfl,by rw [sub_zero,sub_zero]⟩
  · exact ⟨_,_,d.fallback hz t ne,rfl,by rw [KC.ofK_sub,sub_mul]⟩

end

variable {r : ℝ} (p : Profit f.c r u)
include p

section
omit [ArcTheory] [Silo.Warden.LowTheory] [TransferTheory] [FilterTheory] [StaffTheory]
  [OrthoTheory] [Locate]

omit s [FourierTheory] [IntegrationTheory] [GenericTheory] in
theorem light_profit : Profit c r (light f u) :=
  p.wash fun _ _ => (dawn_profile _).price _

theorem fan_profit : Profit c r (fan f u) :=
  (light_profit p).swivel (d.light_hand s).piece.wear q _ _

theorem hold_profit : Profit c r (hold f u) :=
  (d.fan_profit s p).swivel (d.fan_hand s).piece.wear q _ _

theorem clear_profit : Profit c r (clear f u) :=
  (light_profit p).sub (d.hold_profit s p)

end

omit [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory] [OrthoTheory] [Locate] in
theorem dim_profit : Profit c r (dim f u) :=
  let v := d.clear_profit s p
  v.sub (v.wash fun _ hx => d.aperture hx ▸ stop_price _ _)

theorem flash_profit : Profit c r (flash f u) := by
  rintro ⟨θ,a⟩ y hy
  rcases d.clock.tri hy with ⟨z,k,rfl⟩ | t
  · refine (d.flash_hand s).piece.texture.price d k fun ℓ t => ?_
    rw [d.flash_env s k t.toAllowed]
    split
    · exact Price.zero
    refine ((d.band_price k).ofK.mul ?_).mono (zero_add _).symm.le
    exact (d.light_hand s).piece.texture.env_price k (fun _ => light_profit p _ _ hy) _ _ _
  · rw [d.flash_shut s _ hy t]
    exact Price.zero

theorem keep_profit : Profit c r (keep f u) :=
  ((p.sub (light_profit p)).add (d.hold_profit s p)).add (d.flash_profit s p)

theorem fan_strike_profit : Profit c r
    (swivel q .axial .primitive (bonus d.badge (fan f u))) := by
  refine Profit.swivel ?_ (d.bonus_hand s).piece.wear _ _ _
  rw [bonus_eq]
  exact (d.fan_profit s p).wash fun _ hx =>
    (d.clock.royalty hx).mono (by price [clock_ranks c])

section
variable [MeridianTheory]
local notation "cost" => 0.69 * coreFee f.c + r

omit s p [MeridianTheory] [ArcTheory] [ElemTheory] [TransferTheory]
  [FilterTheory] [Silo.Warden.LowTheory] [StaffTheory] [OrthoTheory] [Locate]
  [IntegrationTheory] [FourierTheory] [GenericTheory] in
theorem cost_eq (d : Daylight f) (hz : Place c z) :
    risk c (depth c (view c z).1) = 0.69 * coreFee c := by
  rw [d.clock.depth_view hz,risk,ite_eq_right hz.watch.west]

theorem station_wage (hz : Place c z) (θ) {a} (t : f.road.Plays f.c.wall (booth f a z) ℓ) :
    Price (cost + invoice c z) (E[d.strike u] ℓ θ (a,z)) ∧
    Price (cost + raise c)
      (E[target f u] ℓ θ (a,z) - KC.I * ↑(speed f a z ℓ) * E[d.strike u] ℓ θ (a,z)) := by
  obtain ⟨b,k,g,h,i⟩ := d.receipt s hz θ t
  have v : Price (cost) (E[clear f u] ℓ θ (a,z)) :=
    d.cost_eq hz ▸ (d.clear_hand s).piece.texture.env_price hz
      (fun _ => d.clear_profit s p _ _ (d.clock.ribbon_place hz)) _ _ _

  rw [h,i]
  constructor
  · exact (((Price.I.neg).mul g.gain.ofK).mul v).mono (by linarith only)
  · rw [←mul_assoc (KC.I * _),←sub_mul,mul_mul_mul_comm, mul_neg,KC.I_mul_I,neg_neg,one_mul,
      mul_comm _ (k:KC),←KC.ofK_mul, ←KC.ofK_sub]
    exact (g.leads.ofK.mul v).mono (by linarith only)

theorem strike_profit : Profit c r (d.strike u) := by
  rintro ⟨θ,a⟩ z hz
  rcases d.clock.tri hz with ⟨z,k,rfl⟩ | t
  · rw [d.cost_eq k]
    exact (d.strike_hand s).piece.texture.price d k fun _ t =>
      (d.station_wage s p k _ t).1.mono (le_add_of_nonneg_right invoice_nonneg)
  · rw [d.strike_quiet s hz t]
    exact d.fan_strike_profit s p _ _ hz

theorem station_gain (hz : Place c z) (θ a) :
    Price (cost + raise c)
      (target f u (θ,a) (view c z) - swish c (d.strike u) (θ,a) (view c z)) :=
  (d.strike_hand s).piece.texture.commute d hz (d.target_hand s).piece.texture
    (d.strike_hand s).piece.wear (fun _ k _ t => (d.station_wage s p k _ t).1)
    (fun _ t => (d.station_wage s p hz _ t).2)

end

theorem fan_gain (hz : z ∈ Hot c) (τ) :
    Price (risk c (depth c z.1) + r + raise c)
      (target f u τ z - swish c (d.strike u) τ z) := by
  have hi := (d.bonus_hand s).piece.wear.leaps d.clock q hz
    ((d.fan_profit s p).fan d.clock hz.1) τ
  have k :
      swish c (d.strike u) τ z =
      swish c (swivel q .axial .primitive (bonus d.badge (fan f u))) τ z :=
    difZ_congr (Filter.eventuallyEq_of_mem (mem_nhdsZ.mpr (.disc (fee c z) z))
      (fun _ hy => d.strike_quiet s (d.clock.hot hz hy).1 (.inl (d.clock.hot hz hy).2) τ)) _
  have b : light f u τ z = fan f u τ z :=
    sub_eq_zero.mp (d.shut s z hz.1 (.inl hz.2) τ)
  rw [target,Pi.sub_apply,Pi.sub_apply,d.flash_shut s z hz.1 (.inl hz.2),
    sub_zero,Pi.mul_apply,Pi.mul_apply,cone,wash,d.aperture hz.1,
    clear,Pi.sub_apply,Pi.sub_apply,b,k]
  rw [← KC.smul_def]
  exact hi.sub_symm

theorem remainder [MeridianTheory] :
    Profit c (r + raise c) (u - (keep f u + dim f u + swish c (d.strike u))) := by
  rw [sub_add_eq_sub_sub,left]
  rintro ⟨θ,a⟩ z hz
  rw [←add_assoc]
  rcases d.clock.tri hz with ⟨y,k,rfl⟩ | l | l
  · rw [d.cost_eq k]
    exact d.station_gain s p k θ a
  · exact d.fan_gain s p ⟨hz,l⟩ _
  · rw [Pi.sub_apply,Pi.sub_apply,d.target_dark s hz l,
      swish,difZ_congr _,difZ_const 0, sub_self]
    · exact Price.zero
    · exact Filter.eventuallyEq_of_mem (mem_nhdsZ.mpr (.disc (baud c) z))
        (fun _ hy => d.strike_dark s (d.clock.disc_ribbon hz hy)
          ((d.clock.step_baud' hz hy).dark l) _)

end Daylight

/-! ## The station stock -/

namespace Daylight

variable (d : Daylight f)

abbrev unitCount (c : Chance) (n : ℕ) := n * c.m.v 241.39

def box : Box where
  has n u := Piece d (unitCount f.c n) (dye u)
  retains u := Kept f (dye u)

theorem bill {c : Chance} (le : n ≤ quota c) : unitCount c n ≤ limit c :=
  (Nat.mul_le_mul_right _ le).trans (by ezprice [])

variable {d} {u v : Film}

omit [Request] [Design] [Forecast] in
theorem dye_add : dye (u+v) = dye u + dye v := by funext τ z; simp [dye]

omit [Request] [Design] [Forecast] in
theorem dye_mul : dye (u*v) = dye u * dye v := by funext τ z; simp [dye]

theorem worn (s : d.box.has n u) : Wear d.badge (unitCount f.c n) (dye u) :=
  Piece.wear s

theorem lifts (s : d.box.has n u) (τ) : LiftsOn (u τ) (ribbon f.c) :=
  ((worn s).lifts.comp ((LiftsOn.const τ).pair .id) (fun _ hz => ⟨trivial,hz⟩)).re.congr
    (fun _ _ => KC.ofK_re _)

theorem hol (s : d.box.has n u) (τ) {z} (hz : z ∈ ribbon f.c) :
    Hol (u τ) (disc (baud f.c) z) :=
  (((worn s).wide hz τ).linear KC.reₗ).congr (fun _ _ => KC.ofK_re _)

theorem cyclic (s : d.box.has n u) : Cyclic f.c u := by
  intro a ha τ z hz
  rw [show act a τ = τ + (0, still a) by ext <;> simp [act,add_comm]]
  simpa [dye] using congrArg KC.re ((worn s).rest hz (.cyclic ha) τ)

variable [FourierTheory]

theorem wash (d : Daylight f) {q} (w : Still f.c q) : d.box.has 0 (fun _ => q) := by
  change Piece _ _ _
  rw [unitCount,zero_mul]
  exact Piece.wash w

variable (d)
variable [ArcTheory] [ElemTheory] [FilterTheory] [TransferTheory] [IntegrationTheory]
  [Silo.Warden.LowTheory]

theorem casts : Casts f.c d.box where
  hol _ s τ _ := hol s τ
  const x := d.wash ⟨.const x,fun _ => .const _,fun _ => .const _,fun _ => .const _⟩
  add _ s t := by
    change Piece _ _ _
    rw [dye_add]
    exact Piece.add s t
  mono le cap s := Piece.mono s (Nat.mul_le_mul_right _ le) (bill cap)
  mul cap s t := by
    change Piece _ _ _
    have b := bill cap
    rw [unitCount,add_mul] at b ⊢
    rw [dye_mul]
    exact Piece.mul s t b
  dif _ s := Piece.dye_diff s
  congr _ s e := Piece.congr s (fun _ _ hz => congrArg KC.ofK (e _ _ hz))
  paper := d.wash (d.clock.still_profile (splice_profile _))
  pilot := d.wash d.clock.still_pilot

  keeps_zero := by
    change Kept _ _
    rw [show dye 0 = 0 by funext τ z; simp [dye]]
    exact .zero
  keeps_add s t := by
    change Kept _ _
    rw [dye_add]
    exact Kept.add s t
  lifts _ s := lifts s
  cyclic _ s := cyclic s
  shadow s p _ := Kept.axis s p

variable [StaffTheory] [OrthoTheory] [Locate] [GenericTheory] [MeridianTheory]

theorem divider : Divide f.c d.box := by
  intro n t u _ v tip
  have s : Piece d _ (dye u) := v.has
  have p := Profit.dye v.bid
  have k := d.keep_hand s
  have l := d.dim_hand s
  have w := d.strike_hand s
  exact ⟨_,_,_,
    ⟨k.piece.read,k.pat.pose d.clock v.pose,(d.keep_profit s p).read⟩,
    ⟨l.piece.read,l.pat.pose d.clock v.pose,(d.dim_profit s p).read⟩,
    ⟨w.piece.read,w.pat.pose d.clock v.pose,(d.strike_profit s p).read⟩,
    k.pat.tip tip,l.pat.tip tip,w.pat.tip tip,
    (d.keep_kept s).read d,
    d.dim_off,fun _ _ hz e => by rw [read,d.strike_dark s hz e,KC.zero_re],
    read_profit w.piece.wear (d.remainder s p)⟩

variable [Newton]

theorem solves (x : Asset f.c d.box 1 (seedBonus f.c) u)
    (y : Asset f.c d.box 1 (seedBonus f.c) v) :
    Solved f.c d.box u v :=
  Newton.solve d.clock d.casts.toBasket d.divider x y

end Daylight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
