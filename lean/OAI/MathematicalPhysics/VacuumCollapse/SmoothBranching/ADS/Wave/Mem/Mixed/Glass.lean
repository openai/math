module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed.Drawer

/-!
# Tester calculus in the mixed rows (ADS hcell)

* Identify pure sources and price their interactions against
  two localized mixed waves.
* Glass: view a mixed wave locally in longitude; `Lobe` tester.
* Upgrade weak estimates (using lobes) to strong.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc Pack Hunt
open scoped Matrix ComplexConjugate

/-!
## Sources against mixed rows

Reflecting proof, ADS hcell.

* Pure waves as sources. Carrier delays at base mass, harmonic
  waves (even if nonzero) have negligible mass.
* `Pinch.skip`, `Pinch.hit`: interaction estimate having the
  two mixed slots localized, the other two full pure words.
  The latter can include satellite-charged words; the statements
  do not include the occupation factors.
* `angular_estimate`: ready to integrate one of the mixed slots.
-/

section

variable [Request] [Design] [Block] [Loom] [Through]

open Stitch

namespace Desk
variable (D : Desk)

/-- The prediction without occupation factor. -/
def slipTab (k : Fabric) (w : Word) (e : Bool) (φ : K) (v : Word) : K :=
  ∑ i : Clr, if Stem.car i = v then D.tab k w e i φ else 0

variable {w v : Word} {e : Bool} {i : Clr}

theorem slipTab_harm (hv : Harm v) (k w e φ) : D.slipTab k w e φ v = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right (hv i)

omit [Through] in
theorem car_inj : Function.Injective Stem.car := by
  intro i j h
  by_contra ne
  simpa [Stem.car,ne] using congrFun h i

theorem slipTab_car (i k w e φ) : D.slipTab k w e φ (Stem.car i) = D.tab k w e i φ := by
  simp [slipTab,car_inj.eq_iff]

/-- Positive pure word. -/
structure Lit (v : Word) : Prop where
  pos : D.C.Positive v
  pure : D.C.Pure v

theorem lit_of (hv : D.lamp.X v ≠ 0) : D.Lit v :=
  ⟨D.ready.fits.X.shot hv, D.view.pure hv⟩

theorem slipTab_ne {k φ} (hne : D.slipTab k w e φ v ≠ 0) :
    D.lamp.X v ≠ 0 := by
  by_cases h : Harm v
  · exact (hne (D.slipTab_harm h ..)).elim
  unfold Harm at h; push Not at h
  obtain ⟨i,rfl⟩ := h
  rw [slipTab_car] at hne
  have ai : D.Active i := not_not.mp (fun ni => hne (D.tab_zero ni ..))
  have h := (D.ready.mass ai).ne_zero
  intro g
  apply h
  rw [waveMass,Stem.wave,g,kip2_zero_left]; simp

/-- Representation as a streamer (both helicities). -/
structure Source (v : Word) (S : Streamer) : Prop where
  lit : D.Lit v
  packet : D.lamp.X v = S.packet D.ell
  ruler : ∃ i, D.Active i ∧ S.L = D.line i
  freq (ψ) : S.f ψ = (D.pin v false ψ).f
  tune : TunedPair (D.C.row false v) (D.v.ew v) D.r (D.v.ew v) D.ell S.L S.g
  web (j) : CutWeb (D.v.ew v) D.r (D.v.ew v) (S.u j)
  price : Price 0 S.u

namespace Source

variable {D} {S : Streamer} (s : D.Source v S)
include s

theorem valid : S.L.Valid := (s.tune 0).valid

theorem gap (j φ) : Price (D.r-4*D.A) (S.f φ - (S.leaf j).f φ) := by
  have hb := s.valid.radius.ne_zero
  have c := (s.tune j).closeF φ
  rw [s.freq]
  change Price _ (D.ell^2 * _ - S.g j φ / S.L.β)
  have eq (x : K) : D.ell^2*x - S.g j φ / S.L.β =
      -(D.ell^2/S.L.β) * (S.g j φ/D.ell^2 - S.L.β*x) := by
    have := D.ell_pay.ne_zero
    field_simp
    ring
  rw [eq]
  zprice [D.ell_pay,s.valid.radius,c,D.ew v,D.funds.2.2.1,D.apos]

theorem freq_leaf {m} (hm : 4*D.A ≤ m) (j φ) : Freq m ((S.leaf j).f φ) := by
  have g := s.gap j φ
  rw [s.freq] at g
  have p := D.pin_mild s.lit.pos false φ le_rfl
  exact Freq.mono ⟨by kgrow [g,p.freq.pos,p.freq.low,D.budget],
    by zprice [g,p.freq.price,D.budget], by zprice [g,p.freq.low,D.budget]⟩ hm

theorem easy {m} (hm : 4*D.A ≤ m) : S.Easy D.r m D.ell := by
  refine ⟨?_,fun j φ => (s.gap j φ).mono (by price [hm])⟩
  intro j
  have t := s.tune j
  have b := D.ew v
  have a := D.funds.2.2.1
  exact ⟨⟨⟨t.valid,t.ribbon.mono (by price [a,b,hm]),t.wind,
           fun φ => show Price _ (difZ (S.g j) φ 1) by zprice [t.lip φ,D.ell_pay,a,b,hm],
           s.freq_leaf hm j⟩,
          (s.web j).mono (by price [a,b,hm]) (by price [a,b,hm]) (by price [a,b,hm])⟩,
         (s.price j).mono (by price [hm,D.apos])⟩

theorem frame : S.L.frm = D.frm := (s.tune 0).frame

theorem gap_pin [Echo.Rays.RowSeparation] (h : D.Speck w e) (φ) :
    Low 0 ((D.pin w e φ).f - S.f φ) := by
  rw [s.freq]
  have ne : w ≠ v := fun eq => h.mix (eq ▸ s.lit.pure)
  exact D.freq_gap h.pos.1 s.lit.pos.1 ne h.ext (Bool.false_le _) _

theorem apart (h : D.Speck w e) (φ) {m} (hm : 4*D.A ≤ m) :
    Apart m (D.pin w e φ).L S.L := by
  obtain ⟨i,hi,he⟩ := s.ruler
  rw [he]; exact Low.mono (h.apart hi _) hm

theorem span (h : D.Speck w e) (φ) {m} (hm : 4*D.A ≤ m) :
    Low m ((D.pin w e φ).L.shapeBowl.span S.L.shapeBowl) := by
  obtain ⟨i,hi,he⟩ := s.ruler
  rw [he]; exact Low.mono (h.span hi _).2 hm

theorem out [Echo.Rays.RowSeparation] {v' w' e' S'} (s' : D.Source v' S')
    (h : D.Speck w e) (h' : D.Speck w' e') (φ ψ) {m} (hm : 4*D.A ≤ m) :
    Outlying m (D.pin w e φ) (D.pin w' e' ψ) S S' := by
  have mp : 0 ≤ m := by price [D.apos,hm]
  refine ⟨⟨s.apart h _ hm,s.apart h' _ hm,s'.apart h _ hm,s'.apart h' _ hm,?_,
    s'.frame.symm,s'.frame.symm,s.frame.trans s'.frame.symm⟩,
    (s.gap_pin h φ).mono mp,(s'.gap_pin h φ).mono mp,
    (s.gap_pin h' ψ).mono mp,(s'.gap_pin h' ψ).mono mp⟩
  obtain ⟨i,hi,he⟩ := s.ruler
  obtain ⟨j,hj,hf⟩ := s'.ruler
  rw [he,hf]
  exact (D.line_split hi hj).imp_right (fun g => Low.mono g mp)

end Source

/-- Supply includes replacement by the base prediction. -/
structure Supply (v : Word) (S : Streamer) : Prop extends D.Source v S where
  lag {w : Word} {e : Bool} : D.Speck w e → ∀ (k : Fabric) φ, Price (D.A * c 18)
    (k.delay D.ell (D.pin w e φ).L S.L S.mass φ - D.slipTab k w e φ v)

namespace Source
variable [Mill] {D} {S : Streamer} (s : D.Source v S)
include s

theorem lag (h : D.Speck w e) {m : K → K} (lm : Lifts m) (mp : Price 0 m)
    (gap : Price (D.A*c 18) (S.mass-m)) (k : Fabric) (φ) :
    Price (D.A*c 18)
      (k.delay D.ell (D.pin w e φ).L S.L S.mass φ - Desk.lag k (D.pin w e φ).L S.L m φ) := by
  have sm : Price 0 S.mass := by
    rw [← sub_add_cancel S.mass m]
    exact (gap.mono (by price [D.apos])).add mp
  have y := s.easy le_rfl
  have free : Free (D.pin w e φ).L S.L :=
    ⟨D.pin_valid h.pos.1 _ φ,s.valid,s.span h φ (by price [D.budget])⟩
  rw [← sub_add_sub_cancel _ (Desk.lag k (D.pin w e φ).L S.L S.mass φ)]
  exact ((free.approx (mass_lifts y) (mass_per y) sm ..).mono (by price [D.budget])).add
    (Chute.rush_sub (mass_lifts y) lm gap ..)

theorem supply_harm (hv : Harm v) (small : Price (D.A*c 18) S.u) : D.Supply v S := by
  have sm : Price (D.A*c 18) S.mass := by
    intro ψ
    apply Price.sum
    intro j _
    have f := s.freq_leaf le_rfl j ψ
    have b := ((s.easy le_rfl).leaf j).web.band ψ
    have p := b.price_knorm2 (small j ψ)
    have n : Nat.card (Cart.Index Y) = 2 := by
      change Nat.card ((i : Fin 2) × Unit) = 2
      simp
    rw [n] at p
    have i := b.softZ.integrableZ
    exact (f.price.mul (i.price_kip2 i p p).re).mono (by price [D.apos])
  refine ⟨s, fun {w e} h k φ => ?_⟩
  rw [D.slipTab_harm hv]
  simpa only [Desk.lag,rush,Pi.zero_apply,mul_zero,integralZ_zero] using
    s.lag h (m := 0) (.const _) .zero (by rwa [sub_zero]) k φ

end Source

/-! ### Carriers -/

def lead (i : Clr) : Streamer :=
  ⟨D.line i,D.g D.x i,D.amp D.x i,fun φ => (D.pin (Stem.car i) false φ).f⟩

theorem lead_source (hi : D.Active i) (hv : D.Lit (Stem.car i)) :
    D.Source (Stem.car i) (D.lead i) := by
  refine ⟨hv,D.view.waves_car i,⟨i,hi,rfl⟩,fun _ => rfl,?_,?_,D.view.price_amp i⟩
  · rw [← D.roof_eq]
    have t : TunedPair _ (D.v.pc i) _ _ _ _ _ := D.window.tuned hi
    rw [D.pc_eq] at t
    exact t
  · intro j
    have t : CutWeb (D.v.pc i) _ _ _ := D.view.amp i j
    rw [D.pc_eq] at t; exact t

theorem lead_mass [Mill] [QuadTheory] (hi : D.Active i) (φ) :
    (D.lead i).mass φ = ∑ j, D.x.m i j φ := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have p := (D.view.shape.u i).web j
  have v := (p.band φ).softZ
  have f := (D.view.freq hi j φ).1
  have b : D.β i ≠ 0 := (D.valid_line hi).radius.ne_zero
  have n : ((D.bowl D.x i j).D φ)⁻¹ ≠ 0 :=
    inv_ne_zero (K.sqrt_pos.mpr (mul_pos (abs_pos.mpr b) f)).ne'
  have naked : kip2 (D.naked D.x i j φ) (D.naked D.x i j φ) =
      (D.x.f i j φ)⁻¹ • (1 : KC) := by
    rw [Menu.naked,Bowl.phys,kip2_real_left,kip2_real_right,kip2_qDil v v n,
      D.view.unit hi,smul_smul,← mul_inv,← sq]
    rw [show ((D.bowl D.x i j).f φ) = D.x.f i j φ from rfl, K.sq_sqrt f.le]
  change (D.β i * D.x.f i j φ / D.β i) *
      (kip2 (D.amp D.x i j φ) (D.amp D.x i j φ)).re = _
  rw [mul_div_cancel_left₀ _ b,Seat.amp,kip2_real_left,kip2_real_right,kip2_smul_left,
    kip2_smul_right,naked,smul_smul, ← sq,K.sq_sqrt (D.view.mass hi j φ).1.le, ← mul_assoc]
  rw [mul_comm _ (D.tint _ _ _ _),KC.mul_conj,← KC.sq_abs,D.view.hue hi,
      one_pow,KC.ofK_one,one_mul,KC.smul_re,KC.smul_re,KC.one_re,mul_one,
      mul_left_comm,mul_inv_cancel₀ f.ne',mul_one]

theorem lead_supply [Mill] [QuadTheory] (hi : D.Active i) (hv : D.Lit (Stem.car i)) :
    D.Supply (Stem.car i) (D.lead i) := by
  have s := D.lead_source hi hv
  refine ⟨s,fun h k φ => ?_⟩
  rw [D.slipTab_car]
  refine s.lag h (D.weigh_ribbon i).lifts (D.weigh_price i) (fun ψ => ?_) k φ
  rw [Pi.sub_apply,D.lead_mass hi, Fin.sum_univ_two,weigh,add_sub_add_comm]
  change Price _ ((_ + D.z.m i 0 ψ - _)+(_ + D.z.m i 1 ψ - _))
  rw [add_sub_cancel_left, add_sub_cancel_left]
  exact (D.z_pay.1 i 0 ψ).add (D.z_pay.1 i 1 ψ)

/-! ### Harmonics -/

def antenna (v : Word) : Streamer :=
  ⟨D.lineH v,D.gH D.x v,D.ampH D.x v,fun φ => (D.pin v false φ).f⟩

theorem antenna_line (h : D.Lit v) :
    ∃ i, D.Active i ∧ D.lineH v = D.line i := by
  obtain ⟨i,u⟩ := h.pos.1.2
  refine ⟨i,u.2.1,?_⟩
  have li j hj := D.line_eq u.2.1 (h.pure i j u.1 hj)
  unfold Menu.lineH Menu.line
  congr 1
  · exact Canopy.avg_eq _ _ u.ne_zero (fun j hj => congrArg Line.τ (li j hj).symm)
  · exact Canopy.avg_eq _ _ u.ne_zero (fun j hj => congrArg Line.β (li j hj).symm)

theorem antenna_supply [Mill] (h : D.Lit v) (hv : Harm v) :
    D.Supply v (D.antenna v) := by
  have small : Price (D.A*c 18) (D.x.harm v) := by
    change Price _ (D.base.harm v + D.z.harm v)
    rw [D.sound.harm,Pi.zero_apply,zero_add]
    exact D.z_pay.2.2.2.2.2.2 v
  have p := D.view.price_ampH v small
  refine Source.supply_harm ⟨h,D.view.waves_harm hv,
    D.antenna_line h,fun _ => rfl,?_,?_,p.mono (by price [D.apos])⟩ hv p
  · rw [← D.roof_eq]
    have t : TunedPair _ (D.v.pw v) _ _ _ _ _ :=
      D.window.tunedH ((D.board_iff _).mp h.pos) h.pure
    rw [D.pw_eq] at t; exact t
  · intro j
    have t : CutWeb (D.v.pw v) _ _ _ := D.view.ampH v j
    rw [D.pw_eq] at t; exact t

theorem supply [Mill] [QuadTheory] (hv : D.lamp.X v ≠ 0) : ∃ S, D.Supply v S := by
  have h := D.lit_of hv
  by_cases g : Harm v
  · exact ⟨_, D.antenna_supply h g⟩
  unfold Harm at g; push Not at g
  obtain ⟨i,rfl⟩ := g
  exact ⟨_,D.lead_supply (h.pos.1.uses (by simp [Stem.car])).2.1 h⟩

/-! ### Local response

Estimate all three placements of the mixed packet against a mixed
tester, when both are localized at single rays. Uniform away from the
angular pairing, and uniform over labels including harmonic pure
sources, which make no contribution to the prediction.

Widths:
* `neat`: initial controlled ray profile.
* `oblique .. neat`: angular pairing resolution.
* `redo`: cost for moving the source post by this much when pairing.
-/

abbrev neat := 10^4 * D.A
abbrev redo := 10^50 * D.A
abbrev radius := D.r - 10^40*D.neat

theorem margin_neat : Margin D.r D.neat D.ell :=
  ⟨⟨D.sound.ell_pos,D.ell_pay,by price [D.apos],by price [D.funds]⟩,
   by unfold floss; price [D.funds]⟩

theorem margin_redo : Margin D.r D.redo D.ell :=
  ⟨⟨D.sound.ell_pos,D.ell_pay,by price [D.apos],by price [D.funds]⟩,
   by unfold floss; price [D.funds]⟩

theorem neat_large : 4*D.A ≤ D.neat := by price [D.apos]
theorem redo_large : 4*D.A ≤ D.redo := by price [D.apos]

/-- A localized piece (single helicity). -/
def Notch (m : ℝ) (w : Word) (e : Bool) (φ : K) (x : Rad) :=
  ∃ a : Arrow, a.Easy m ∧ a.post = D.pin w e φ ∧ x = a.signal D.ell

structure Pinch (w : Word) (e : Bool) (φ : K) (x : Rad) : Prop where
  speck : D.Speck w e
  notch : D.Notch D.neat w e φ x
  broad : ∀ ψ, Price D.radius (wrapAngle (φ-ψ)) → D.Notch D.redo w e ψ x

/-- Coefficient (for the first placement only) under label matching,
where u is the mixed input and the first pure input has label v. -/
def factor (k : Fabric) (w : Word) (e : Bool) (φ : K) (u v : Word) : K :=
  if u = w then (D.pin w e φ).f / D.ell^2 * D.slipTab k w e φ v else 0

/-- Sharper away from angular matching. -/
def Angular (θ : K) (z : KC) : Prop :=
  Price (D.r + D.A*c 18/2) z ∧
  (¬ Price D.radius (wrapAngle θ) → Price (2.5*D.r) z)

variable [Mill] [QuadTheory] [Echo.Rays.RowSeparation] [OfficeTheory]

namespace Pinch

variable {D} {u : Word} {b : Bool} {ψ φ : K} {x z : Rad}
  (t : D.Pinch w e φ z) (s : D.Pinch u b ψ x) {v' : Word}
include t s

theorem skip (hv : D.lamp.X v ≠ 0) (hv' : D.lamp.X v' ≠ 0) (k : Fabric) :
    Price (2.5*D.r) (k.box (D.lamp.X v) x z (D.lamp.X v')) ∧
    Price (2.5*D.r) (k.box (D.lamp.X v) (D.lamp.X v') z x) ∧
    (¬ Near D.radius (D.pin u b ψ) (D.pin w e φ) →
      Price (2.5*D.r) (k.box x (D.lamp.X v) z (D.lamp.X v'))) := by
  obtain ⟨_,p⟩ := D.supply hv
  obtain ⟨_,q⟩ := D.supply hv'
  obtain ⟨a,ha,ea,rfl⟩ := s.notch
  obtain ⟨b',hb,eb,rfl⟩ := t.notch
  have d := D.neat_large
  have r := OfficeTheory.office D.margin_neat (by price [D.apos])
  obtain ⟨p₁,p₂,p₃⟩ := r.skip ha hb (p.easy d) (q.easy d)
    (by rw [ea,eb]; exact p.out q.toSource s.speck t.speck _ _ d) k
  have budget : 2.5*D.r ≤ 3*D.r-floss D.neat := by unfold floss; price [D.funds]
  rw [p.packet,q.packet]
  exact ⟨p₁.mono budget,p₂.mono budget,
    fun n => (p₃ (.inl (by rw [ea,eb]; exact n))).mono budget⟩

omit [Mill] [QuadTheory] [Echo.Rays.RowSeparation] in
theorem inner :
    Price (3*D.r-floss D.neat) (kip2 z x) ∧
    (¬ Near D.radius (D.pin u b ψ) (D.pin w e φ) → kip2 z x = 0) := by
  obtain ⟨a,ha,ea,rfl⟩ := s.notch
  obtain ⟨b',hb,eb,rfl⟩ := t.notch
  rw [← ea,← eb]
  exact (OfficeTheory.office D.margin_neat (by price [D.apos])).inner ha hb (by rw [ea,eb]; rfl)

theorem hit (hv : D.lamp.X v ≠ 0) (hv' : D.lamp.X v' ≠ 0)
    (labels : u = w → v' = v) (k : Fabric) :
    D.Angular (ψ-φ)
      (k.box x (D.lamp.X v) z (D.lamp.X v') - D.factor k w e φ u v • kip2 z x) := by
  obtain ⟨pi,pn⟩ := t.inner s
  by_cases n : Near D.radius (D.pin u b ψ) (D.pin w e φ)
  swap
  · rw [pn n,smul_zero,sub_zero]
    have p := (t.skip s hv hv' k).2.2 n
    exact ⟨p.mono (by price [D.budget]),fun _ => p⟩
  refine ⟨?_,fun g => (g n.1).elim⟩
  obtain ⟨rfl,rfl⟩ := s.speck.same t.speck (by price [D.funds]) n
  obtain ⟨S,hS⟩ := D.supply hv
  obtain ⟨a,ha,ea,rfl⟩ := s.broad φ n.1
  obtain ⟨b',hb,eb,rfl⟩ := t.broad φ (by rw [sub_self,wrapAngle_zero]; exact .zero)
  have d := D.redo_large
  have p := (OfficeTheory.office D.margin_redo (by price [D.apos])).face ha hb
    (hS.easy d) (by rw [ea,eb]) (by
      rw [ea,eb]; exact hS.out hS.toSource s.speck t.speck _ _ d)
    (by rw [eb]; exact hS.span t.speck _ d) k
  rw [eb] at p
  rw [labels rfl,hS.packet,factor,ite_eq_left rfl]
  have trip {z x y : KC} {p} (h : Price p (z-x)) (g : Price p (x-y)) : Price p (z-y) := by
    rw [← sub_add_sub_cancel z x y]
    exact h.add g
  refine trip (p.mono (by unfold floss; price [D.budget])) ?_
  rw [← sub_smul,← mul_sub]
  unfold floss at pi
  simp only [show (D.pin u b φ).α = φ from rfl]
  zprice [pi,hS.lag t.speck k φ,D.pin_exact t.speck.pos.1 b φ,D.ell_pay,D.ew u,D.budget]

end Pinch

omit [QuadTheory] [Echo.Rays.RowSeparation] [OfficeTheory] in
theorem angular_estimate {φ : K} {f : K → KC} (lf : Lifts f)
    (h : ∀ ψ, D.Angular (ψ-φ) (f ψ)) :
    Price (2*D.r + D.A*c 18/4) (integralZ circleZ f) := by
  have hw := Hot.hit D.sound.ell_pos (D.ell_pay.price.mono (by price [D.budget])) φ
  refine hw.bound lf (fun ψ => ?_)
  by_cases n : Price D.radius (wrapAngle (ψ - φ))
  · rw [hot,inv_inv]
    zprice [n,(h ψ).1,D.ell_pay,D.budget]
  · have g : Low 0 (hot D.ell (ψ-φ)) := hw.low ψ
    zprice [g,(h ψ).2 n,D.budget]

end Desk

end

/-!
## Through a narrow angular shutter

`Lobe`: mixed tube radiation in one component, seen through
an angular aperture of width ℓ at φ. No additional
regularity beyond tube width. This qualifies it for the
two-patch estimates of `OfficeTheory`: we prove the conversion
to a local-profile representation, including with a relocated
patch center.
-/

section

variable [Request] [Design] [Block] [Loom] [Through]

open Stitch

namespace Desk

variable (D : Desk)

/-- We'll use as testers as well. -/
structure Lobe (w : Word) (e : Bool) (φ : K) (x : Rad) : Prop extends D.Chip w e x where
  price : Price 0 (D.film x)
  zone {z} : D.film x z ≠ 0 → Price D.r (wrapAngle (z.2.1-φ))
  mono : ∃ j : Fin 2, ∀ z i, i ≠ j → D.film x z i = 0

def freqPhase (w : Word) (e : Bool) (ψ : K) (z : Polar) : K :=
  (D.C.row e w).F ψ * z.1 - (D.C.row e w).G ψ * z.2.1

def modulate (w : Word) (e : Bool) (x : Rad) (ψ : K) : Film :=
  fun z => KC.phase (D.freqPhase w e ψ z) • D.film x z

def plane (p : Post) (u : K × Y) : Polar :=
  p.L.screen D.ell (p.α+D.ell*u.1) u.2

/-- Pullback with cutoff to avoid other copies. -/
def plate (m : ℝ) (w : Word) (e : Bool) (ψ : K) (x : Rad) (j : Fin 2) : Tile :=
  let p := D.pin w e ψ
  let c := D.plane p 0
  fun u => cap (-m/4) u.1 *
    (KC.phase (-D.freqPhase w e ψ c) *
     (p.L.factor⁻¹ • D.modulate w e x ψ (D.plane p u) j))

variable {D} {w : Word} {e : Bool} {x : Rad} {φ ψ : K}
variable [Mill] [TubeTheory]

omit [Mill] in
theorem Chip.modulate_hol (h : D.Chip w e x) (z : Polar) :
    Hol (D.modulate w e x z.2.1) (disc auxTop z) :=
  fun _ ag mg => h.screen.hol z ag fun _ ht =>
    ⟨by rw [div_one]; exact (mg ht).fst, (mg ht).snd⟩

theorem Chip.hol (h : D.Chip w e x) {q : ℝ} (hq : auxTop ≤ q) {z : Polar}
    (hz : Price (2*D.v.ew w - q) (ψ-z.2.1)) :
    Hol (D.modulate w e x ψ) (disc q z) := by
  let s := D.C.row e w
  have hw := h.index.pos.1
  have f : Price (-q) (s.F ψ - s.F z.2.1) :=
    (D.basic.lip_row_F hw (D.span hw).price hz e).mono (by price [])
  have g : Price (-q) (s.G ψ - s.G z.2.1) :=
    (D.basic.lip_G hw (D.span hw).price hz).mono (by price [])
  intro a ha ma
  have l : Arc (fun t => KC.phase ((s.F ψ - s.F z.2.1) * (a t).1 -
                                     (s.G ψ - s.G z.2.1) * (a t).2.1)) := by
    apply ((Arc.mul (.const _) ha.fst).sub (.mul (.const _) ha.snd.fst)).phase
    intro t ht
    have p := (ma ht).sub_trans (ma zero_mem_delta).sub_symm
    rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
    exact ((f.mul p.fst.price).sub (g.mul p.snd.fst.price)).mono (by price [])
  intro i
  refine (l.mul ((h.modulate_hol z ha (fun _ ht => disc_anti hq (ma ht))).apply i)).congr ?_
  intro t _
  unfold modulate freqPhase
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc, ← KC.phase_add]
  unfold s
  ring_nf

section Plane

omit [Mill] [TubeTheory]

variable (D) (p : Post)

theorem plane_lifts : Lifts (D.plane p) :=
  .pair (.sub (.const _) (.mul (.const _) (LiftsOn.id.snd.apply _)))
    (.pair (.sub (.add (.const _) (.mul (.const _) LiftsOn.id.fst))
      (.mul (.const _) (LiftsOn.id.snd.apply _))) (.mul (.const _) (LiftsOn.id.snd.apply _)))

theorem plane_arc {u} (a : Arc u) : Arc (fun t => D.plane p (u t)) :=
  .pair (.sub (.const _) (.mul (.const _) (a.snd.apply _)))
    (.pair (.sub (.add (.const _) (.mul (.const _) a.fst))
      (.mul (.const _) (a.snd.apply _))) (.mul (.const _) (a.snd.apply _)))

theorem plane_lip (hp : p.L.Valid) {u v} {q} (hq : High q (u-v)) :
    High (D.r+q) (D.plane p u - D.plane p v) := by
  have b := hp.radius
  have l := D.ell_pay
  have g i : High q (u.2 i - v.2 i) := hq.snd.apply i
  have t : High q (u.1 - v.1) := hq.fst
  apply High.pair
  · dsimp [plane,Line.screen]
    rw [sub_sub_sub_cancel_left,← mul_sub]
    zprice [b,l,(g 0).sub_symm]
  · apply High.pair
    · dsimp [plane,Line.screen,Line.σ]
      rw [sub_sub_sub_comm,add_sub_add_left_eq_sub,← mul_sub,← mul_sub]
      zprice [b,l,t,g 0]
    · dsimp [plane,Line.screen]
      rw [← mul_sub]
      zprice [l,g 1]

theorem phase_plane (hw : D.C.Shot w) (e ψ u) :
    D.freqPhase w e ψ (D.plane (D.pin w e ψ) u) -
    D.freqPhase w e ψ (D.plane (D.pin w e ψ) 0) =
    -((D.pin w e ψ).g*u.1/D.ell) := by
  dsimp [freqPhase,plane,Line.screen,Post.g]
  rw [(D.pin_valid hw e ψ).σ_eq]
  have l := D.ell_pay.ne_zero
  have f := (D.row_freq hw e ψ).ne_zero
  have g := (D.row_angular hw e ψ).ne_zero
  dsimp [pin]
  field_simp
  ring

end Plane

namespace Lobe
variable (h : D.Lobe w e φ x) {m : ℝ} (lo : D.neat ≤ m)
  (hp : Price (D.r-m/10) (wrapAngle (φ-ψ)))

include h

omit [Mill] [TubeTheory] in
theorem plate_price (m ψ j) : Price 0 (D.plate m w e ψ x j) := by
  intro u
  unfold plate modulate Line.factor
  simp only [Pi.smul_apply]
  zprice [cap_price (-m/4) u.1,h.price (D.plane (D.pin w e ψ) u) j,
    (D.pin_valid h.index.pos.1 e ψ).radius]

omit [Mill] in
theorem plate_lifts (m ψ j) : Lifts (D.plate m w e ψ x j) := by
  unfold plate modulate
  simp only [Pi.smul_apply,smul_eq_mul]
  have l := D.plane_lifts (D.pin w e ψ)
  exact (LiftsOn.id.fst.post (cap_lifts _)).mul
    (.mul (.const _) (.smul (.const _)
      (LiftsOn.mul (.phase (.sub (.mul (.const _) l.fst) (.mul (.const _) l.snd.fst)))
        ((l.post h.toChip.screen.lifts).apply j))))

omit [Mill] in
theorem plane_support {ψ u} (hn : D.film x (D.plane (D.pin w e ψ) u) ≠ 0) :
    Price (-2*D.A) u.2 := by
  have a := h.index.screen h.toChip.screen hn
  dsimp [plane,Line.screen] at a
  have b := (D.pin_valid h.index.pos.1 e ψ).radius
  rw [show (D.C.row e w).τ = (D.pin w e ψ).L.τ from rfl, sub_right_comm,
    sub_self,zero_sub] at a
  intro i
  fin_cases i
  · change Price _ (u.2 0)
    zprice [D.ell_pay,b,a]
  · change Price _ (u.2 1)
    zprice [D.ell_pay,a]

include lo
omit [Mill] in
theorem plate_support (ψ) {j u} (hn : D.plate m w e ψ x j u ≠ 0) : Price (-m/4) u := by
  refine ⟨cap_support (left_ne_zero_of_mul hn),?_⟩
  refine (h.plane_support (ψ := ψ) (fun hz => hn ?_)).mono (by price [lo,D.apos])
  unfold plate modulate
  simp [hz]

theorem band (ψ j) : Band m (D.plate m w e ψ x j) where
  lifts := h.plate_lifts ..
  support _ hn := (h.plate_support lo ψ hn).mono (by price [lo,D.apos])
  hol u := by
    intro v av mv
    by_cases hu : Price (-m/4) u
    · let p := D.pin w e ψ
      let z := D.plane p u
      have pv : p.L.Valid := D.pin_valid h.index.pos.1 e ψ
      have hz : Price (2*D.v.ew w - (D.r+m)) (ψ - z.2.1) := by
        dsimp [z,plane,Line.screen,Line.σ]
        rw [show p.α = ψ from rfl, sub_sub_eq_add_sub,add_sub_add_left_eq_sub]
        zprice [pv.radius,hu.1,hu.2 0,D.ell_pay,D.funds,D.ew w,lo]
      have a := h.toChip.hol (by price [D.funds,lo]) hz (D.plane_arc _ av)
        (fun _ ht => D.plane_lip _ pv (mv ht))
      have b := (cap_band (-m/4)).hol u.1 av.fst
        (fun _ ht => (mv ht).fst.mono (by price [D.apos,lo]))
      exact b.mul (.mul (.const _) (.smul (.const _) (a.apply _)))
    · refine (Arc.const 0).congr fun t ht => Eq.symm (by_contra fun hn => hu ?_)
      have p : Price (-m/4) (v t-u) := (mv ht).price.mono (by price [lo,D.apos])
      simpa only [sub_sub_cancel] using (h.plate_support lo _ hn).sub p

section Replay

omit [Mill]
include hp

theorem live_tick (z) (hz : D.film x z ≠ 0) :
    High (-m/4) ((D.pin w e ψ).tick D.ell ((D.pin w e ψ).L.shear z)) := by
  let p := D.pin w e ψ
  have dz : Price (D.r - m/10) ((z.1 - p.L.τ)/p.L.β) := by
    have t : Price (D.r - 2*D.A) (z.1 - p.L.τ) := (h.index.screen h.toChip.screen hz).1
    have b : ExactPrice 0 p.L.β := (D.pin_valid h.index.pos.1 e ψ).radius
    zprice [t,b,lo,D.apos]
  have a := ((h.zone hz).mono (by price [lo,D.apos])).wrapAngle_add hp
  rw [sub_add_sub_cancel] at a
  have b := a.wrapAngle_sub dz.wrap_angle
  rw [sub_right_comm] at b
  change High _ (wrapAngle (z.2.1 - (z.1-p.L.τ)/p.L.β - ψ) / D.ell)
  exact (b.div D.ell_pay.low).high (by price [lo,D.apos])

theorem restore (j z) :
    let p := D.pin w e ψ
    p.wave D.ell (D.plate m w e ψ x j) (p.L.shear z) (p.L.transverse D.ell z) =
      p.L.factor⁻¹ • D.film x z j := by
  intro p
  have pv : p.L.Valid := D.pin_valid h.index.pos.1 e ψ
  let u := (p.tick D.ell (p.L.shear z), p.L.transverse D.ell z)
  have a : D.film x (D.plane p u) = D.film x z := by
    dsimp only [plane,u,Post.tick]
    obtain ⟨k,hk,ek⟩ := KC.exists_turn (phase_wrapAngle (p.L.shear z - p.α))
    rw [mul_div_cancel₀ _ D.ell_pay.ne_zero,ek, ← add_assoc,add_sub_cancel]
    have s := pv.screen_shear D.ell_pay.ne_zero z
    dsimp only [Line.screen]
    rw [add_sub_right_comm,h.toChip.screen.periodic _ _ _ hk]
    exact congrArg _ s
  let M := p.g*u.1/D.ell
  let f := D.freqPhase w e ψ
  have b : M + -f (D.plane p 0) + f (D.plane p u) = 0 := by
    have i : f (D.plane p u) - f (D.plane p 0) = -M := D.phase_plane h.index.pos.1 e ψ u
    rw [add_right_comm,add_assoc, ← sub_eq_add_neg,i,add_neg_cancel]
  change KC.phase M * (cap _ u.1 * (KC.phase (-f (D.plane p 0)) *
    (p.L.factor⁻¹ • (KC.phase (f (D.plane p u)) * D.film x (D.plane p u) j)))) = _
  rw [a]
  by_cases hz : D.film x z = 0
  · simp [hz]
  rw [cap_one (h.live_tick lo hp z hz), one_mul]
  rw [mul_smul_comm,mul_smul_comm,← mul_assoc,← mul_assoc,
    ← KC.phase_add,← KC.phase_add,b,KC.phase_zero,one_mul]

omit lo hp in
theorem thin {i} (hi : ∀ z, D.film x z i = 0) (a) : x a i = 0 := by
  rw [← h.toChip.read]
  change unradiation _ _ _ _ = _
  unfold unradiation unpolar
  split
  · rfl
  · simp only [Pi.smul_apply, integralZ_apply, hi, smul_zero, integralZ_zero, mul_zero]

theorem vector {j} (hj : ∀ z i, i ≠ j → D.film x z i = 0) :
    x = (D.pin w e ψ).vector D.ell j (D.plate m w e ψ x j) := by
  let p := D.pin w e ψ
  let u := p.wave D.ell (D.plate m w e ψ x j)
  have a : p.L.exposeFilm D.ell 0 (fun a b => Pi.single j (u a b)) = D.film x := by
    funext z i
    rw [Line.exposeFilm,stamp_zero,Pi.one_apply,one_smul,Pi.smul_apply]
    by_cases he : i = j
    · subst i; dsimp only [u,p]; rw [Pi.single_eq_same, h.restore lo hp j z]
      exact smul_inv_smul₀ (D.pin_valid h.index.pos.1 e ψ).factor_pos.ne' _
    · rw [Pi.single_eq_of_ne he,smul_zero,hj z i he]
  have b : p.L.packOne D.ell j 0 u = x :=
    (congrArg D.read a).trans h.toChip.read
  funext z i
  change _ = (Pi.single j (p.L.packOne D.ell j 0 u z j) : Hel) i
  rw [b]
  by_cases he : i = j
  · subst i; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he]
    exact h.thin (fun _ => hj _ _ he) z

end Replay

include hp in
theorem notch : D.Notch m w e ψ x := by
  obtain ⟨j,hj⟩ := h.mono
  exact ⟨⟨D.pin w e ψ,j,D.plate m w e ψ x j⟩,
    ⟨⟨D.pin_mild h.index.pos e ψ (by price [D.apos,lo]), h.band lo ψ j⟩,
      (h.plate_price m ψ j).mono (show -m ≤ 0 by price [D.apos,lo])⟩,
    rfl, h.vector lo hp hj⟩

omit lo in
theorem pinch : D.Pinch w e φ x :=
  ⟨h.index,h.notch le_rfl (by rw [sub_self,wrapAngle_zero]; exact .zero),
   fun _ hp => h.notch (by price [D.apos]) (hp.mono (by price [D.apos]))⟩

end Lobe

/-! ### Cutting lobes -/

variable (D)

/-- Real angular aperture to apply to radiation. -/
structure Glass (g : K → K) : Prop where
  ribbon : Ribbon auxTop g
  pay (θ) : Price 0 (g θ)
  zone {θ} : g θ ≠ 0 → Price D.r (wrapAngle θ)

def veil (c : Taper) (θ : K) : KC := c (wrapAngle θ / D.ell)

namespace Veil
omit [TubeTheory] [Mill]
variable {c : Taper} (hc : Band 0 c)
include hc

theorem small (θ) (h : c θ ≠ 0) : |θ| < K.pi / D.ell := by
  kgrow [hc.support θ h,D.ell_pay,D.sound.ell_pos,D.funds]

theorem zone {θ} (h : D.veil c θ ≠ 0) : Price D.r (wrapAngle θ) := by
  zprice [hc.support (wrapAngle θ / D.ell) h,D.ell_pay]

theorem ribbon : Ribbon auxTop (D.veil c) where
  periodic := periodicAngle_wrapAngle.post (fun t => c (t / D.ell))
  lifts := lifts_wrapAngle_div D.sound.ell_pos hc.lifts (small D hc)
  hol θ := by
    intro a ha ma
    have d t (ht : t ∈ delta) : High D.r (a t - θ) := (ma ht).mono D.ready.top
    by_cases hθ : Price D.r (wrapAngle θ)
    · have high := hθ.high (show 0 < _ by price [D.funds])
      let b t := (a t - θ + wrapAngle θ) / D.ell
      have l : Arc b := by
        simp only [b,div_eq_mul_inv]
        exact ((ha.sub (.const _)).add (.const _)).mul (.const _)
      refine (hc.hol (wrapAngle θ / D.ell) l ?_).congr ?_
      · intro t ht
        change High 0 ((a t - θ + wrapAngle θ) / D.ell - wrapAngle θ / D.ell)
        rw [← sub_div,add_sub_cancel_right]
        zprice [d t ht,D.ell_pay]
      · intro t ht
        dsimp only [veil,b]
        rw [← sub_eq_iff_eq_add.mp (wrapAngle_inc high ((d t ht).mono (by price [D.funds])))]
    · refine (Arc.const 0).congr (fun t ht => Eq.symm (by_contra fun hn => hθ ?_))
      simpa only [sub_sub_cancel] using (zone D hc hn).wrapAngle_sub (d t ht).price.wrap_angle

theorem glass (p : ∀ t, Price 0 (c t)) : D.Glass (fun θ => (D.veil c θ).re) :=
  ⟨(ribbon D hc).re, fun _ => (p _).re,
    fun hn => zone D hc (fun he => hn (by rw [he, KC.zero_re]))⟩

end Veil

/-- For positive testing. -/
def flash (θ : K) : K := (D.veil (cap 0) θ).re

/-- For expansion. -/
def reed (θ : K) : K := (D.veil thread θ).re

section
omit [TubeTheory]
theorem flash_glass : D.Glass D.flash :=
  Veil.glass D (by simpa only [neg_zero] using cap_band 0) (cap_price _)

theorem reed_glass : D.Glass D.reed :=
  Veil.glass D thread_band thread_price

theorem reed_avg (φ) :
    (2*K.pi/D.ell) * (∫ᶻ θ, D.reed (φ-θ) ∂circleZ) = 1 := by
  have g := D.reed_glass.ribbon.translate φ
  have n := circleZ_neg g.periodic g.lifts
  rw [show (fun θ => D.reed (φ-θ)) = (fun θ => D.reed (-θ + φ)) from
        funext fun θ => by rw [sub_eq_add_neg, add_comm],
      n, circleZ_translate _ D.reed_glass.ribbon.periodic D.reed_glass.ribbon.lifts]
  have eq := (circleZ_wrapAngle_div D.sound.ell_pos thread_band.lifts
    (Veil.small D thread_band)).trans thread_mass
  have r := congrArg KC.re eq
  rw [KC.smul_re,re_integralZ,KC.one_re] at r
  exact r

omit [Mill] in
theorem flash_nonneg (θ) : 0 ≤ D.flash θ := by
  simp [flash,veil,cap,bell]
  exact mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

omit [Mill] in
theorem flash_one {θ} (h : High D.r (wrapAngle θ)) : D.flash θ = 1 := by
  unfold flash veil
  rw [cap_one (by zprice [h,D.ell_pay])]
  simp
end

def peep (g : K → K) (x : Rad) (φ : K) (j : Fin 2) : Film :=
  fun z => g (z.2.1-φ) • Pi.single j (D.film x z j)

def bit (g : K → K) (x : Rad) (φ : K) (j : Fin 2) : Rad :=
  D.read (D.peep g x φ j)

namespace Chip

variable {D} (h : D.Chip w e x)
include h
omit [Mill]

theorem screen_single (j) :
    ScreenTube auxTop (D.C.row e w) (fun z => Pi.single j (D.film x z j)) where
  lifts := by
    apply LiftsOn.pi; intro i
    by_cases he : i = j
    · subst i; simp only [Pi.single_eq_same]; exact h.screen.lifts.apply _
    · simp only [Pi.single_eq_of_ne he]; exact .const _
  periodic t φ z k hk := by rw [h.screen.periodic t _ z hk]
  support t φ z hn := h.screen.support _ _ _ fun hz => hn (by rw [hz,Pi.zero_apply,Pi.single_zero])
  hol z := by
    intro u au mu i
    simp only [Pi.smul_apply]
    by_cases he : i = j
    · subst i; simp only [Pi.single_eq_same]
      exact (h.screen.hol z au mu).apply _
    · simp only [Pi.single_eq_of_ne he, smul_zero]
      exact .const _

variable {g : K → K} (s : D.Glass g)
include s

theorem peep (φ j) : ScreenTube auxTop (D.C.row e w) (D.peep g x φ j) := by
  unfold Desk.peep
  simp only [sub_eq_add_neg]
  exact screen_multiply (h.screen_single _) (s.ribbon.translate _)

theorem bit (φ j) : D.Chip w e (D.bit g x φ j) :=
  ⟨h.index,(h.peep s φ j).unradiation h.good⟩

theorem film_bit (φ j) : D.film (D.bit g x φ j) = D.peep g x φ j :=
  h.good.tubeRules.radiation_unradiation (h.peep s φ j)

theorem lobe (px : Price 0 (D.film x)) (φ j) :
    D.Lobe w e φ (D.bit g x φ j) where
  toChip := h.bit s φ j
  price := by
    rw [h.film_bit s]; intro z i
    rw [Desk.peep,Pi.smul_apply]
    by_cases he : i = j
    · subst i; rw [Pi.single_eq_same]
      simpa only [zero_add] using (s.pay _).smul (px z j)
    · rw [Pi.single_eq_of_ne he, smul_zero]; exact .zero
  zone hz := by
    rw [h.film_bit s,Desk.peep] at hz
    exact s.zone fun he => hz (by rw [he,zero_smul])
  mono := ⟨j,fun z i hi => by
    rw [h.film_bit s,Desk.peep,Pi.smul_apply,Pi.single_eq_of_ne hi,smul_zero]⟩

theorem lifts_bit (j) : Lifts (fun z : K × Sp => D.bit g x z.1 j z.2) := by
  have a : LiftPacket (fun φ => D.peep g x φ j) Set.univ :=
    ((LiftsOn.id.snd.snd.fst.sub LiftsOn.id.fst).post s.ribbon.lifts).smul
      (LiftsOn.id.snd.post (h.screen_single j).lifts)
  have b := lifts_radiation_iff (B := Set.univ) (fun _ _ => h.good)
    ⟨_,fun _ _ => le_rfl⟩ (.const _) (fun φ _ => (h.bit s φ j).tube)
  exact (b.mp (a.congr (fun _ _ => congrFun (h.film_bit s _ _).symm _))).mono
    (fun _ _ => Set.mem_univ _)

omit s

/-- Reconstruction by both helicity components, before integrating in φ. -/
theorem duo (g φ z) :
    D.bit g x φ 0 z + D.bit g x φ 1 z =
      g ((polarWitness D.frm z).1.2.1 - φ) • x z := by
  unfold Desk.bit
  rw [← Pi.add_apply,← map_add,
    show D.peep g x φ 0 + D.peep g x φ 1 = fun z => g (z.2.1-φ) • D.film x z by
      funext z i
      fin_cases i <;> simp [Desk.peep]]
  conv_rhs => arg 2; rw [← h.read]
  rw [← Pi.smul_apply,← map_smul]
  have local_eq {f g : Film}
      (e : ∀ t, f (t,(polarWitness D.frm z).1.2) = g (t,(polarWitness D.frm z).1.2)) :
      D.read f z = D.read g z := by
    change unradiation D.frm f z = unradiation D.frm g z
    unfold unradiation unpolar
    simp only [e]
  exact local_eq (fun _ => rfl)

end Chip

theorem Chip.expand {D : Desk} (h : D.Chip w e x) (z) :
    (2*K.pi/D.ell) • (∫ᶻ φ, D.bit D.reed x φ 0 z + D.bit D.reed x φ 1 z ∂circleZ) = x z := by
  rw [integralZ_congr (fun φ _ => h.duo D.reed φ z),integralZ_smul_const,
      smul_smul,D.reed_avg,one_smul]

end Desk

end

/-!
## Testing upgrade in the mixed sector

A localized tester sees processes within its longitude and time
window. Use angular integration in polar coordinates on that
window, hence a volume of order ℓ³.

At a point witnessing large radiation of the output, testing
against (a shuttered, normalized, single-helicity version of) that
very output gives a lower bound, by positivity. Using demodulated
regularity, we pay only a tiny price beyond 3r.
-/

section

open scoped Stitch

/-! ### Integration on a polar window -/

section

variable [Zoom]

def pool (f : Polar → KC) : KC :=
  ∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1, ∫ᶻ t, f (t,φ,z)

theorem filmIP_eq (g h) : filmIP g h = pool (fun a => kip (g a) (h a)) := rfl

/-- Short interval. -/
abbrev ice (q : ℝ) (x : K) := boxZ (x - mon q) (x + mon q)

structure Sprig (q : ℝ) (z : Polar) (f : Polar → KC) : Prop where
  pos : 0 < q
  low : High 0 z.2.2
  lifts : Lifts f
  periodic (t y) : PeriodicAngle (fun φ => f (t,φ,y))
  zone {a} : f a ≠ 0 → High q (a.1 - z.1) ∧
    High q (wrapAngle (a.2.1-z.2.1)) ∧ High q (a.2.2-z.2.2)

variable {p q : ℝ} {z : Polar} {x a b : K}

theorem ice_order (q x) : x - mon q ≤ x + mon q := by
  linarith only [mon_pos q]

@[simp] theorem mem_ice : a ∈ (ice q x).set ↔ |a-x| ≤ mon q := by
  rw [ice, boxZ_set_k, Set.uIcc_of_le (ice_order q x), Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith only [l,h]

variable [Mill]

omit [Mill] in
theorem ice_mass (q x) : (ice q x).mass = 2*mon q := by
  rw [ice, boxZ_mass_k]; ring

theorem ice_crop {f : K → KC} (l : Lifts f) (lo : a ≤ x - mon q) (hi : x + mon q ≤ b)
    (s : ∀ t, a ≤ t → t ≤ b → f t ≠ 0 → High q (t-x)) :
    integralZ (boxZ a b) f = integralZ (ice q x) f := by
  rw [← boxZ_add_k (b := x + mon q) (l.restrict _),
      ← boxZ_add_k (b := x - mon q) (l.restrict _)]
  have left : integralZ (boxZ a (x - mon q)) f = 0 := by
    rw [← integralZ_zero (boxZ a (x - mon q)) (B := KC)]
    apply integralZ_congr
    rw [boxZ_set_k, Set.uIcc_of_le lo]
    rintro t ⟨l,h⟩
    by_contra hn
    have p := s t l (h.trans ((ice_order q x).trans hi)) hn
    have : -mon q < t-x := (abs_lt.mp (show |t-x| < mon q from by kgrow [p])).1
    linarith only [h,this]
  have right : integralZ (boxZ (x + mon q) b) f = 0 := by
    rw [← integralZ_zero (boxZ (x + mon q) b) (B := KC)]
    apply integralZ_congr
    rw [boxZ_set_k, Set.uIcc_of_le hi]
    rintro t ⟨l,h⟩
    by_contra hn
    have p := s t (lo.trans ((ice_order q x).trans l)) h hn
    have : t-x < mon q := by kgrow [p]
    linarith only [l,this]
  rw [left,right,zero_add,add_zero]

theorem ice_circle {f : K → KC} (l : Lifts f) (hp : PeriodicAngle f) (hq : 0 < q)
    (s : ∀ t, f t ≠ 0 → High q (wrapAngle (t-x))) :
    integralZ (boxZ 0 (2*K.pi)) f = integralZ (ice q x) f := by
  rw [boxZ_eq_circleZ,← boxZ_turn (x-K.pi) hp l]
  have m : mon q ≤ K.pi := by kgrow [hq]
  apply ice_crop l (by linarith only [m]) (by linarith only [m])
  intro t lo hi hn
  exact (s t hn).of_abs_le (abs_wrapAngle_eq (by rw [abs_le]; constructor <;>
    linarith only [lo,hi])).ge

theorem re_lower {f : K → KC} (l : Lifts f) (le : a ≤ b) {d}
    (h : ∀ t ∈ (boxZ a b).set, d ≤ (f t).re) :
    (b-a)*d ≤ (integralZ (boxZ a b) f).re := by
  have m : 0 ≤ (boxZ a b).mass := by rw [boxZ_mass_k]; exact sub_nonneg.mpr le
  rw [re_integralZ,← boxZ_mass_k,← smul_eq_mul,← integralZ_const]
  exact integralZ_mono_finite m (.const _) (l.re.restrict _) h

theorem re_nonneg {f : K → KC} (l : Lifts f) (le : a ≤ b) (h : ∀ t, 0 ≤ (f t).re) :
    0 ≤ (integralZ (boxZ a b) f).re := by
  simpa only [mul_zero] using re_lower l le (fun t _ => h t)

theorem ice_lower {f : K → KC} (l : Lifts f) (qp : q < p) (h : ∀ t, 0 ≤ (f t).re)
    {d} (lo : ∀ t ∈ (ice p x).set, d ≤ (f t).re) :
    2*mon p*d ≤ (integralZ (ice q x) f).re := by
  rw [ice,← boxZ_add_k (b := x + mon p) (l.restrict _),
      ← boxZ_add_k (b := x - mon p) (l.restrict _), KC.add_re,KC.add_re]
  have m : mon p ≤ mon q := by kgrow [qp]
  have a := re_lower l (ice_order p x) lo
  rw [show x + mon p - (x - mon p) = 2*mon p by ring] at a
  exact (a.trans (le_add_of_nonneg_left (re_nonneg l (by linarith only [m]) h))).trans
    (le_add_of_nonneg_right (re_nonneg l (by linarith only [m]) h))

theorem price_ice {f : K → KC} (l : Lifts f) (h : Price p f) (q x) :
    Price (q+p) (integralZ (ice q x) f) :=
  price_integralZ_finite (by rw [ice_mass]; zprice []) (l.restrict _) (fun _ _ => h _)

namespace Sprig

variable {f : Polar → KC} (h : Sprig q z f)
include h

def step (q) (z : Polar) (f : Polar → KC) (φ y) := ∫ᶻ t, f (t,φ,y) ∂ice q z.1
def step₂ (q) (z : Polar) (f : Polar → KC) (φ) :=
  ∫ᶻ y, step q z f φ y ∂ice q z.2.2

omit [Mill] in
theorem lifts_t (φ y) : Lifts (fun t => f (t,φ,y)) :=
  (LiftsOn.id.pair (.const _)).post h.lifts

theorem lifts_step : Lifts (Function.uncurry (step q z f)) :=
  liftsOn_boxZ (.const _) (.const _) ((LiftsOn.id.snd.pair LiftsOn.id.fst).post h.lifts)

theorem lifts_y (φ) : Lifts (step q z f φ) :=
  ((LiftsOn.const φ).pair .id).post h.lifts_step

theorem lifts_step₂ : Lifts (step₂ q z f) :=
  liftsOn_boxZ (.const _) (.const _) (h.lifts_step.restrict _)

omit [Mill] in
theorem step_support {φ y} (hn : step q z f φ y ≠ 0) :
    High q (wrapAngle (φ-z.2.1)) ∧ High q (y-z.2.2) := by
  by_contra bad
  exact hn ((integralZ_congr (fun t _ =>
    show f (t,φ,y) = 0 from by_contra fun h' => bad (h.zone h').2)).trans (integralZ_zero _))

theorem eq : pool f = integralZ (ice q z.2.1) (step₂ q z f) := by
  rw [← ice_circle h.lifts_step₂ _ h.pos]
  · apply integralZ_congr; intro φ _
    have a : -1 ≤ z.2.2 - mon q := by kgrow [h.low,h.pos]
    have b : z.2.2 + mon q ≤ 1 := by kgrow [h.low,h.pos]
    unfold step₂
    rw [← ice_crop (h.lifts_y φ) a b (fun _ _ _ hn => (h.step_support hn).2)]
    apply integralZ_congr; intro y _
    exact volumeZ_eq_boxZ (h.lifts_t φ y) (fun _ => ice_order q _) (fun _ hn => mem_ice.mpr
      (by have hh := (h.zone hn).1; dsimp only at hh; kgrow [hh]))
  · intro φ hn
    by_contra bad
    exact hn ((integralZ_congr (fun y _ =>
      show step q z f φ y = 0 from by_contra fun hy => bad (h.step_support hy).1)).trans
       (integralZ_zero _))
  · intro φ k hk
    exact integralZ_congr (fun y _ => integralZ_congr (fun t _ => h.periodic t y φ hk))

theorem upper (hf : Price p f) : Price (3*q+p) (pool f) := by
  rw [h.eq, show 3*q+p = q+(q+(q+p)) by ring]
  exact price_ice h.lifts_step₂ (fun φ => price_ice (h.lifts_y φ) (fun y =>
    price_ice (h.lifts_t φ y) (p := p) (fun _ => hf _) ..) ..) ..

theorem lower (qp : q < p) (hf : ∀ a, 0 ≤ (f a).re) {d}
    (lo : ∀ a, Price p (a-z) → d ≤ (f a).re) :
    (2*mon p)^3*d ≤ (pool f).re := by
  rw [h.eq, show (2*mon p)^3*d = 2*mon p*(2*mon p*(2*mon p*d)) by ring]
  have hy φ y : 0 ≤ (step q z f φ y).re :=
    re_nonneg (h.lifts_t φ y) (ice_order ..) (fun _ => hf _)
  apply ice_lower h.lifts_step₂ qp (fun φ => re_nonneg (h.lifts_y φ) (ice_order ..) (hy φ))
  intro φ hφ
  apply ice_lower (h.lifts_y φ) qp (hy φ)
  intro y hy
  apply ice_lower (h.lifts_t φ y) qp (fun _ => hf _)
  intro t ht
  have b {x y} (h : x ∈ (ice p y).set) : Price p (x-y) :=
    (Price.mon p).of_abs_le ((mem_ice.mp h).trans (le_abs_self _))
  exact lo _ ⟨b ht,b hφ,b hy⟩

end Sprig

end

/-! ### Tester estimates -/

variable [Request] [Design] [Block] [Loom] [Through]

namespace Desk

variable {D : Desk} {w : Word} {e : Bool} {φ : K} {z : Polar} {x y : Rad} {p : ℝ}
variable [TubeTheory]

/-- Periodicity for radiation films. -/
def Returns (g : Film) :=
  ∀ t y, PeriodicAngle (fun φ => g (t,φ,y))

theorem Chip.returns (h : D.Chip w e x) : Returns (D.film x) :=
  fun t y φ _ hk => h.screen.periodic t φ y hk

theorem Chip.kip (h : D.Chip w e x) (hy : RadNice y) :
    kip2 x y = filmIP (D.film x) (D.film y) :=
  (filmIP_radiation D.frm h.band.nice hy).symm

theorem Chip.center (h : D.Chip w e x) (hz : D.film x z ≠ 0) :
    Price (D.r-2*D.A) (z.1 - (D.C.row e w).τ) ∧ Price (D.r-2*D.A) z.2.2 :=
  h.index.screen h.screen hz

namespace Lobe
variable (h : D.Lobe w e φ x) {g : Film}
include h

theorem sprig (l : Lifts g) (r : Returns g) {z : Polar}
    (pt : Price (D.r-2*D.A) (z.1 - (D.C.row e w).τ))
    (eq : φ = z.2.1) (py : Price (D.r-2*D.A) z.2.2) :
    Sprig (D.r-3*D.A) z (fun a => Pack.kip (D.film x a) (g a)) where
  pos := by price [D.funds]
  low := py.high (by price [D.funds])
  lifts := h.toChip.screen.lifts.kip l
  periodic t y ψ _ hk := congrArg₂ _ (h.toChip.returns t y ψ hk) (r t y ψ hk)
  zone {a} hn := by
    have ne : D.film x a ≠ 0 := fun hz => hn (by rw [hz,kip_zero_left])
    obtain ⟨t,y⟩ := h.toChip.center ne
    exact ⟨(t.sub_trans pt.sub_symm).high (by price [D.apos]),
      by rw [← eq]; exact (h.zone ne).high (by price [D.apos]),
      (y.sub py).high (by price [D.apos])⟩

theorem estimate [Mill] (l : Lifts g) (r : Returns g)
    (pg : ∀ a, D.film x a ≠ 0 → Price p (g a)) :
    Price (3*(D.r-3*D.A)+p) (filmIP (D.film x) g) :=
  (h.sprig l r (z := ((D.C.row e w).τ,φ,0)) (by dsimp; rw [sub_self]; exact .zero)
    rfl .zero).upper (fun a => by
      by_cases ne : D.film x a = 0
      · dsimp only; rw [ne,kip_zero_left]; exact .zero
      · simpa only [zero_add] using (h.price a).kip (pg a ne))

end Lobe

/-- Test all lobes for one row word. -/
def Weak (D : Desk) (w : Word) (x : Rad) : Prop :=
  ∀ {e φ y}, D.Lobe w e φ y → Price (3*D.r + 100*D.save) (kip2 y x)

variable [Mill]

namespace Chip
variable (h : D.Chip w e x)
include h

theorem light (px : Price 0 (D.film x)) {j} (nz : ¬ Price D.A (D.film x z j)) {a}
    (ha : Price (D.r + 10*D.A) (a-z)) :
    mon (2*D.A) ≤ (D.film x a j).abs := by
  let g := D.modulate w e x z.2.1
  have pg : Price 0 g := fun a => by
    unfold g modulate
    simpa only [add_zero] using (show Price 0 (KC.phase _) from by zprice []).smul (px a)
  have d : Price (5*D.A) (g a - g z) :=
    ((h.modulate_hol z).price_sub_disc (fun y _ => pg y)
      (ha.high (by price [D.funds])) (by zprice []) ha).mono (by price [D.funds])
  have nl : Low D.A (g z j) := by
    dsimp only [g,modulate,Pi.smul_apply,smul_eq_mul]
    zprice [nz]
  have na : Low D.A (g a j) := by
    have e : Price (5*D.A) (g a j - g z j) := d j
    simpa only [add_sub_cancel] using nl.add (e.high (by price [D.apos]))
  rw [show (D.film x a j).abs = (g a j).abs by
        simp only [g,modulate,Pi.smul_apply,smul_eq_mul,KC.abs_mul,KC.abs_phase,one_mul]]
  kgrow [na,D.apos]

theorem strong (px : Price 0 (D.film x)) {j} (nz : ¬ Price D.A (D.film x z j)) :
    ∃ y, D.Lobe w e z.2.1 y ∧ Low (3*D.r + 34*D.A) (kip2 y x) := by
  let y := D.bit D.flash x z.2.1 j
  have t : D.Lobe w e z.2.1 y := h.lobe D.flash_glass px _ _
  have f : D.film y = D.peep D.flash x z.2.1 j :=
    h.film_bit D.flash_glass _ _
  have hn : D.film x z ≠ 0 := fun he => nz (by rw [he]; exact .zero)
  obtain ⟨hz,hy⟩ := h.center hn
  have s := t.sprig h.screen.lifts h.returns hz rfl hy
  have dot a : (Pack.kip (D.film y a) (D.film x a)).re =
      D.flash (a.2.1-z.2.1) * (D.film x a j).abs ^ 2 := by
    rw [f,Desk.peep,kip_real_left,KC.smul_re,kip_pi,Finset.sum_eq_single j]
    · rw [Pi.single_eq_same,kip_kc,mul_comm (conj _),KC.mul_conj,KC.ofK_re,KC.sq_abs]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi,kip_zero_left]
    · simp
  have m : (2*mon (D.r+10*D.A))^3 * mon (2*D.A)^2 ≤ (kip2 y x).re := by
    rw [t.toChip.kip h.band.nice]
    apply s.lower (by price [D.apos])
    · intro a; rw [dot]; exact mul_nonneg (D.flash_nonneg _) (sq_nonneg _)
    · intro a ha; rw [dot,D.flash_one (θ := a.2.1-z.2.1) ((ha.2.1.high (by price [D.apos])).wrap_angle),one_mul]
      exact pow_le_pow_left₀ (mon_pos _).le (h.light px nz ha) _
  refine ⟨y,t,?_⟩
  have r : Low (3*D.r+34*D.A) (kip2 y x).re := by kgrow [m]
  intro hn
  exact r hn.re

theorem upgrade (px : Price p (D.film x))
    (hweak : ∀ {φ y}, D.Lobe w e φ y → Price (3*D.r+100*D.save) (kip2 y x)) :
    Price D.save (D.film x) := by
  by_contra bad
  have l : Low D.save (D.film x) := fun g => bad g.price
  obtain ⟨s,ps⟩ := between px l
  let t := mon (-s)
  have ex : ExactPrice 0 (D.film (t • x)) := by
    rw [map_smul]
    simpa only [neg_add_cancel] using (ExactPrice.mon (-s)).smul ps
  obtain ⟨z,j,nz⟩ : ∃ z j, ¬ Price D.A (D.film (t • x) z j) := by
    by_contra! g
    exact ex.low ((show Price D.A (D.film (t • x)) from g).high D.apos)
  obtain ⟨y,ty,hy⟩ := (h.smul t).strong ex.price nz
  apply hy
  rw [kip2_real_right]
  have le : s ≤ D.save := le_of_not_gt (fun h => l (ps.price.high h))
  exact ((Price.mon (-s)).smul (hweak ty)).high (by price [le,D.budget])

end Chip

theorem Sheet.upgrade (h : D.Sheet w x) (px : Price p (D.film x)) (hweak : D.Weak w x) :
    Price D.save (D.film x) := by
  have go e : Price D.save (D.film (D.scrap w e x)) := by
    by_cases hn : D.scrap w e x = 0
    · rw [hn,map_zero]; exact .zero
    have c := h.chip hn
    apply c.upgrade (h.scrap_pay px e)
    intro φ y ty
    have dot : (fun a => Pack.kip (D.film y a) (D.film (D.scrap w e x) a)) =
        fun a => Pack.kip (D.film y a) (D.film x a) := by
      funext a
      by_cases hz : D.film y a = 0
      · simp [hz]
      rw [h.scrap_film,ite_eq_left (ty.toChip.tag hz)]
    have k : kip2 y (D.scrap w e x) = kip2 y x := by
      rw [ty.toChip.kip c.band.nice,ty.toChip.kip h.band.nice]
      rw [filmIP_eq,filmIP_eq,dot]
    rw [k]
    exact hweak ty
  rw [← h.scrap_add,map_add]
  exact (go false).add (go true)

theorem Cabinet.upgrade [FitTheory] {X} (h : D.Cabinet X) (weak : ∀ w, D.Weak w (X w)) :
    Price D.save (D.films X) := by
  obtain ⟨_,p⟩ := D.top.solid.priced h
  exact fun w => (h.sheet w).upgrade (h.film_price p w) (weak w)

end Desk

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed
