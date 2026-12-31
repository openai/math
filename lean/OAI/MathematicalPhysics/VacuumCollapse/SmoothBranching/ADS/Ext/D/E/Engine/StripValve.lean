module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Ceremony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Propagating ceremonies and slicing through bare calls
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Through the bare nonlinearity at a single point

For estimates/conditions tested at one spatial point we can use
uniform polynomial approximation there. The coefficients are allowed
to depend on that point; in particular we can use the venue, a common
value for the family we are considering up to high price error. The
family can include any passive variables like oscillator clocks.
Only bounded quantities are used as factors.
-/

section
namespace Clay

open ZoomCalc Logic

variable [Zoom] {X : Type}

/-- A test space. -/
structure Ring (P : Space X) : Prop where
  const (c) : P (fun _ => c)
  add {f g} : P f → P g → P (f + g)
  mul {f g} : P f → P g → P (f * g)

/-- Bounded functions uniformly approximable to arbitrary price. -/
def close (P : Space X) : Space X :=
  fun f => (∃ q, Price q f) ∧ (∀ p, ∃ g, P g ∧ Price p (f - g))

variable {P : Space X} {f g : X → KC}

theorem close_in (hf : P f) {p} (h : Price p f) : close P f :=
  ⟨⟨_,h⟩, fun _ => ⟨_,hf,by rw [sub_self]; exact .zero⟩⟩

theorem of_close (h : close (close P) f) : close P f := by
  refine ⟨h.1,fun p => ?_⟩
  obtain ⟨_,⟨_,hy⟩,e⟩ := h.2 p
  obtain ⟨_,hz,e'⟩ := hy p
  exact ⟨_,hz,e.sub_trans e'⟩

namespace Ring
variable (h : Ring P)
include h

theorem neg (hf : P f) : P (-f) := by
  simpa only [show (fun _ : X => (-1:KC)) = -1 from rfl,neg_one_mul] using
    h.mul (h.const (-1)) hf

theorem sub (hf : P f) (hg : P g) : P (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add hf (h.neg hg)

theorem closure : Ring (close P) where
  const c := by
    obtain ⟨p,hp⟩ := exists_price c
    exact close_in (h.const c) (p := p) (fun _ => hp)
  add {f g} hf hg := by
    obtain ⟨q,hq⟩ := hf.1
    obtain ⟨r,hr⟩ := hg.1
    refine ⟨⟨min q r,(hq.mono (min_le_left ..)).add (hr.mono (min_le_right ..))⟩, fun p => ?_⟩
    obtain ⟨_,ha,e⟩ := hf.2 p
    obtain ⟨_,hb,e'⟩ := hg.2 p
    exact ⟨_,h.add ha hb,by rw [add_sub_add_comm]; exact e.add e'⟩
  mul {f g} hf hg := by
    obtain ⟨q,hq⟩ := hf.1
    obtain ⟨r,hr⟩ := hg.1
    refine ⟨⟨_,hq.mul hr⟩, fun p => ?_⟩
    obtain ⟨a,ha,e⟩ := hf.2 (max q (p - r))
    obtain ⟨b,hb,e'⟩ := hg.2 (p - q)
    refine ⟨_,h.mul ha hb,Price.sub_trans (b := a*g) ?_ ?_⟩
    · rw [← sub_mul]
      exact (e.mul hr).mono (sub_le_iff_le_add.mp (le_max_right ..))
    · have aq : Price q a := by
        simpa using hq.sub (e.mono (le_max_left ..))
      simpa only [mul_sub,add_sub_cancel,add_sub_cancel_right] using aq.mul e'

def rel : EE.Rel KC (X → KC) where
  r _ _ := P
  mono p _ := p
  add := h.add
  neg := h.neg
  mul := h.mul
  zero := h.const 0
  one := h.const 1
  half := by
    rw [show (EE.half : X → KC) = fun _ => EE.half from funext fun x =>
      EE.map_half (Pi.evalRingHom (fun _ => KC) x)]
    exact h.const _

end Ring

theorem gain (hg : close P g) {q r} (he : Price q (f-g)) (hr : 0 < r)
    (step : ∀ x p, q ≤ p → close P x → Price p (f-x) →
      ∃ y, close P y ∧ Price (p+r) (f-y)) :
    close P f := by
  obtain ⟨w,hw⟩ := hg.1
  refine of_close ⟨⟨min q w,?_⟩, fun u => ?_⟩
  · simpa using (he.mono (min_le_left ..)).add (hw.mono (min_le_right ..))
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-q)/r)
  suffices ∃ y, close P y ∧ Price (q+n*r) (f-y) by
    obtain ⟨_,hy,e⟩ := this
    exact ⟨_,hy,e.mono (by linarith only [(div_lt_iff₀ hr).mp hn])⟩
  clear hn
  induction n with
  | zero => exact ⟨_,hg,by simpa⟩
  | succ n ih =>
    obtain ⟨_,hx,e⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact step _ _ (le_add_of_nonneg_right (by positivity)) hx e

namespace Ring

variable (h : Ring P)
include h

theorem inverse (hf : close P f) {u v} {c : KC} (lc : Low u c)
    (b : ∀ x, Price v (c - f x)) (gap : u < v) :
    close P (fun x => (f x)⁻¹) := by
  have lf (x) : Low u (f x) :=
    fun hx => lc (by simpa using ((b x).high gap).add hx)
  have start : Price (-u) ((fun x => (f x)⁻¹) - (fun _ => (0:KC))) :=
    fun x => by simpa using (lf x).inv
  apply gain (h.closure.const 0) start (sub_pos.mpr gap)
  intro z p _ hz e
  refine ⟨_, h.closure.add hz (h.closure.mul (h.closure.const c⁻¹)
    (h.closure.sub (h.closure.const 1) (h.closure.mul hf hz))), fun x => ?_⟩
  have a := (e x).mul ((b x).div lc)
  change Price _ ((f x)⁻¹ - (z x + c⁻¹ * (1 - f x * z x)))
  convert a using 1
  change _ = ((f x)⁻¹ - z x) * _
  field_simp [lc.ne_zero,(lf x).ne_zero]
  ring

theorem root (hf : close P f) {u v} {c : KC} (hc : 0 < c.re) (lc : Low u c.re)
    (b : ∀ x, Price v (c - f x)) (gap : u < v) :
    close P (fun x => (f x).sqrt) := by
  have pos (x) : 0 < (f x).re := by
    have a := ((b x).re.high gap).abs_lt lc
    rw [abs_of_pos hc,KC.sub_re] at a
    linarith only [(abs_lt.mp a).2]
  have d x := price_sqrt_sub hc (pos x) lc (b x)
  apply gain (h.closure.const c.sqrt) (fun x => (d x).sub_symm)
    (show 0 < (v-u/2) - u/2 by linarith only [gap])
  intro z p hp hz e
  have l : Low (u/2) (2 * c.sqrt) := by
    simpa only [map_ofNat, zero_add] using (ExactPrice.complex (show (2:ℂ) ≠ 0 by norm_num)).low.mul
      ((low_of_re lc).csqrt hc)
  refine ⟨_, h.closure.add hz (h.closure.mul (h.closure.const (2*c.sqrt)⁻¹)
    (h.closure.sub hf (h.closure.mul hz hz))), fun x => ?_⟩
  have d' := (d x).sub_trans ((e x).mono hp)
  have a := (e x).mul (((d x).add d').div l)
  change Price _ ((f x).sqrt - (z x + (2*c.sqrt)⁻¹ * (f x - z x * z x)))
  convert a using 1
  change _ = ((f x).sqrt - z x) * _
  field_simp [((low_of_re lc).csqrt hc).ne_zero]
  linear_combination KC.sq_sqrt (pos x)

variable {r : Oracle} {a : Air} {x : K4} {g : X → MF}

omit h in
theorem price (hv : r.Valid) (hr : ∀ t, r.Ready .bare a (g t)) (t) :
    PairPay (10^6*r.w) (-r.w) (r.venue a x) (g t x) := by
  have v := (hv.patch a x).price x (by simp)
  have d : Price (10^6*r.w) (g t x - r.venue a x) := (hr t).price x
  refine ⟨v,?_, d.sub_symm.mono (by linarith only [hv.pos])⟩
  simpa using (d.mono (by linarith only [hv.pos])).add v

open EE.Spot

theorem bake (hv : r.Valid) (hr : ∀ t, r.Ready .bare a (g t))
    (hg : (close P).Matrix (fun t => g t x))
    (hd : ∀ i, (close P).Matrix (fun t => dm (g t) x i))
    (hdd : ∀ i j, (close P).Matrix (fun t => ddm (g t) x i j)) :
    (close P).Matrix (fun t => r.serve .bare a (g t) x) := by
  let R := h.closure.rel
  have hm : R.mat_pi 0 0 (fun t => g t x) := hg
  have det : close P (fun t => (g t x).det) := R.det_pi hm
  have b t := ((price (x := x) hv hr t).det hv.pos.le).diff
  have l : Low r.w (r.venue a x).det := by
    simpa using (low_of_re (hv.patch a x).low).neg
  have gap : r.w < -(4*r.w) + 10^6*r.w := by linarith only [hv.pos]
  have inv : (close P).Matrix (fun t => (g t x)⁻¹) := by
    have d := h.inverse det l b gap
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact fun i j => h.closure.mul d (R.adjugate_pi hm i j)
  have v : close P (fun t => Raw.vol (g t) x) :=
    h.root (h.closure.neg det) (hv.patch a x).pos (hv.patch a x).low
      (fun t => by simpa [sub_eq_add_neg,add_comm] using (b t).sub_symm) gap
  simp only [hv.bare]
  exact R.density_pi (Λ := 0) (μ := 0) (u := 0) (dg := 0) (ddg := 0)
    (Λ' := fun _ => r.Λ) (μ' := fun t => Raw.vol (g t) x)
    (u' := fun t => (g t x)⁻¹) (dg' := fun t => dm (g t) x) (ddg' := fun t => ddm (g t) x)
    (h.closure.const r.Λ) v hm inv hd hdd

theorem bake_of [RawTheory] (hv : r.Valid) (hr : ∀ t, r.Ready .bare a (g t))
    (hg : P.Matrix (fun t => g t x))
    (hd : ∀ i, P.Matrix (fun t => dm (g t) x i))
    (hdd : ∀ i j, P.Matrix (fun t => ddm (g t) x i j)) :
    (close P).Matrix (fun t => r.serve .bare a (g t) x) := by
  let f (t : X) (i j) (z : K × K4) := g t z.2 i j
  have u t i j : UniformZ r.w (f t i j) :=
    RawTheory.inert (RawTheory.uniform_matrix.mp (hr t).width i j)
  have p t i j : Price (-r.w) (f t i j) :=
    fun z => (price hv hr t).right i j
  have d t i j := RawTheory.dx_price (u t i j) (p t i j)
  exact h.bake hv hr
    (fun i j => close_in (hg i j) (fun t => p t i j (0,x)))
    (fun k i j => close_in (hd k i j) (fun t => d t i j k (0,x)))
    (fun k l i j => close_in (hdd k l i j) (fun t =>
      RawTheory.dx_price (RawTheory.dx (u t i j) l) (d t i j l) k (0,x)))

end Ring

end Clay
end

/-!
## Bare calls preserve ceremony
-/

section
namespace Strip

open ZoomCalc Place Aurora
open scoped ArrayFast
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom] [Socket]
variable {m : Menu} {b : Book}

variable [ArcTheory] [IntegrationTheory]

theorem dx_seat [ElemTheory] {y : Film m} {w} (hy : Film.Regular w y)
    (a θ x l i) :
    HasDifZ (fun z => seat y (a,θ,z) l) x (Pi.single i 1) (seat (Site.dx i y) (a,θ,x) l) := by
  have h (k) : Hol (fun z => y (a,k,z)) (disc w x) :=
    fun _ g s => hy.width.hol (a,k,x)
      ((Arc.const a).pair ((Arc.const k).pair g))
      (fun t ht => by rw [disc_prod,disc_prod]; exact ⟨mem_disc_self,mem_disc_self,s ht⟩)
  simp only [seat,fourierCoeffZ_apply,smul_eq_mul]
  refine (hasDifZ_integralZ_finite_hol (fun _ _ => (Hol.const _).mul (h _)) ?_
    (NearZ.disc w x) _).congr_value (integralZ_congr' fun z _ => ?_)
  · intro z _
    have hw : Lifts (waveZ (-l)) := ((LiftsOn.const (-l)).pairZ LiftsOn.id).wave
    exact (hw.mul (lifts_slice hy.width.lifts (a,θ,z))).mono (Set.subset_univ _)
  · exact ((HolAt.hasDifZ ⟨_,h (enc z.1 z.2 θ)⟩ (Pi.single i 1)).linear
      (LinearMap.mul K KC (waveZ (-l) z))).difZ

variable [RailTheory]

omit [Request] [Design] [Forecast] [Size] [Socket] [IntegrationTheory] in
private theorem wash_dif {c : Wash} {x : K → K4} {f : K → K4 → KC} {g : K → KC} {q : ℝ}
    {v : K4} (h : ∀ ⦃a⦄, Price q a → c.ok fun t => f t (x t + a))
    (d : ∀ t ∈ c.set, HasDifZ (f t) (x t) v (g t)) : c.ok g := by
  obtain ⟨w,p⟩ := exists_price v
  let u (n : ℕ) := mon (max (q-w) (n:ℝ))
  refine Wash.ok.lim (a := fun n t => (u n)⁻¹ • (f t (x t + u n • v) - f t (x t))) (fun n => ?_) ?_
  · simp only [Algebra.smul_def]
    have h0 : c.ok (fun t => f t (x t)) := by simpa using h .zero
    exact (Wash.ok.const _).mul ((h (((ExactPrice.mon _).price.smul p).mono
      (sub_le_iff_le_add.mp (le_max_left ..)))).sub h0)
  intro t ht p
  obtain ⟨r,H⟩ := d t ht p
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop r)] with n hn
  exact H _ ((ExactPrice.mon _).price.mono (le_max_of_le_right hn)) (mon_pos _).ne'

variable {o : Office b} {s : Show o.toJar} {τ : Season} {c : Ceremony b.page}

structure Orchestra (o : Office b) (s : Show o.toJar) (τ : Season)
    (c : Ceremony b.page) (y : K → Film b.page) : Prop where
  plays : ∀ t ∈ c.wash.set, o.space s τ (y t)
  sound : c.sound y

variable {y z : K → Film b.page}
variable (hc : c.Valid s) (hr : o.rig.Room .bare o.ether (o.space s τ))

include hc hr

theorem dx [ElemTheory] (hy : Orchestra o s τ c y) (i) :
    Orchestra o s τ c (fun t => Site.dx i (y t)) where
  plays t ht := hr.dx (hy.plays t ht) i
  sound := by
    intro p hp l hl
    obtain ⟨v,hv⟩ := hc.tiny
    let f (t : K) (X : K4) := p.dye t l *
      seat (y t) ((p.path t).1,(p.path t).2.1,X) (p.turn t l)
    apply wash_dif (x := fun t => (p.path t).2.2) (f := f) (q := v) (v := Pi.single i 1)
    · intro a ha
      have h := (hv ha hp).tunes
        (fun t ht _ _ => (hy.plays t ((hc.wash hp) ▸ ht)).1.carries)
        (fun p' hp' _ => hy.sound p' hp') l hl
      exact h.congr fun t _ => by simp only [Hop.run,Hop.shift,one_mul]; rfl
    · intro t ht
      exact (dx_seat (hy.plays t ((hc.wash hp) ▸ ht)).1.regular _ _ _ _ i).linear
        (LinearMap.mul K KC (p.dye t l))

section
omit [ArcTheory] [RailTheory] [IntegrationTheory]

omit hc in
theorem add_play {u v} (hu : o.space s τ u) (hv : o.space s τ v) : o.space s τ (u+v) :=
  Hull.Stable.add (f := fun _ => u) (g := fun _ => v) hr.full.stable hu hv

omit hc in
theorem add (hy : Orchestra o s τ c y) (hz : Orchestra o s τ c z) :
    Orchestra o s τ c (y+z) :=
  ⟨fun t ht => add_play hr (hy.plays t ht) (hz.plays t ht), hy.sound.add hz.sound⟩

theorem const [FourierTheory] (a : KC) : Orchestra o s τ c (fun _ _ => a) := by
  have h : o.space s τ (fun _ => a * 1) :=
    Hull.Stable.smul (f := 1) hr.full.stable a hr.full.one
  exact ⟨fun _ _ => by simpa using h, hc.plain (fun _ _ => .const a)⟩

theorem mul [ScanTheory] (hy : Orchestra o s τ c y) (hz : Orchestra o s τ c z) :
    Orchestra o s τ c (y*z) where
  plays t ht := hr.full.mul (hy.plays t ht) (hz.plays t ht)
  sound := by
    intro p hp
    have hs := hc.valid.scans hp
    refine tunes_mul hs (hy.sound p hp) (hz.sound p hp)
      (fun t ht => ⟨_, (hy.plays t ((hc.wash hp) ▸ ht)).1.regular⟩)
      (fun t ht => ⟨_, (hz.plays t ((hc.wash hp) ▸ ht)).1.regular⟩) ?_
    intro t ht j k hj hk ny nz
    exact hc.valid.dye hp t ht hj hk
      ((hy.plays t ((hc.wash hp) ▸ ht)).1.carries ((hs.lat ht j).mpr hj) ny)
      ((hz.plays t ((hc.wash hp) ▸ ht)).1.carries ((hs.lat ht k).mpr hk) nz)

end

omit hc hr

/-- Restricted sample points at fixed d. -/
abbrev Samples (c : Ceremony m) := c.wash.set × Label m

def music (o : Office b) (s : Show o.toJar) (τ : Season)
    (c : Ceremony b.page) (d : PixelSite) : Space (Samples c) :=
  fun f => ∃ y, Orchestra o s τ c y ∧ f = fun u => y u.1 (atSlot d u.2)

include hc hr

variable [ScanTheory] [FourierTheory]

omit [IntegrationTheory] [RailTheory] [ArcTheory] in
theorem ring (d) : Clay.Ring (music o s τ c d) where
  const a := ⟨_,const hc hr a,rfl⟩
  add := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,g,rfl⟩; exact ⟨_,add hr h g,rfl⟩
  mul := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,g,rfl⟩; exact ⟨_,mul hc hr h g,rfl⟩

omit hr [ScanTheory] [IntegrationTheory] in
theorem of_music (hl : ∀ t ∈ c.wash.set, Lifts (y t))
    (hm : ∀ d, Clay.close (music o s τ c d) (fun u => y u.1 (atSlot d u.2))) :
    c.sound y := by
  refine hc.approx hl fun d => ?_
  have h (n : ℕ) : ∃ z, Orchestra o s τ c z ∧ ∀ t ∈ c.wash.set, ∀ l,
      Price n (z t (atSlot d l) - y t (atSlot d l)) := by
    obtain ⟨_,⟨_,g,rfl⟩,p⟩ := (hm d).2 n
    exact ⟨_,g, fun t ht l => Price.sub_symm (p (⟨t,ht⟩,l))⟩
  choose z g p using h
  refine ⟨z, fun n => (g n).sound,
    fun t ht n => ((g n).plays t ht).1.regular.width.lifts,
    fun t ht q => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop q)] with n hn
  exact fun l _ => (p n t ht l).mono hn

theorem serve [ElemTheory] [RawTheory] {g F : K → packet b.page}
    (hv : o.oracle.Valid)
    (hg : ∀ t ∈ c.wash.set, (o.house s τ).Has (g t))
    (hf : ∀ t ∈ c.wash.set, (o.house s τ).Has (F t))
    (ready : ∀ t ∈ c.wash.set, ∀ a k,
      o.oracle.Ready .bare a (fun X => g t a (k,X)))
    (eq : F = fun t a z => o.oracle.serve .bare a (fun X => g t a (z.1,X)) z.2)
    (h : c.matrix g) : c.matrix F := by
  have hg' i j : Orchestra o s τ c (fun t z => g t z.1 z.2 i j) :=
    ⟨fun t ht => hg t ht i j,h i j⟩
  intro i j
  apply of_music (o := o) (τ := τ) hc
    (fun t ht => (hf t ht i j).1.regular.width.lifts)
  subst F
  intro d
  exact (ring hc hr d).bake_of (a := d.1) (x := d.2.2)
    (g := fun u x => g u.1 d.1 ((atSlot d u.2).2.1,x))
    hv (fun u => ready _ u.1.property _ _)
    (fun i j => ⟨_,hg' i j,rfl⟩)
    (fun k i j => ⟨_,dx hc hr (hg' i j) k,rfl⟩)
    (fun k l i j => ⟨_,dx hc hr (dx hc hr (hg' i j) l) k,rfl⟩)
    i j

end Strip
end

/-!
## Ceremonies through the bare solve
-/

section
namespace Strip

open ZoomCalc Place Aurora
open scoped ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom] [Socket]
variable {m : Menu}

variable {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season}

section
variable (o : Office b) (date : Option ℕ)
abbrev fuel (b : Book) := Fuel (Fin (G.dim b.page))
abbrev pot := o.rig.furnace (.mac date)
abbrev turn := (pot o date).stage .bare
abbrev motion := (pot o date).solve .bare
abbrev taste (k : fuel b) := (pot o date).serve .bare k.1
end

variable {date : Option ℕ}

/-- Properties of an iterate needed to keep stepping under
additional tests. -/
structure Prepared (o : Office b) (s : Show o.toJar) (τ : Season)
    (date : Option ℕ) (k : fuel b) (y : packet b.page) : Prop where
  osc (a) : Clock.osc (y a) = y a
  out : (o.house s τ).Has y ∧ Hushed y
  food : (o.house s τ).Has (taste o date k y) ∧ Hushed (taste o date k y)
  field : (o.house s τ).Has (overlay k.1 y)
  ready : ∀ a l, o.oracle.Ready .bare a (fun x => overlay k.1 y a (l,x))

theorem Prepared.lifts {k y} (h : Prepared o s τ date k y) :
    Lifts (Function.uncurry y) :=
  LiftsOn.matrix fun i j => (h.out.1 i j).1.regular.width.lifts

structure Cooking (o : Office b) (s : Show o.toJar) (τ : Season)
    (date : Option ℕ) (k : fuel b) : Prop where
  step (n) : Prepared o s τ date k (turn o date k n)
  end_ : Prepared o s τ date k (motion o date k).y
  lim : Convs (turn o date k) (motion o date k).y

theorem cook [Axis.Theory] [VentTheory] [BoilerTheory] [AfterTheory]
    (ho : o.Hot) (hg : o.Guarded) (hs : s.Valid) (ht : τ.Valid)
    {k} (hk : o.Filtered s τ date k) :
    Cooking o s τ date k := by
  obtain ⟨g,t,r,q,p⟩ := hk
  have lit : (o.tent s τ g).Lit (pot o date) .bare :=
    ho.sound.lit ((hg.corner hs ht t).place (by simp) r)
  have inc {y} (hy : (o.tent s τ g).Has y) :
      (o.house s τ).Has y ∧ Hushed y :=
    ⟨fun i j => (hy i j).1, fun i j => q _ (hy i j)⟩
  have prep {y} (hy : (o.tent s τ g).Wave y)
      (pr : Price ((pot o date).oracle.floor .bare) y) :
      Prepared o s τ date k y := by
    have done := lit.warm.hot (lit.done p.metric hy pr)
    refine ⟨hy.osc, inc hy.has, inc done.F, (inc ?_).1, done.ready⟩
    intro i j
    exact Hull.Stable.add
      (f := fun _ z => k.1 z.1 z.2.2 i j)
      (g := fun _ z => y z.1 z.2 i j)
      lit.full.stable (p.metric.1 i j) (hy.has i j)
  exact ⟨fun n => prep (lit.stage_wave p n) (lit.stage_price p n),
    prep (lit.ticket p).graded.y (lit.price_y p),
    lit.converges p⟩

theorem playing [ArcTheory] [IntegrationTheory] [RailTheory] [ScanTheory]
    [FourierTheory] [ElemTheory] [RawTheory]
    (hv : o.oracle.Valid)
    (hr : o.rig.Room .bare o.ether (o.space s τ))
    {c : Ceremony b.page} (hc : c.Valid s) (ha : o.Angled s τ c)
    {k : K → fuel b} (hk : ∀ t ∈ c.wash.set, Cooking o s τ date (k t))
    (hm : c.matrix (fun t a => inert ((k t).1 a))) (hd : c.matrix (fun t => (k t).2)) :
    c.matrix (fun t => (motion o date (k t)).y) ∧
    c.matrix (fun t => (motion o date (k t)).F) := by
  have food {y : K → packet b.page}
      (p : ∀ t ∈ c.wash.set, Prepared o s τ date (k t) (y t)) (hy : c.matrix y) :
      c.matrix (fun t => taste o date (k t) (y t)) :=
    serve hc hr hv (fun t ht => (p t ht).field)
      (fun t ht => (p t ht).food.1) (fun t ht => (p t ht).ready) rfl (hm.add hy)
  have it (n) : c.matrix (fun t => turn o date (k t) n) := by
    induction n with
    | zero =>
      simp only [turn, Furnace.stage_zero]
      exact Ceremony.matrix.zero
    | succ n ih =>
      have p t ht := (hk t ht).step n
      have C := ha.C date (fun t ht => (p t ht).out) ih
      have T := ha.T date (fun t ht => (p t ht).food) (food p ih)
      refine hc.congr ((hd.add C).sub T) fun t ht => ?_
      funext a
      dsimp only [Pi.sub_apply,Pi.add_apply]
      rw [(p t ht).osc a]
      exact congrFun ((pot o date).stage_next .bare (k t) n).symm a
  have h : c.matrix (fun t => (motion o date (k t)).y) :=
    hc.lim (fun t ht n => ((hk t ht).step n).lifts) (fun t ht => (hk t ht).end_.lifts)
      (fun t ht a q => ((hk t ht).lim q).mono fun _ e => e a) it
  exact ⟨h,hc.congr (food (fun t ht => (hk t ht).end_) h)
    (fun t _ => ((pot o date).solve_F .bare (k t)).symm)⟩

section
open EE.Spot
variable {U : Set K4} (hu : ∀ x ∈ U, ∃ p : ℝ, disc p x ⊆ U)
include hu

omit [Request] [Design] [Forecast] [Size] [Socket] in
theorem local_entry {r : Oracle} (hv : r.Valid)
    (a a') {g g'} (h : Set.EqOn g g' U) :
    Set.EqOn (r.serve .bare a g) (r.serve .bare a' g') U := by
  have e {f f' : K4 → KC} (h : Set.EqOn f f' U) {x} (hx : x ∈ U) (v) :
      difZ f x v = difZ f' x v := by
    obtain ⟨p,hp⟩ := hu x hx
    apply difZ_congr
    filter_upwards [disc_mem_nhdsZ p] with z hz using h (hp hz)
  have d : Set.EqOn (dm g) (dm g') U := by
    intro x hx
    ext j l n : 2
    exact e (f := fun z => g z l n) (f' := fun z => g' z l n) (by intro z hz; simp only [h hz]) hx _
  have dd : Set.EqOn (ddm g) (ddm g') U := by
    intro x hx
    ext i j l n : 3
    exact e (f := fun z => dm g z j l n) (f' := fun z => dm g' z j l n)
      (by intro z hz; simp only [d hz]) hx _
  intro x hx
  simp only [hv.bare, Raw.E, EE.Spot.density, Raw.vol, h hx,d hx,dd hx]

theorem slicing (hv : o.oracle.Valid) (hs : o.Shunt s τ)
    {a a' θ θ' z} {k k'} (hk : Cooking o s τ none k) (hk' : Cooking o s τ none k')
    (e : Set.EqOn (k.1 a) (k'.1 a') U) (h : Slice U a a' θ θ' z k.2 k'.2) :
    Slice U a a' θ θ' z (motion o none k).y (motion o none k').y ∧
    Slice U a a' θ θ' z (motion o none k).F (motion o none k').F := by
  have food {y y'} (hy : Slice U a a' θ θ' z y y') :
      Slice U a a' θ θ' z (taste o none k y) (taste o none k' y') := by
    intro x hx v
    refine local_entry hu hv a a' (fun _ hz => ?_) hx
    exact congrArg₂ (· + ·) (e hz) (hy hz v)
  have it (n) : Slice U a a' θ θ' z (turn o none k n) (turn o none k' n) := by
    induction n with
    | zero =>
      simp only [turn, Furnace.stage_zero]
      intro _ _ _; rfl
    | succ n ih =>
      have p := hk.step n
      have q := hk'.step n
      intro x hx v
      have C := (hs.CT p.out.1 p.out.2 q.out.1 q.out.2 ih).1 hx v
      have T := (hs.CT p.food.1 p.food.2 q.food.1 q.food.2 (food ih)).2 hx v
      dsimp only at C
      rw [p.osc, q.osc] at C
      simp only [turn, Furnace.stage_next]
      exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (h hx v) C) T
  have m : Slice U a a' θ θ' z (motion o none k).y (motion o none k').y := by
    intro x hx v
    apply Convs.uniq (f := fun n => turn o none k n a (pack (v,θ),x))
    · exact fun p => (hk.lim p).mono fun _ q => q a _
    · exact fun p => (hk'.lim p).mono fun n q => by dsimp only; rw [it n hx v]; exact q a' _
  refine ⟨m,?_⟩
  simp only [motion,Furnace.solve_F]
  exact food m

end

omit [Request] [Design] [Forecast] [Size] [Socket] [Zoom] in
public theorem makeCeremonyTheory
    [Axis.Theory] [VentTheory] [BoilerTheory] [AfterTheory]
    [ArcTheory] [IntegrationTheory] [RailTheory] [ScanTheory]
    [FourierTheory] [ElemTheory] [RawTheory] :
    CeremonyTheory where
  valve ho hg hs ht sh :=
    ⟨fun _ _ hc ha _ hk =>
        playing ho.sound.valid (ho.room hs ht) hc ha
          (fun t h => cook ho hg hs ht (hk t h)),
      fun hk hk' _ _ _ _ _ _ hu => slicing hu ho.sound.valid sh
        (cook ho hg hs ht hk) (cook ho hg hs ht hk')⟩

end Strip
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Strip.makeCeremonyTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
