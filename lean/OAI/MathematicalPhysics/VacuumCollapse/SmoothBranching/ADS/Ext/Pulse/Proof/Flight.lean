module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSpark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Proof of transmission: long moves and preparation for short moves

See `K.Pulse` for motivation and definitions. Here we establish:

* carrier and geometry facts;
* a Fourier-and-nonstationary-phase cancellation test;
* tools for working in slope coordinates, including consequences
  of the microscopic test;
* that with the pulse conditions, a sufficiently **long** move
  vanishes;
* preparation for short moves. We'll use an admission predicate
  `Clear` for working in slope coordinates with clocks. It's
  compatible with Taylor expansion in slope and action time.
  `short_reduce` reduces the short case to pieces localized in speed.

Later we'll handle short moves by local expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pulse.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc ChirpPair DSL Hull

variable [Zoom] {α β ρ : Type} {ι : α → Type}
variable {a : Action ι} {r s q η cost j : ℝ} {e : Palette β ρ} {m : Move}
variable {P : Ground β ρ → Prop} {V : Sheet β ι ρ → Prop} {Y : Sheet β ι ρ}
variable {n : ℕ} {p : β → Site ι ρ → K}

/-! ## Carrier -/

theorem tint (c : KC) (μ : MeasureZ K) (f : K → KC) :
    ∫ᶻ x, c * f x ∂μ = c * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mul K KC c)).symm

theorem signal_carrier [FourierTheory] (Y : Sheet β ι ρ) : Signal (Action.carrier ι) Y where
  periodic b z t u hu := by
    dsimp only
    rw [Action.act_carrier, Action.act_carrier, KC.wave_add_int _ (cartInt_k.mp hu)]
  mean b z := by
    simp only [Action.act_carrier, mul_comm _ (Y b z), tint]
    have h : (∫ᶻ t, KC.wave t ∂unitZ) = 0 := by
      simpa only [waveZ, pairZ_k, one_mul, one_ne_zero, ite_false] using
        unitZ_waveZ (cartInt_k.mpr IntK.one)
    rw [h, mul_zero]

theorem rotate_carrier {H} (v : Stable V) : Rotate (Action.carrier ι) H V where
  gen {F} hf := by
    have he : (Action.carrier ι).gen F = difZ KC.wave 0 1 • F := by
      funext b z
      simp only [Action.gen, Action.act_carrier, Pi.smul_apply, smul_eq_mul,
        mul_comm _ (F b z), scale_dif]
    rw [he]
    exact v.smul _ hf
  conv {F ψ} hf _ _ d := by
    have he : (Action.carrier ι).conv ψ d F = (∫ᶻ t, ψ t * KC.wave (d * t)) • F := by
      funext b z
      simp only [Action.conv, Action.act_carrier, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      simp only [mul_comm _ (F b z), tint]
    rw [he]
    exact v.smul _ hf

/-! ## Geometry -/

theorem cheap [ChartTheory] [Finite ρ] (h : e.Quality q η cost)
    (hr : 2 * q ≤ r) (hb : q + e.band ≤ r)
    (b v l) : Cheap r e b v l := by
  have hw := h.vision.warp b
  have hq : q ≤ r := by linarith only [hr, h.nonneg]
  have line (w : K) {p p' : ℝ} (le : p ≤ p') :
      Set.MapsTo (fun y => (l, y)) (disc p' w) (disc p (l, w)) := by
    rw [disc_prod]
    exact fun _ hy => ⟨mem_disc_self, disc_anti le hy⟩
  constructor
  · exact fun w => ((hw.rich v).g.hol _).comp ((Hol.const l).pair .id)
      (line w (by linarith only [hb]))
  · intro w
    have lm {p : ℝ} (le : p ≤ r) :
        Set.MapsTo (fun y => (v, l, y)) (disc r w) (disc p (v, l, w)) := by
      rw [disc_prod]
      exact fun _ hy => ⟨mem_disc_self, line w le hy⟩
    exact ((h.chart b).light.hol _).comp
      ((hw.unbend.hol _).comp ((Hol.const v).pair ((Hol.const l).pair .id)) (lm hq))
      ((hw.maps_unbend h.nonneg _).comp (lm (by linarith only [hr])))
  · exact fun side w => (((hw.rich v).limit side).hol _).comp ((Hol.const l).pair .id) (line w hq)

/-! ## Nonstationarity in a periodic family

We Fourier analyze a moving-frame holomorphicity condition.
Intuitively, each nonzero Fourier mode is riding a sufficiently
steep local plane wave to cancel in the integral.
-/

structure Fast (f : K → K → KC) : Prop where
  lifts : Lifts (Function.uncurry f)
  periodic (y) : PeriodicZ (f y)
  mean (y) : ∫ᶻ t, f y t ∂unitZ = 0
  slide (y t) : f y t ≠ 0 → ∃ (r s : ℝ) (u : K), r < s ∧ Low (-s) u ∧
    ∀ t', Hol (fun z => f z (t' + -(u * z))) (disc r y)

theorem bound_support {F : K → KC} {R : K} (hs : ∀ y, F y ≠ 0 → |y| ≤ R) :
    BoundSupportZ F := by
  obtain ⟨p, hp⟩ := exists_price R
  exact ⟨p, fun y hn => hp.of_abs_le ((hs y hn).trans (le_abs_self _))⟩

theorem box_support [IntegrationTheory] {F : K → KC} {R : K} (hR : 0 ≤ R) (hf : Lifts F)
    (hs : ∀ y, F y ≠ 0 → |y| ≤ R) :
    integralZ volumeZ F = integralZ (boxZ (-R) R) F := by
  have le : -R ≤ R := (neg_nonpos.mpr hR).trans hR
  refine volumeZ_eq_boxZ hf ?_ ?_
  · exact fun _ => le
  intro y hy
  rw [boxZ_set_k, Set.uIcc_of_le le]
  exact abs_le.mp (hs y hy)

namespace Fast

variable {f : K → K → KC} {k y : K}

private theorem low_mode (hk : CartInt k) (hne : k ≠ 0) : Low 0 k := by
  rw [cartInt_k] at hk
  apply (show Low 0 (1 : K) by zprice []).of_abs_le
  rw [abs_one]
  rcases hne.lt_or_gt with h|h
  · rw [abs_of_neg h]
    linarith only [hk.add_one_le .zero h]
  · rw [abs_of_pos h]
    simpa only [zero_add] using IntK.zero.add_one_le hk h

private theorem exists_nonzero (hn : fourierCoeffZ (f y) k ≠ 0) : ∃ t, f y t ≠ 0 := by
  by_contra! h
  exact hn (by rw [funext h, fourierCoeffZ_zero])

variable [FourierTheory]

private theorem nsp (h : Fast f) (hk : CartInt k) (hn : fourierCoeffZ (f y) k ≠ 0) :
    ∃ r, NonstationaryZ r (fun z => fourierCoeffZ (f z) k) y := by
  have kne : k ≠ 0 := by
    rintro rfl
    exact hn (by rw [fourierCoeffZ_zero_index, h.mean])
  obtain ⟨t, ht⟩ := exists_nonzero hn
  obtain ⟨r, s, u, hrs, hu, hol⟩ := h.slide _ _ ht
  have low : Low (-s) (2 * K.pi * k * u) := by zprice [hu, low_mode hk kne]
  refine ⟨r, NonstationaryZ.of_demod_k (fun hp => (hp.le low).not_gt (neg_lt_neg hrs)) ?_⟩
  have fl z : Lifts (f z) := ((LiftsOn.const z).pair .id).post h.lifts
  let g (z t : K) := f z (t + -(u * z))
  have gl z : Lifts (g z) := (LiftsOn.id.add (.const _)).post (fl z)
  have gp z : PeriodicZ (g z) := by
    intro t a ha
    unfold g
    rw [add_right_comm, h.periodic z _ _ ha]
  have gh : Hol (fun z => fourierCoeffZ (g z) k) (disc r y) := by
    intro c hc hm
    exact (arc_iff_fourierCoeffZ (f := fun x => g (c x)) (fun _ _ => gl _) (fun _ _ => gp _)).mp
      (fun t => (hol t).arc hc hm) k hk
  refine gh.congr (fun z _ => ?_)
  dsimp only [g]
  rw [fourierCoeffZ_translate (fl z) (h.periodic z) _ hk, waveZ, pairZ_k, KC.wave]
  rw [show 2*K.pi * (k * -(u*z)) = -(2*K.pi*k*u)*z by ring]

variable [GenericTheory] [IntegrationTheory] [OscTheory]

theorem cancel (h : Fast f) {R : K} (hR : 0 ≤ R)
    (hs : ∀ y t, f y t ≠ 0 → |y| ≤ R) (t : K) :
    ∫ᶻ y, f y t = 0 := by
  let μ := boxZ (-R) R
  let g (t : K) := ∫ᶻ y, f y t ∂μ
  have sw (U) : LiftsOn (fun z : K × K => f z.2 z.1) U :=
    (LiftsOn.id.snd.pair LiftsOn.id.fst).post h.lifts
  have gl : Lifts g := LiftsOn.integralZ_finite (sw _)
  have gp : PeriodicZ g := fun t a ha =>
    integralZ_congr' (fun y _ => h.periodic y t a ha)
  have hl : Lifts (fun y => f y t) := (LiftsOn.id.pair (.const t)).post h.lifts
  rw [box_support hR hl (fun y => hs y t)]
  suffices g = fun _ => 0 from congrFun this t
  refine fourierCoeffZ_inj gl gp (.const _) (fun _ _ _ => rfl) (fun k hk => ?_)
  have kl : Lifts (fun y => fourierCoeffZ (f y) k) :=
    liftsOn_fourierCoeffZ (h.lifts.mono (Set.subset_univ _)) (.const _)
  have ks (y) (hy : fourierCoeffZ (f y) k ≠ 0) : |y| ≤ R := by
    obtain ⟨t, ht⟩ := exists_nonzero hy
    exact hs y t ht
  rw [fourierCoeffZ_zero, fourierCoeffZ_apply]
  calc
    _ = ∫ᶻ t, (∫ᶻ y, waveZ (-k) t * f y t ∂μ) ∂unitZ :=
      integralZ_congr' (fun _ _ => (tint _ _ _).symm)
    _ = ∫ᶻ y, fourierCoeffZ (f y) k ∂μ := by
      simp only [fourierCoeffZ_apply, smul_eq_mul]
      apply integralZ_swap_finite
      simp only [waveZ, pairZ_k]
      exact ((LiftsOn.const _).mul LiftsOn.id.fst).wave.mul (sw _)
    _ = ∫ᶻ y, fourierCoeffZ (f y) k := (box_support hR kl ks).symm
    _ = 0 := volumeZ_eq_zero_of_nonstationary kl (bound_support ks)
      (fun _ hn => nsp h hk hn)

end Fast

/-! ## Slope coordinates

For the actual integrals we use the child chart and a variable child slope
`y`. Put all coordinates including slope into a tuple (`Seat`).
-/

abbrev Seat (ι : α → Type) (ρ : Type) :=
  Clocks ι × (ρ → K) × Coord K

namespace seat

def v (z : Seat ι ρ) : ρ → K := z.2.1
def launch (z : Seat ι ρ) : Launch K := z.2.2.1
def w (z : Seat ι ρ) : K := z.2.2.2
def setW (z : Seat ι ρ) (y : K) : Seat ι ρ := (z.1, v z, launch z, y)

variable (e) (b : β)

def visit (z : Seat ι ρ) : Site ι ρ := site e b (v z) (launch z) z.1 (w z)

def flag (n : ℕ) (b : β) (z : Seat ι ρ) : KC :=
  flare n (light e b (v z) (launch z) (w z))

def guardFlag (m : Move) (b : β) (z : Seat ι ρ) : KC :=
  flare m.guard ((e.warp b (v z)).limit m.side z.2.2)

def g (z : Seat ι ρ) : K := (e.warp b (v z)).g z.2.2
def slopeG (z : Seat ι ρ) : K := (e.warp b (v z)).gSlope z.2.2

end seat
open seat

def weight (e : Palette β ρ) (m : Move) (b : β) (z : Seat ι ρ) : KC :=
  flag e m.child b z * guardFlag e m b z

/-- Weighted child. -/
def cargo (e : Palette β ρ) (m : Move) (Y : Sheet β ι ρ) : InkOn β ι ρ :=
  fun b z => weight e m b z * Y b (visit e b z)

/-- Also bring along a signature power for use in expansion. -/
def enriched (e : Palette β ρ) (m : Move) (Y : Sheet β ι ρ) (k : ℕ) : InkOn β ι ρ :=
  fun b z => cargo e m Y b z * (g e b z : KC) ^ k

def shape (e : Palette β ρ) (m : Move) (b : β) (z : Seat ι ρ) (y : K) : KC :=
  kernel (fun u => g e b (setW z u)) m.kernel m.scale (w z) y

def flight (e : Palette β ρ) (m : Move) (Y : Sheet β ι ρ) : InkOn β ι ρ :=
  fun b z => ∫ᶻ y, shape e m b z y * cargo e m Y b (setW z y)

theorem apply_eq :
    e.apply m Y = e.stamp m.root (e.bend (flight e m Y)) := rfl

variable {F : InkOn β ι ρ} {b : β} {z : Seat ι ρ}

def play (a : Action ι) (F : InkOn β ι ρ) (b : β) (z : Seat ι ρ)
    (c : K × K) : KC :=
  a.act c.2 F b (setW z c.1)

section
variable {X : Type} (a : Action ι) (F : β → Clocks ι × X → KC) (b : β) (z : Clocks ι × X)

theorem act_zero : a.act 0 F b z = F b z := by simp [Action.act, Action.shift]

theorem act_add (t u : K) :
    a.act (t+u) F b z = KC.wave (a.freq*t) * a.act u F b (a.shift t z) := by
  simp only [Action.act, Action.shift, mul_add, KC.wave_add, mul_assoc, add_smul, add_assoc]
end

theorem play_zero {y : K} : play a F b z (y, 0) = F b (setW z y) :=
  act_zero ..

theorem play_cargo {y t : K} :
    play a (cargo e m Y) b z (y, t) =
      weight e m b (setW z y) * a.act t Y b (visit e b (setW z y)) :=
  mul_left_comm ..

theorem play_enriched {k : ℕ} {y t : K} :
    play a (enriched e m Y k) b z (y, t) =
      play a (cargo e m Y) b z (y, t) * (g e b (setW z y) : KC)^k :=
  (mul_assoc ..).symm

theorem shape_bound (hm : m.Legal e.band) {y} (hy : shape e m b z y ≠ 0) :
    |y - w z| ≤ 2 * m.scale :=
  hm.disk.bound hm.scale hy

theorem abs_shape_bound (hm : m.Legal e.band) {y} (hy : shape e m b z y ≠ 0) :
    |y| ≤ 2 * m.scale + |w z| :=
  calc
    _ ≤ |y - w z| + |w z| := by
      simpa only [sub_add_cancel] using abs_add_le (y-w z) (w z)
    _ ≤ _ := add_le_add_left (shape_bound hm hy) _

/-! ### Liftability -/

theorem set_lifts : Lifts (fun c : Seat ι ρ × K => setW c.1 c.2) :=
  LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
    (LiftsOn.id.fst.snd.snd.fst.pair LiftsOn.id.snd))

theorem shift_lifts : Lifts (fun c : Seat ι ρ × K => a.shift c.2 c.1) :=
  (LiftsOn.id.fst.fst.add (LiftsOn.id.snd.smul (.const a.vel))).pair LiftsOn.id.fst.snd

theorem play_lifts (h : Lifts (F b)) :
    Lifts (fun c : Seat ι ρ × K × K => play a F b c.1 c.2) :=
  ((LiftsOn.const a.freq).mul LiftsOn.id.snd.snd).wave.mul
    (((((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).post set_lifts).pair
      LiftsOn.id.snd.snd).post shift_lifts).post h)

section
variable [ChartTheory] [Finite ρ]

section
variable (h : e.Quality q η cost)
include h

theorem visit_lifts : Lifts (visit (ι := ι) e b) :=
  LiftsOn.id.fst.pair ((LiftsOn.id.snd.post (h.vision.warp b).unbend.lifts).post
    (h.vision.chart b).embark.lifts)

theorem flag_lifts : Lifts (flag (ι := ι) e n b) :=
  ((LiftsOn.id.snd.post (h.vision.warp b).unbend.lifts).post
    (h.chart b).light.lifts).post (flare_uniform n).lifts

omit [ChartTheory] [Finite ρ] in
theorem limit_uniform (b) (side : Side) :
    UniformZ q (fun c : (ρ → K) × Coord K => (e.warp b c.1).limit side c.2) := by
  cases side
  · exact (h.warp b).plus
  · exact (h.warp b).minus

theorem cargo_lifts (hy : Lifts (Y b)) : Lifts (cargo e m Y b) :=
  ((flag_lifts h).mul ((LiftsOn.id.snd.post (limit_uniform h b m.side).lifts).post
    (flare_uniform _).lifts)).mul ((visit_lifts h).post hy)

omit [ChartTheory] [Finite ρ] in
theorem g_lifts : Lifts (g (ι := ι) e b) :=
  LiftsOn.id.snd.post (h.warp b).g.lifts

theorem slope_lifts : Lifts (slopeG (ι := ι) e b) :=
  LiftsOn.id.snd.post (h.vision.warp b).gSlope.lifts

theorem enriched_lifts (hy : Lifts (Y b)) (k : ℕ) : Lifts (enriched e m Y k b) :=
  (cargo_lifts h hy).mul ((g_lifts h).ofK.pow k)

omit [ChartTheory] [Finite ρ] in
theorem shape_joint (hm : m.Legal e.band) :
    Lifts (fun c : Seat ι ρ × K => shape e m b c.1 c.2) :=
  ((LiftsOn.const m.scale⁻¹).smul ((LiftsOn.id.snd.pair (set_lifts.post (g_lifts h))).sub
    (LiftsOn.id.fst.snd.snd.snd.pair (LiftsOn.id.fst.post (g_lifts h))))).post
    hm.disk.uniform.lifts

omit [ChartTheory] [Finite ρ] in
theorem shape_lifts (hm : m.Legal e.band) : Lifts (shape e m b z) :=
  ((LiftsOn.const z).pair .id).post (shape_joint h hm)

end

variable [ArcTheory]

theorem enriched_local [Finite α] [∀ i, Finite (ι i)]
    (h : e.Quality q η cost) (hy : ∀ z, HolAt (Y b) z) (k : ℕ) :
    HolAt (enriched e m Y k b) z := by
  have u : HolAt (fun z : Seat ι ρ => Warp.unbendAt (e.warp b) z.2) z :=
    HolAt.comp ⟨_, (h.vision.warp b).unbend.hol _⟩ HolAt.id.snd
  have visit : HolAt (visit e b) z :=
    HolAt.id.fst.pair (HolAt.comp ⟨_, (h.vision.chart b).embark.hol _⟩ u)
  have flag : HolAt (flag e m.child b) z :=
    (HolAt.comp ⟨_, (flare_uniform m.child).hol _⟩ (HolAt.comp ⟨_, (h.chart b).light.hol _⟩ u) : _)
  have guard : HolAt (guardFlag e m b) z :=
    (HolAt.comp ⟨_, (flare_uniform m.guard).hol _⟩
      (HolAt.comp ⟨_, (limit_uniform h b m.side).hol _⟩ HolAt.id.snd) : _)
  have g : HolAt (g e b) z :=
    (HolAt.comp ⟨_, (h.warp b).g.hol _⟩ (HolAt.id (x := z)).snd : _)
  exact ((flag.mul guard).mul ((hy _).comp visit)).mul
    ((g.linear (Algebra.linearMap K KC)).pow k)

omit [ChartTheory] in
theorem play_local [ElemTheory] [Finite α] [∀ i, Finite (ι i)]
    (hf : ∀ z, HolAt (F b) z) (c : K × K) : HolAt (play a F b z) c := by
  have i : HolAt (fun c => c) c := .id
  have hc : HolAt (fun c : K × K => a.shift c.2 (setW z c.1)) c :=
    ((HolAt.const z.1).add (i.snd.smul (.const a.vel))).pair
      ((HolAt.const (v z)).pair ((HolAt.const (launch z)).pair i.fst))
  exact (HolAt.comp ⟨_, hol_wave _⟩ ((HolAt.const a.freq).mul i.snd)).mul ((hf _).comp hc)

/-! ## The weighted child in motion -/

abbrev Frugal (r : ℝ) (e : Palette β ρ) (b : β) (z : Seat ι ρ) : Prop :=
  Cheap r e b (v z) (launch z)

omit [Finite ρ] in
theorem weight_hol (h : e.Quality q η cost) (c : Frugal r e b z) :
    Hol (fun y => weight e m b (setW z y)) (disc r (w z)) := by
  have marker (n) {f : K → K} (hf : Hol f (disc r (w z))) (hi : ∀ y, f y ∈ Set.Icc 0 1) :
      Hol (fun y => flare n (f y)) (disc r (w z)) :=
    ((flare_uniform n).hol _).comp hf
      (hf.mapsTo_disc (fun y _ => Price.one.of_le (hi y).1 (hi y).2))
  refine (marker m.child (c.light _) (fun _ => ((h.chart b).legal _).light _)).mul
    (marker m.guard (c.guard m.side _) ?_)
  have le := (h.warp b).legal (v z)
  cases m.side
  · exact fun _ => le.plus _
  · exact fun _ => le.minus _

/-- Along the Micro direction through time `t`. -/
def tone (a : Action ι) (F : InkOn β ι ρ) (b : β) (z : Seat ι ρ)
    (u t y : K) : KC :=
  play a F b z (y, t + -(u * (y - w z)))

structure Motion (a : Action ι) (r s : ℝ) (e : Palette β ρ) (m : Move) (Y : Sheet β ι ρ)
    (b : β) (z : Seat ι ρ) (u t : K) : Prop where
  hol : Hol (tone a (cargo e m Y) b z u t) (disc r (w z))
  active {y} : y ∈ disc r (w z) → tone a (cargo e m Y) b z u t y ≠ 0 →
    Frugal r e b z ∧ Low (-s) u

omit [Finite ρ] in
theorem motion (h : e.Quality q η cost) (hp : Level a r s e V Y n p)
    (hn : flag e n b z ≠ 0) (t : K) :
    Motion a r s e m Y b z (p b (visit e b z)) t := by
  let u := p b (visit e b z)
  have zero (hz : ∀ y ∈ disc r (w z), tone a (cargo e m Y) b z u t y = 0) :
      Motion a r s e m Y b z u t :=
    ⟨(Hol.const 0).congr (fun y hy => (hz y hy).symm),
      fun hy hne => (hne (hz _ hy)).elim⟩
  rcases hp.test b (v z) (launch z) with d | ⟨c, beat⟩
  · refine zero (fun y _ => ?_)
    rw [tone, play_cargo]
    by_cases hz : weight e m b (setW z y) = 0
    · rw [hz, zero_mul]
    · unfold Action.act
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (d _ _ (left_ne_zero_of_mul hz) _))
  let dest (y : K) := a.shift t (visit e b (setW z y))
  let modulate (δ : K) := a.act (-(u * δ)) Y b (dest (w z + δ))
  have hm : Beat r s u modulate := by
    specialize beat (w z) hn (z.1 + t • a.vel)
    change let u := p b (a.shift t (visit e b z))
           Beat r s u (fun δ => a.act (-(u*δ)) Y b (dest (w z + δ))) at beat
    rw [hp.invariant] at beat
    exact beat
  have eq (y) :
      tone a (cargo e m Y) b z u t y =
        weight e m b (setW z y) * (KC.wave (a.freq * t) * modulate (y-w z)) := by
    unfold tone modulate
    rw [play_cargo, act_add, add_sub_cancel]
  have shift : Set.MapsTo (fun y => y - w z) (disc r (w z)) (disc r 0) := by
    intro y hy
    simpa only [mem_disc, sub_zero]
  rcases hm with ⟨low, hol⟩|hz
  · refine ⟨?_, fun _ _ => ⟨c, low⟩⟩
    exact ((weight_hol (m := m) (z := z) h c).mul ((Hol.const _).mul
      (hol.comp (Hol.id.sub (.const _)) shift))).congr (fun y _ => (eq y).symm)
  · refine zero (fun y hy => ?_)
    rw [eq, hz _ (shift hy), mul_zero, mul_zero]

omit [ChartTheory] [Finite ρ] [ArcTheory] in
theorem Motion.enriched_hol {u t : K} (hm : Motion a r s e m Y b z u t)
    (hb : 0 ≤ e.band) (k : ℕ) :
    Hol (tone a (enriched e m Y k) b z u t) (disc r (w z)) := by
  have eq (y) :
      tone a (enriched e m Y k) b z u t y =
        tone a (cargo e m Y) b z u t y * (g e b (setW z y) : KC)^k :=
    play_enriched
  by_cases c : Frugal r e b z
  · have gh : Hol (fun y => g e b (setW z y)) (disc r (w z)) :=
      (c.g _).mono (disc_anti (sub_le_self r hb))
    exact (hm.hol.mul ((gh.linear (Algebra.linearMap K KC)).pow k)).congr
      (fun y _ => (eq y).symm)
  · refine (Hol.const 0).congr (fun y hy => ?_)
    have hz : tone a (cargo e m Y) b z u t y = 0 :=
      not_ne_iff.mp (fun hn => c (hm.active hy hn).1)
    rw [eq, hz, zero_mul]

/-! ## Long moves -/

omit [ChartTheory] [Finite ρ] [ArcTheory] in
private theorem shape_hol (h : e.Quality q η cost) (hm : m.Legal e.band)
    (hd : ExactPrice j m.scale) (c : Frugal r e b z) (y : K) :
    Hol (shape e m b z) (disc (max r (j+e.band)) y) := by
  let G (x) := g e b (setW z x)
  let S := disc (max r (j+e.band)) y
  have gh : Hol G S := (c.g _).mono (disc_anti
    ((sub_le_self r h.band).trans (le_max_left _ _)))
  have hh : Hol (gap G m.scale (w z)) S :=
    (Hol.const m.scale⁻¹).smul ((Hol.id.pair gh).sub (.const (w z, G (w z))))
  refine (hm.disk.uniform.hol (gap G m.scale (w z) y)).comp hh (fun x hx => ?_)
  rw [mem_disc, ← gap_add _ _ _ y x, add_sub_cancel_left]
  have xy : High (j + e.band) (x - y) :=
    mem_disc.mp (disc_anti (le_max_right ..) hx)
  have gg : High (j + e.band) (G x - G y) := by
    have sec : Price 0 ((G x - G y)/(x-y)) := (h.warp b).sec_g _ _ _ _
    by_cases hz : x = y
    · rw [hz, sub_self]; exact .zero
    rw [← div_mul_cancel₀ (G x - G y) (sub_ne_zero.mpr hz)]
    zprice [sec, xy]
  have sg : High (j + e.band) (sig G x - sig G y) := xy.pair gg
  unfold gap
  simpa only [neg_add_cancel_left] using hd.inv.price.smul_high sg

private theorem long_fast (h : e.Quality q η cost) (hy : Lifts (Y b))
    (hs : Signal a Y) (hp : Level a r s e V Y (m.child + 1) p) (hm : m.Legal e.band)
    (hd : ExactPrice j m.scale) (hrs : r < s) (hj : j + e.band < s) :
    Fast (fun y t => shape e m b z y * play a (cargo e m Y) b z (y, t)) where
  lifts :=
    (LiftsOn.id.fst.post (shape_lifts h hm)).mul
      (((LiftsOn.const z).pair .id).post (play_lifts (cargo_lifts h hy)))
  periodic y t u hu := by
    simp only [play_cargo]
    rw [show a.act (t+u) Y b _ = _ from hs.periodic b _ t u hu]
  mean y := by
    simp only [play_cargo, tint, hs.mean, mul_zero]
  slide y t hn := by
    have pn := right_ne_zero_of_mul hn
    have fn : flag e m.child b (setW z y) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (play_cargo ▸ pn))
    have fn' : flag e (m.child + 1) b (setW z y) ≠ 0 :=
      (flare_next fn).trans_ne one_ne_zero
    let u := p b (visit e b (setW z y))
    have mot (t) : Motion a r s e m Y b (setW z y) u t :=
      motion h hp fn' t
    have nz : tone a (cargo e m Y) b (setW z y) u t y ≠ 0 := by
      rw [tone, show w (setW z y) = y from rfl, sub_self, mul_zero, neg_zero, add_zero]
      exact pn
    obtain ⟨c, low⟩ := (mot t).active mem_disc_self nz
    refine ⟨_, _, u, max_lt hrs hj, low, fun t' => ?_⟩
    refine (shape_hol (z := z) h hm hd c y).mul ?_
    refine ((mot (t' - u*y)).hol.mono (disc_anti (le_max_left ..))).congr (fun x _ => ?_)
    rw [tone, show w (setW z y) = y from rfl,
      show t' - u*y + -(u*(x-y)) = t' + -(u*x) by ring]
    rfl

theorem long [FourierTheory] [GenericTheory] [IntegrationTheory] [OscTheory]
    (h : e.Quality q η cost) (hy : Good Y)
    (hs : Signal a Y) (hp : Micro a r s e V Y) (hrs : r < s)
    (hm : m.Legal e.band) (hd : ExactPrice j m.scale) (hj : j + e.band < s) :
    e.apply m Y = 0 := by
  obtain ⟨p, hp⟩ := hp m.child
  have hf (b z) : flight e m Y b z = 0 := by
    have R : 0 ≤ 2*m.scale + |w z| :=
      add_nonneg (mul_nonneg (by norm_num) hm.scale.le) (abs_nonneg _)
    have hh := (long_fast (z := z) h (hy b) hs hp hm hd hrs hj).cancel R
      (fun _ _ hy => abs_shape_bound hm (left_ne_zero_of_mul hy)) 0
    simpa only [flight, play_zero] using hh
  rw [apply_eq]
  funext b z
  simp only [Palette.stamp, Chart.push, Palette.bend, hf, mul_zero, Finset.sum_const_zero,
    Pi.zero_apply]

end

/-! ## Short moves

Here we'll reduce the problem to localized pieces.
First, a rescaling formula, to be used later to straighten out
the pulse speeds.
-/

private theorem rescale [IntegrationTheory] {f : K → KC} {x d D : K}
    (hf : Lifts f) (hs : ∀ y, f y ≠ 0 → |y - x| ≤ d) (hD : 0 < D) (hle : 2*d ≤ D) :
    (∫ᶻ y, f y) = ∫ᶻ t in (-2)..2, disk t * f (x + D*t) * D := by
  have hi := hf.integrable_volumeZ (bound_support (R := d + |x|) (by
    intro y hy
    exact (show |y| ≤ |y - x| + |x| by
      simpa only [sub_add_cancel] using abs_add_le (y-x) x).trans
        (add_le_add_left (hs _ hy) _)))
  rw [← volumeZ_translate x hi]
  let g (v : K) := f (v + x)
  have gl : Lifts g := (LiftsOn.id.add (.const x)).post hf
  have gs v (hv : g v ≠ 0) : |v| ≤ d := by
    simpa only [add_sub_cancel_right] using hs _ hv
  have gi := gl.integrable_volumeZ (bound_support gs)
  change integralZ volumeZ g = _
  rw [← volumeZ_scale gi hD.ne', show Nat.card (Cart.Index K) = 1 by
      change Nat.card Unit = 1; exact Nat.card_unique,
    pow_one, abs_of_pos hD, KC.smul_def]
  simp only [smul_eq_mul]
  have dl : Lifts (fun t => g (D*t)) := ((LiftsOn.const D).mul .id).post gl
  have ds t (ht : g (D*t) ≠ 0) : |t| ≤ 1/2 := by
    have hh := gs _ ht
    rw [abs_mul, abs_of_pos hD] at hh
    apply le_of_mul_le_mul_right _ hD
    linarith only [hh, hle]
  rw [box_support (show (0:K) ≤ 2 by norm_num) dl
      (fun _ h => (ds _ h).trans (by norm_num)), ← tint]
  refine integralZ_congr' (fun t _ => ?_)
  rw [mul_comm, add_comm x]
  by_cases ht : g (D*t) = 0
  · simp only [show f (D*t+x) = 0 from ht, ht, mul_zero, zero_mul]
  · rw [disk_one (ds _ ht), one_mul]

section
variable [ChartTheory] [IntegrationTheory] [Finite ρ]
variable (h : e.Quality q η cost) (hm : m.Legal e.band) (hy : Lifts (Y b))
include h hm hy

theorem replay {k : K} (hk : 4*m.scale ≤ k) :
    flight e m Y b z =
      ∫ᶻ t in (-2)..2, disk t * (shape e m b z (w z + k*t) *
        cargo e m Y b (setW z (w z + k*t))) * k := by
  refine rescale ((shape_lifts (z := z) h hm).mul
    ((((LiftsOn.const z).pair .id).post set_lifts).post (cargo_lifts h hy)))
    (fun _ hn => shape_bound hm (left_ne_zero_of_mul hn)) ?_ ?_
  · linarith only [hm.scale, hk]
  · linarith only [hk]

theorem flight_lifts [GenericTheory] [SepTheory] : Lifts (flight e m Y b) := by
  rw [funext (fun z => replay (z := z) h hm hy le_rfl)]
  refine LiftsOn.integralZ_finite ?_
  have id : Lifts (fun c : Seat ι ρ × K => c) := .id
  have pair := id.fst.pair (id.fst.snd.snd.snd.add ((LiftsOn.const (4*m.scale)).mul id.snd))
  exact (((id.snd.post uniform_disk.lifts).mul ((pair.post (shape_joint h hm)).mul
    ((pair.post set_lifts).post (cargo_lifts h hy)))).mul (.const _)).mono (Set.subset_univ _)

end

/-! ### Admission in slope coordinates -/

/-- Slope-coordinate version of `Admits`. -/
def Clear (e : Palette β ρ) (V : Sheet β ι ρ → Prop) (F : InkOn β ι ρ) : Prop :=
  ∀ n, ∃ X, V X ∧ ∀ b z, flag e n b z ≠ 0 → F b z = X b (visit e b z)

theorem clear_visit (hy : V Y) : Clear e V (fun b z => Y b (visit e b z)) :=
  fun _ => ⟨_, hy, fun _ _ _ => rfl⟩

section

variable (h : e.Quality q η cost)
include h

private def bent (e : Palette β ρ) (b : β) (z : Seat ι ρ) : Seat ι ρ :=
  (z.1, v z, (e.warp b (v z)).bend z.2.2)

private theorem bent_surjective : Function.Surjective (bent (ι := ι) e b) :=
  fun z => ⟨(z.1, v z, (e.warp b (v z)).unbend z.2.2), Prod.ext rfl
    (Prod.ext rfl (((h.warp b).legal _).bend_unbend _))⟩

private theorem visit_bent :
    visit e b (bent e b z) = (z.1, z.2.1, (e.chart b z.2.1).pos z.2.2) := by
  exact Prod.ext rfl (Prod.ext rfl (congrArg (e.chart b z.2.1).pos
    (((h.warp b).legal z.2.1).unbend_bend z.2.2)))

private theorem flag_bent :
    flag e n b (bent e b z) = flare n ((e.chart b z.2.1).light z.2.2) :=
  congrArg (fun c => flare n ((e.chart b z.2.1).light c))
    (((h.warp b).legal z.2.1).unbend_bend z.2.2)

theorem clear_iff : Clear e V F ↔ e.Admits V (e.bend F) := by
  constructor
  · intro hc n
    obtain ⟨X, hx, he⟩ := hc n
    refine ⟨X, hx, fun b θ v c => ?_⟩
    specialize he b (bent e b (θ,v,c))
    rw [visit_bent h, flag_bent h] at he
    exact he
  · intro hc n
    obtain ⟨X, hx, he⟩ := hc n
    refine ⟨X, hx, fun b z => ?_⟩
    obtain ⟨w, rfl⟩ := bent_surjective (b := b) h z
    rw [visit_bent h, flag_bent h]
    exact he b w.1 w.2.1 w.2.2

theorem stable_clear [HullTheory] [ChartTheory] [Finite α] [∀ i, Finite (ι i)] [Finite ρ]
    (path : e.Path P V) : Stable (fun F => Good F ∧ Clear e V F) :=
  (stable_good.comap path.stable h.vision.normal_bend).congr (fun _ =>
    and_congr_right fun hg =>
      ((and_iff_right (h.vision.normal_bend.good hg)).trans (clear_iff h).symm))

theorem pad_flag [ChartTheory] (hz : flag e n b z ≠ 0) (k : ℕ) :
    flag e k b z = flare k ((e.chart b (v z)).pad (visit e b z).2.2) :=
  congrArg (flare k) (((h.chart b).legal _).pad_at (Visible.pos ⟨n,hz⟩)).symm

end

/-- Ink multipliers, on the slope chart. -/
def Tint (e : Palette β ρ) (V : Sheet β ι ρ → Prop) (c : InkOn β ι ρ) : Prop :=
  ∀ ⦃F⦄, Clear e V F → Clear e V (fun b z => c b z * F b z)

theorem Tint.once {c} (t : Tint e V c) (h : Clear e V F) :
    Clear e V (fun b z => F b z * c b z) := by
  simpa only [mul_comm (c _ _)] using t h

theorem tint_g {W} (h : e.Quality q η cost) (i : e.Installed W P)
    (p : e.Path P V) : Tint e V (fun b z => ↑(g e b z)) :=
  fun _ hf => (clear_iff h).mpr (p.mul i.g ((clear_iff h).mp hf))

theorem tint_slope {W} (h : e.Quality q η cost) (i : e.Installed W P)
    (p : e.Path P V) : Tint e V (fun b z => ↑(slopeG e b z)) :=
  fun _ hf => (clear_iff h).mpr (p.mul i.gSlope.val ((clear_iff h).mp hf))

theorem tint_phase {W} (h : e.Quality q η cost) (i : e.Installed W P)
    (p : e.Path P V) {ξ : K} (hx : Price (-W) ξ) :
    Tint e V (fun b z => KC.phase (ξ * slopeG e b z)) :=
  fun _ hf => (clear_iff h).mpr (p.mul (i.gSlope.phase hx) ((clear_iff h).mp hf))

theorem clear_enriched [ChartTheory] {W} (h : e.Quality q η cost) (i : e.Installed W P)
    (p : e.Path P V) (c : Crew P V) (hy : V Y) (k : ℕ) :
    Clear e V (enriched e m Y k) := by
  have flag_mul : Tint e V (flag e m.child) := by
    intro F hf n
    obtain ⟨X, hx, he⟩ := hf n
    refine ⟨_, c.mul (i.pad m.child) hx, fun b z hz => ?_⟩
    dsimp only
    rw [pad_flag h hz, he b z hz]
    rfl
  have guard_mul : Tint e V (guardFlag e m) :=
    fun _ hf => (clear_iff h).mpr (p.mul (i.limit m.side m.guard) ((clear_iff h).mp hf))
  unfold enriched
  induction k with
  | zero =>
    simpa only [cargo, weight, pow_zero, mul_one, mul_assoc] using
      flag_mul (guard_mul (clear_visit hy))
  | succ k ih =>
    simpa only [pow_succ, mul_assoc] using (tint_g h i p).once ih

/-! ### Admission of Taylor data -/

def along (F : InkOn β ι ρ) : InkOn β ι ρ :=
  fun b z => difZ (fun c => F b (z.1, v z, c)) z.2.2 (0, 1)

theorem clear_along (h : e.Quality q η cost) (p : e.Path P V) (hf : Clear e V F) :
    Clear e V (along F) :=
  (clear_iff h).mpr (p.diff_slope ((clear_iff h).mp hf) (0, 1))

theorem clear_gen (rot : Rotate a e.band V) (hf : Clear e V F) :
    Clear e V (a.gen F) := by
  intro n
  obtain ⟨X, hx, he⟩ := hf n
  refine ⟨_, rot.gen hx, fun b z hz => ?_⟩
  have eo (t) : a.act t F b z = a.act t X b (visit e b z) := by
    rw [Action.act, he b (a.shift t z) hz]
    rfl
  rw [Action.gen, Action.gen, funext eo]

private theorem play_along (c : K × K) :
    difZ (play a F b z) c (1, 0) = play a (along F) b z c := by
  let v := a.shift c.2 (setW z c.1)
  change _ = KC.wave _ * difZ (fun u => F b (v.1, v.2.1, u)) v.2.2 (0,1)
  rw [← scale_dif]
  refine difZ_congr_line (Filter.Eventually.of_forall (fun t => ?_))
  simp only [play, Action.act, Prod.smul_mk, smul_zero, Prod.fst_add, Prod.snd_add, add_zero]
  rw [show v.2.2 + (0, t • 1) = (launch z, c.1 + t • 1) by exact Prod.ext (add_zero _) rfl]
  rfl

private theorem play_gen (c : K × K) :
    difZ (play a F b z) c (0, 1) = play a (a.gen F) b z c := by
  rw [play, Action.act, Action.gen, ← scale_dif]
  refine difZ_congr_line (Filter.Eventually.of_forall (fun t => ?_))
  simp only [play, Prod.smul_mk, smul_zero, Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  exact act_add ..

private theorem unit_cases (i : Cart.Index (K × K)) :
    Cart.unit i = (1,0) ∨ Cart.unit i = (0,1) := by
  classical
  rcases i with (_|_)
  · left
    apply Cart.coord.injective
    rw [Cart.coord_unit]
    funext j
    rw [Pi.single_apply]
    rcases j with (_|_)
    · rw [ite_eq_left (by rfl)]; rfl
    · rw [ite_eq_right (by nofun)]; rfl
  · right
    apply Cart.coord.injective
    rw [Cart.coord_unit]
    funext j
    rw [Pi.single_apply]
    rcases j with (_|_)
    · rw [ite_eq_right (by nofun)]; rfl
    · rw [ite_eq_left (by rfl)]; rfl

theorem clear_iter (h : e.Quality q η cost) (p : e.Path P V) (rot : Rotate a e.band V)
    (hf : Clear e V F) (n : ℕ) (j : Fin n → Cart.Index (K × K)) :
    Clear e V (fun b z =>
      iterZ n (play a F b z) (w z, 0) (fun i => Cart.unit (j i))) := by
  induction n generalizing F with
  | zero =>
    simp only [iterZ_zero, play_zero]
    exact hf
  | succ n ih =>
    simp only [iterZ_succ']
    rcases unit_cases (j (Fin.last n)) with hj | hj
    · simp only [hj, play_along]
      exact ih (clear_along h p hf) (fun i => j i.castSucc)
    · simp only [hj, play_gen]
      exact ih (clear_gen rot hf) (fun i => j i.castSucc)

/-! ## Short reduction -/

variable [ArcTheory] [ChartTheory]

private theorem short_speed (h : e.Quality q η cost) (hp : Level a r s e V Y n p)
    (hm : m.Legal e.band) (hd : Price j m.scale) (hj : r < j)
    (hz : flag e n b z ≠ 0) (hf : flight e m Y b z ≠ 0) :
    p b (visit e b z) ≠ 0 := by
  intro zero
  apply hf
  unfold flight
  rw [← integralZ_zero (volumeZ : MeasureZ K)]
  refine integralZ_congr' (fun y _ => ?_)
  by_contra hn
  have dy : Price j (y - w z) :=
    (show Price j (2*m.scale) by zprice [hd]).of_abs_le
      ((shape_bound hm (left_ne_zero_of_mul hn)).trans (le_abs_self _))
  have active := (motion (m := m) h hp hz 0).active (mem_disc.mpr (dy.high hj))
  simp only [zero, tone, zero_mul, neg_zero, add_zero, play_zero] at active
  exact (active (right_ne_zero_of_mul hn)).2.ne_zero rfl

theorem short_reduce [HullTheory] [SepTheory] [GenericTheory] [IntegrationTheory]
    [Finite α] [∀ i, Finite (ι i)] [Finite ρ]
    (h : e.Quality q η cost) (path : e.Path P V) (hy : Good Y)
    (hp : Micro a r s e V Y) (hm : m.Legal e.band)
    (hd : Price j m.scale) (hj : r < j)
    (piece : ∀ n p, Level a r s e V Y n p → ∀ d, d ≠ 0 → ∀ χ, Ringlet χ →
      Clear e V (fun b z =>
        flag e n b z * χ (p b (visit e b z) / d) * flight e m Y b z)) :
    V (e.apply m Y) := by
  rw [apply_eq]
  refine (path.shows.mp ((clear_iff h).mp ?_)).1 _
  intro n
  obtain ⟨p, hp⟩ := hp n
  let f (b z) := flag e (n+1) b z * flight e m Y b z
  have fg : Good f := fun b => (flag_lifts h).mul (flight_lifts h hm (hy b))
  have pl (b) : Lifts (fun z => p b (visit e b z)) :=
    (visit_lifts h).post (hp.lifts b)
  have fc : Clear e V f := by
    refine ((stable_clear h path).dyad fg pl (fun b z hn =>
      short_speed h hp hm hd hj (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)) ?_).2
    intro d hd χ hc
    refine ⟨fun b => (fg b).mul ?_, ?_⟩
    · simp only [div_eq_mul_inv]
      exact ((pl b).mul (.const d⁻¹)).post hc.uniform.lifts
    · simp only [f]
      convert piece _ _ hp d hd χ hc using 1
      funext b z
      exact mul_right_comm ..
  obtain ⟨X, hx, he⟩ := fc n
  refine ⟨X, hx, fun b z hz => ?_⟩
  rw [← he b z hz]
  unfold f
  rw [show flag e (n+1) b z = 1 from flare_next hz, one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pulse.Proof
