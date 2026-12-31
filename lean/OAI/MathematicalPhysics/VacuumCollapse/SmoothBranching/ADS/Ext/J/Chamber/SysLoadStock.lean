module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadRim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif

/-!
# Energy and sector estimates for the junction wake

In ADS jbelt and dstations, as we encounter parts of profiles
associated with given signed waves, we keep track of *energy
localization*. Thus wake-active hard-sector coefficients in a fresh junction
calculation are under the strong constraint
`Price (-bandN) (q*(d-pitch)^2)`. This localization then works
for us: e.g., the width loss due to glider motion becomes tolerable.
In using energy for the widths, we also need angular precision;
see `energy_shift` for the width variation bound at a radial test.

* `Stock`: bundle the hypotheses on our configuration,
  and some background facts.
* `Bud`: bounds associated to an active sector, with hard/soft
  distinction.
* `LiveAt`: admissibility at a pitch; properties for
  wake boxes and section coordinates.

There is also a toolkit for carrier estimates, using the
decomposition in `skin_eq`.

* Width controls for `bough`, a glider primitive,
  and `rod`, a coefficient of the transverse momentum.
* `foil_soft_phase`: in a soft sector, even before stripping the
  carrier its own phase is good for angular widths.
* `tug_phase`: in every active sector, under a tiny Cartesian
  translation we can charge the carrier difference cheaply.
* `thin_delta`: carrier differences between observers don't
  incur extra beats, even for more substantial motions.
* `kink_phase`: for products, the defect phase is also cheap
  when both fields are subject to energy localization
  (cf. `ready_mul`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped DPrice XPay KArith

open ZoomCalc D

section
variable [Zoom]
open scoped ComplexConjugate

theorem hol_star {P : Type} [Arcs P] {V : Set P} {f : P → KC}
    (h : Hol f V) :
    Hol (fun z => conj (f z)) V := by
  intro g hg hm
  have hf := h hg hm
  simpa only [arc_kc_iff, KC.conj_re, KC.conj_im] using And.intro hf.re hf.im.neg

theorem phase_hol_neg {P : Type} [Arcs P] {V : Set P} {f : P → K}
    (h : Hol (fun z => KC.phase (f z)) V) :
    Hol (fun z => KC.phase (-f z)) V :=
  (hol_star h).congr (fun _ _ => KC.conj_phase _)

theorem phase_hol_add {P : Type} [Arcs P] {V : Set P} {f g : P → K}
    (hf : Hol (fun z => KC.phase (f z)) V) (hg : Hol (fun z => KC.phase (g z)) V) :
    Hol (fun z => KC.phase (f z + g z)) V :=
  (hf.mul hg).congr (fun _ _ => (KC.phase_add _ _).symm)

theorem phase_hol_sub {P : Type} [Arcs P] {V : Set P} {f g : P → K}
    (hf : Hol (fun z => KC.phase (f z)) V) (hg : Hol (fun z => KC.phase (g z)) V) :
    Hol (fun z => KC.phase (f z - g z)) V := by
  simp only [sub_eq_add_neg]
  exact phase_hol_add hf (phase_hol_neg hg)

theorem phase_hol_lin [ElemTheory] {P : Type} [Arcs P] {V : Set P} {f : P → K}
    {r : ℝ} {y : K} (hy : Price (-r) y)
    (hf : Hol f V) (a) (hm : Set.MapsTo f V (disc r a)) :
    Hol (fun z => KC.phase (y * f z)) V := by
  refine (hol_phase (y*a)).comp ((Hol.const _).mul hf) (fun x hx => ?_)
  rw [mem_disc,← mul_sub]
  simpa only [neg_add_cancel] using hy.mul_high (mem_disc.mp (hm hx))

end

variable [Request] [Design] [Forecast] [Zoom]

/-- Stock hypotheses on the configuration. -/
structure Stock (c : Chamber) (s : Stage) (d : Slip) (G : Rest)
    {b : Book} (v : Speed b) (l : ℝ) : Prop extends c.Quay s d G where
  book : b.Valid s
  speed : v.Valid s l
  first : s.firstBand ≤ l
  last : l ≤ s.lastBand

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {b : Book} {v : Speed b} {l : ℝ} {m n : Ink b.Wave}
variable (A : c.Stock s d G v l)

theorem stock_of {k : ℕ} {r : ℝ} (Q : c.Quay s d G)
    (hb : b.Valid s) (hv : v.Valid s l) (t : s.Tier k r l) :
    c.Stock s d G v l :=
  ⟨Q,hb,hv,t.first,t.last⟩

theorem last_full (s : Stage) : s.lastBand ≤ s.fullWidth := by xpay s.weight_pos []

theorem arm_shelves (s : Stage) : s.armCap ≤ s.shelves := by
  rw [← Nat.cast_le (α := ℝ)]
  xpay []

theorem shelves_store (s : Stage) : s.shelves ≤ s.storeCap := by
  rw [← Nat.cast_le (α := ℝ)]
  xpay []

namespace Stock
include A

theorem full : l ≤ s.fullWidth := A.last.trans (last_full _)
theorem stage : s.Valid := A.proper.valid
theorem laws [BookTheory] : b.Laws s := A.book.laws A.stage
theorem ear [FaintTheory] : s.Hearing := FaintTheory.hearing A.stage
theorem motion [FaintTheory] : v.Motion s l := FaintTheory.motion A.stage A.speed A.full
theorem bark [BarkTheory] : b.Bark s := A.book.bark A.stage
theorem frame : s.frame.Valid (s.fy s.geom) := A.stage.frame
theorem plane : s.toPlane.Valid (s.fy s.geom) := A.frame.plane
theorem calc_plane [PlaneTheory] : s.toPlane.Calculus (s.fy s.geom) := A.plane.calculus
theorem bounds [PlaneTheory] : s.toPlane.Bounds := A.plane.bounds
theorem drift : s.toDrift.Valid (s.fy s.geom) := A.frame.drift
theorem kit [RoomTheory] : c.Kit s G := A.proper.kit

end Stock

/-! ## Plane ingredients -/

variable {r : ℝ} {x y : K}

structure Leveled (s : Stage) (f : K → K) : Prop
    extends UniformZ (s.fy s.geom) f where
  slope (x : K) : Price 0 (difZ f x 1)

namespace Leveled
variable [ArcTheory] {f : K → K} (h : Leveled s f)
include h

theorem holAt (x : K) : HolAt f x := ⟨_,h.hol _⟩

theorem shift (lo : s.fy s.geom ≤ r) (hx : High r (x - y)) :
    High r (f x - f y) := by
  rw [← zero_add r]
  refine (h.hol y).high_sub_of_difZ (fun z _ v hv => ?_)
    (mem_disc.mpr (hx.mono lo)) mem_disc_self hx
  simpa only [← (h.holAt z).difZ_dir_smul, zero_add,
    show v • (1 : K) = v by simp] using hv.smul (h.slope z)

end Leveled

namespace Stock
variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
include A

theorem xi_exact (x : K) : ExactPrice 0 (s.ξ x) :=
  (A.bounds.ξ_unit _).exactPrice

theorem xi : Leveled s s.ξ :=
  ⟨⟨A.plane.ξ_reg.lifts,A.plane.ξ_reg.hol⟩,fun _ => (A.bounds.ξ.dif _).price⟩

theorem xi_dif : Leveled s (fun x => difZ s.ξ x 1) := by
  refine ⟨A.xi.difZ_dir 1, fun x => ?_⟩
  rw [eq_sub_iff_add_eq.mpr (A.plane.center x)]
  zprice [(A.bounds.f.value x).price, (A.bounds.k.value x).price, A.xi_exact x]

theorem twig_price (x : K) : Price 0 (s.twig x) := by
  unfold Plane.twig
  zprice [A.xi_exact x, A.xi.slope x]

theorem twig : Leveled s s.twig := by
  unfold Plane.twig
  refine ⟨⟨A.xi_dif.lifts.mul A.xi.lifts,fun x => (A.xi_dif.hol _).mul (A.xi.hol _)⟩,fun x => ?_⟩
  rw [(A.xi_dif.holAt x).difZ_mul (A.xi.holAt x)]
  zprice [A.xi_exact x, A.xi.slope x, A.xi_dif.slope x]

theorem planeW : Leveled s s.W := by
  refine ⟨A.calc_plane.W_uniform,fun x => ?_⟩
  rw [A.calc_plane.W_dif]
  zprice [(A.bounds.A_unit x).exactPrice, (A.bounds.f.value x).price, A.xi_exact x]

theorem bough : Leveled s s.bough := by
  unfold Plane.bough
  refine ⟨⟨A.twig.lifts.add A.planeW.lifts,fun x => (A.twig.hol _).add (A.planeW.hol _)⟩,
    fun x => ?_⟩
  rw [(A.twig.holAt x).difZ_add (A.planeW.holAt x)]
  exact (A.twig.slope x).add (A.planeW.slope x)

end Stock

/-! ## Energy coordinates -/

/-- For a nonzero axial charge: width of localization. -/
structure Flank (s : Stage) (L : Label) (k : ℝ) : Prop where
  lo : 0 ≤ k
  hi : k ≤ s.bandN / 2
  exact_q : ExactPrice (-s.bandN + 2 * k) L.q

variable {L : Label} {k : ℝ}

theorem bandN_pos (s : Stage) : 0 < s.bandN := by xpay s.weight_pos []

theorem flank_of_band (h : Book.qBand s L.q) : ∃ k, Flank s L k := by
  have hn := half_pos (bandN_pos s)
  rcases h with h | h
  · exact ⟨0,le_rfl,hn.le,by rwa [mul_zero,add_zero]⟩
  · exact ⟨_,hn.le,le_rfl,by rwa [mul_div_cancel₀ _ (by karith : (2:ℝ) ≠ 0),neg_add_cancel]⟩

theorem energy_vacant (h : L.q = 0) : s.Energy L x := by
  rw [Params.Energy,h,zero_mul]
  exact .zero

namespace Flank
variable (w : Flank s L k)
include w

theorem energy : s.Energy L x ↔ Price (-k) (x - L.pitch) := by
  unfold Params.Energy
  constructor
  · intro h
    zprice [w.exact_q,h]
  · intro h
    zprice [w.exact_q,h]

theorem move (h : s.Energy L x) (e : Price 0 (y-x)) : s.Energy L y :=
  w.energy.mpr (by
    rw [← sub_add_sub_cancel y x]
    exact (e.mono (neg_nonpos.mpr w.lo)).add (w.energy.mp h))

theorem floor (h : s.Energy L x)
    (hp : Low (r - s.bandN) (1 + |x - L.pitch|)) :
    s.bandN - k ≤ r := by
  zprice [w.energy.mp h,w.lo,hp]

/-- Angular energy coefficient variation across a test box. -/
theorem shift (h : s.Energy L x)
    (e : High (s.bandN - k) (y-x)) :
    High 0 (L.q * (y-L.pitch)^2 - L.q * (x-L.pitch)^2) := by
  have p := w.move h (e.price.mono (by karith [w.hi,w.lo]))
  rw [← mul_sub, sq_sub_sq, sub_sub_sub_cancel_right]
  zprice [w.exact_q, w.energy.mp h, w.energy.mp p,e]

end Flank

/-! ## Active sectors -/

/-- Unshifted label. -/
abbrev flag (s : Stage) (b : Book) (m : Ink b.Wave) :=
  s.frame.lab (b.charge m.word)

/-- Active sector within shelving limit. -/
structure Bud (c : Chamber) (s : Stage) (d : Slip) (G : Rest)
    {b : Book} (v : Speed b) (l : ℝ) (m : Ink b.Wave) : Prop
    extends c.Stock s d G v l where
  sector : b.Sector s m
  card : m.card ≤ s.shelves

namespace Stock
include A

theorem bud (hs : b.Sector s m) (hc : m.card ≤ s.armCap) :
    c.Bud s d G v l m :=
  ⟨A,hs,hc.trans (arm_shelves _)⟩

theorem tine_q (m : Ink b.Wave) (δ : K) : (b.tine s m δ).q = (flag s b m).q := by
  change _ * (b.strand m δ).2 = _ * _
  rw [Book.strand_snd]

theorem flag_q : (flag s b m).q = 0 ↔ (b.charge m.word).2 = 0 :=
  mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero 2 (alpha_pos s).ne') A.drift.cu_ne)

end Stock

theorem tine_zero : b.tine s m 0 = flag s b m := by
  exact congrArg s.frame.lab (add_zero (b.charge m.word))

namespace Bud
variable (B : c.Bud s d G v l m)
include B

theorem store : m.card ≤ s.storeCap := B.card.trans (shelves_store _)

variable [BookTheory]

theorem q_band (h : (b.charge m.word).2 ≠ 0) :
    Book.qBand s (flag s b m).q :=
  B.laws.band B.store B.sector h

theorem freq_price : Price (-(s.fy 2)) (b.charge m.word) := by
  have p := B.laws.price_charge m.word
  unfold Params.fy at *
  rwa [mul_neg] at p

theorem b_price : Price (-s.belt-s.bandN) (flag s b m).b :=
  B.laws.price_charge_b _

theorem clear (h : (b.charge m.word).2 = 0) : b.Clear m :=
  B.book.clear_of_sector B.sector B.store h

theorem soft_beat (h : (b.charge m.word).2 = 0) :
    ∃ i, s.Allows s.lastBand i ∧ (b.charge m.word).1 = s.sound i :=
  ⟨_,(B.book.allows_cue m).mono (by xpay s.weight_pos []),
    congrArg Prod.fst (B.book.charge_of_clear (B.clear h))⟩

end Bud

theorem sound_guard (hs : s.Valid) {i : Beat} (h : s.Allows s.lastBand i) :
    Price (-(s.fy (2.1 * s.b'))) (s.sound i) :=
  (hs.price_sound h.2).mono (by xpay s.weight_pos [])

namespace Bud
variable (B : c.Bud s d G v l m)
include B

variable [BookTheory]

theorem flank (h : (b.charge m.word).2 ≠ 0) :
    ∃ k, Flank s (flag s b m) k :=
  flank_of_band (B.q_band h)

theorem q_price : Price (-s.bandN) (flag s b m).q :=
  B.laws.price_charge_q _

theorem q_low (h : (b.charge m.word).2 ≠ 0) : Low 0 (flag s b m).q := by
  obtain ⟨k,w⟩ := B.flank h
  exact w.exact_q.low.mono (by karith [w.hi])

theorem pitch : Price (-s.belt-s.bandN) (flag s b m).pitch := by
  by_cases h : (b.charge m.word).2 = 0
  · rw [Label.pitch,B.flag_q.mpr h,div_zero]; exact .zero
  simpa only [sub_zero] using B.b_price.div (B.q_low h)

theorem strut : Price (-s.pitchR) (flag s b m).strut := by
  unfold Label.strut
  dprice s.weight_pos [B.q_price,B.pitch]

theorem soft_freq (h : (b.charge m.word).2 = 0) :
    Price (-(s.fy (2.1 * s.b'))) (b.charge m.word).1 := by
  obtain ⟨i,hi,e⟩ := B.soft_beat h
  rw [e]
  exact sound_guard B.stage hi

theorem soft_b (h : (b.charge m.word).2 = 0) :
    Price (s.peel - s.fy (2.2 * s.b')) (flag s b m).b := by
  change Price _ (s.α * (s.ct * _ + s.cz * (b.charge m.word).2))
  rw [h,mul_zero,add_zero]
  dprice s.weight_pos [alpha_exact s, B.drift.ct_price, B.soft_freq h]

theorem soft_phase (h : (b.charge m.word).2 = 0) (t) :
    v.phase s m.word t = 0 :=
  B.speed.phase_clear (B.clear h) _

variable {h : ℝ}

theorem near (ha : (b.charge m.word).2 ≠ 0) (he : s.Energy (flag s b m) x) :
    Price (-s.pitchR) x := by
  obtain ⟨k,w⟩ := B.flank ha
  rw [← sub_add_cancel x (flag s b m).pitch]
  exact ((w.energy.mp he).mono (neg_le_neg
    (w.hi.trans (by xpay s.weight_pos [])))).add (B.pitch.mono (by xpay s.weight_pos []))

theorem energy_move (he : s.Energy (flag s b m) x) (e : Price 0 (y-x)) :
    s.Energy (flag s b m) y := by
  by_cases ha : (b.charge m.word).2 = 0
  · exact energy_vacant (B.flag_q.mpr ha)
  obtain ⟨k,w⟩ := B.flank ha
  exact w.move he e

variable [BarkTheory]

theorem radial (ha : (b.charge m.word).2 ≠ 0) (he : s.Energy (flag s b m) x) :
    s.Rad (b.sites s) x r ↔ Low (r-s.bandN) (1 + |x-(flag s b m).pitch|) := by
  have u := B.bark.energy_radius B.sector (δ := 0) (d := x) .zero B.card
  rw [tine_zero] at u
  exact (u (mt B.flag_q.mp ha) he).2 r

theorem floor (ha : (b.charge m.word).2 ≠ 0) (he : s.Energy (flag s b m) x)
    (hr : s.Rad (b.sites s) x r) : s.bandN/2 ≤ r := by
  obtain ⟨k,w⟩ := B.flank ha
  exact le_trans (by karith [w.hi]) (w.floor he ((B.radial ha he).mp hr))

theorem energy_nudge (he : s.Energy (flag s b m) x)
    (hr : s.Rad (b.sites s) x r) (e : Price r (y-x)) :
    s.Energy (flag s b m) y := by
  by_cases ha : (b.charge m.word).2 = 0
  · exact energy_vacant (B.flag_q.mpr ha)
  exact B.energy_move he (e.mono ((half_pos (bandN_pos s)).le.trans (B.floor ha he hr)))

theorem energy_shift (he : s.Energy (flag s b m) x)
    (hr : s.Rad (b.sites s) x r) (e : High r (y-x)) :
    let L := flag s b m
    High 0 (L.q * (y-L.pitch)^2 - L.q * (x-L.pitch)^2) := by
  by_cases ha : (b.charge m.word).2 = 0
  · dsimp only
    rw [B.flag_q.mpr ha, zero_mul, zero_mul, sub_self]
    exact .zero
  obtain ⟨k,w⟩ := B.flank ha
  exact w.shift he (e.mono (w.floor he ((B.radial ha he).mp hr)))

end Bud

/-! ## Sector interference -/

/-- Defect of the residual angular drift label. -/
def kink (s : Stage) (b : Book) (m n : Ink b.Wave) :=
  (flag s b (m+n)).strut - (flag s b m).strut - (flag s b n).strut

/-- Admissibility, including energy constraint. -/
abbrev Ready (s : Stage) (b : Book) (m : Ink b.Wave) (x : K) :=
  b.Sector s m ∧ s.Energy (flag s b m) x

/-- Energy expressed in chamber pitch. -/
abbrev LiveAt (c : Chamber) (s : Stage) (b : Book) (m : Ink b.Wave) (p : K) :=
  Ready s b m (c.wand s p)

namespace Stock
include A

theorem ready_mul [BarkTheory] (hc : (m+n).card ≤ s.shelves)
    (hm : Ready s b m x) (hn : Ready s b n x) :
    Ready s b (m+n) x ∧ Price (-s.bandN) (kink s b m n) := by
  have h := A.bark.interference hm.1 hn.1 (δ := 0) (ε := 0) (d := x) .zero .zero hc
  rw [add_zero,tine_zero,tine_zero,tine_zero] at h
  obtain ⟨hs,he,hk⟩ := h hm.2 hn.2
  exact ⟨⟨hs,he⟩,hk⟩

variable [BookTheory]

theorem ready_dist (hc : m.card ≤ s.armCap)
    (h : Ready s b m x) (e : Price 0 (y-x)) :
    Ready s b m y :=
  ⟨h.1,(A.bud h.1 hc).energy_move h.2 e⟩

variable [BarkTheory]

theorem ready_nudge (hc : m.card ≤ s.armCap) (hr : s.Rad (b.sites s) x r)
    (h : Ready s b m x) (e : Price r (y-x)) :
    Ready s b m y :=
  ⟨h.1,(A.bud h.1 hc).energy_nudge h.2 hr e⟩

variable {p p' : K} {q z : K4}

theorem live_nudge (hc : m.card ≤ s.armCap)
    (hr : c.Husk s (b.sites s) p r)
    (h : c.LiveAt s b m p) (e : Price r (p'-p)) :
    c.LiveAt s b m p' :=
  A.ready_nudge hc hr.wand h (by rw [wand_sub]; exact (e.div (alpha_exact s).low).neg)

theorem live_move (hc : m.card ≤ s.armCap)
    (g : c.Brink s (b.sites s) r q) (hz : z ∈ rindBox s r q) :
    c.LiveAt s b m (q 2) ↔ c.LiveAt s b m (z 2) :=
  ⟨fun h => A.live_nudge hc g.husk h (hz 2).price,
    fun h => A.live_nudge hc (g.move A.toQuay hz).husk h (hz 2).price.sub_symm⟩

end Stock

/-! ## Chamber-pitch and section measurements of energy -/

/-- Adjusted radius of a Penrose point. -/
abbrev adjusted (s : Stage) (u : K4) := u 2 / s.ξ (u 3)

variable {u q : K4}

namespace Stock
variable [BookTheory] [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
include A

theorem adjusted_price (r : ℝ) :
    Price r (adjusted s u) ↔ Price r (u 2) := by
  have hx := A.xi_exact (u 3)
  constructor
  · intro h
    simpa only [adjusted, div_mul_cancel₀ _ hx.low.ne_zero, add_zero] using h.mul hx.price
  · intro h
    simpa only [sub_zero] using h.div hx.low

end Stock

namespace Bud
variable [BookTheory] [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable (B : c.Bud s d G v l m)
include B

theorem energy_pocket (hu : u ∈ s.U) :
    s.Energy (flag s b m) (c.wand s (c.downChart s u 2)) ↔
    s.Energy (flag s b m) (adjusted s u) := by
  by_cases h : (b.charge m.word).2 = 0
  · have q := B.flag_q.mpr h
    exact iff_of_true (energy_vacant q) (energy_vacant q)
  have d (h' : Price (-s.pitchR) (u 2)) :
      Price 0 (c.wand s (c.downChart s u 2) - adjusted s u) :=
    (B.wand_section hu (h'.mono (by xpay s.weight_pos []))).mono (by xpay s.weight_pos [])
  exact ⟨fun e => B.energy_move e (d
      ((B.price_wand hu (by xpay s.weight_pos [])).mp (B.near h e))).sub_symm,
    fun e => B.energy_move e (d ((B.adjusted_price _).mp (B.near h e)))⟩

end Bud

namespace Stock
variable [BookTheory] [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
include A

theorem live_down (hc : m.card ≤ s.armCap) (hu : u ∈ s.U) :
    c.LiveAt s b m (c.downChart s u 2) ↔ Ready s b m (adjusted s u) :=
  and_congr_right fun hs => (A.bud hs hc).energy_pocket hu

theorem live_up (hc : m.card ≤ s.armCap) (hq : q ∈ c.Q s) :
    c.LiveAt s b m (q 2) ↔ Ready s b m (adjusted s (c.upChart s q)) := by
  rw [← A.live_down hc (A.up_mem hq), A.down_up hq]

end Stock

/-! ## Temporal offsets

Prices are here for offsets of size up to the last beat band. We lose
little enough in `b` to absorb the correction into time widths.
-/

/-- Offset range used at the last band. -/
abbrev Stirred (s : Stage) (δ : K) := Price (-(s.fy (2.1 * s.b'))) δ

/-- Pitch multiplier change coefficient from a temporal offset. -/
abbrev tint (s : Stage) (δ : K) := s.α * s.ct * δ

variable {δ : K}

theorem stirred_seed (h : Stirred s δ) : s.seed δ :=
  h.mono (by xpay s.weight_pos [])

theorem tine_b :
    (b.tine s m δ).b = (flag s b m).b + tint s δ := by
  change s.α * (s.ct * (b.strand m δ).1 + s.cz * (b.strand m δ).2) =
    s.α * (s.ct * _ + s.cz * _) + _
  rw [Book.strand_fst, Book.strand_snd]
  unfold tint
  ring

namespace Stock
include A

theorem tine_pitch :
    (b.tine s m δ).pitch = (flag s b m).pitch + tint s δ / (flag s b m).q := by
  rw [Label.pitch,tine_b,A.tine_q,add_div]

theorem tint_price (h : Stirred s δ) :
    Price (s.peel - s.fy (2.2 * s.b')) (tint s δ) := by
  unfold tint
  dprice s.weight_pos [alpha_exact s, A.drift.ct_price, show Price _ _ from h]

end Stock

namespace Bud
variable [BookTheory]
variable (B : c.Bud s d G v l m)
include B

theorem pitch_delta (h : Stirred s δ) :
    Price (s.fy 0.48) ((b.tine s m δ).pitch - (flag s b m).pitch) := by
  rw [B.tine_pitch, add_sub_cancel_left]
  by_cases e : (b.charge m.word).2 = 0
  · rw [B.flag_q.mpr e, div_zero]
    exact .zero
  exact ((B.tint_price h).div (B.q_low e)).mono (by xpay s.weight_pos [])

theorem strut_delta (h : Stirred s δ) :
    Price (s.fy 0.4) ((b.tine s m δ).strut - (flag s b m).strut) := by
  have hp := B.pitch_delta h
  have g : Price (-s.belt-s.bandN) (b.tine s m δ).pitch :=
    by simpa only [sub_add_cancel] using (hp.mono (by xpay s.weight_pos [])).add B.pitch
  rw [Label.strut,Label.strut,B.tine_q,← sub_div,← mul_sub,sq_sub_sq]
  dprice s.weight_pos [B.q_price,B.pitch,g,hp]

theorem energy_tine (h : Stirred s δ) :
    s.Energy (b.tine s m δ) x ↔ s.Energy (flag s b m) x := by
  let z := (b.tine s m δ).pitch - (flag s b m).pitch
  have e : s.Energy (b.tine s m δ) x ↔ s.Energy (flag s b m) (x - z) := by
    unfold Params.Energy
    rw [B.tine_q,sub_sub,sub_add_cancel]
  have p : Price 0 (x - (x-z)) := by
    rw [sub_sub_cancel]
    exact (B.pitch_delta h).mono (by xpay s.weight_pos [])
  exact e.trans ⟨fun g => B.energy_move g p, fun g => B.energy_move g p.sub_symm⟩

end Bud

/-! ## Carrier ingredients

`rod`, read off near the junction, accounts for the leg of the phase
multiplying the transverse label `b`. `clockAt` is pen time in this
chart. `skin` is the bare carrier phase, without sky modulation or
rotations in the chamber variables.
-/

def rod (c : Chamber) (s : Stage) (q : K4) :=
  c.upChart s q 0 + c.wand s (q 2) * s.twig (q 3)

def clockAt (c : Chamber) (s : Stage) (q : K4) :=
  s.frame.t (c.upChart s q)

def skin (c : Chamber) (s : Stage) (L : Label) (q : K4) :=
  s.scar L (c.upChart s q 0) (c.upChart s q 1) (c.wand s (q 2)) (q 3)

theorem skin_eq (c : Chamber) (s : Stage) (L : Label) (q : K4) :
    c.skin s L q =
      L.q * c.upChart s q 1 + L.b * c.rod s q - L.strut * s.bough (q 3) := by
  unfold skin Plane.scar rod
  rw [mul_add,← mul_assoc _ (c.wand ..),← add_assoc]

theorem foil_eq (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (m a q) :
    c.foil s v m a q =
      c.skin s (flag s b m) q + (b.charge m.word).1 * a 0 + (b.charge m.word).2 * a 1 +
        v.phase s m.word (c.clockAt s q + a 0) := rfl

section

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [RoomTheory] [FaintTheory] [ElemTheory]

namespace Stock
include A

theorem up_lifts : LiftsOn (c.upChart s) (c.Q s) :=
  .pi fun i => (.mul (.const (dilWeight s.α⁻¹ i)) (A.proper.fold_rate.lifts.apply i))

theorem clock_lifts : LiftsOn (c.clockAt s) (c.Q s) :=
  .add (.mul (.const _) (A.up_lifts.apply 0)) (.mul (.const _) (A.up_lifts.apply 3))

theorem rod_lifts : LiftsOn (c.rod s) (c.Q s) := by
  unfold rod wand
  simp only [div_eq_mul_inv]
  exact .add (A.up_lifts.apply 0)
    (.mul (.mul (.sub (.const _) (.apply .id 2)) (.const _))
      (.post (.apply .id 3) A.twig.lifts))

theorem skin_lifts (L : Label) : LiftsOn (c.skin s L) (c.Q s) := by
  rw [funext (skin_eq c s L)]
  exact .sub (.add (.mul (.const _) (A.up_lifts.apply 1)) (.mul (.const _) A.rod_lifts))
    (.mul (.const _) (.post (.apply .id 3) A.bough.lifts))

theorem foil_lifts (m : Ink b.Wave) :
    LiftsOn (fun z : Sky × K4 => c.foil s v m z.1 z.2) (Set.univ ×ˢ c.Q s) := by
  simp only [foil_eq]
  exact .add (.add (.add
    ((A.skin_lifts _).comp (.snd .id) (fun _ hz => hz.2))
    (.mul (.const _) (.apply (.fst .id) 0))) (.mul (.const _) (.apply (.fst .id) 1)))
    (.post (.add
      (A.clock_lifts.comp (.snd .id) (fun _ hz => hz.2)) (.apply (.fst .id) 0))
      (A.motion.uniform_phase m.word).lifts)

theorem up_hol (hq : q ∈ c.Q s) :
    Hol (c.upChart s) (disc s.shirt q) :=
  hol_pi_iff.mpr fun i => .mul (.const _) ((A.proper.fold_rate.hol _ hq).apply i)

theorem clock_hol (hq : q ∈ c.Q s) :
    Hol (c.clockAt s) (disc s.shirt q) :=
  .add (.mul (.const _) ((A.up_hol hq).apply 0)) (.mul (.const _) ((A.up_hol hq).apply 3))

theorem rod_hol (hq : q ∈ c.Q s) :
    Hol (c.rod s) (disc (s.fy s.geom) q) := by
  unfold rod wand
  simp only [div_eq_mul_inv]
  exact .add (((A.up_hol hq).mono (disc_anti (by xpay s.weight_pos []))).apply 0)
    (.mul (.mul (.sub (.const _) (.apply .id 2)) (.const _))
      ((A.twig.hol (q 3)).comp (.apply .id 3) (fun _ hz => (mem_disc.mp hz).apply 3)))

theorem skin_hol (hq : q ∈ c.Q s) (L : Label) :
    Hol (c.skin s L) (disc (s.fy s.geom) q) := by
  rw [funext (skin_eq c s L)]
  exact .sub (.add (.mul (.const _)
    (((A.up_hol hq).mono (disc_anti (by xpay s.weight_pos []))).apply 1))
    (.mul (.const _) (A.rod_hol hq))) (.mul (.const _) ((A.bough.hol (q 3)).comp
      (.apply .id 3) (fun _ hz => (mem_disc.mp hz).apply 3)))

variable {z : K4}

theorem fold_shift (hq : q ∈ c.Q s)
    (hl : s.fee ≤ r) (hz : z ∈ disc r q) :
    High (r - s.fee) (c.fold z - c.fold q) :=
  A.kit.fold_cheap.lip hq (sub_nonneg.mpr hl) (by rwa [sub_add_cancel])

theorem up0_shift (hq : q ∈ c.Q s)
    (hl : s.fee ≤ r) (hz : z ∈ disc r q) :
    High (r - s.fee - s.peel) (c.upChart s z 0 - c.upChart s q 0) := by
  change High _ (s.α⁻¹ * _ - s.α⁻¹ * _)
  rw [← mul_sub]
  exact ((alpha_exact s).inv.price.mul_high
    ((A.fold_shift hq hl hz).apply 0)).mono (by karith)

theorem up1_shift (hq : q ∈ c.Q s)
    (hl : s.fee ≤ r) (hz : z ∈ disc r q) :
    High (r - s.fee - 2*s.peel) (c.upChart s z 1 - c.upChart s q 1) := by
  change High _ (s.α⁻¹ ^ 2 * _ - s.α⁻¹ ^ 2 * _)
  rw [← mul_sub]
  exact (((alpha_exact s).inv.price.pow 2).mul_high
    ((A.fold_shift hq hl hz).apply 1)).mono (by norm_num)

theorem up3_shift (hq : q ∈ c.Q s)
    (hl : s.fee ≤ r) (hz : z ∈ disc r q) :
    High (r - s.fee) (c.upChart s z 3 - c.upChart s q 3) := by
  change High _ (1 * _ - 1 * _)
  rw [one_mul,one_mul]
  exact (A.fold_shift hq hl hz).apply 3

theorem clock_shift (hq : q ∈ c.Q s)
    (hl : s.fee ≤ r) (hz : z ∈ disc r q) :
    High (r - s.fee - s.fy s.geom) (c.clockAt s z - c.clockAt s q) := by
  change High _ (s.α * s.ct * _ + s.τ * _ - (s.α * s.ct * _ + s.τ * _))
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  exact (((alpha_exact s).price.mul A.drift.ct_price).mul_high
    (A.up0_shift hq hl hz) |>.mono (by karith)).add
    ((A.drift.τ_price.mul_high (A.up3_shift hq hl hz)).mono (by karith))

theorem clock_diff (hq : q ∈ c.Q s) :
    Price (-s.fee) (q 0 - c.clockAt s q) := by
  have h := (A.proper.deploy_diff (A.proper.fold_maps hq)).apply 0
  rw [A.proper.deploy_fold hq] at h
  exact h

theorem wand_coarse (hq : q ∈ c.Q s) :
    Price (-s.peel) (c.wand s (q 2)) := by
  have h : High s.shirt (q 2 - c.pJ) := hq
  exact (h.price.sub_symm.div (alpha_exact s).low).mono (by xpay s.weight_pos [])

theorem rod_shift (hq : q ∈ c.Q s)
    (hl : s.fy s.geom ≤ r) (hz : z ∈ disc r q) :
    High (r - s.fee - s.peel) (c.rod s z - c.rod s q) := by
  rw [rod,rod,add_sub_add_comm]
  refine (A.up0_shift hq (le_trans (by xpay s.weight_pos []) hl) hz).add ?_
  rw [← sub_add_sub_cancel _ (c.wand s (q 2)*s.twig (z 3)),← sub_mul,wand_sub,← mul_sub]
  have pos : 0 ≤ s.fee := by xpay s.weight_pos []
  refine High.add ?_ ?_
  · exact ((((mem_disc.mp hz).apply 2).div (alpha_exact s).low).neg.mul_price
      (A.twig_price _)).mono (by karith [pos])
  · exact ((A.wand_coarse hq).mul_high
      (A.twig.shift hl ((mem_disc.mp hz).apply 3))).mono (by karith [pos])

end Stock

namespace Bud
variable (B : c.Bud s d G v l m) [BookTheory] {z : K4}
include B

theorem skin_rough (hq : q ∈ c.Q s)
    (hz : z ∈ disc (s.fy 4) q) :
    High 0 (c.skin s (flag s b m) z - c.skin s (flag s b m) q) := by
  rw [skin_eq,skin_eq,sub_sub_sub_comm,add_sub_add_comm,← mul_sub,← mul_sub,← mul_sub]
  refine High.sub (.add ?_ ?_) ?_
  · exact (B.q_price.mul_high
      (B.up1_shift hq (by xpay s.weight_pos []) hz)).mono (by xpay s.weight_pos [])
  · exact (B.b_price.mul_high
      (B.rod_shift hq (by xpay s.weight_pos []) hz)).mono (by xpay s.weight_pos [])
  · exact (B.strut.mul_high (B.bough.shift (by xpay s.weight_pos [])
      ((mem_disc.mp hz).apply 3))).mono (by xpay s.weight_pos [])

theorem skin_soft (h : (b.charge m.word).2 = 0) (z) :
    c.skin s (flag s b m) z = (flag s b m).b * c.rod s z := by
  rw [skin_eq,Label.strut,B.flag_q.mpr h]
  simp

theorem skin_soft_shift (h : (b.charge m.word).2 = 0) (hq : q ∈ c.Q s)
    (hz : z ∈ disc s.rindTurn q) :
    High 0 (c.skin s (flag s b m) z - c.skin s (flag s b m) q) := by
  rw [B.skin_soft h,B.skin_soft h,← mul_sub]
  exact ((B.soft_b h).mul_high (B.rod_shift hq
    (by xpay s.weight_pos []) hz)).mono (by xpay s.weight_pos [])

theorem skin_soft_phase (h : (b.charge m.word).2 = 0) (hq : q ∈ c.Q s) :
    Hol (fun q => KC.phase (c.skin s (flag s b m) q)) (disc s.rindTurn q) :=
  (hol_phase _).comp
    ((B.skin_hol hq _).mono (disc_anti (by xpay s.weight_pos [])))
    (fun _ hz => B.skin_soft_shift h hq hz)

end Bud

/-! ## The modulated carrier -/

variable {a : Sky}

/-- Coarse disc, including sky. -/
abbrev veranda (s : Stage) (a : Sky) (q : K4) :=
  disc s.rindTurn a ×ˢ disc s.rindTurn q

theorem Brink.veranda {Z : Set K} (g : c.Brink s Z r q) :
    gateBox s r a q ⊆ veranda s a q :=
  Set.prod_mono Set.Subset.rfl g.coarse

def clapper (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave)
    (a : Sky) (q : K4) :=
  v.phase s m.word (c.clockAt s q + a 0)

namespace Stock
include A

theorem clapper_phase (hq : q ∈ c.Q s) (m : Ink b.Wave) (a) :
    Hol (fun z => KC.phase (c.clapper s v m z.1 z.2)) (veranda s a q) := by
  refine ((A.motion.uniform_exp m.word).hol (c.clockAt s q + a 0)).comp
    (.add ((A.clock_hol hq).comp (.snd .id)
      (fun _ hz => disc_anti (by xpay s.weight_pos []) hz.2))
      (.apply (.fst .id) 0)) ?_
  intro z hz
  rw [mem_disc,add_sub_add_comm]
  exact ((A.clock_shift hq (by xpay s.weight_pos []) hz.2).mono (by xpay s.weight_pos [])).add
    (((mem_disc.mp hz.1).apply 0).mono (by xpay s.weight_pos []))

end Stock

/-! ### Exponential widths -/

namespace Bud
variable (B : c.Bud s d G v l m) [BookTheory]
include B

theorem foil_soft (h : (b.charge m.word).2 = 0) (a q) :
    c.foil s v m a q =
      c.skin s (flag s b m) q + (b.charge m.word).1 * a 0 := by
  rw [foil_eq,h,zero_mul,B.soft_phase h,add_zero,add_zero]

theorem foil_soft_phase (h : (b.charge m.word).2 = 0) (hq : q ∈ c.Q s) :
    Hol (fun z => KC.phase (c.foil s v m z.1 z.2)) (veranda s a q) := by
  simp only [B.foil_soft h]
  exact phase_hol_add
    ((B.skin_soft_phase h hq).comp (.snd .id) (fun _ hz => hz.2))
    (phase_hol_lin ((B.soft_freq h).mono (by xpay s.weight_pos []))
      (.apply (.fst .id) 0) (a 0) (fun _ hz => (mem_disc.mp hz.1).apply 0))

theorem foil_rough_phase (hq : q ∈ c.Q s) :
    Hol (fun z => KC.phase (c.foil s v m z.1 z.2))
      (disc (s.fy 4) a ×ˢ disc (s.fy 4) q) := by
  have hs := (hol_phase _).comp ((B.skin_hol hq (flag s b m)).mono
    (disc_anti (by xpay s.weight_pos []))) (fun _ hz => B.skin_rough hq hz)
  have hc := (B.clapper_phase hq m a).mono
    (Set.prod_mono (disc_anti (show s.rindTurn ≤ s.fy 4 by xpay s.weight_pos []))
      (disc_anti (show s.rindTurn ≤ s.fy 4 by xpay s.weight_pos [])))
  have hp : Price (-(s.fy 4)) (b.charge m.word) :=
    B.freq_price.mono (by xpay s.weight_pos [])
  simp only [foil_eq]
  refine phase_hol_add (phase_hol_add (phase_hol_add ?_ ?_) ?_) hc
  · exact hs.comp (.snd .id) (fun _ hz => hz.2)
  · exact phase_hol_lin hp.fst (.apply (.fst .id) 0) (a 0)
      (fun _ hz => (mem_disc.mp hz.1).apply 0)
  · exact phase_hol_lin hp.snd (.apply (.fst .id) 1) (a 1)
      (fun _ hz => (mem_disc.mp hz.1).apply 1)

end Bud

/-! ## Carrier differences -/

theorem foil_delta (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (m a q q') :
    c.foil s v m a q' - c.foil s v m a q =
      c.skin s (flag s b m) q' - c.skin s (flag s b m) q +
      (c.clapper s v m a q' - c.clapper s v m a q) := by
  rw [foil_eq,foil_eq,add_sub_add_comm,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  rfl

namespace Stock
include A

/-- Holomorphy transfer for carrier increments. -/
theorem foil_delta_phase {P : Type} [Arcs P] {V : Set P}
    {w : P → Sky} {x y : P → K4} {q' : K4}
    (hq : q ∈ c.Q s) (hq' : q' ∈ c.Q s)
    (hw : Hol w V) (hx : Hol x V) (hy : Hol y V)
    (wa : Set.MapsTo w V (disc s.rindTurn a))
    (xm : Set.MapsTo x V (disc s.rindTurn q))
    (ym : Set.MapsTo y V (disc s.rindTurn q'))
    (hk : Hol (fun z => KC.phase
      (c.skin s (flag s b m) (y z) - c.skin s (flag s b m) (x z))) V) :
    Hol (fun z => KC.phase
      (c.foil s v m (w z) (y z) - c.foil s v m (w z) (x z))) V := by
  simp only [foil_delta]
  have g := (A.clapper_phase hq' m a).comp (hw.pair hy) (fun _ hz => ⟨wa hz,ym hz⟩)
  have h := (A.clapper_phase hq m a).comp (hw.pair hx) (fun _ hz => ⟨wa hz,xm hz⟩)
  exact phase_hol_add hk (phase_hol_sub g h)

end Stock

namespace Bud
variable (B : c.Bud s d G v l m) [BookTheory]
include B

theorem tug_phase (hq : q ∈ c.Q s) {t : K4} (ht : High (s.fy 20) t) :
    Hol (fun z => KC.phase
      (c.foil s v m z.1 (c.tug t z.2) - c.foil s v m z.1 z.2))
      (veranda s a q) := by
  have mem {z} (hz : z ∈ veranda s a q) : z.2 ∈ c.Q s :=
    B.kit.disc_Q hq (disc_anti (by xpay s.weight_pos []) hz.2)
  have jm : Set.MapsTo (fun z => c.tug t z.2) (veranda s a q) (disc s.rindTurn q) := by
    intro z hz
    rw [mem_disc,← sub_add_sub_cancel _ z.2]
    exact ((mem_disc.mp (B.tugged (mem hz) ht).2).mono (by xpay s.weight_pos [])).add hz.2
  have jh : Hol (fun z => c.tug t z.2) (veranda s a q) :=
    (B.tug_hol hq ht).comp (.snd .id) (fun _ hz => hz.2)
  refine B.foil_delta_phase (a := a) hq hq (.fst .id) (.snd .id) jh
    (fun _ hz => hz.1) (fun _ hz => hz.2) jm ?_
  have sh := (B.skin_hol hq (flag s b m)).mono
    (disc_anti (show s.fy s.geom ≤ s.rindTurn by xpay s.weight_pos []))
  refine (hol_phase 0).comp
    ((sh.comp jh jm).sub (sh.comp (.snd .id) (fun _ hz => hz.2))) (fun z hz => ?_)
  rw [mem_disc,sub_zero]
  exact B.skin_rough (mem hz) (disc_anti (by xpay s.weight_pos []) (B.tugged (mem hz) ht).2)

end Bud

end

/-! ## Sky width for carrier differences -/

/-- Faint sky signal. -/
abbrev Thin (s : Stage) (l : ℝ) (f : Sky → KC) :=
  ∃ g, s.Faint l g ∧ ∀ a, f a = g (a 0)

/-- We normally encounter `Thin` via a field with more arguments,
e.g., `Thin s l (fun a => ...)`. -/
theorem thin_congr {f g : Sky → KC} (hf : Thin s l f) (e : ∀ a, f a = g a) :
    Thin s l g :=
  funext e ▸ hf

theorem thin_at {f : Sky → KC} (hf : Thin s l f) {a a' : Sky} (e : a 0 = a' 0) :
    f a = f a' := by
  obtain ⟨_,_,h⟩ := hf
  rw [h,h a',e]

theorem thin_faint {f : Sky → KC} (hf : Thin s l f) :
    s.Faint l (fun t => f ![t,0,0]) := by
  obtain ⟨g,hg,h⟩ := hf
  exact (show (fun t => f ![t,0,0]) = g from funext fun _ => h _).symm ▸ hg

namespace Stock
variable [FaintTheory]
include A

variable {f g : Sky → KC}

theorem thin_const (x : KC) : Thin s l (fun _ => x) :=
  ⟨_,A.ear.const _ _,fun _ => rfl⟩

theorem thin_add (hf : Thin s l f) (hg : Thin s l g) : Thin s l (fun a => f a + g a) :=
  let ⟨_,p,h⟩ := hf
  let ⟨_,p',h'⟩ := hg
  ⟨_,A.ear.add p p',fun a => congrArg₂ _ (h a) (h' a)⟩

theorem thin_mul (hf : Thin s l f) (hg : Thin s l g) : Thin s l (fun a => f a * g a) :=
  let ⟨_,p,h⟩ := hf
  let ⟨_,p',h'⟩ := hg
  ⟨_,A.ear.mul A.full p p',fun a => congrArg₂ _ (h a) (h' a)⟩

open scoped ComplexConjugate in
theorem thin_star (hf : Thin s l f) : Thin s l (fun a => conj (f a)) :=
  let ⟨_,p,h⟩ := hf
  ⟨_,A.ear.conjugate p,fun a => congrArg _ (h a)⟩

theorem thin_integral {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Finite]
    {f : I → Sky → KC}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (h : ∀ i ∈ μ.set, Thin s l (f i)) :
    Thin s l (fun a => ∫ᶻ i, f i a ∂μ) := by
  refine ⟨fun t => ∫ᶻ i, f i ![t,0,0] ∂μ,
    A.ear.integral ?_ (fun i hi => thin_faint (h i hi)),
    fun a => integralZ_congr fun i hi => thin_at (h i hi) rfl⟩
  exact hf.comp (.pair (.fst .id) (.pi (by
    intro i
    fin_cases i
    · exact .snd .id
    all_goals exact .const 0))) (fun _ hz => ⟨hz.1,trivial⟩)

theorem thin_delay (w : Word b.Wave) {x y : K} (e : Price (-s.fy 10) (y - x)) :
    Thin s l (fun a => KC.phase (v.phase s w (y + a 0) - v.phase s w (x + a 0))) := by
  refine ⟨_,A.ear.translate x (A.motion.delay w _ e),fun a => ?_⟩
  rw [add_assoc, add_sub_cancel, add_comm _ y, add_comm _ x]

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [RoomTheory] [ElemTheory]

/-- On a clock line (or fixed echo step), if the two points don't
differ too far in time, the carrier difference is a thin sky signal. -/
theorem thin_delta {q' : K4} (hq : q ∈ c.Q s) (hq' : q' ∈ c.Q s)
    (e : Price (-s.fy 10) (q' 0 - q 0)) (m : Ink b.Wave) :
    Thin s l (fun a => KC.phase (c.foil s v m a q' - c.foil s v m a q)) := by
  have t := (A.clock_diff hq').sub (A.clock_diff hq)
  rw [sub_sub_sub_comm] at t
  have d := e.sub (t.mono (by xpay s.weight_pos []))
  rw [sub_sub_cancel] at d
  simp only [foil_delta, KC.phase_add]
  exact A.thin_mul (A.thin_const _) (A.thin_delay m.word d)

end Stock

/-! ## Carrier algebra -/

theorem charge_nil : b.charge (0 : Ink b.Wave).word = 0 := by
  simp [Book.charge]

theorem charge_flip : b.charge m.flip.word = -b.charge m.word := by
  simp only [Book.charge,Ink.word_flip,Word.neg_dot]

theorem charge_add : b.charge (m+n).word = b.charge m.word + b.charge n.word := by
  simp only [Book.charge,Ink.word_add,Word.add_dot]

theorem flag_nil : flag s b 0 = 0 := by
  rw [flag,charge_nil]
  simp [Frame.lab]

theorem flag_flip : flag s b m.flip = -flag s b m := by
  rw [flag,charge_flip,flag]
  simp only [Frame.lab,Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add]
  rfl

theorem flag_add : flag s b (m+n) = flag s b m + flag s b n := by
  rw [flag,charge_add,flag,flag]
  simp only [Frame.lab,Prod.fst_add,Prod.snd_add,mul_add,Prod.mk_add_mk]
  rw [add_add_add_comm,add_add_add_comm (s.frame.τ * _)]

theorem pitch_neg (L : Label) : (-L).pitch = L.pitch :=
  neg_div_neg_eq _ _

theorem strut_neg (L : Label) : (-L).strut = -L.strut := by
  unfold Label.strut
  rw [pitch_neg,show (-L).q = -L.q from rfl,neg_mul,neg_div]

variable (c s v)

theorem foil_nil (a : Sky) (q : K4) : c.foil s v 0 a q = 0 := by
  rw [foil_eq,charge_nil,flag_nil,skin_eq]
  simp [Label.strut,Label.q,Label.b]

theorem foil_flip (m : Ink b.Wave) (a : Sky) (q : K4) :
    c.foil s v m.flip a q = -c.foil s v m a q := by
  rw [foil_eq,charge_flip,flag_flip,skin_eq,strut_neg,Ink.word_flip,v.phase_neg,foil_eq,skin_eq]
  simp only [Label.q,Label.b,Prod.fst_neg,Prod.snd_neg,neg_mul]
  abel

/-- The carrier defect for a product. -/
theorem foil_mul (m n : Ink b.Wave) (a : Sky) (q : K4) :
    c.foil s v m a q + c.foil s v n a q - c.foil s v (m+n) a q =
      kink s b m n * s.bough (q 3) := by
  simp only [foil_eq,skin_eq,charge_add]
  simp only [Ink.word_add,Speed.phase_add,kink,
    flag_add,Label.q,Label.b,Prod.fst_add,Prod.snd_add,add_mul,sub_mul]
  abel

variable {c s v}

namespace Stock
include A

theorem ready_nil [BookTheory] : Ready s b 0 x :=
  ⟨.zero,energy_vacant (by rw [flag_nil]; rfl)⟩

theorem ready_flip [BookTheory] (h : Ready s b m x) : Ready s b m.flip x := by
  refine ⟨h.1.flip, ?_⟩
  rw [flag_flip,Params.Energy,pitch_neg]
  change Price _ (-_ * _)
  rw [neg_mul]
  exact h.2.neg

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem kink_phase (h : Price (-s.bandN) (kink s b m n)) (x : K) :
    Hol (fun y => KC.phase (kink s b m n * s.bough y)) (disc s.bandN x) := by
  have e : s.fy s.geom ≤ s.bandN := by xpay s.weight_pos []
  exact phase_hol_lin h ((A.bough.hol x).mono (disc_anti e)) _
    (fun _ hz => A.bough.shift e hz)

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
