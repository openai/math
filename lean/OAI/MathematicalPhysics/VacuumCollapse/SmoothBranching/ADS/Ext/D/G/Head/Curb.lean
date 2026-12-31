module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCalibration

/-!
# Keeping the planar tests pronounced

There are two subsidiary scales below any nonzero price. The hard tiers are
separated by powers of a log. We use an even slower growing cap on hard
digits so that passing from fixed finite to variable nonstandard
digits doesn't compromise the two nonvanishing tests on one family (planar
longitude and discriminant). This implements planar genericity on the
whole digit box, regardless of hards of other colors. Cf. ADS `dann`, F.C2,
and the ordinary palettes in bchirp.

We also place the slot origins on the mask clock, at even smaller spacing than
the inverse digit cap, appreciable modulo subpowers of the log. This suffices
in lieu of origins with irrational differences.

Also the press recipe (`unmarked`, before slope rounding, and
`Temper` as a predicate usable even after rounding), and the
calibration of the palette:
* rendering unmarked rolls, given the spindle renderings;
* pricing, conservation, payment balance;
* coherence on optical stencils.

These do not yet require applying the nonvanishing tests to modes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.ZRead
open Classical

open Ultra ZoomCalc Filter

namespace Curb

set_option backward.isDefEq.respectTransparency.types false in
/-- Two tests: planar longitudinal component, and planar discriminant. -/
inductive Test
| longitudinal
| square
deriving Fintype

variable [Pen.Press]

section
variable {R : Type} [Field R] (t : Test) (o : Bool)

omit [Pen.Press] in
def plays (k : Label R) : Prop :=
  k ≠ 0 ∧
  match t with
  | .longitudinal => o = true → ¬ k.pair
  | .square => ∀ i, ¬k.sings i

variable [Algebra ℝ R]

def u (i : Fin 24) : R := algebraMap ℝ R ((Pen.Press.family o).u i)

def vote (k : Label R) (i) := k.full i * algebraMap ℝ R ((Pen.Press.family o).wt i)

def E (k : Label R) := ∑ i, vote o k i
def B (k : Label R) := ∑ i, vote o k i * u o i
def J (k : Label R) := ∑ i, vote o k i * (u o i * u o i)

def result (k : Label R) : R :=
  match t with
  | .longitudinal => E o k
  | .square => E o k * J o k - B o k ^ 2

end

def cast (k : Pen.Label) : Label ℝ := fun i => k i

section
omit [Pen.Press]

private theorem pair_cast {k : Pen.Label} (n : cast k ≠ 0) (h : k.Half) : (cast k).pair := by
  simp only [Label.pair, decide_eq_true_eq]
  refine ⟨n, ?_⟩
  obtain ⟨_, _, rfl⟩ := h
  ext i
  simp [cast, Label.half, Pen.Label.half, Pen.Voice.label, Pen.Voice.half]

private theorem sings_cast {k : Pen.Label} (h : k.Vertex) : ∃ i, (cast k).sings i := by
  obtain ⟨i, n, hn, rfl⟩ := h
  have e : cast (Pen.Label.single i n) = Label.single i (n : ℝ) := by
    funext j
    simp [cast, Pen.Label.single, Pen.Voice.label, Pen.Voice.single, Label.single,
      Label.ofCounts, eq_comm]
  rw [e]
  exact ⟨_, Label.sings_single _ (Int.cast_ne_zero.mpr hn)⟩

end

theorem real_test {t o k} (p : plays t o (cast k)) : result t o (cast k) ≠ 0 := by
  let x := Pen.Press.family o
  let w := Pen.counts x.wt k.base
  have a : k.base.label = k := by funext i; rw [Pen.Voice.label, k.base_last, k.base_castSucc, sub_zero]
  have n : k.base.label ≠ 0 := a.symm ▸ show k ≠ 0 from fun e => p.1 (by rw [e]; ext; simp [cast])
  have v : vote o (cast k) = w := by
    funext i
    change _ * (x.wt i) = (k.base i : ℝ) * x.wt i
    cases i using Fin.lastCases
    · rw [Label.full_last, k.base_last, Int.cast_zero]
    · rw [Label.full_castSucc, k.base_castSucc]; rfl
  cases t
  · rw [result,E,v]
    exact (Pen.Press.proper o).long n (fun g h => p.2 g (pair_cast p.1 (a ▸ h)))
  · rw [result,E,B,J,v]
    refine (Pen.Press.proper o).nonvertex n (fun h => ?_)
    obtain ⟨i,hi⟩ := sings_cast (a ▸ h : k.Vertex)
    exact p.2 i hi

def box (n : ℕ) : Set Pen.Label :=
  Set.Icc (fun _ => -n) (fun _ => n)

def allows (X : ℝ) (n : ℕ) : Prop :=
  ∀ k ∈ box n, ∀ t o, plays t o (cast k) →
    1 ≤ X * |result t o (cast k)|

def cap (X : ℝ) : ℕ :=
  Nat.findGreatest (allows X) ⌊X⌋₊

variable {X : Hy ℝ}

theorem upper (h : Huge 0 X) : Ev (cap X ≤ X) := by
  filter_upwards [h.const_lt 0] with _ hx
  refine le_trans ?_ (Nat.floor_le hx.le)
  exact Nat.cast_le.mpr (Nat.findGreatest_le _)

theorem lower (h : Huge 0 X) (n : ℕ) : Ev (n ≤ cap X ∧ allows X (cap X)) := by
  have e : Ev (allows X n) := by
    refine (eventually_all_finite (Set.finite_Icc ..)).mpr fun k _ =>
      eventually_all.mpr fun t => eventually_all.mpr fun o => ?_
    by_cases p : plays t o (cast k)
    · filter_upwards [h.const_lt (1 / |result t o (cast k)|)] with _ hx
      exact fun _ => (div_le_iff₀ (abs_pos.mpr (real_test p))).mp hx.le
    · exact Ev.of_forall fun q => (p q).elim
  filter_upwards [h.const_lt n,e] with _ hx hx'
  exact ⟨Nat.le_findGreatest (Nat.le_floor hx.le) hx', Nat.findGreatest_spec (Nat.le_floor hx.le) hx'⟩

variable [Zoom]

omit [Pen.Press] in
theorem plays_key {k : Label K} {r : Hy (Label ℝ)} (h : k.Key r)
    {t o} (p : plays t o k) : Ev (plays t o r) := by
  cases t
  · exact (h.ne.and h.pair).mono fun e => ⟨e.1.mp p.1, by rw [← e.2]; exact p.2⟩
  · have a : Ev (∀ i, k.sings i ↔ r.sings i) := eventually_all.mpr h.sings
    exact (h.ne.and a).mono fun e => ⟨e.1.mp p.1, fun i j => p.2 i ((e.2 i).mpr j)⟩

theorem result_key {k : Label K} {r : Hy (Label ℝ)} (h : k.Key r) (t o) :
    Reads (result t o k) (result t o r) := by
  have v (i) : Reads (vote o k i) (vote o r i) :=
    (h.full i).rd.mul (.real _)
  have a (i) : Reads (u o i : K) (u o i) := .real _
  have e : Reads (E o k) (E o r) := by unfold E; zread [v]
  cases t
  · exact e
  · simp only [result,J,B]
    zread [e,v,a]

def Clear (τ d : K) : Prop :=
  ∀ k : Label K, (∀ i, IntK (k i)) → (∀ i, |k i| < d) →
    ∀ t o, plays t o k → 1 ≲ₖ[ksubpow τ⁻¹] result t o k

private theorem clear (h : Huge 0 X) {x τ d : K} (rx : Reads x X)
    (hx : x ≲ₖ[ksubpow τ⁻¹] 1) (rd : Reads d (↑(cap X))) : Clear τ d := by
  intro k ki kb t o p
  choose z hz using ki
  let v : Hy Pen.Label := fun i => z i
  have a : k.Key (cast v) := fun i => Keyed.cast (hz i)
  have m : Ev (∀ i, |v i| ≤ (cap X : ℤ)) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(hz i).abs.ev_lt rd (kb i)] with _ e
    exact_mod_cast e.le
  have l : 1 ≤ x * |result t o k| := by
    apply Reads.one.le (rx.mul (result_key a t o).abs)
    filter_upwards [lower h 0, plays_key a p, m] with _ b u r
    exact b.2 v ⟨fun i => neg_le_of_abs_le (r i), fun i => le_of_abs_le (r i)⟩ t o u
  kgrow [l,hx]

structure Quality (τ d : K) : Prop where
  pos : 0 < τ
  small : τ ≺ₖ 1
  price : ExactPrice 0 τ
  huge : KHuge d
  bound : d ≲ₖ[ksubpow τ⁻¹] 1
  clear : Clear τ d

def tauR (F : ℝ) := (Real.log F)⁻¹

def limitR (F : ℝ) : ℝ := cap (Real.log (Real.log F))

private theorem limit (h : Huge 0 X) {x τ : K} (rx : Reads x X)
    (hx : x ≲ₖ[ksubpow τ⁻¹] 1) :
    ∃ d : K, Reads d (↑(cap X)) ∧ KHuge d ∧ d ≲ₖ[ksubpow τ⁻¹] 1 ∧ Clear τ d := by
  have md : Moderate (↑(cap X)) := by
    have m := rx.moderate
    unfold Moderate at *
    kgrow [m, upper h]
  obtain ⟨d,rd⟩ := md.exists_value
  have hd : KHuge d := by
    intro r
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine (K.real_strictMono hn).trans_le ((Reads.real _).le rd ?_)
    exact (lower h n).mono fun e => Nat.cast_le.mpr e.1
  exact ⟨d,rd,hd,by kgrow [hd, hx, rd.le rx (upper h)], clear h rx hx rd⟩

theorem recipe {F : Hy ℝ} {f : ℝ} (pos : 0 < f) (h : Reads (mon (-f)) F) :
    ∃ τ d : K, Reads τ (tauR F) ∧ Reads d (limitR F) ∧ Quality τ d := by
  have r := h.log (mon_pos _).ne'
  set y : K := (mon (-f)).log
  have hy : KHuge y := by rw [show y = _ from K.log_mon (-f)]; kgrow [pos]
  have g := r.khuge_iff.mp hy
  have s := r.log hy.pos.ne'
  have b : y.log ≲ₖ[ksubpow y⁻¹⁻¹] 1 := by
    rw [inv_inv,r.ksubpow_eq,s.kbound_iff .one one_ne_zero]
    exact g.log_subpow
  obtain ⟨d,rd,hu,bd,c⟩ := limit g.log s b
  refine ⟨y⁻¹,d,r.inv hy.pos.ne',rd,inv_pos.mpr hy.pos,by kgrow [hy],?_,hu,bd,c⟩
  rw [show y = _ from K.log_mon (-f)]
  kgrow [pos]

end Curb

/-- Place the pool origins inside the mask interval, with sub-subprice
separation. -/
def Curb.center {ι R : Type} [Finite ι] [Field R] (d : R) (i : ι) : R :=
  1/2 + (Finite.equivFin ι i).val / d^3

namespace Curb.Quality

variable [Zoom] {ι : Type} [Finite ι] [Pen.Press] {τ d : K} (h : Curb.Quality τ d)
include h

theorem center (p : ι) : Curb.center d p ≲ₖ 1 := by
  unfold Curb.center
  kgrow [h.huge]

theorem center_reads {x : Hy ℝ} (r : Reads d x) :
    Reads (Curb.center d : ι → K) (Curb.center x) := by
  unfold Curb.center
  zread [r]
  · exact fun _ => two_ne_zero
  · exact fun _ => pow_ne_zero _ h.huge.pos.ne'

theorem lanes (p : ι) (v : K) (hv : |v| ≤ 8) :
    Curb.center d p + τ * v ∈ Set.Ioo 0 1 := by
  unfold Curb.center
  rw [add_assoc]
  set y := _ + τ * v
  have e : y ≺ₖ 1 := by unfold y; kgrow [hv,h.small,h.huge]
  have s : |y| < 1/2 := by kgrow [e]
  constructor <;> linarith only [(abs_lt.mp s).1,(abs_lt.mp s).2]

theorem space (p q : ι) (i j : K) (n : p ≠ q) (ii : IntK i) (ni : i ≠ 0)
    (ib : |i| ≤ d^2) (ji : IntK j) :
    1 ≲ₖ[ksubpow τ⁻¹] i * (Curb.center d p - Curb.center d q) - j := by
  let a := (Finite.equivFin ι p).val
  let b := (Finite.equivFin ι q).val
  unfold Curb.center
  rw [add_sub_add_left_eq_sub, ← sub_div]
  change 1 ≲ₖ[ksubpow τ⁻¹] i * (((a:K) - b) / d^3) - j
  by_cases nj : j = 0
  · have e : a ≠ b := fun z => n ((Finite.equivFin ι).injective (Fin.ext z))
    have k := Roll.one_int ((IntK.natCast a).sub (IntK.natCast b))
      (sub_ne_zero.mpr (Nat.cast_injective.ne e))
    rw [nj,sub_zero]
    kgrow [Roll.one_int ii ni, h.bound, k, h.huge]
  · kgrow [Roll.one_int ji nj, ib, h.huge]

end Curb.Quality

/-! ## Press recipe (before slope rounding) -/

open Geo T.Glide

namespace Roll

variable [Request] [Design] [Forecast] [Pen.Press] {m : Menu}

section
variable {R : Type} [Field R] [Algebra ℝ R]

/-- Alter just the slope corrections. -/
def mark (b : Roll m R) (fix dot) :=
  {b with fix, dot}

def weightCell (b : Roll m R) (h p i k t) :=
  Pen.repair (b.paint p).solve (b.money h p k t) i / b.hard h

/-- Inserting the weight repair. -/
def engrave (b : Roll m R) : Roll m R :=
  {b with repair := fun h p i => ![b.weightCell h p i 1 0, b.weightCell h p i 0 1]}

theorem engrave_weight (b : Roll m R) (h p i k t) :
    b.engrave.weight h p i k t = k * b.ref p i + b.weightCell h p i k t := by
  have e : b.money h p k t = k • b.money h p 1 0 + t • b.money h p 0 1 := by
    rw [← money_mul, ← money_mul, ← money_add]; simp
  change k * b.ref p i + (k * b.weightCell h p i 1 0 + t * b.weightCell h p i 0 1) = _
  unfold weightCell
  rw [e, Pen.Moments.repair_add, Pen.Moments.repair_smul, Pen.Moments.repair_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def swatch (fee : ℝ → R) :=
  Pen.Print.paint (fee (db m * c 7))
    (fee (Spice.dilation m) / fee (pitchFee m) * algebraMap ℝ R intercept)
    (fee (db m * c 8)) ∘ printAt (m := m)

def palette (sp : Hue m → Spindle R) (fee : ℝ → R) (τ d : R) : Roll m R where
  spindle := sp
  dur h := fee h.band.scale
  turn := 2 * algebraMap ℝ R Real.pi
  pitch := fee (pitchFee m)
  angle h := algebraMap ℝ R (tune h)
  alpha := fee (Spice.dilation m)
  root := fee ((Spice.dilation m - pitchFee m) / 2)
  soft h := fee (-h.mask)
  n := fee (-Spice.hard m)
  tier h := τ ^ level h
  chirp h := fee (-h.band.chirp)
  mesh h := fee (-h.band.grid)
  time := 1
  tau := τ
  limit := d
  pool := Curb.center d
  yaw := fee (db m * c 7)
  offset := fee (db m * c 8)
  shift p := (swatch fee p).D
  P h := calibrateP (fee (Dial.buffer m)) (fee h.band.scale)
  Q h := calibrateQ (fee h.band.scale)
  vel p := (swatch fee p).t
  ref p := (swatch fee p).wt
  repair := 0
  fix := 0
  dot := 0

end

def unmarked (m : Menu) [Camera] (A : Ann ℝ) (Y : Almanac ℝ) : Roll m ℝ :=
  .engrave <| palette
    (fun h => Camera.spool A Y.nextDial (feeR m Y h.band.scale) h.seat (tune h))
    (feeR m Y) (Curb.tauR (baseR m Y)) (Curb.limitR (baseR m Y))

variable [Zoom]

/-- The properties installed independently of slope corrections. -/
structure Temper (b : Roll m K) (f : ℝ) : Prop extends Register b f where
  printed : b.Printed
  clear : Curb.Clear b.tau b.limit
  lanes (p) (v : K) : |v| ≤ 8 → b.pool p + b.tau * v ∈ Set.Ioo 0 1
  time : b.time = 1
  P (h) : b.P h = calibrateP (bufferUnit m f) (b.dur h)
  Q (h) : b.Q h = calibrateQ (b.dur h)

theorem Temper.mark {b : Roll m K} {f : ℝ} (r : b.Temper f) (g d) :
    (b.mark g d).Temper f :=
  { r with
    toRegister := { r.toRegister with }
    printed := { r.printed with } }

omit [Pen.Press] in
theorem Renders.mark {b : Roll m K} {w : Hy (Roll m ℝ)} (r : b.Renders w)
    {g d} {G : Hy (Hue m → ℝ → Two ℝ)} {D : Hy (Hue m → Pool m → Fin 24 → Fin 2 → ℝ → Two ℝ)}
    (hg : ∀ h, Models (g h) (G h)) (hd : ∀ h p i j, Models (d h p i j) (D h p i j)) :
    (b.mark g d).Renders (w.mark G D) :=
  { r with fix := hg, dot := hd }

def rate (f : ℝ) (x : ℝ) : K := mon (f * x)

section
variable {f : ℝ} {τ d : K} (c : Curb.Quality τ d) (sp : Hue m → Spindle K)
include c

private theorem tempered (hf : 0 < f) : (palette sp (rate f) τ d).engrave.Temper f where
  pos := hf
  dur _ := rfl
  turn := rfl
  pitch := rfl
  angle _ := rfl
  alpha := rfl
  root_pos := mon_pos _
  root := by
    change rate f _ ^ 2 = rate f _ / rate f _
    unfold rate
    rw [sq, ← mon_add, ← mon_sub]
    congr 1
    ring
  soft _ := by rw [← mul_neg]; rfl
  n := by rw [← mul_neg]; rfl
  tier _ := rfl
  chirp _ := by rw [← mul_neg]; rfl
  mesh _ := by rw [← mul_neg]; rfl
  yaw := rfl
  offset := rfl
  tau_pos := c.pos
  tau_small := c.small
  tau := c.price
  limit_pos := c.huge.pos
  growing := (khuge_iff c.huge.pos.le).mp c.huge
  limit := c.bound
  pool := c.center
  space := c.space
  printed := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, engrave_weight _⟩
  clear := c.clear
  lanes := c.lanes
  time := rfl
  P _ := rfl
  Q _ := rfl

variable {T D : Hy ℝ} {G : Hy (ℝ → ℝ)} (hg : ∀ x, Reads (rate f x) (G x))
include hg

omit c in
private theorem paintR (p : Pool m) : (swatch (rate f) p).Renders (swatch G p) :=
  Pen.Print.paint_renders (hg _)
    (((hg _).div (hg _) (mon_pos _).ne').mul (.real _)) (hg _) (mon_pos _).ne' _

private theorem inks {S : Hy (Hue m → Spindle ℝ)}
    (s : ∀ h, (sp h).Renders (S h)) (ht : Reads τ T) (hd : Reads d D) :
    (palette sp (rate f) τ d).Renders (palette S G T D) where
  spindle := s
  dur _ := hg _
  turn := Reads.mul (.ofNat _) (.real _)
  pitch := hg _
  angle _ := .real _
  alpha := hg _
  root := hg _
  soft _ := hg _
  n := hg _
  tier _ := ht.pow _
  chirp _ := hg _
  mesh _ := hg _
  time := .one
  tau := ht
  limit := hd
  pool := c.center_reads hd
  yaw := hg _
  offset := hg _
  shift p := (paintR hg p).D
  P := by
    simp only [palette,calibrateP]
    zread [hg]
    exact fun _ => pow_ne_zero _ (mul_ne_zero (by norm_num) (mon_pos _).ne')
  Q := by
    simp only [palette,calibrateQ]
    zread [hg]
    exact fun _ => mul_ne_zero (by norm_num) (mon_pos _).ne'
  vel p := (paintR hg p).t
  ref p := (paintR hg p).wt
  repair := .zero
  fix _ := fun _ _ _ _ => .zero
  dot _ _ _ _ := fun _ _ _ _ => .zero

end
omit [Pen.Press] in
private theorem Register.hard_ne {b : Roll m K} {f : ℝ} (r : b.Register f) (h) :
    b.hard h ≠ 0 := by
  rw [hard,r.n,r.tier]
  exact mul_ne_zero (mon_pos _).ne' (pow_ne_zero _ r.tau_pos.ne')

private theorem renders_engrave {b : Roll m K} {w : Hy (Roll m ℝ)} {f : ℝ}
    (t : b.engrave.Temper f) (r : b.Renders w)
    (s : ∀ p, Reads (b.paint p).solve (w.paint p).solve) :
    b.engrave.Renders w.engrave := by
  refine { r with repair := ?_ }
  intro h p i
  have e : Models (fun x : K × K => b.weightCell h p i x.1 x.2)
      (fun x => w.weightCell h p i x.1 x.2) := by
    unfold weightCell Pen.repair Pen.contract money plot hard
    zread [s,r.chirp,r.P,r.Q,r.shift,r.tau,r.mesh,r.n,r.tier]
    · exact fun _ _ _ _ => mul_ne_zero t.tau_pos.ne' (t.toRegister.mesh_pos h).ne'
    · exact t.toRegister.hard_ne h
  have k : Reads (b.weightCell h p i 1 0) (w.weightCell h p i 1 0) :=
    @e (1,0) trivial (fun [_] => (1,0)) ⟨.one,.zero⟩
  have u : Reads (b.weightCell h p i 0 1) (w.weightCell h p i 0 1) :=
    @e (0,1) trivial (fun [_] => (0,1)) ⟨.zero,.one⟩
  intro j; fin_cases j
  · exact k
  · exact u

/-- Installing all fields except the slope corrections. -/
theorem exists_temper [Camera] {p : Concert m} (h : p.Ready)
    (s : ∀ j : Hue m, ((p.picture j.band).spindle j.seat).Renders
      ((p.picture j.band).spool j.seat)) :
    ∃ b : Roll m K, b.Temper p.f ∧ b.Renders (unmarked m p.raw p.Y) ∧
      ∀ j, b.spindle j = (p.picture j.band).spindle j.seat := by
  obtain ⟨τ,d,ht,hd,c⟩ := Curb.recipe h.f_pos
    (F := baseR m p.Y) ((Reads.mon _).congr (h.base.mono Eq.symm))
  let sp (j : Hue m) := (p.picture j.band).spindle j.seat
  have r := tempered c sp h.f_pos
  refine ⟨_,r,?_,fun _ => rfl⟩
  unfold unmarked
  apply renders_engrave r
  · exact inks c sp (G := feeR m p.Y) h.read_fee s ht hd
  · intro v
    exact (paintR (G := feeR m p.Y) h.read_fee v).solve

/-! ## The calibration -/

open scoped Matrix BandPrice

namespace Temper

abbrev yawRate (m : Menu) (f : ℝ) := f * (db m * c 7)
abbrev pitchRate (m : Menu) (f : ℝ) := f * pitchFee m
abbrev alphaRate (m : Menu) (f : ℝ) := f * Spice.dilation m
abbrev qRate (m : Menu) (f : ℝ) := alphaRate m f - pitchRate m f
abbrev widthRate (h : Hue m) (f : ℝ) := f * h.band.scale

variable {b : Roll m K} {f : ℝ} {p : Pool m}

section
variable (r : b.Temper f)
include r

theorem pitchTag : ExactPrice (pitchRate m f) b.pitch :=
  r.pitch ▸ ExactPrice.mon _

theorem alphaTag : ExactPrice (alphaRate m f) b.alpha :=
  r.alpha ▸ ExactPrice.mon _

theorem yawTag : ExactPrice (yawRate m f) b.yaw :=
  r.yaw ▸ ExactPrice.mon _

theorem softTag (h : Hue m) : ExactPrice (-(f * h.mask)) (b.soft h) :=
  r.soft h ▸ ExactPrice.mon _

theorem durTag (h : Hue m) : ExactPrice (widthRate h f) (b.dur h) :=
  r.dur h ▸ ExactPrice.mon _

theorem chirpTag (h : Hue m) : ExactPrice (-(f * h.band.chirp)) (b.chirp h) :=
  r.chirp h ▸ ExactPrice.mon _

theorem offsetTag : ExactPrice (f * (db m * c 8)) b.offset :=
  r.offset ▸ ExactPrice.mon _

theorem nTag : ExactPrice (-(f * Spice.hard m)) b.n :=
  r.n ▸ ExactPrice.mon _

theorem tierTag (h) : ExactPrice 0 (b.tier h) := by
  rw [r.tier]
  simpa using r.tau.pow (level h)

theorem hardTag (h) : ExactPrice (-(f * Spice.hard m)) (b.hard h) := by
  simpa only [hard,add_zero] using r.nTag.mul (r.tierTag h)

theorem qTag : ExactPrice (qRate m f) b.q := r.alphaTag.div r.pitchTag
theorem yaw_pos : 0 < yawRate m f := by eprice [r.pos]
theorem yaw_q : yawRate m f < qRate m f := by eprice [r.pos]

end

section
omit [Zoom] [Request] [Design] [Forecast]

/-- The axial numerator of the half does not vanish (use
its planar discriminant with vanishing longitudinal sum). -/
theorem intercept_ne : intercept ≠ 0 := by
  let x := Pen.Press.family true
  let c := Pen.Voice.half 1
  have h : x.Proper true := Pen.Press.proper true
  have v : c.label.Half := ⟨1, one_ne_zero, rfl⟩
  intro e
  apply h.nonvertex v.ne_zero v.not_vertex
  change Pen.momentH _ * _ - intercept^2 = 0
  rw [e,h.half_wt rfl]; ring

/-- None of the conserving weights vanishes. -/
theorem wt_ne (o i) : (Pen.Press.family o).wt i ≠ 0 := by
  let c := Pen.Voice.single i 1
  have v : c.label.Vertex := ⟨i,1,one_ne_zero,rfl⟩
  have l := (Pen.Press.proper o).long v.ne_zero (fun _ h => h.not_vertex v)
  simpa [Pen.momentA, Pen.counts, c, Pen.Voice.single] using l

end

/-- Pool line. -/
def slope : Pool m → ℝ
| .pole L .. => L.val
| .solo .. => 0
| .stress .. => 0

/-- Pool shim. -/
def shim (b : Roll m K) : Pool m → K
| .pole _ r _ => b.q * K.real intercept * (r.val + 1)
| .solo .. => 0
| .stress .. => 0

abbrev fore (p : Pool m) := Pen.Press.family (pole p)
abbrev yawMat (b : Roll m K) (p : Pool m) := Pen.Print.yaw b.yaw (K.real (slope p))
abbrev invYawMat (b : Roll m K) (p : Pool m) := Pen.Print.unyaw b.yaw (K.real (slope p))

variable (r : b.Temper f)

section
variable (hp : solo p = false)
include hp

include r in
theorem ref_eq : b.ref p = (fore p).weights (shim b p) := by
  rw [r.printed.ref]
  cases p <;> first | contradiction | rfl

include r in
theorem vel_eq : b.vel p = (fore p).velocities (yawMat b p) := by
  rw [r.printed.vel]
  cases p
  · contradiction
  · rw [yawMat,slope,map_zero]; rfl
  · rw [yawMat,slope,map_natCast]; rfl

theorem solve_eq : (b.paint p).solve = (fore p).solver (invYawMat b p) := by
  cases p
  · contradiction
  · rw [invYawMat,slope,map_zero]; rfl
  · rw [invYawMat,slope,map_natCast]; rfl

include r

theorem balance : Pen.Balance (b.vel p) (b.ref p) 0 := by
  rw [r.vel_eq hp,r.ref_eq hp]
  exact (Pen.Press.proper (pole p)).balance _ _

theorem repairs : Pen.Repairs (b.vel p) (b.paint p).solve (pole p) := by
  rw [r.vel_eq hp, solve_eq hp]
  exact (Pen.Press.proper _).repairs (Pen.Print.yaw_unyaw r.yawTag.low.ne_zero _)

end

include r

theorem shimTag (p : Pool m) : Price (qRate m f) (shim b p) := by
  cases p
  · exact .zero
  · exact .zero
  · rw [shim]
    ezprice [r.qTag]

theorem solveTag (p : Pool m) :
    Price (-yawRate m f + -yawRate m f) (b.paint p).solve := by
  by_cases hp : solo p = false
  · rw [solve_eq hp]
    exact Pen.Print.price_solver _ _
      (Pen.Print.price_unyaw r.yaw_pos.le r.yawTag.low (.real _))
  · cases p <;> first | contradiction | exact Price.zero

theorem refErr (hp : solo p = false) (i) :
    Price (qRate m f) (b.ref p i - K.real ((fore p).wt i)) := by
  rw [r.ref_eq hp, Pen.Family.weights]
  change Price _ (K.real _ + _ - _)
  rw [add_sub_cancel_left]
  simpa only [add_zero] using! (r.shimTag p).mul (Price.real ((fore p).shim i))

theorem refTag (p i) : ExactPrice 0 (b.ref p i) := by
  by_cases hp : solo p = false
  · have a := (r.refErr hp i).high (r.yaw_pos.trans r.yaw_q)
    simpa only [add_sub_cancel] using (ExactPrice.real (wt_ne (pole p) i)).add a
  · rw [r.printed.ref]
    cases p <;> first | contradiction | exact ExactPrice.one

theorem velTag (p i) : Price 0 (b.vel p i) := by
  by_cases hp : solo p = false
  · rw [r.vel_eq hp]; intro j
    exact (Pen.Print.approx_vel r.yaw_pos.le _ r.yawTag.price (.real _) i j).left
  · rw [r.printed.vel]
    cases p <;> first | contradiction | exact Pen.Print.price_iso _

theorem whole : b.Whole where
  pitch_ne := r.pitchTag.low.ne_zero
  alpha_ne := r.alphaTag.low.ne_zero
  tau_ne := r.tau_pos.ne'
  mesh_ne h := (r.toRegister.mesh_pos h).ne'
  ref_ne p i := (r.refTag p i).low.ne_zero

theorem shiftTag (p) : Price 0 (b.shift p) := by
  rw [r.printed.shift]
  cases p
  · exact .zero
  · intro i j
    change Price _ (if _ then b.offset else 0)
    have a := r.offsetTag.price.mono (show 0 ≤ _ by eprice [r.pos])
    split_ifs <;> first | exact a | exact Price.zero
  · exact .zero

theorem symm (h p k t) : (b.money h p k t).IsSymm := by
  rw [money,r.P,r.Q,r.printed.shift]
  apply Matrix.IsSymm.add
  · apply Matrix.IsSymm.smul
    apply Matrix.IsSymm.sub
    · apply Matrix.IsSymm.smul
      apply Matrix.IsSymm.smul
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · apply Matrix.IsSymm.smul
      apply Matrix.IsSymm.smul
      exact Matrix.isSymm_one
  · apply Matrix.IsSymm.smul
    cases p
    · exact Matrix.isSymm_zero
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · exact Matrix.isSymm_zero

theorem PTag (h : Hue m) : Price (-(2 * widthRate h f)) (b.P h) := by
  rw [r.P,calibrateP,bufferUnit]
  ezprice [r.durTag h,r.pos]

theorem QTag (h : Hue m) : Price (-widthRate h f) (b.Q h) := by
  rw [r.Q,calibrateQ]
  ezprice [r.durTag h]

theorem moneyTag (h p k t) (x : Price 0 k) (y : Price 0 (b.plot h t)) :
    Price (-(f * (2 * h.band.scale + h.band.chirp))) (b.money h p k t) := by
  rw [money]
  ezprice [r.pos,x,y,r.PTag h,r.QTag h,r.shiftTag p,r.chirpTag h]

theorem detuned (hp : solo p = false) (h k t) :
    Pen.Balance (b.vel p) (fun i => b.weight h p i k t)
      ((b.hard h)⁻¹ • b.money h p k t) := by
  have a := (r.balance hp).smul k
  have s := a.add (((r.repairs hp).balance _ (r.symm h p k t)).smul (b.hard h)⁻¹)
  simp only [smul_zero,zero_add] at s
  convert s using 1
  funext i
  rw [r.printed.weight, div_eq_inv_mul]
  rfl

theorem repairTag (h p i k t) (x : Price 0 k) (y : Price 0 (b.plot h t)) :
    Price (f * Spice.hard m - yawFee m f) (b.weight h p i k t - k * b.ref p i) := by
  rw [r.printed.weight,add_sub_cancel_left,Pen.repair,Pen.contract]
  have mny := (r.moneyTag h p k t x y).mono
    (show -(f * (db m * c 5)) ≤ _ by eprice [r.pos])
  have se := (r.solveTag p).apply i
  rw [sub_eq_add_neg, add_comm, ← neg_neg (f * Spice.hard m), ← sub_eq_add_neg]
  refine Price.div (Price.sum fun j _ => Price.sum fun k _ =>
    ((se.entry _ _).mul (mny.entry _ _)).mono ?_) (r.hardTag h).low
  eprice [r.pos]

theorem slotTag (h p i σ) (y : Price 0 (b.plot h σ)) :
    ExactPrice 0 (b.weight h p i 1 σ) := by
  have a := r.repairTag h p i 1 σ .one y
  rw [one_mul] at a
  simpa only [add_sub_cancel] using (r.refTag p i).add (a.high (by eprice [r.pos]))

theorem paired (L n pol) :
    Pen.momentH (b.ref (.pole L n pol)) = b.q * K.real intercept * (n.val + 1) := by
  rw [r.ref_eq (by rfl)]
  exact (Pen.Press.proper true).momentH _ rfl

theorem paired_exact (L n pol h k t) :
    let p := Pool.pole L n pol
    Pen.momentH (fun i => b.weight h p i k t) = k * Pen.momentH (b.ref p) := by
  intro p
  have e : (fun i => b.weight h p i k t) =
      k • b.ref p + (b.hard h)⁻¹ • Pen.repair (b.paint p).solve (b.money h p k t) := by
    funext i
    rw [r.printed.weight, div_eq_inv_mul]
    rfl
  rw [e, Pen.Moments.momentH_add, Pen.Moments.momentH_smul, Pen.Moments.momentH_smul,
    (r.repairs (p := p) rfl).half _ (r.symm h p k t) rfl, mul_zero, add_zero]

section
omit r [Request] [Design] [Forecast] [Pen.Press]

theorem contract_sum {ι : Type} [Fintype ι] (G : Sym K) (M : ι → Sym K) :
    Pen.contract G (∑ i, M i) = ∑ i, Pen.contract G (M i) := by
  simp only [Pen.Moments.contract_trace, Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum]

theorem moment_square (t : Pen.Velocity K) (w : Pen.Weights K) (G : Sym K) :
    ∑ i, w i * (t i ⬝ᵥ (G *ᵥ t i)) = Pen.contract G (Pen.momentL t w) := by
  rw [Pen.Moments.momentL_sum, contract_sum]
  simp only [Pen.contract_smul_right, Pen.contract_vecMulVec]

private theorem pay {t : Pen.Velocity K} {w : Pen.Weights K} {M : Sym K}
    (bal : Pen.Balance t w M) (g : Fin 24 → Two K) (z : ∑ i, g i = 0)
    (x y z' α : K) (W : Sym K) :
    ∑ i, (w i *
      (x / α^2 + (t i 0 * y + t i 1 * z') / α + t i ⬝ᵥ (W *ᵥ t i)) +
      (g i 0 * x + g i 1 * y)) = Pen.contract W M := by
  have sg (j) : ∑ i, g i j = 0 := by rw [← Finset.sum_apply,z]; rfl
  simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [moment_square,bal.matrix]
  simp only [← mul_assoc, ← Finset.sum_mul, sg]
  have sv (j) : ∑ i, w i * t i j = 0 := congrFun bal.vector j
  simp [sv, show ∑ i, w i = 0 from bal.scalar]

end

theorem ink (d : ∀ h p, solo p = false → ∀ j y, ∑ i, b.dot h p i j y = 0) :
    b.Ink f where
  printed := r.printed
  intercept_ne := intercept_ne
  balance _ := r.balance
  detuned _ := r.detuned
  paired := r.paired
  paired_exact := r.paired_exact
  ref := r.refTag
  vel := r.velTag
  repair := r.repairTag
  slot := r.slotTag
  money := r.moneyTag
  balanced := by
    intro h p hp k t u
    have a := (r.detuned hp h k t).smul (b.hard h)
    rw [smul_smul, mul_inv_cancel₀ (r.hardTag h).low.ne_zero, one_smul] at a
    refine pay a (fun i => k • b.dot h p i 0 u.1 + t • b.dot h p i 1 u.1) ?_
      (u.2.1 0) (u.2.1 1) (u.2.1 2) b.alpha u.2.2
    simp [Finset.sum_add_distrib, ← Finset.smul_sum, d h p hp]

theorem weight_solo (h v i k t) : b.weight h (.solo v) i k t = k := by
  rw [r.printed.weight,r.printed.ref]
  change k * 1 + Pen.contract 0 _ / _ = _
  simp [Pen.contract]

end Temper

/-- Two anchor pools on a line, with consecutive node numbers 1 and 2. -/
def lowPool (L : Stripe m) : Pool m := .pole L ⟨0, Nat.zero_lt_succ _⟩ (fun _ => false)

def highPool (L : Stripe m) : Pool m :=
  .pole L ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (fun _ => false)

namespace PoleFamily
omit [Pen.Press]
variable {X : Type} [AddCommGroup X] [Module K X] {F : Pool m → X}

theorem interp (h : PoleFamily F) (L n pol) :
    F (.pole L n pol) = F (lowPool L) + (n.val : K) • (F (highPool L) - F (lowPool L)) := by
  obtain ⟨u,v,e⟩ := h L
  simp only [lowPool, highPool, e, Nat.cast_zero, Nat.cast_one]
  module

theorem slope (hf : ∀ L, ∃ d, ∀ n pol,
    F (.pole L n pol) = F (lowPool L) + (n.val : K) • d) : PoleFamily F := by
  intro L
  obtain ⟨d,e⟩ := hf L
  refine ⟨F (lowPool L) - d, d, fun n pol => ?_⟩
  rw [e]
  module

end PoleFamily

namespace Temper
variable {b : Roll m K} {f : ℝ} (r : b.Temper f)
include r

theorem pole_vel (L n pol) :
    b.vel (.pole L n pol) = b.vel (lowPool L) := by
  rw [r.printed.vel, r.printed.vel]; rfl

theorem family_weight (h i k t) :
    PoleFamily (fun p => b.weight h p i k t) := by
  apply PoleFamily.slope
  intro L
  let d := K.real ((Pen.Press.family true).shim i)
  refine ⟨k * (b.q * K.real intercept) * d, fun n pol => ?_⟩
  have e : b.money h (.pole L n pol) k t = b.money h (lowPool L) k t := by
    rw [money,money,r.printed.shift,r.printed.shift]
    rfl
  rw [r.printed.weight,r.printed.weight,e,r.printed.ref,r.printed.ref]
  let v := K.real ((Pen.Press.family true).wt i)
  let s := Pen.repair (b.paint (lowPool L)).solve (b.money h (lowPool L) k t) i / b.hard h
  change k * (v + b.q * K.real intercept * (n.val + 1) * d) + s =
    k * (v + b.q * K.real intercept * ((0 : ℕ) + 1) * d) + s + _
  rw [smul_eq_mul, Nat.cast_zero]
  ring

theorem family_pen (h i k t) (u : Packet K)
    (D : ∀ j, PoleFamily (fun p => b.dot h p i j u.1)) :
    PoleFamily (fun p => b.pen h p i k t u) := by
  apply PoleFamily.slope
  intro L
  refine ⟨b.pen h (highPool L) i k t u - b.pen h (lowPool L) i k t u, fun n pol => ?_⟩
  have vel : b.vel (highPool L) = b.vel (lowPool L) := r.pole_vel ..
  simp only [pen, r.pole_vel, vel, (r.family_weight h i k t).interp, (D _).interp,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem solo_pen (h v i k t) (d : b.dot h (.solo v) i 1 = 0) :
    b.pen h (.solo v) i k t = b.pen h (.solo v) i k 0 := by
  funext u
  simp only [pen,r.weight_solo,d,Pi.zero_apply,smul_zero]

end Temper
end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
