module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core

/-!
# An exposure test

Upon renewal the newly prepared data will come with guarantees on
the far exposures. We arrange a checkpoint taking advantage of
each exposure's sweep having an individual (not paired) recipe, as
does its optical energy. We test both approximations as well as the
plate marker, on a common elementary window (large enough to
accommodate cutoffs).

See ADS, "Renewal of compact equations".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Fare

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

abbrev Cloth (R : Type) :=
  (Fin 4 → R) → Matrix (Fin 4) (Fin 4) R

/-- Baseline to which we compare in an exposure. -/
structure Offer (R : Type) where
  g : Cloth R
  lamp : Plate.Fn R

/-- Data as read from a checkpoint. -/
structure Card (R : Type) where
  g : Cloth R
  graph : Plate.Fn R
  mark : Plate.Fn R

/-- A simple window. -/
structure Window (X freq : ℝ) (z : Plate.Pt ℝ) : Prop where
  time : |z.1 0| ≤ 8 / freq
  radius : Hall.radius z.1 ≤ 7 + 2 / X
  low : 1/2 ≤ Hall.length z.2
  high : Hall.length z.2 ≤ 2

/-- Raw exposure test for one side; `zone` indicates where we
require the comparisons (subject to the test window). -/
def Test (X freq tol : ℝ) (zone : Set (Fin 4 → ℝ)) (o : Offer ℝ) (p : Card ℝ) : Prop :=
  ∀ z : Plate.Pt ℝ, z.1 ∈ zone → Window X freq z →
    (∀ i j, |p.g z.1 i j - o.g z.1 i j| ≤ tol) ∧
    |p.graph z - o.lamp z| ≤ tol ∧ |p.mark z| ≤ tol

variable [Zoom]

private theorem length_reads {p : Fin 3 → K} {r : Hy (Fin 3 → ℝ)} (h : Reads p r) :
    Reads (Hall.length p) (Hall.length r) := by
  have : Reads (p ⬝ᵥ p) (r ⬝ᵥ r) := by
    unfold dotProduct
    exact Reads.sum (fun i _ => (h.apply i).mul (h.apply i))
  exact this.sqrt

private theorem radius_reads {p : Fin 4 → K} {r : Hy (Fin 4 → ℝ)} (h : Reads p r) :
    Reads (Hall.radius p) (Hall.radius r) := by
  have : Reads (Hall.spatialPart p) (Hall.spatialPart r) := fun i => h.apply i.succ
  exact length_reads this

private theorem half_reads : Reads ((1:K)/2) ((1:ℝ)/2) :=
  Reads.one.div (Reads.ofNat 2) (by norm_num)

structure Params (X freq : K) (x f : Hy ℝ) : Prop where
  pos : 0 < X
  freq_pos : 0 < freq
  x_read : Reads X x
  f_read : Reads freq f

variable {X freq : K} {x f : Hy ℝ}

private theorem Params.time (h : Params X freq x f) :
    Reads (8 / freq) (8 / f) := (Reads.ofNat 8).div h.f_read h.freq_pos.ne'

private theorem Params.radius (h : Params X freq x f) :
    Reads (7 + 2 / X) (7 + 2 / x) :=
  (Reads.ofNat 7).add ((Reads.ofNat 2).div h.x_read h.pos.ne')

private theorem Params.inside (h : Params X freq x f)
    {z : Plate.Pt K} {r : Hy (Plate.Pt ℝ)} (hz : Reads z r)
    (ht : |z.1 0| < 8 / freq)
    (hr : Hall.radius z.1 < 7 + 2 / X)
    (hu : Hall.length z.2 = 1) :
    Ev (Window x f r) :=
  let l := length_reads hz.snd
  have a := (hz.fst.apply 0).abs.ev_lt h.time ht
  have b := (radius_reads hz.fst).ev_lt h.radius hr
  have c := half_reads.ev_lt l (by rw [hu]; norm_num)
  have d := l.ev_lt (Reads.ofNat 2) (by rw [hu]; norm_num)
  (a.and (b.and (c.and d))).mono fun ⟨aa, bb, cc, dd⟩ => ⟨aa.le, bb.le, cc.le, dd.le⟩

omit [Zoom] in
private theorem coord_le (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ Hall.length v := by
  change _ ≤ Real.sqrt _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, sq]
  unfold dotProduct
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

private theorem witness {r b : Hy ℝ} (h : Moderate b) (hle : Ev (|r| ≤ b)) :
    ∃ z : K, Reads z r := by
  apply Moderate.exists_value
  obtain ⟨p,hp⟩ := moderate_iff.mp h
  exact moderate_iff.mpr ⟨p, (hle.and hp).mono fun ⟨i,j⟩ => i.trans ((le_abs_self _).trans j)⟩

private theorem Params.witness (h : Params X freq x f)
    {r : Hy (Plate.Pt ℝ)} (hr : Ev (Window x f r)) :
    ∃ z : Plate.Pt K, Reads z r := by
  have ha (i : Fin 4) : ∃ z : K, Reads z (r.1 i) := by
    cases i using Fin.cases with
    | zero => exact Fare.witness h.time.moderate (hr.mono fun w => w.time)
    | succ j =>
      exact Fare.witness h.radius.moderate
        (hr.mono fun w => (coord_le (Hall.spatialPart r.1) j).trans w.radius)
  have hb (i : Fin 3) : ∃ z : K, Reads z (r.2 i) :=
    Fare.witness (.const 2) (hr.mono fun w => (coord_le r.2 i).trans w.high)
  choose a ha' using ha
  choose b hb' using hb
  exact ⟨(a,b), ha', hb'⟩

/-- Renderers pay in an exposure. No assertion outside it.
It suffices that the raw position lies in this zone. -/
structure Link (zone : Hy (Set (Fin 4 → ℝ)))
    (o : Offer K) (p : Card K) (ora : Hy (Offer ℝ)) (pra : Hy (Card ℝ)) : Prop where
  bed {x : Fin 4 → K} {y : Hy (Fin 4 → ℝ)} : Reads x y → Ev (y ∈ zone) →
    ∀ i j, Reads (p.g x i j - o.g x i j) (pra.g y i j - ora.g y i j)
  lamp {z : Plate.Pt K} {y : Hy (Plate.Pt ℝ)} : Reads z y → Ev (y.1 ∈ zone) →
    1/2 ≤ Hall.length z.2 → Hall.length z.2 ≤ 2 →
    Reads (p.graph z - o.lamp z) (pra.graph y - ora.lamp y)
  mark {z : Plate.Pt K} {y : Hy (Plate.Pt ℝ)} : Reads z y → Ev (y.1 ∈ zone) →
    1/2 ≤ Hall.length z.2 → Hall.length z.2 ≤ 2 → Reads (p.mark z) (pra.mark y)

/-- Test goals at a test point in K. -/
structure Match (q : ℝ) (o : Offer K) (p : Card K) (z : Plate.Pt K) : Prop where
  bed : Price q (p.g z.1 - o.g z.1)
  lamp : Price q (p.graph z - o.lamp z)
  mark : Price q (p.mark z)

variable {zone : Hy (Set (Fin 4 → ℝ))}
  {o : Offer K} {p : Card K} {ora : Hy (Offer ℝ)} {pra : Hy (Card ℝ)}
  {tol : K} {tiny : Hy ℝ} {q : ℝ}

theorem Link.ingress (L : Link zone o p ora pra)
    (h : Params X freq x f) (rt : Reads tol tiny) (pay : Price q tol)
    (test : Ev (Test x f tiny zone ora pra)) {z : Plate.Pt K} {y : Hy (Plate.Pt ℝ)}
    (read : Reads z y) (mem : Ev (y.1 ∈ zone)) (ht : |z.1 0| < 8 / freq)
    (hr : Hall.radius z.1 < 7 + 2 / X) (hu : Hall.length z.2 = 1) :
    Match q o p z := by
  have low : 1/2 ≤ Hall.length z.2 := by rw [hu]; norm_num
  have high : Hall.length z.2 ≤ 2 := by rw [hu]; norm_num
  have ok := (test.and (mem.and (h.inside read ht hr hu))).mono
    (fun ⟨t,m,w⟩ => t y m w)
  have transfer {a : K} {r : Hy ℝ} (ha : Reads a r) (b : Ev (|r| ≤ tiny)) : Price q a :=
    pay.of_abs_le ((ha.abs.le rt b).trans (le_abs_self _))
  exact
    { bed := fun i j => transfer (L.bed read.fst mem i j) (ok.mono fun t => t.1 i j)
      lamp := transfer (L.lamp read mem low high) (ok.mono fun t => t.2.1)
      mark := transfer (L.mark read mem low high) (ok.mono fun t => t.2.2) }

omit [Zoom] in
private theorem ev_finite {ι : Type} [Finite ι] {p : Hy (ι → Prop)}
    (h : ∀ i, Ev (p i)) : Ev (∀ i, p i) :=
  (Filter.eventually_all (p := fun i u => @p u i)).mpr h

theorem Link.egress (L : Link zone o p ora pra)
    (h : Params X freq x f) (rt : Reads tol tiny) (pos : 0 < tol)
    {a : ℝ} (pay : Low a tol) (gap : a < q)
    (pass : ∀ z : Plate.Pt K, ∀ y : Hy (Plate.Pt ℝ),
      Reads z y → Ev (y.1 ∈ zone) → Hall.radius z.1 ≤ 7 + 2 / X →
      1/2 ≤ Hall.length z.2 → Hall.length z.2 ≤ 2 → Match q o p z) :
    Ev (Test x f tiny zone ora pra) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun mem => ev_imp.mpr fun w => ?_
  obtain ⟨z, read⟩ := h.witness w
  have len := length_reads read.snd
  have lo := half_reads.le len (w.mono fun w => w.low)
  have hi := len.le (Reads.ofNat 2) (w.mono fun w => w.high)
  have k := pass z y read mem
    ((radius_reads read.fst).le h.radius (w.mono fun w => w.radius)) lo hi
  have transfer {v : K} {r : Hy ℝ} (hv : Reads v r) (e : Price q v) : Ev (|r| ≤ tiny) :=
    (hv.abs.ev_lt rt (((e.high gap).abs_lt pay).trans_eq (abs_of_pos pos))).mono fun t => t.le
  exact Ev.and (ev_finite fun i => ev_finite fun j =>
      transfer (L.bed read.fst mem i j) (k.bed i j))
    ((transfer (L.lamp read mem lo hi) k.lamp).and (transfer (L.mark read mem lo hi) k.mark))

section
variable [Request] [Design] [Forecast]

def allowance {F : Type} [Field F] (y : Almanac F) :=
  y.X⁻¹ ^ (4 * y.page.ratio * y.page.v 234.8)

/-- Our intended raw exposure test. -/
def TestAt (y : Almanac ℝ) :=
  Test y.X y.time.inherited (allowance y)

theorem allowance_pos (y : Slip) (hy : 0 < y.X) : 0 < allowance y.toAlmanac :=
  pow_pos (inv_pos.mpr hy) _

theorem allowance_read {y : Slip} {r : Hy (Almanac ℝ)}
    (h : y.Link r) (hy : 0 < y.X) :
    Reads (allowance y.toAlmanac) (allowance r) := by
  unfold allowance
  refine ((h.X.inv hy.ne').pow _).congr (h.page.mono fun e => ?_)
  rw [e]

theorem allowance_price (y : Slip) (hy : ExactPrice (-y.x) y.X) :
    ExactPrice (4 * (y.f * y.page.v 234.8)) (allowance y.toAlmanac) := by
  have b := hy.inv.pow (4 * y.page.ratio * y.page.v 234.8)
  push_cast at b
  rw [show 4 * (y.f * y.page.v 234.8) =
    4 * y.page.ratio * y.page.v 234.8 * (- -y.x) from by unfold Slip.f; ring]
  exact b

omit [Request] [Design] [Forecast] in
theorem exists_shift (hf : 0 < freq) (t : K) :
    ∃ dt, IntK (freq * dt / (2 * K.pi)) ∧ |t + dt| < 8 / freq := by
  let w := freq / (2 * K.pi)
  have pi4 : K.pi ≤ 4 :=
    (Reads.real Real.pi).le (Reads.ofNat 4) (.of_forall Real.pi_le_four)
  have p : 0 < 2 * K.pi := mul_pos (by norm_num) K.pi_pos
  have wp : 0 < w := div_pos hf p
  obtain ⟨z, hz, near⟩ := IntK.exists_nearest (t * w)
  refine ⟨-(z / w), ?_, ?_⟩
  · rw [mul_comm freq, mul_div_assoc, neg_mul, show freq / (2 * K.pi) = w from rfl,
      div_mul_cancel₀ _ wp.ne']
    exact hz.neg
  rw [← sub_eq_add_neg]
  calc
    _ = |t * w - z| / w := by
      rw [show t - z / w = (t * w - z) / w from by rw [sub_div, mul_div_cancel_right₀ _ wp.ne'],
        abs_div, abs_of_pos wp]
    _ ≤ (1/2) / w := div_le_div_of_nonneg_right near wp.le
    _ = K.pi / freq := by unfold w; rw [div_div_eq_mul_div]; ring
    _ < _ := (div_lt_div_iff_of_pos_right hf).mpr (by linarith)

theorem Link.unit (y : Slip) (r : Hy (Almanac ℝ))
    (link : y.Link r) (xp : 0 < y.X) (tp : 0 < y.time.inherited)
    (pr : ExactPrice (-y.x) y.X)
    (L : Link zone o p ora pra) (test : Ev (TestAt r zone ora pra))
    (z : Plate.Pt K)
    (hr : Hall.radius z.1 ≤ 7 + 1 / y.X)
    (hu : Hall.length z.2 = 1)
    (period : ∀ dt, IntK (y.time.inherited * dt / (2 * K.pi)) →
      let w := Plate.shift dt z
      (∀ x : Hy (Fin 4 → ℝ), Reads w.1 x → Ev (x ∈ zone)) ∧
      p.g w.1 = p.g z.1 ∧ o.g w.1 = o.g z.1 ∧
      p.graph w = p.graph z ∧ o.lamp w = o.lamp z ∧ p.mark w = p.mark z) :
    Match (4 * (y.f * y.page.v 234.8)) o p z := by
  obtain ⟨dt, hdt, ht⟩ := exists_shift tp (z.1 0)
  let w := Plate.shift dt z
  have ht' : |w.1 0| < 8 / y.time.inherited := by simpa [w, Plate.shift] using ht
  have rad : Hall.radius w.1 < 7 + 2 / y.X := by
    have e : Hall.radius w.1 = Hall.radius z.1 :=
      congrArg Hall.length (by funext i; simp [Hall.spatialPart, w, Plate.shift])
    rw [e]
    exact hr.trans_lt (by gcongr; norm_num)
  obtain ⟨keep, e₁, e₂, e₃, e₄, e₅⟩ := period dt hdt
  obtain ⟨a, read⟩ := exists_reads w
  have k := L.ingress ⟨xp,tp,link.X,link.time.inherited⟩
    (allowance_read link xp) (allowance_price y pr).price test
    read (keep _ read.fst) ht' rad hu
  constructor
  · rw [←e₁, ←e₂]; exact k.bed
  · rw [←e₃, ←e₄]; exact k.lamp
  · rw [←e₅]; exact k.mark

end

/-! ## Moving the test through a zone -/

open Plate

section Length

private theorem coord_k (v : Fin 3 → K) (i : Fin 3) :
    |v i| ≤ |Hall.length v| := by
  refine LE.le.trans ?_ (le_abs_self _)
  change _ ≤ K.sqrt _
  apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
  rw [sq_abs, sq, dotProduct, K.sq_sqrt (Finset.sum_nonneg (fun j _ => mul_self_nonneg (v j)))]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

theorem band_length {z : Pt K} :
    z ∈ band ↔ ExactPrice 0 (Hall.length z.2) := by
  rw [mem_band]
  constructor
  · intro h
    have pr : Price (0+0) (z.2 ⬝ᵥ z.2) := Price.sum fun j _ =>
      (h.price j).mul (h.price j)
    exact ⟨((show (0+0)/2 = (0:ℝ) from by norm_num) ▸ pr.sqrt :
      Price 0 (Hall.length z.2)),
      fun high => h.low (high_pi_iff.mpr fun i => high.of_abs_le (coord_k _ i))⟩
  · intro h
    refine ⟨fun i => h.price.of_abs_le (coord_k _ i), fun high => ?_⟩
    have pr : High (0+0) (z.2 ⬝ᵥ z.2) := High.sum fun j _ =>
      (high.apply j).mul (high.apply j)
    exact h.low ((show (0+0)/2 = (0:ℝ) from by norm_num) ▸ pr.sqrt :
      High 0 (Hall.length z.2))

private theorem low_num {n : ℕ} (hn : n ≠ 0) : Low 0 (1 / (n:K)) :=
  (ExactPrice.one.low.div (Price.natCast n) (by exact_mod_cast hn)).mono (by simp)

private theorem band_of_window {z : Pt K}
    (l : 1/2 ≤ Hall.length z.2) (h : Hall.length z.2 ≤ 2) : z ∈ band :=
  have half : Low 0 (1/2 : K) := by simpa using low_num (n:=2) (by decide)
  band_length.mpr ⟨(Price.ofNat 2).of_le ((show (0:K) ≤ 1/2 from by norm_num).trans l) h,
    half.of_abs_le ((abs_of_nonneg (by norm_num)).trans_le (l.trans (le_abs_self _)))⟩

theorem exists_unit {z : Pt K} (hz : z ∈ band) :
    ∃ r, 0 < r ∧ ExactPrice 0 r ∧ Hall.length (zoom r z).2 = 1 := by
  have p := band_length.mp hz
  have pos := lt_of_le_of_ne (show 0 ≤ Hall.length z.2 from K.sqrt_nonneg _) p.low.ne_zero.symm
  let a := (Hall.length z.2)⁻¹
  refine ⟨a, inv_pos.mpr pos, by simpa only [neg_zero] using p.inv, ?_⟩
  change K.sqrt ((a • z.2) ⬝ᵥ (a • z.2)) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, K.sqrt_mul (sq_nonneg _),
    K.sqrt_sq (show 0 ≤ a from (inv_pos.mpr pos).le)]
  exact inv_mul_cancel₀ pos.ne'

theorem sample (x : Fin 4 → K) : ∃ p, (x,p) ∈ band :=
  let p := (fun _ : Fin 3 => (1 : K))
  ⟨p, mem_band.mpr
    ⟨fun _ => Price.one, fun h => ExactPrice.one.low (h.apply 0)⟩⟩

end Length

theorem link (bed : ModelsOn p.g pra.g Set.univ)
    (graph : ModelsOn p.graph pra.graph band)
    (mark : ModelsOn p.mark pra.mark band)
    (sweep : ModelsOn o.g ora.g Set.univ)
    (lamp : ModelsOn o.lamp ora.lamp band) : Link zone o p ora pra where
  bed r _ i j := (bed trivial r i j).sub (sweep trivial r i j)
  lamp r _ lo hi :=
    let b := band_of_window lo hi
    (graph b r).sub (lamp b r)
  mark r _ lo hi := mark (band_of_window lo hi) r

private theorem Match.scale_back
    (hp : Conic p.graph) (ho : Conic o.lamp)
    (hm : ∀ {z : Pt K}, z.2 ≠ 0 → ∀ {r}, 0 < r → p.mark (zoom r z) = p.mark z)
    {z : Pt K} (hz : z ∈ band) {r : K} (hr : 0 < r) (he : ExactPrice 0 r)
    (m : Match q o p (zoom r z)) :
    Match q o p z :=
  let hs := ne_zero_of_mem_band hz
  { bed := m.bed
    mark := hm hs hr ▸ m.mark
    lamp := by
      have h := m.lamp
      rw [hp hs hr, ho hs hr, ← mul_sub] at h
      simpa only [mul_div_cancel_left₀ _ hr.ne', sub_zero] using h.div he.low }

/-! ## Zone passage -/

variable [Request] [Design] [Forecast]

abbrev pay (y : Slip) : ℝ := y.f * y.page.v 234.8

/-- Calendar at which to test. -/
structure Clock (y : Slip) (r : Hy (Almanac ℝ)) : Prop where
  link : y.Link r
  pos : 0 < y.X
  freq : 0 < y.time.inherited
  price : ExactPrice (-y.x) y.X
  pay_pos : 0 < pay y

/-- Enough periodicity at ingress. -/
def Time (y : Slip) (f : Fn K) : Prop :=
  ∀ t, IntK (y.time.inherited * t / (2 * K.pi)) → ∀ z : Pt K,
    z.2 ≠ 0 → f (shift t z) = f z

def RegularHours (y : Slip) (g : Cloth K) : Prop :=
  ∀ t, IntK (y.time.inherited * t / (2 * K.pi)) → ∀ x, g (x + Pi.single 0 t) = g x

structure OpenCard (y : Slip) (swing : Fn K) (p : Card K) : Prop where
  hours : RegularHours y p.g
  graph : Time y p.graph
  mark : Time y p.mark
  conic : Conic p.graph
  conic_mark {z : Pt K} : z.2 ≠ 0 → ∀ {r}, 0 < r → p.mark (zoom r z) = p.mark z
  tagged : ∀ z : Pt K, z.2 ≠ 0 → p.mark z ≤ 1/5 → swing z = 0
  compact : ∀ z : Pt K, z.2 ≠ 0 → 7 ≤ Hall.radius z.1 → swing z = 0

structure OpenOffer (y : Slip) (o : Offer K) : Prop where
  hours : RegularHours y o.g
  lamp : Time y o.lamp
  conic : Conic o.lamp

/-- Clearance at an exposure. -/
structure Clear (y : Slip) (U : Set (Fin 4 → K))
    (g : Cloth K) (pl : Plate K) (o : Offer K) : Prop where
  bed : ∀ x ∈ U, Price (4 * pay y) (g x - o.g x)
  graph : ∀ z ∈ band, z.1 ∈ U → Hall.radius z.1 ≤ 7 + 1 / y.X →
    Price (4 * pay y) (pl.H z - o.lamp z)
  vacant : ∀ z : Pt K, z.1 ∈ U → z.2 ≠ 0 → pl.S z = 0

def Inside (y : Slip) (U : Set (Fin 4 → K)) (zone : Hy (Set (Fin 4 → ℝ))) : Prop :=
  ∀ x ∈ U, ∀ dt, IntK (y.time.inherited * dt / (2 * K.pi)) →
    ∀ a : Hy (Fin 4 → ℝ), Reads (x + Pi.single 0 dt) a → Ev (a ∈ zone)

def enter (g : Cloth K) (pl : Plate K) (far : Fn K) : Card K :=
  ⟨g,pl.H,far⟩

variable {y : Slip} {r : Hy (Almanac ℝ)} {U : Set (Fin 4 → K)}

private theorem attend (clock : Clock y r) {swing : Fn K}
    (L : Link zone o p ora pra)
    (card : OpenCard y swing p) (offer : OpenOffer y o)
    (inside : Inside y U zone)
    (test : Ev (TestAt r zone ora pra))
    {z : Pt K} (hz : z ∈ band) (mem : z.1 ∈ U) (rad : Hall.radius z.1 ≤ 7 + 1 / y.X) :
    Match (4 * pay y) o p z := by
  obtain ⟨a,pos,pr,len⟩ := exists_unit hz

  refine Match.scale_back card.conic offer.conic card.conic_mark hz pos pr ?_
  have slit := ne_zero_of_mem_band (zoom_mem_band hz pr)
  exact L.unit y r clock.link clock.pos clock.freq clock.price test (zoom a z) rad len
    (fun t ht =>
      ⟨inside _ mem _ ht, card.hours t ht _, offer.hours t ht _,
       card.graph t ht _ slit, offer.lamp t ht _ slit, card.mark t ht _ slit⟩)

private theorem vacancy (clock : Clock y r) {swing : Fn K}
    (L : Link zone o p ora pra)
    (card : OpenCard y swing p) (offer : OpenOffer y o)
    (inside : Inside y U zone)
    (test : Ev (TestAt r zone ora pra))
    {z : Pt K} (mem : z.1 ∈ U) (hz : z.2 ≠ 0) :
    swing z = 0 := by
  rcases le_total 7 (Hall.radius z.1) with h|h
  · exact card.compact z hz h
  obtain ⟨a,pos,hb⟩ := exists_zoom_mem_band hz
  refine card.tagged z hz ?_
  rw [← card.conic_mark hz pos]
  have rad := h.trans (le_add_of_nonneg_right (one_div_nonneg.mpr clock.pos.le))
  have m := (attend clock L card offer inside test hb mem rad).mark
  have hi := m.high (mul_pos (by norm_num) clock.pay_pos)
  have fifth : Low 0 ((1:K) / 5) := by simpa using low_num (n:=5) (by decide)
  exact (le_abs_self _).trans ((hi.abs_lt fifth).le.trans_eq (abs_of_pos (by norm_num)))

/-- Pass the ingress test at bounded time with an elementary window.
Then the zone is clear, comparing with an unpaired sweep. -/
theorem enter_clear (clock : Clock y r) {g : Cloth K} {pl : Plate K} {far : Fn K}
    (L : Link zone o (enter g pl far) ora pra)
    (card : OpenCard y pl.S (enter g pl far)) (offer : OpenOffer y o)
    (inside : Inside y U zone)
    (test : Ev (TestAt r zone ora pra))
    (end_eq : ∀ x ∈ U, 7 ≤ Hall.radius x → g x = o.g x) :
    Clear y U g pl o where
  bed := by
    intro x hx
    rcases le_total 7 (Hall.radius x) with h|h
    · rw [end_eq x hx h, sub_self]
      exact Price.zero
    obtain ⟨p,hp⟩ := sample x
    have rad := h.trans (le_add_of_nonneg_right (one_div_nonneg.mpr clock.pos.le))
    exact (attend clock L card offer inside test hp hx rad).bed
  graph _ hz hx hr := (attend clock L card offer inside test hz hx hr).lamp
  vacant _ hx hz := vacancy clock L card offer inside test hx hz

/-- Enough comparison to leave a checkpoint.
Here we expect a sharp zero on the marker as well. -/
structure Leave (y : Slip) (U : Set (Fin 4 → K)) (p : Card K) (o : Offer K) : Prop where
  bed : ∀ x ∈ U, Price (6 * pay y) (p.g x - o.g x)
  graph : ∀ z ∈ band, z.1 ∈ U → Hall.radius z.1 ≤ 7 + 2 / y.X →
    Price (6 * pay y) (p.graph z - o.lamp z)
  marked : ∀ z ∈ band, z.1 ∈ U → p.mark z = 0

def Covers (U : Set (Fin 4 → K)) (zone : Hy (Set (Fin 4 → ℝ))) : Prop :=
  ∀ x, ∀ a : Hy (Fin 4 → ℝ), Reads x a → Ev (a ∈ zone) → x ∈ U

theorem leave_test (clock : Clock y r) (L : Link zone o p ora pra)
    (cover : Covers U zone) (paid : Leave y U p o) :
    Ev (TestAt r zone ora pra) := by
  have params : Params y.X y.time.inherited r.X r.time.inherited :=
    ⟨clock.pos,clock.freq,clock.link.X,clock.link.time.inherited⟩
  have gap : 4 * pay y < 6 * pay y :=
    mul_lt_mul_of_pos_right (by norm_num) clock.pay_pos
  apply L.egress params (allowance_read clock.link clock.pos) (allowance_pos _ clock.pos)
    (allowance_price _ clock.price).low gap
  intro z t read mem rad lo hi
  have b := band_of_window lo hi
  have h := cover _ _ read.fst mem
  exact ⟨paid.bed _ h, paid.graph z b h rad, paid.marked z b h ▸ Price.zero⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Fare
