module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Profile

/-!
# Leading motif on a patch

ADS hmem. We compare the local (`sheet`) edge model with the
corresponding integral density from the regularized table. In fact
we arrange for a frequency slide on each wing, and a dye on each bra;
these are the matrices we will need with the zipper identity. The
smallness hypotheses on slides and dyes here are local.

* `center_ticks`: the lane's center term is an integral of the kernel
  at frozen angles and frequencies.
* `motif`: a local integral of the true (unfrozen, regularized)
  kernel; recovers the table after averaging. The integration is in
  rescaled longitude variables (`ticks`).
* `coupon`: integrand with possible frequency slides.
* `rig`: perform a slide and dye on both legs of a chord.
* `Spool.rig_error`: the rigged value is approximated by a coupon
  integral with dye factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Edge

/-! ## Ticks -/

/-- One patch longitude variable. -/
abbrev beatBox (w : ℝ) := tin (-w)

/-- Pair of patch longitude variables. -/
abbrev duo (w : ℝ) : MeasureZ Spin :=
  boxZ (-mon (-w), -mon (-w)) (mon (-w), mon (-w))

abbrev ticks (m : ℝ) := duo (reachW m)

theorem mem_duo {w : ℝ} {u : Spin} :
    u ∈ (duo w).set ↔ u.1 ∈ (beatBox w).set ∧ u.2 ∈ (beatBox w).set := by
  rw [duo,boxZ_set_prod]
  rfl

theorem ticks_left {u : Spin} (h : u ∈ (ticks m).set) : Price (-reachW m) u.1 :=
  tin_price (mem_duo.mp h).1

theorem ticks_right {u : Spin} (h : u ∈ (ticks m).set) : Price (-reachW m) u.2 :=
  tin_price (mem_duo.mp h).2

theorem duo_mass_price [IntegrationTheory] (w : ℝ) : Price (-(2*w)) (duo w).mass := by
  have e : (duo w).mass = (beatBox w).mass * (beatBox w).mass := by
    have h : LiftsOn (fun _ => (1:K)) (duo w).set := .const _
    simpa only [integralZ_const, smul_eq_mul, mul_one] using boxZ_prod h
  rw [e,beatBox,tin,boxZ_mass_k]
  zprice []

/-! ## Lane kernel -/

namespace Lane

abbrev paint (k : Lane) (ℓ : K) (x y : Chip) (θ : K) : KC :=
  match k with
  | .silk f => kernel f (ℓ^10) ℓ x y θ
  | .wool => 0

variable (k : Lane)

theorem stain_paint (ℓ : K) (x y : Chip) (θ : K) (a b c d : KC) :
    k.paint ℓ (x.stain a b) (y.stain c d) θ =
      a * conj b * (c * conj d) * k.paint ℓ x y θ := by
  cases k <;> [exact stain_kernel ..; exact (mul_zero _).symm]

theorem paint_ne {x y : Chip} {θ : K} (h : k.paint ℓ x y θ ≠ 0) : x.u ≠ 0 ∧ y.u ≠ 0 := by
  constructor
  · intro e
    have hx : x.stain 0 1 = x := by cases x; simp_all [Chip.stain]
    have hy : y.stain 1 1 = y := by simp [Chip.stain]
    exact h (by simpa [hx,hy] using k.stain_paint ℓ x y θ 0 1 1 1)
  · intro e
    have hx : x.stain 1 1 = x := by simp [Chip.stain]
    have hy : y.stain 0 1 = y := by cases y; simp_all [Chip.stain]
    exact h (by simpa [hx,hy] using k.stain_paint ℓ x y θ 1 1 0 1)

variable [Rack] [CLogTheory] [QuadTheory]

theorem price_paint {x y : Chip} (hx : x.Stock m) (hy : y.Stock m) (ℓ θ : K) :
    Price (-(20*m)) (k.paint ℓ x y θ) := by
  cases k
  · exact hx.kernel_price hy _ _ _ _
  · exact Price.zero

theorem lifts_paint {I R : Type} [Reps I R] {x y : I → Chip} {U : Set I}
    (hl : 0 < ℓ) (hx : Chip.Book m x U) (hy : Chip.Book m y U)
    {θ : I → K} (d : LiftsOn θ U) :
    LiftsOn (fun i => k.paint ℓ (x i) (y i) (θ i)) U := by
  cases k
  · exact hx.lifts_kernel hy d _ (pow_pos hl _) ℓ
  · exact .const 0

end Lane

/-! ## Kernel on rows -/

def row (d : Dyad) (t : K) : Chip :=
  ⟨d.p.L,d.p.f,fun y => d.u (t,y),fun y => d.v (t,y)⟩

def Lane.detail (k : Lane) (ℓ : K) (c : Chord) (u : Spin) :=
  k.paint ℓ (row c.x u.1) (row c.y u.2) c.θ

theorem center_full (k : Lane) (ℓ : K) (c : Chord) :
    k.center ℓ c = ∫ᶻ t, ∫ᶻ v, k.detail ℓ c (t,v) := by
  have kernel_full (f : Fabric) :
      (∫ᶻ t, ∫ᶻ v, (Lane.silk f).detail ℓ c (t,v)) =
        coast f (ℓ^10) ℓ c.x.p.L c.y.p.L c.θ • (c.x.stdMass*c.y.stdMass) -
        ∫ᶻ t, ∫ᶻ v, harm f (row c.x t) (row c.y v) c.θ := by
    simp only [Lane.detail,Lane.paint,kernel,row,integralZ_sub,integralZ_smul,
      integralZ_const_mul_c,integralZ_mul_const_c]
    rfl
  match k with
  | .wool => simp [Lane.center,Lane.detail,Lane.paint]
  | .silk .through =>
    rw [kernel_full]
    simp only [harm,Trapped,reduceCtorEq,false_and,↓reduceIte,integralZ_zero,sub_zero]
    rfl
  | .silk .flat =>
    rw [kernel_full,Lane.center,Chord.flatLead]
    refine congrArg (Sub.sub _) ?_
    have e (t v : K) : Trapped .flat (row c.x t) (row c.y v) ↔ c.Opp := and_iff_right rfl
    split
    next h =>
      simp only [harm,ite_eq_left ((e _ _).mpr h),integralZ_smul]
      rfl
    next h => simp only [harm,ite_eq_right ((e _ _).not.mpr h),integralZ_zero]

def Hem (w : ℝ) (d : Dyad) : Prop :=
  ∀ t, (row d t).u ≠ 0 → t ∈ (beatBox w).set

section
variable {n : ℝ} (d : m ≤ n)
include d

theorem row_stock {a : Dyad} (h : a.Good m n) (t : K) : (row a t).Stock n :=
  ⟨⟨h.mild.valid,h.mild.freq.mono d,h.band_u.fix_fst t,h.band_v.fix_fst t⟩,
    (fun _ => h.price_u _),(fun _ => h.price_v _)⟩

theorem row_book {a : Dyad} (h : a.Good m n) : Chip.Book n (row a) Set.univ :=
  ⟨fun _ _ => (row_stock d h _).toGood,⟨a.p.L,fun _ => rfl⟩,.const _,
    h.band_u.lifts.restrict _,h.band_v.lifts.restrict _⟩

variable [Rack] [QuadTheory] [CLogTheory] (hl : 0 < ℓ) (k : Lane)
    {c : Chord} (h : c.Good m n)
include hl h

theorem detail_lifts : Lifts (k.detail ℓ c) :=
  k.lifts_paint hl
    ((row_book d h.x).comp (.fst .id) (Set.mapsTo_univ ..))
    ((row_book d h.y).comp (.snd .id) (Set.mapsTo_univ ..)) (.const _)

theorem center_ticks {w : ℝ} (hx : Hem w c.x) (hy : Hem w c.y) :
    k.center ℓ c = ∫ᶻ u, k.detail ℓ c u ∂(duo w) := by
  have f := detail_lifts d hl k h
  rw [center_full,boxZ_prod (f.restrict _)]
  calc
    _ = ∫ᶻ t, ∫ᶻ v, k.detail ℓ c (t,v) ∂(beatBox w) :=
      integralZ_congr' fun t _ =>
        volume_tin ((LiftsOn.pair (.const t) .id).post f)
          (fun _ ne => hy _ (k.paint_ne ne).2)
    _ = _ := by
      refine volume_tin (.integralZ_finite (f.restrict _)) ?_
      intro t ne
      by_contra b
      apply ne
      refine (integralZ_congr' ?_).trans (integralZ_zero _)
      intro v _
      by_contra nz
      exact b (hx _ (k.paint_ne nz).1)

end

/-! ## Coupon and motif -/

def knots (u : Spin) : KC := thread u.1 * thread u.2

def Chip.slip (x : Chip) (s : K) : Chip := x.tuning (x.f+s/x.L.β)

/-- Read a pair of functions. -/
def readPair {A : Type} (f : (K → A) × (K → A)) (z : Spin) : A × A :=
  (f.1 z.1, f.2 z.2)

namespace Lane
variable (k : Lane)

/-- Center angles for this lane. -/
def spot (z : Spin) : Spin := (z.1, k.right z)

def snoop (ℓ : K) (x : Fold) (y s : Spin) : KC :=
  k.paint ℓ ((frame x.a y.1).slip s.1) ((frame x.b y.2).slip s.2) (y.1-y.2)

/-- Local kernel integrand, including the narrow tapers. -/
def coupon (ℓ : K) (x : Fold) (z u s : Spin) : KC :=
  knots u * k.snoop ℓ x (k.spot z + ℓ • u) s

/-- Local approximation to the patch value. -/
def motif (m : ℝ) (ℓ : K) (x : Fold) (z : Spin) : KC :=
  ∫ᶻ u, k.coupon ℓ x z u 0 ∂(ticks m)

def head (ℓ : K) (x : Fold) : KC :=
  match k with
  | .wool => 0
  | .silk f => tableClip f (ℓ^10) ℓ x

end Lane

@[simp] theorem Chip.slip_zero (x : Chip) : x.slip 0 = x := by
  rw [slip,zero_div,add_zero]; rfl

theorem frame_windBy (a : Wing) (h : K → K) (ψ : K) :
    frame (a.windBy h) ψ = (frame a ψ).slip (h ψ) := by
  simp only [frame,Wing.ket,Wing.windBy,Leaf.f,Pi.add_apply,add_div]
  rfl

theorem motif_windBy (k : Lane) (m : ℝ) (ℓ : K) (x : Fold) (z : Spin) (h : Fold.Freqs) :
    k.motif m ℓ (x.windBy h) z =
      ∫ᶻ u, k.coupon ℓ x z u (readPair h (k.spot z + ℓ • u)) ∂(ticks m) := by
  simp only [Lane.motif,Lane.coupon,Lane.snoop,Prod.fst_zero,Prod.snd_zero,
    Fold.windBy,Chip.slip_zero,frame_windBy,readPair]

namespace Chip

theorem Stock.slip {x : Chip} (h : x.Stock m) {s : K} (d : High m s) :
    (x.slip s).Stock m := h.tuning (by rw [add_sub_cancel_left]; zprice [d,h.valid.radius])

theorem Book.slip {I R : Type} [Reps I R] {x : I → Chip} {U : Set I}
    (h : Book m x U) {s : I → K} (hs : LiftsOn s U) (d : ∀ i ∈ U, High m (s i)) :
    Book m (fun i => (x i).slip (s i)) U :=
  ⟨fun i hi => (h.good i hi).tuning (by rw [add_sub_cancel_left]; zprice [d i hi,(h.good i hi).valid.radius]),
    h.fixed,h.f.add (hs.div (h.lifts_line _) (fun _ hi => (h.good _ hi).valid.radius.ne_zero)),
    h.u,h.v⟩

theorem Good.slip_path {x : Chip} (h : x.Good m) {s : K → K}
    (hs : Arc s) (d : ∀ t ∈ delta, High (100*m) (s t)) :
    Path m (fun t => x.slip (s t)) := by
  refine h.tuning_path ?_ (fun t ht => by rw [add_sub_cancel_left]; zprice [d t ht,h.valid.radius])
  simp only [div_eq_mul_inv]
  exact (Arc.const _).add (hs.mul (.const _))

end Chip

section
variable {I R : Type} [Reps I R] {U : Set I}

theorem lifts_readPair {A S : Type} [Reps A S] {f : (K → A) × (K → A)}
    (l : Lifts f.1) (r : Lifts f.2) : Lifts (readPair f) :=
  (LiftsOn.id.fst.post l).pair (LiftsOn.id.snd.post r)

theorem lifts_spot (k : Lane) : Lifts k.spot := by
  cases k; exacts [.id,.pair (.fst .id) (.fst .id)]

variable [Rack]

theorem lifts_knots : Lifts knots :=
  (LiftsOn.id.fst.post thread_band.lifts).mul (LiftsOn.id.snd.post thread_band.lifts)

variable [QuadTheory] [CLogTheory] {x : Fold} (h : x.Easy r m ℓ) (k : Lane)
include h

theorem coupon_lifts (hl : 0 < ℓ)
    {z u s : I → Spin} (hz : LiftsOn z U) (hu : LiftsOn u U) (hs : LiftsOn s U)
    (d : ∀ i ∈ U, High m (s i)) :
    LiftsOn (fun i => k.coupon ℓ x (z i) (u i) (s i)) U :=
  have w := (hz.post (lifts_spot k)).add ((LiftsOn.const ℓ).smul hu)
  (hu.post lifts_knots).mul (k.lifts_paint hl
    ((frame_bookOn h.left w.fst).slip hs.fst (fun _ hi => (d _ hi).fst))
    ((frame_bookOn h.right w.snd).slip hs.snd (fun _ hi => (d _ hi).snd))
    (w.fst.sub w.snd))

theorem motif_lifts (hl : 0 < ℓ) :
    Lifts (k.motif m ℓ x) :=
  .integralZ_finite (coupon_lifts h k hl (.fst .id) (.snd .id) (.const 0)
    (fun _ _ => High.zero))

omit [CLogTheory] in
theorem coupon_arc (z u : Spin) {s : K → Spin} (hs : Arc s)
    (d : ∀ t ∈ delta, High (100*m) (s t)) :
    Arc (fun t => k.coupon ℓ x z u (s t)) := by
  refine (Arc.const (knots u)).mul ?_
  cases k
  · exact ((frame_stock h.left _).toGood.slip_path hs.fst (fun _ ht => (d _ ht).fst)).kernel_arc
      ((frame_stock h.right _).toGood.slip_path hs.snd (fun _ ht => (d _ ht).snd))
      (fun _ _ => rfl) (fun _ _ => rfl) _ _ ℓ _
  · exact .const 0

end

/-! ### Recovery of the table -/

section
variable [IntegrationTheory] [GenericTheory] {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Finite]

theorem avg_integral {f : Spin → I → KC}
    (h : LiftsOn (Function.uncurry f) (Set.univ ×ˢ μ.set)) :
    avg (fun z => ∫ᶻ i, f z i ∂μ) = ∫ᶻ i, avg (fun z => f z i) ∂μ := by
  have e (α : K) : (∫ᶻ β, ∫ᶻ i, f (α,β) i ∂μ ∂circleZ) =
      ∫ᶻ i, ∫ᶻ β, f (α,β) i ∂circleZ ∂μ :=
    integralZ_swap_finite (h.comp (.pair (.pair (.const _) (.fst .id)) (.snd .id))
      (fun _ hz => ⟨trivial,hz.2⟩))
  simp only [avg,e]
  exact integralZ_swap_finite (.integralZ_finite (h.comp
    (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
    (fun _ hz => ⟨trivial,hz.1.2⟩)))

end

namespace Spool
variable [Rack] (l : Spool r m ℓ)
include l

theorem knots_mass : integralZ (ticks m) knots = 1 := by
  have e : integralZ (beatBox (reachW m)) thread = 1 :=
    (volume_tin thread_band.lifts (fun _ h => tin_mem
      ((thread_support h).high (by price [l.active])))).symm.trans thread_mass
  rw [boxZ_prod (lifts_knots.restrict _)]
  suffices (∫ᶻ t, ∫ᶻ v, thread t * thread v ∂(beatBox (reachW m)) ∂(beatBox (reachW m))) = 1
      from this
  simp only [integralZ_const_mul_c,e,mul_one]

theorem motif_avg [QuadTheory] [CLogTheory] {x : Fold} (h : x.Easy r m ℓ) (k : Lane) :
    avg (k.motif m ℓ x) = k.head ℓ x := by
  have e (u : Spin) : avg (fun z => k.snoop ℓ x (k.spot z + ℓ • u) 0) = k.head ℓ x := by
    simp only [Lane.snoop,Prod.fst_zero,Prod.snd_zero,Chip.slip_zero]
    cases k with
    | silk f => exact (fruit_swirl h (pow_pos l.pos _) f).slide _
    | wool => exact avg_const 0
  unfold Lane.motif
  rw [avg_integral (coupon_lifts h k l.pos (.fst .id) (.snd .id)
    (.const 0) (fun _ _ => High.zero))]
  have g (u : Spin) : avg (fun z => k.coupon ℓ x z u 0) = knots u * k.head ℓ x := by
    rw [← e u]
    simp only [Lane.coupon,avg,integralZ_const_mul_c]
  simp only [g,integralZ_mul_const_c,l.knots_mass,one_mul]

end Spool

/-! ## Dressing chords -/

def Peaked (m : ℝ) (u : Tile) : Prop :=
  ∀ z, u z ≠ 0 → z.1 ∈ (beatBox (reachW m)).set

structure Fringe (m : ℝ) (u : Tile) : Prop where
  band : Band (bigW m) u
  price : Price (-bigW m) u
  peak : Peaked m u
  cross (t : K) : Band (smallW m) (fun y => u (t,y))

structure Selvedge (m : ℝ) (d : Dyad) : Prop where
  mild : d.p.Mild (smallW m)
  left : Fringe m d.u
  right : Fringe m d.v

namespace Selvedge
variable {d : Dyad} (h : Selvedge m d)
include h

theorem fit : Fit m d :=
  ⟨h.mild,h.left.band,h.right.band,h.left.price,h.right.price⟩

theorem cross : d.Cross (smallW m) :=
  ⟨h.left.cross,h.right.cross⟩

theorem hem : Hem (reachW m) d := by
  intro t ne
  by_contra b
  apply ne
  funext y
  by_contra nz
  exact b (h.left.peak (t,y) nz)

end Selvedge

/-- A local dye on a ket, or the conjugate of the dye on a bra. -/
structure Hue (m : ℝ) (v : Taper) : Prop where
  lifts : Lifts v
  price : Price 0 v
  hol (t : K) : Price (-reachW m) t → Hol v (disc (bigW m) t)

def backDye (v : Taper) : Tile → Tile := dye (fun t => conj (v t))

def clad (d : Dyad) (s : K) (v : Taper) : Dyad :=
  { d with p := slide d.p s, v := backDye v d.v }

abbrev Dyes := Taper × Taper

def rig (c : Chord) (s : Spin) (v : Dyes) : Chord :=
  ⟨clad c.x s.1 v.1, clad c.y s.2 v.2⟩

def dyePair (v : Dyes) (u : Spin) := v.1 u.1 * v.2 u.2

theorem tint_clad (d : Dyad) (s : K) (v : Taper) (b : Ticket) :
    tint b (clad d s v) = clad (tint b d) s v := by
  refine Dyad.ext rfl rfl rfl rfl ?_
  funext y
  exact (mul_smul_comm _ _ _).symm

theorem color_rig (c : Chord) (s : Spin) (v : Dyes) (b : Bill) :
    color b (rig c s v) = rig (color b c) s v := by
  simp only [rig,color,tint_clad]

namespace Hue
variable {v : Taper}

theorem one (m : ℝ) : Hue m 1 :=
  ⟨.const 1, (fun _ => Price.one),fun _ _ _ _ _ => .const 1⟩

theorem of_ink (h : Ink (bigW m) v) (b : Price 0 v) :
    Hue m v :=
  ⟨h.lifts,b,fun t _ => h.hol t⟩

theorem conjugate (h : Hue m v) : Hue m (fun t => conj (v t)) :=
  ⟨h.lifts.conj,(fun t => (h.price t).conj),
    fun t ht _ a d => arc_conj (h.hol t ht a d)⟩

end Hue

namespace Fringe
variable {u : Tile} (h : Fringe m u)
include h

theorem painted {v : Taper} (hv : Hue m v) (hm : 0 ≤ m) :
    Fringe m (dye v u) where
  band := {
    lifts := (LiftsOn.id.fst.post hv.lifts).mul h.band.lifts
    support := fun z nz => h.band.support _ (right_ne_zero_of_mul nz)
    hol := by
      intro z p a d
      have d₁ t (ht : t ∈ delta) : High (bigW m) ((p t).1-z.1) := High.fst (d ht)
      by_cases b : Price (-reachW m) z.1
      · exact (hv.hol _ b a.fst (fun t => d₁ t)).mul (h.band.hol z a d)
      · refine (Arc.const 0).congr fun t ht => Eq.symm ?_
        by_contra nz
        have e := tin_price (h.peak (p t) (right_ne_zero_of_mul nz))
        exact b (by zprice [d₁ t ht,e,hm])
  }
  price z := ((hv.price _).mul (h.price z)).mono (by rw [zero_add])
  peak z nz := h.peak _ (right_ne_zero_of_mul nz)
  cross t := (h.cross t).const_smul (v t)

theorem back {v : Taper} (hv : Hue m v) (hm : 0 ≤ m) :
    Fringe m (backDye v u) := h.painted hv.conjugate hm

end Fringe

abbrev gear (m : ℝ) := tick m 60

theorem Selvedge.dress {d : Dyad} (h : Selvedge m d) {v : Taper} (hv : Hue m v)
    (hm : 0 ≤ m) {s : K} (hs : High (gear m) s) :
    Selvedge m (clad d s v) :=
  ⟨slide_mild h.mild (by price [hm]) (hs.mono (by price [hm])),h.left,h.right.back hv hm⟩

/-- Both ends ready. -/
structure Parcel (k : Lane) (m : ℝ) (c : Chord) : Prop where
  left : Selvedge m c.x
  right : Selvedge m c.y
  zone : Zone k m c.x.p.L c.y.p.L c.x.p.α c.y.p.α

structure Dressed (m : ℝ) (s : Spin) (v : Dyes) : Prop where
  shift : High (gear m) s
  left : Hue m v.1
  right : Hue m v.2

theorem Dressed.one {s : Spin} (hs : High (gear m) s) : Dressed m s 1 :=
  ⟨hs,.one m,.one m⟩

variable {k : Lane}

namespace Parcel
variable {c : Chord} (h : Parcel k m c)
include h

theorem chart : Chart k m c := ⟨h.left.fit,h.right.fit,h.zone⟩

theorem cross : c.Cross (smallW m) := ⟨h.left.cross,h.right.cross⟩

theorem dress (hm : 0 ≤ m) {s : Spin} {v : Dyes} (h' : Dressed m s v) :
    Parcel k m (rig c s v) :=
  ⟨h.left.dress h'.left hm h'.shift.fst,h.right.dress h'.right hm h'.shift.snd,h.zone⟩

end Parcel

namespace Spool
variable [Rack] (l : Spool r m ℓ)
include l

omit [Rack] in
theorem peaked_tile (a : Leaf) (α b : K) {f : Taper} (hf : Shade m f) :
    Peaked m (b • a.tile ℓ α f) := by
  intro z ne
  refine tin_mem ((hf.band.support _ ?_).high (by price [l.active]))
  intro e
  apply ne
  simp [Leaf.tile,e]

theorem swatch_selvedge {a : Wing} (h : a.Easy r m ℓ)
    {f g : Taper} (hf : Shade m f) (hg : Shade m g) {α : K} {b : Ticket}
    (hb : Booked m ℓ a α b) :
    Selvedge m (tint b (swatch ℓ a f g α)) :=
  have fit := l.tinted_fit h hf hg hb
  have c := l.tinted_cross (α := α) h f g b
  ⟨fit.mild,
    ⟨fit.band_u,fit.price_u,l.peaked_tile a.ket α _ hf,c.cross_u⟩,
    ⟨fit.band_v,fit.price_v,l.peaked_tile a.bra α _ hg,c.cross_v⟩⟩

variable {x : Fold} (h : x.Easy r m ℓ) (e : k.Guard x)
include h e

theorem sheet_colored {z : Spin} {b : Bill} (hb : k.Budget m ℓ x z b) :
    Parcel k m (color b (k.sheet m ℓ x z)) :=
  ⟨l.swatch_selvedge h.left l.thin l.broad hb.1,
    l.swatch_selvedge h.right (l.pick_shade k) l.broad hb.2,l.sheet_zone h e z⟩

theorem sheet_parcel (z : Spin) : Parcel k m (k.sheet m ℓ x z) := by
  simpa only [color_one] using l.sheet_colored h e (l.budget_one h k z)

end Spool

/-! ## Unfreezing

From the kernel on a dressed pair of rows, pass to actual frequencies
and angles. Homogeneity exactly clears all the chirps, with just the
dye, color and narrow tapers remaining.
-/

namespace Thaw

def actualF (ℓ : K) (a : Wing) (α t s : K) :=
  a.ket.f (α + ℓ*t) + s/a.L.β

private def blot (ℓ : K) (a : Wing) (α : K) (f : Taper) (b t : K) : KC :=
  KC.ofK b * (f t * chirp ℓ a.g α t)

private theorem blot_product [Rack] (l : Spool r m ℓ)
    (a : Wing) (α : K) (b : Ticket) (t : K) (d : KC) :
    blot ℓ a α thread b.1 t * conj (conj d * blot ℓ a α (wide m) b.2 t) =
      KC.ofK (b.1*b.2) * d * thread t := by
  unfold blot
  by_cases h : thread t = 0
  · simp [h]
  have e : wide m t = 1 := tent_one (by price [l.active])
    ((thread_support h).high (by price [l.active]))
  rw [e,one_mul,map_mul,map_mul,starRingEnd_self_apply,KC.conj_ofK,KC.ofK_mul]
  have g : chirp ℓ a.g α t * conj (chirp ℓ a.g α t) = 1 := by
    rw [chirp_eq,KC.conj_phase,← KC.phase_add,add_neg_cancel,KC.phase_zero]
  conv => rhs; rw [← mul_one (_ * thread t), ← g]
  ac_rfl

private theorem thaw_row
    (a : Wing) (α : K) (b : Ticket) (t s : K) (v : Taper) :
    (row (clad (tint b (swatch ℓ a thread (wide m) α)) s v) t).tuning
        (actualF ℓ a α t s) =
      ((frame a (α + ℓ*t)).slip s).stain
        (blot ℓ a α thread b.1 t)
        (conj (v t) * blot ℓ a α (wide m) b.2 t) := by
  unfold Chip.tuning Chip.stain
  congr 1
  all_goals
    funext y
    simp only [row,clad,tint,swatch,Leaf.tile,Wing.ket,Wing.bra,Pi.smul_apply,
      backDye,dye,blot,frame,Chip.slip,Chip.tuning,KC.smul_def,smul_eq_mul,mul_assoc]

def thaw (k : Lane) (ℓ : K) (x : Fold) (z s : Spin) (c : Chord) (u : Spin) :=
  k.paint ℓ
    ((row c.x u.1).tuning (actualF ℓ x.a z.1 u.1 s.1))
    ((row c.y u.2).tuning (actualF ℓ x.b (k.right z) u.2 s.2))
    ((k.spot z + ℓ • u).1 - (k.spot z + ℓ • u).2)

theorem thaw_rig [Rack] (l : Spool r m ℓ)
    (k : Lane) (x : Fold) (z : Spin) (b : Bill) (s : Spin) (v : Dyes) (u : Spin) :
    thaw k ℓ x z s (rig (color b (k.sheet m ℓ x z)) s v) u =
      dyePair v u * (due b • k.coupon ℓ x z u s) := by
  cases k with
  | wool => simp [thaw,Lane.coupon,Lane.snoop,Lane.paint]
  | silk f =>
    dsimp only [thaw,Lane.sheet,rig,color,Lane.pick]
    rw [thaw_row,thaw_row,Lane.stain_paint,blot_product l,blot_product l]
    rw [dyePair,due,Lane.coupon,Lane.snoop,knots,KC.smul_def,
      KC.ofK_mul (_ * _) (_ * _)]
    dsimp only [Lane.spot,Prod.fst_add,Prod.snd_add, Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ac_rfl

end Thaw

open Thaw

def alarm (k : Lane) (ℓ : K) (x : Fold) (z : Spin) :=
  k.weight ℓ x.a.L x.b.L (z.1-z.2)

namespace Spool
variable [Rack] (l : Spool r m ℓ)
include l

abbrev thawRate (r m : ℝ) := r-tick m 25

private theorem thaw_move {a : Wing} (h : a.Easy r m ℓ) (α s : K)
    {t : K} (d : Price (-reachW m) t) :
    Price (thawRate r m) (actualF ℓ a α t s - (a.ket.f α+s/a.L.β)) := by
  rw [actualF,add_sub_add_right_eq_sub,Leaf.f,Leaf.f,← sub_div]
  have g := h.ketEasy.carrier
  have p : Price (r - reachW m) (α+ℓ*t-α) := by rw [add_sub_cancel_left]; zprice [l.price,d]
  zprice [stamp_lip g p,g.valid.radius,l.active]

variable [QuadTheory] [CLogTheory]

private theorem thaw_compare (x : Fold) (z s : Spin) {c : Chord} (h : Chart k m c)
    (u : Spin)
    (a : Price (thawRate r m) (actualF ℓ x.a z.1 u.1 s.1 - c.x.p.f))
    (b : Price (thawRate r m) (actualF ℓ x.b (k.right z) u.2 s.2 - c.y.p.f))
    (d : Price (thawRate r m) ((k.spot z + ℓ • u).1 - (k.spot z + ℓ • u).2 - c.θ)) :
    Price (-(tick m 40)) (thaw k ℓ x z s c u) ∧
      Price (r - tick m 40) ((k.cost ℓ c)⁻¹ •
        (k.detail ℓ c u - thaw k ℓ x z s c u)) := by
  have small : smallW m ≤ bigW m := by price [l.active]
  have A := row_stock small h.left u.1
  have B := row_stock small h.right u.2
  have n : bigW m < thawRate r m := by price [l.room,l.active]
  refine ⟨(k.price_paint (A.tuning (a.high n)) (B.tuning (b.high n)) ℓ _).mono
    (by price [l.active]),?_⟩
  cases k with
  | wool =>
    change Price _ (_ • ((0:KC)-0))
    zprice []
  | silk f =>
    exact (kernel_shift f (by price [l.active,l.room]) (pow_pos l.pos 10) l.pos
      (l.price.price.mono (by price [l.active])) A B
      (h.zone.gutters.mono (by price [l.active])) a b d).mono (by price [l.active])

variable {x : Fold} (h : x.Easy r m ℓ) (e : k.Guard x) {z : Spin} {b : Bill}
    (hb : k.Budget m ℓ x z b) {s : Spin}
include h e hb

private theorem rig_compare {v : Dyes} (g : Dressed m s v) {u : Spin}
    (hu : u ∈ (ticks m).set) :
    let lead := dyePair v u * (due b • k.coupon ℓ x z u s)
    Price (-(tick m 40)) lead ∧ Price (r - tick m 40)
      ((alarm k ℓ x z)⁻¹ •
        (k.detail ℓ (rig (color b (k.sheet m ℓ x z)) s v) u - lead)) := by
  dsimp only
  rw [← thaw_rig l, alarm, ← k.sheet_cost m]
  refine l.thaw_compare x z s
    ((l.sheet_colored h e hb).dress l.active.le g).chart u
    (l.thaw_move h.left _ _ (ticks_left hu)) (l.thaw_move h.right _ _ (ticks_right hu)) ?_
  change Price (thawRate r m)
    (z.1 + ℓ*u.1 - (k.right z + ℓ*u.2) - (z.1 - k.right z))
  rw [add_sub_add_comm,add_sub_cancel_left]
  zprice [l.price,ticks_left hu,ticks_right hu,l.active]

theorem coupon_price (hs : High (gear m) s) {u : Spin} (hu : u ∈ (ticks m).set) :
    Price (-(tick m 40)) (due b • k.coupon ℓ x z u s) := by
  simpa only [dyePair,Prod.fst_one,Prod.snd_one,Pi.one_apply,one_mul] using
    (l.rig_compare h e hb (.one hs) hu).1

theorem coupon_estimate {p : Spin → Spin}
    (hp : LiftsOn p (ticks m).set)
    (d : ∀ u ∈ (ticks m).set, High (gear m) (p u)) :
    Price (-(tick m 41))
      (due b • ∫ᶻ u, k.coupon ℓ x z u (p u) ∂(ticks m)) := by
  rw [← integralZ_smul]
  exact (price_integralZ_finite (duo_mass_price _)
    ((LiftsOn.const _).smul (coupon_lifts h k l.pos (.const _) .id hp
      (fun _ hu => (d _ hu).mono (by price [l.active]))))
    (fun _ hu => l.coupon_price h e hb (d _ hu) hu)).mono (by price [l.active])

variable [EdgeTheory]

/-- At a given pair of slide displacements and for given dyes:
the value is estimated by the kernel integral with these changes.
Also lets the product of dyes be replaced by `p` (which will be used
for the expected Fourier phase). -/
theorem rig_error (hm : x.Match) {v : Dyes} (g : Dressed m s v)
    {p : Spin → KC} (hp : LiftsOn p (ticks m).set)
    (d : ∀ u ∈ (ticks m).set, Price (r - tick m 80) (dyePair v u - p u)) :
    Price (r - tick m 82) ((alarm k ℓ x z)⁻¹ • due b •
      (k.value r m ℓ (rig (k.sheet m ℓ x z) s v) -
        ∫ᶻ u, p u * k.coupon ℓ x z u s ∂(ticks m))) := by
  have a := (l.sheet_parcel h e z).dress l.active.le g
  have j := (l.sheet_colored h e hb).dress l.active.le g
  let c := rig (color b (k.sheet m ℓ x z)) s v
  have warn : alarm k ℓ x z = k.cost ℓ c := (k.sheet_cost m ℓ x z).symm
  have lw : Low 0 (alarm k ℓ x z) := warn ▸ l.cost_low k c
  have n : smallW m ≤ bigW m := by price [l.active]
  rw [smul_sub,← l.value_color a.chart,color_rig,← sub_add_sub_cancel _ (k.center ℓ c),smul_add]
  refine Price.add ?_ ?_
  · rw [warn]
    exact (l.value_error j.chart hm (fun _ => j.cross)).mono (by price [l.active])
  rw [center_ticks n l.pos k j.chart.good j.left.hem j.right.hem,
    ← integralZ_smul,← integralZ_sub,← integralZ_smul]
  have cp : LiftsOn (fun u => k.coupon ℓ x z u s) (ticks m).set :=
    coupon_lifts h k l.pos (.const _) .id (.const _) (fun _ _ => g.shift.mono (by price [l.active]))
  refine (price_integralZ_finite (duo_mass_price _) ((LiftsOn.const _).smul
    (((detail_lifts n l.pos k j.chart.good).restrict _).sub
      ((LiftsOn.const _).smul (hp.mul cp)))) ?_ (q := r - tick m 81)).mono
      (by price [l.active])
  intro u hu
  let Q := due b • k.coupon ℓ x z u s
  rw [← mul_smul_comm]
  change Price _ (_ • (_ - p u * Q))
  rw [← sub_add_sub_cancel _ (dyePair v u * Q),← sub_mul,smul_add]
  refine ((l.rig_compare h e hb g hu).2.mono (by price [l.active])).add ?_
  have q : Price (-(tick m 40)) Q := l.coupon_price h e hb g.shift hu
  zprice [d u hu,q,lw,l.active]

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
