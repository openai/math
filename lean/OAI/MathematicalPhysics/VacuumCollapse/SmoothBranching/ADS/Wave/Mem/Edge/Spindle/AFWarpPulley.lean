module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle.AFWarpMixer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# The bobbin representation

For `Mem.WarpCore`. Construct a mild-band function `M` of the scaled
mixer variable and match it to the shuttered mixer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

@[expose] public section
noncomputable section
open scoped RealLinear

/-!
## The bobbin function

The mild-band function of the mixer variable, after pulling the central
phase out (see `Edge.CoreLaw`). Its argument `v` ranges over a whole
plane; values only go into the finite part near `v=0`, up to a scale `s/ℓ`.
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

def selvage (p : ℝ) (x : K) : KC :=
  KC.ofK (K.smoothTransition (2-mon p*x) * K.smoothTransition (2+mon p*x))

theorem selvage_price (p : ℝ) : Price 0 (selvage p) := fun x =>
  (((Price.smoothTransition _).mul (Price.smoothTransition _)).ofK).mono (by norm_num)

theorem selvage_band [ElemTheory] {p} (hn : 0 ≤ p) : Band p (selvage p) where
  lifts :=
    ((LiftsOn.const _ |>.sub (.mul (.const _) .id)).smoothTransition.mul
      (LiftsOn.const _ |>.add (.mul (.const _) .id)).smoothTransition).ofK
  support x h := by
    have b : |mon p*x| ≤ 2 := abs_le.mpr <| by
      constructor
      · by_contra! lt
        exact h (by rw [selvage, K.smoothTransition.zero_of_nonpos
          (show 2+mon p*x ≤ 0 by linarith)]; simp)
      · by_contra! lt
        exact h (by rw [selvage, K.smoothTransition.zero_of_nonpos
          (show 2-mon p*x ≤ 0 by linarith)]; simp)
    have : Price 0 (mon p*x) := Price.of_abs_le (b := 2) (by zprice []) (by simpa using b)
    zprice [this]
  hol x y a hy := by
    have step (i) (hi : i ∈ delta) : Price 0 (mon p*(y i - y 0)) := by
      have : High p (y i - y 0) := High.sub_trans (hy hi) (High.sub_symm (hy zero_mem_delta))
      zprice [this, hn]
    refine (Arc.mul (Arc.smoothTransition (.sub (.const _) (.mul (.const _) a)) ?_)
      (Arc.smoothTransition (.add (.const _) (.mul (.const _) a)) ?_)).ofK
    · intro i hi; convert (step i hi).neg using 1; ring
    · intro i hi; convert (step i hi) using 1; ring

theorem selvage_eq {p} {x} (h : High (-p) x) : selvage p x = 1 := by
  obtain ⟨l,u⟩ := abs_lt.mp (by
    simpa using (show High 0 (mon p*x) by zprice [h]).abs_lt_mon :
    |mon p*x| < 1)
  rw [selvage, K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith)]
  simp

/-! A broad ket-side shutter only to ensure this representation uses
nearby blowups. The shutter does not affect the formula: the ket is
evaluated on the support of the bra, which uses a small shutter. -/

def skirt (n : ℝ) : Taper := selvage (extra n)

def back (ℓ : K) (d : Dyad) := d.p.blowup ℓ d.j tickle d.v

def front (n : ℝ) (ℓ : K) (d : Dyad) := d.p.blowup ℓ d.i (skirt n) d.u

section

variable (ℓ s : K) (c : Chord) (v : Y) (x : Duo)

def χ : K :=
  K.smoothTransition (2 - (ℓ/s)^2 * N c v)

def stepD : K := K.sqrt (1 + ℓ^2 * N c v)

def latch : K := (stepD ℓ c v)⁻¹

def spring : KC := (ℓ * latch ℓ c v) • coax c v

def spinWt : KC := ferm c (latch ℓ c v) (spring ℓ c v)

def bend : K := N c v * latch ℓ c v / (1 + stepD ℓ c v)

def cross : Duo := x + drift c v

def bed : Duo := base c + ℓ • x

def loop : Duo :=
  latch ℓ c v • T c v x - bend ℓ c v • bed ℓ c (cross c v x)

def throughPos : Duo := cross c v x + ℓ • loop ℓ c v x

def twine : KC := KC.phase (pairZ (mom c) (loop ℓ c v x))

theorem sq_nonnegN : 0 ≤ N c v := KC.normSq_nonneg _

theorem stepD_sq : stepD ℓ c v ^ 2 = 1 + ℓ^2 * N c v :=
  K.sq_sqrt (by have := sq_nonnegN c v; positivity)

theorem stepD_low : 1 ≤ stepD ℓ c v := by
  have q : 1 ≤ 1 + ℓ^2 * N c v := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sq_nonnegN ..))
  apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
  rwa [K.sq_sqrt (zero_le_one.trans q), one_pow]

theorem pull : ℓ^2 * bend ℓ c v = 1 - latch ℓ c v := by
  have h : 0 < stepD ℓ c v := lt_of_lt_of_le one_pos (stepD_low ..)
  rw [bend,latch]
  field_simp
  linear_combination -stepD_sq ℓ c v

theorem pivot :
    bed ℓ c (throughPos ℓ c v x) =
      latch ℓ c v • (bed ℓ c x + ℓ • T c v (bed ℓ c x)) := by
  unfold throughPos loop bed cross drift
  rw [map_add, map_smul]
  linear_combination (norm := module) -pull ℓ c v •
    (base c + ℓ • (x + T c v (base c)))

end

variable (n : ℝ) (ℓ s : K) (c : Chord) (v : Y)

def fiber (x : Duo) : KC :=
  let z := throughPos ℓ c v x
  spinWt ℓ c v * KC.ofK (weight (bed ℓ c x)) * twine ℓ c v x *
    (front n ℓ c.x z.1 * front n ℓ c.y z.2) *
    conj (back ℓ c.x x.1 * back ℓ c.y x.2)

def M : KC := χ ℓ s c v • ∫ᶻ x, fiber n ℓ c v x

end

/-!
## Moving the bobbin

Along very small arcs in the chord and mixer variable, the coefficients
move little. This gives the mild band by an arc argument.
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

variable {r m n p : ℝ} {ℓ s : K}

theorem flatB {a b : K → K} (ha : Breeze r p a) (hb : Breeze r p b) :
    Breeze r p (fun i => arr4 (a i) (b i) 0 0) :=
  (ha.pair hb).lin (f := fun z => arr4 z.1 z.2 0 0)
    ⟨fun _ _ => by ext i; fin_cases i <;> simp,
     fun _ _ => by ext i; fin_cases i <;> simp,
     fun h i => by fin_cases i; exact h.1; exact h.2; exact .zero; exact .zero⟩

variable [ArcTheory] [ElemTheory]

section
variable {d : K → Post} (h : Float r m d)
include h

theorem floatB {x : K → Sp} (b : Breeze r p (fun i => axes (d i) (x i))) :
    Breeze r p x := by
  simpa only [axes_eq, spin_spin_inv] using h.frame_ax b

theorem floatZ : Breeze r (-2*m) (fun i => (d i).Z) := by
  apply floatB h
  simp only [axes_Z]
  exact flatB (((Breeze.const (by zprice [] : Price 0 (2:K))).mul h.cB).mono (by rlinear []))
    (.const .zero)

theorem floatζ : Breeze r (-2*m) (fun i => (d i).ζ) := by
  apply floatB h
  simp only [axes_ζ]
  exact (flatB (h.time.mul h.cB) (h.beta.mul h.cB)).mono (by rlinear [])

end

theorem norm_eq (z : KC) : z.normSq = pairZ z z := by
  rw [pairZ_kc, KC.normSq_apply]
  ring

theorem normB {z : K → KC} (h : Breeze r p z) :
    Breeze r (p+p) (fun i => (z i).normSq) := by
  simp only [norm_eq]
  exact h.pairing h

theorem starB {z : K → KC} (h : Breeze r p z) :
    Breeze r p (fun i => conj (z i)) :=
  h.lin ⟨map_add _, fun _ _ => by ext <;> simp, fun h => h.conj⟩

theorem joinB {v : K → Y} (h : Breeze r p v) :
    Breeze r p (fun i => KC.mk (v i 0) (v i 1)) :=
  h.lin (f := fun w => KC.mk (w 0) (w 1))
    ⟨fun _ _ => by ext <;> simp, fun _ _ => by ext <;> simp, fun h => (h 0).mk (h 1)⟩

theorem skB {b : K → KC} {x : K → Duo} (h : Breeze r p b) (k : Breeze r m x) :
    Breeze r (p+m) (fun i => sk (b i) (x i)) :=
  have l : Breeze r m (fun i => (x i).1) :=
    k.lin ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => h.1⟩
  have u : Breeze r m (fun i => (x i).2) :=
    k.lin ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => h.2⟩
  ((starB h).neg.bil u free_spC).pair (h.bil l free_spC)

theorem oneLow {a : K} (h : 1 ≤ a) : Low 0 a :=
  (show Low 0 (1 : K) by zprice []).of_abs_le (by simpa using h.trans (le_abs_self _))

structure Tension (r m n : ℝ) (ℓ s : K) (c : K → Chord) (v : K → Y) : Prop where
  dock : ∀ i ∈ delta, Dock r m n ℓ s (c i)
  move : Chord.Motion c (10^16*n)
  run : Breeze (10^16*n) (-2*n) v

namespace Tension
variable {c : K → Chord} {v : K → Y}
variable (g : Tension r m n ℓ s c v)
include g

local notation "k" => (10^16*n)

theorem root : Dock r m n ℓ s (c 0) := g.dock _ zero_mem_delta

theorem facts : 0 ≤ m ∧ m ≤ n ∧ 10^30*n ≤ r := ⟨g.root.nm,g.root.le,g.root.room.le⟩

theorem X : Float k m (fun i => (c i).x.p) :=
  ⟨g.root.nm, by rlinear [g.facts], g.move.x.move, fun i h => (g.dock i h).x.mild⟩

theorem Y' : Float k m (fun i => (c i).y.p) :=
  ⟨g.root.nm, by rlinear [g.facts], g.move.y.move, fun i h => (g.dock i h).y.mild⟩

theorem baseB : Breeze k (-2*m) (fun i => base (c i)) :=
  (floatZ g.X).pair (floatZ g.Y')

theorem momB : Breeze k (-2*m) (fun i => mom (c i)) :=
  (floatζ g.X).pair (floatζ g.Y')

theorem mu : Breeze k (-6*m) (fun i => μ (c i)) := by
  simp only [μ, mul_inv]
  exact (((Breeze.const (by zprice [] : Price 0 (2:K)⁻¹)).mul
    g.X.ciB).mul g.Y'.ciB).mono (by rlinear [])

theorem coaxB : Breeze k (-8*n) (fun i => coax (c i) (v i)) :=
  (g.mu.smul (joinB g.run)).mono (by rlinear [g.facts])

theorem normSqB : Breeze k (-16*n) (fun i => N (c i) (v i)) :=
  (normB g.coaxB).mono (by rlinear [])

theorem u : Breeze k (-10*n) (fun i => drift (c i) (v i)) :=
  (skB g.coaxB g.baseB).mono (by rlinear [g.facts])

theorem vel : Breeze k (-10*n) (fun i => kick (c i) (v i)) :=
  (skB g.coaxB g.momB).mono (by rlinear [g.facts])

theorem len : Breeze k r (fun _ => ℓ) := .const g.root.pitch.price.price

theorem stepB : Breeze k 0 (fun i => stepD ℓ (c i) (v i)) := by
  have h (i) : 1 ≤ 1 + ℓ^2 * N (c i) (v i) :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonnegN ..))
  exact ((Breeze.add (.const .one)
    ((g.len.sq.mul g.normSqB).mono (by rlinear [g.facts]))).sqrt
    (oneLow (h _)) (fun i _ => zero_le_one.trans (h i))).mono (by rlinear [])

theorem latchB : Breeze k 0 (fun i => latch ℓ (c i) (v i)) :=
  (g.stepB.inv (fun _ _ => oneLow (stepD_low ..))).mono (by rlinear [])

theorem bendB : Breeze k (-16*n) (fun i => bend ℓ (c i) (v i)) :=
  ((g.normSqB.mul g.latchB).div (Breeze.add (.const .one) g.stepB)
    (fun _ _ => oneLow (le_add_of_nonneg_right
      (zero_le_one.trans (stepD_low ..))))).mono (by rlinear [])

theorem springB : Breeze k (r-8*n) (fun i => spring ℓ (c i) (v i)) :=
  ((g.len.mul g.latchB).smul g.coaxB).mono (by rlinear [])

theorem bedB {x : K → Duo} (h : Breeze k (-10000*n) x) :
    Breeze k (-2*m) (fun i => bed ℓ (c i) (x i)) :=
  g.baseB.add' (g.len.smul h) (by rlinear [g.facts])

variable {x : Duo} (hx : Price (-10000*n) x)
include hx

theorem crossB : Breeze k (-10000*n) (fun i => cross (c i) (v i) x) :=
  (Breeze.const hx).add' g.u (by rlinear [g.facts])

theorem loopB : Breeze k (-11000*n) (fun i => loop ℓ (c i) (v i) x) :=
  (g.latchB.smul (skB g.coaxB (.const hx))).sub'
    (g.bendB.smul (g.bedB (g.crossB hx))) (by rlinear [g.facts])

theorem posB : Breeze k (-10000*n) (fun i => throughPos ℓ (c i) (v i) x) :=
  (g.crossB hx).add' (g.len.smul (g.loopB hx)) (by rlinear [g.facts])

theorem twineArc : Arc (fun i => twine ℓ (c i) (v i) x) :=
  let a := g.momB.pairing (g.loopB hx)
  a.arc.phase (fun i hi => (a.step i hi).price.mono (by rlinear [g.facts]))

end Tension

/-! Cutoff properties -/

variable {c : Chord}

theorem χ_price (v : Y) : Price 0 (χ ℓ s c v) := .smoothTransition _

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]

theorem move_const' (d : Dyad) : Dyad.Motion (fun _ => d) p :=
  ⟨move_const ..,fun _ _ => rfl,fun _ _ => rfl,.const _,.const _⟩

theorem chord_const (c : Chord) : Chord.Motion (fun _ => c) p :=
  ⟨move_const' _,move_const' _⟩

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem facts : 0 ≤ m ∧ m ≤ n ∧ 10^30*n ≤ r := ⟨g.nm,g.le,g.room.le⟩

theorem coax_price {v : Y} (hv : Price p v) : Price (-m+p) (coax c v) :=
  Price.smul (by unfold μ; zprice [C_low g.x.mild,C_low g.y.mild]) ((hv 0).mk (hv 1))

theorem ratio : High (10^8*m) (ℓ/s) := by
  obtain ⟨a,b,h⟩ := g.pitch.s_lower
  zprice [g.pitch.price,b,h]

theorem hit {v : Y} (hv : Price (-(10^7*m)) v) : χ ℓ s c v = 1 := by
  have t : High 0 ((ℓ/s)^2*N c v) := by
    zprice [g.ratio,(show Price _ (N c v) from (g.coax_price hv).normSq),g.nm]
  apply K.smoothTransition.one_of_one_le
  have := (abs_lt.mp t.abs_lt_mon).2
  rw [mon_zero] at this
  linarith

theorem cutoff {v : Y} (h : χ ℓ s c v ≠ 0) : Price (-2*n) v := by
  have norm : Price (-2*n) (N c v) := by
    have lt : (ℓ/s)^2*N c v ≤ 2 := by
      by_contra! lt
      exact h (K.smoothTransition.zero_of_nonpos (by linarith))
    have b : Price 0 ((ℓ/s)^2*N c v) := Price.of_le (by zprice [])
      (mul_nonneg (sq_nonneg _) (sq_nonnegN ..)) lt
    zprice [b,g.pitch.price,g.pitch.s_upper,g.pitch.s_pos.ne']
  rw [N,KC.normSq_apply,coax] at norm
  simp at norm
  have mu : Low m (μ c) := by
    unfold μ
    zprice [C_price g.x.mild,C_low g.x.mild,C_price g.y.mild,C_low g.y.mild]
  intro i
  have b : Price (-(2*n)) ((μ c * v i)^2) := by
    apply norm.of_le (sq_nonneg _)
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  zprice [b,mu,g.le]

theorem stay {v : Y} (hv : Price (-2*n) v) :
    Tension r m n ℓ s (fun _ => c) (fun _ => v) :=
  ⟨fun _ _ => g,chord_const _,.const hv⟩

end Dock

theorem Tension.arc_χ {c : K → Chord} {v : K → Y} (g : Tension r m n ℓ s c v) :
    Arc (fun i => χ ℓ s (c i) (v i)) := by
  have r2 : Price 0 ((ℓ/s)^2) := by zprice [g.root.ratio,g.root.nm]
  have b := (Breeze.const r2).mul g.normSqB
  apply (Arc.sub (.const _) b.arc).smoothTransition
  intro i hi
  rw [sub_sub_sub_cancel_left]
  exact (b.step i hi).sub_symm.price.mono (by rlinear [g.facts])

end

/-!
## Lifts and band for the bobbin
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

open Set
variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

theorem reset (c : Chord) : c.set c.θ = c := by simp [Chord.set,Chord.θ]

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem skirt_band : Band (extra n) (skirt n) :=
  selvage_band (g.nn.trans g.ne')

theorem backLaw {d : Dyad} (h : d.Good m n) (j : Fin 2) :
    d.p.ShotLaw r n ℓ j tickle d.v :=
  shotLaw g.warp (h.mild.mono g.le) j (tickle_band g.nn) h.band_v

theorem frontLaw {d : Dyad} (h : d.Good m n) (j : Fin 2) :
    d.p.ShotLaw r (extra n) ℓ j (skirt n) d.u :=
  shotLaw g.warp' (h.mild.mono g.me) j g.skirt_band (h.band_u.mono g.ne' g.ne')

theorem back_support {d : Dyad} (h : d.Good m n) {x : Sp} (ne : back ℓ d x ≠ 0) :
    Price (-10000*n) x := by
  rw [neg_mul]
  exact (g.backLaw h _).band_blowup.support x ne

theorem fiber_support (v : Y) (x : Duo) (ne : fiber n ℓ c v x ≠ 0) :
    Price (-10000*n) x :=
  ⟨g.back_support g.x (fun e => ne (by simp [fiber,e])),
   g.back_support g.y (fun e => ne (by simp [fiber,e]))⟩

section
variable {A S : Type} [Reps A S] {v : A → Y}

omit g in
theorem coaxL (c : Chord) (hv : Lifts v) : Lifts (fun i => coax c (v i)) :=
  (LiftsOn.const _).smul ((hv.apply _).mk (hv.apply _))

omit g in
theorem tiltL (c : Chord) (hv : Lifts v) :
    Lifts (fun i => latch ℓ c (v i)) ∧
    Lifts (fun i => bend ℓ c (v i)) ∧
    Lifts (fun i => spinWt ℓ c (v i)) := by
  have n : Lifts (fun i => N c (v i)) := (coaxL c hv).normSq
  have pos (i) : 0 < stepD ℓ c (v i) := lt_of_lt_of_le one_pos (stepD_low ..)
  have d : Lifts (fun i => stepD ℓ c (v i)) :=
    ((LiftsOn.const _).add ((LiftsOn.const _).mul n)).sqrt
  have l := d.inv (fun i _ => (pos i).ne')
  have sp : Lifts (fun i => spring ℓ c (v i)) :=
    ((LiftsOn.const _).mul l).smul (coaxL c hv)
  refine ⟨l, (n.mul l).div ((LiftsOn.const _).add d)
    (fun i _ => (add_pos one_pos (pos i)).ne'), ?_⟩
  unfold spinWt ferm fermAt
  split_ifs
  · exact .const _
  · exact (l.pow 8).ofK
  · exact sp.pow _
  · exact (sp.pow _).conj
  · exact .const _

variable {θ : A → K}

theorem fiberL (hv : Lifts v) (ht : Lifts θ) {x : A → Duo} (hx : Lifts x) :
    Lifts (fun i => fiber n ℓ (c.set (θ i)) (v i) (x i)) := by
  let d i := c.set (θ i)
  have px : Mast univ m (fun i => (d i).x.p) :=
    ⟨liftsOn_post_iff.mpr ⟨.const c.x.p.L,ht.add (.const _),.const c.x.p.f⟩,
     fun i _ => (g.set _).x.mild⟩
  have py : Mast univ m (fun i => (d i).y.p) := Mast.const g.y.mild
  have z : Lifts (fun i => base (d i)) := px.pos.pair py.pos
  have t := coaxL c hv
  have skL {y : A → Duo} (hy : Lifts y) : Lifts (fun i => T (d i) (v i) (y i)) :=
    (free_spC.lifts t.conj.neg hy.snd).pair (free_spC.lifts t hy.fst)
  have q : Lifts (fun i => cross (d i) (v i) (x i)) := hx.add (skL z)
  obtain ⟨l,b,sp⟩ := tiltL (ℓ:=ℓ) c hv
  have e := LiftsOn.const (U := (univ : Set A)) ℓ
  have u : Lifts (fun i => loop ℓ (d i) (v i) (x i)) :=
    (l.smul (skL hx)).sub (b.smul (z.add (e.smul q)))
  have f : Lifts (fun i => throughPos ℓ (d i) (v i) (x i)) := q.add (e.smul u)
  have h := sp.mul (((z.add (e.smul hx)).post lifts_weight).ofK)
  have h' := h.mul (((px.mom.pair py.mom).pairZ u).phase)
  have fx := (px.relax g.me).blowL g.warp' (.const g.skirt_band)
    (.const (g.x.band_u.mono g.ne' g.ne')) f.fst c.x.i
  have fy := (py.relax g.me).blowL g.warp' (.const g.skirt_band)
    (.const (g.y.band_u.mono g.ne' g.ne')) f.snd c.y.i
  have bx := (px.relax g.le).blowL g.warp (.const (tickle_band g.nn))
    (.const g.x.band_v) hx.fst c.x.j
  have by' := (py.relax g.le).blowL g.warp (.const (tickle_band g.nn))
    (.const g.y.band_v) hx.snd c.y.j
  exact (h'.mul (fx.mul fy)).mul (bx.mul by').conj

theorem bobbinL (hv : Lifts v) (ht : Lifts θ) :
    Lifts (fun i => M n ℓ s (c.set (θ i)) (v i)) := by
  have h : Lifts (fun i => χ ℓ s (c.set (θ i)) (v i)) :=
    ((LiftsOn.const _).sub ((LiftsOn.const _).mul (coaxL c hv).normSq)).smoothTransition
  apply h.smul
  apply LiftsOn.integralZ
  · exact (g.fiberL (LiftsOn.id.fst.post hv) (LiftsOn.id.fst.post ht) (.snd .id)).mono
      (subset_univ _)
  · exact fence (-10000*n) (fun i _ => (g.set _).fiber_support _)

end

theorem fiber_lifts (v : Y) : Lifts (fiber n ℓ c v) := by
  simpa only [reset] using g.fiberL (.const v) (.const c.θ) .id

theorem M_lifts : Lifts (M n ℓ s c) := by
  simpa only [reset] using g.bobbinL .id (.const c.θ)

theorem fiber_int (v : Y) : IntegrableZ (fiber n ℓ c v) volumeZ :=
  (g.fiber_lifts v).integrable_volumeZ ⟨_,g.fiber_support v⟩

theorem M_support {v : Y} (h : M n ℓ s c v ≠ 0) : Price (-2*n) v :=
  g.cutoff (fun e => h (by simp [M,e]))

end Dock

theorem conjugate {z : K → KC} (a : Arc z) : Arc (fun i => conj (z i)) :=
  (show FreeLin (fun z : KC => conj z) from
    ⟨map_add _, fun _ _ => by ext <;> simp, fun h => h.conj⟩).arc a

theorem weight_arc {x : K → Duo} (a : Arc x) : Arc (fun i => weight (x i)) := by
  have d := free_spdet.arc a.1 a.2
  simp only [weight,detSq,KC.normSq_apply,div_eq_mul_inv]
  exact (((d.1.pow 2).add (d.2.pow 2)).mul (.const _)).mul (.const _)

namespace Tension

variable {c : K → Chord} {v : K → Y}
variable (g : Tension r m n ℓ s c v)
include g

theorem spin_arc : Arc (fun i => spinWt ℓ (c i) (v i)) := by
  have a : Arc (fun i => ferm (c 0) (latch ℓ (c i) (v i)) (spring ℓ (c i) (v i))) := by
    unfold ferm fermAt
    split_ifs
    · exact .const _
    · exact (g.latchB.arc.pow _).ofK
    · exact g.springB.arc.pow _
    · exact conjugate (g.springB.arc.pow _)
    · exact .const _
  apply a.congr
  intro i h
  simp only [spinWt,ferm,g.move.x.index_i _ h,g.move.y.index_i _ h,
    g.move.x.index_j _ h,g.move.y.index_j _ h]

theorem back_arc {d : K → Dyad} (a : Dyad.Motion d (10^16*n))
    (b : ∀ i ∈ delta, (d i).Good m n) (x : Sp) :
    Arc (fun i => back ℓ (d i) x) :=
  (float_win g.root.warp (move_mono a.move (by rlinear [g.facts]))
    (fun i hi => (b i hi).mild.mono g.root.le)
    (fun _ _ => tickle_band g.root.nn) (.const _)
    (fun i hi => (b i hi).band_v) a.arc_v
    (d 0).j (.const x) (by simp)).1.congr
      (fun i h => by simp [back,a.index_j i h])

theorem front_arc {d : K → Dyad} (a : Dyad.Motion d (10^16*n))
    (b : ∀ i ∈ delta, (d i).Good m n) {x : K → Sp} (hx : Arc x)
    (dx : ∀ i ∈ delta, High (500*extra n) (x i - x 0)) :
    Arc (fun i => front n ℓ (d i) (x i)) :=
  (float_win g.root.warp' (move_mono a.move (by unfold extra; rlinear [g.facts]))
    (fun i hi => (b i hi).mild.mono g.root.me)
    (fun _ _ => g.root.skirt_band) (.const _)
    (fun i hi => (b i hi).band_u.mono g.root.ne' g.root.ne') a.arc_u
    (d 0).i hx dx).1.congr (fun i h => by simp [front,a.index_i i h])

theorem arc_fiber (x : Duo) : Arc (fun i => fiber n ℓ (c i) (v i) x) := by
  by_cases hx : Price (-10000*n) x
  · have p := g.posB hx
    have t : 500*extra n ≤ 10^16*n + -10000*n := by unfold extra; rlinear [g.facts]
    have bx := fun i h => (g.dock i h).x
    have by' := fun i h => (g.dock i h).y
    exact (((g.spin_arc.mul (weight_arc (g.bedB (.const hx)).arc).ofK).mul
      (g.twineArc hx)).mul
        ((g.front_arc g.move.x bx p.arc.1 (fun i h => ((p.step i h).mono t).fst)).mul
         (g.front_arc g.move.y by' p.arc.2 (fun i h => ((p.step i h).mono t).snd)))).mul
      (conjugate ((g.back_arc g.move.x bx x.1).mul (g.back_arc g.move.y by' x.2)))
  · exact (Arc.const 0).congr (fun i h => Eq.symm (by_contra fun ne =>
      hx ((g.dock _ h).fiber_support _ _ ne)))

theorem arc : Arc (fun i => M n ℓ s (c i) (v i)) :=
  g.arc_χ.smul (arc_integralZ (fun x _ => g.arc_fiber x)
    (fun i h => (g.dock i h).fiber_int _))

end Tension

theorem joint {c : K → Chord} {v : K → Y} (a : Chord.Motion c (10^16*n))
    (d : ∀ i ∈ delta, Dock r m n ℓ s (c i)) (h : Arc v)
    (dv : ∀ i ∈ delta, High (10^16*n) (v i - v 0)) :
    Arc (fun i => M n ℓ s (c i) (v i)) := by
  have nn := (d _ zero_mem_delta).nn
  have p i hi : Price (-2*n) (v i - v 0) := (dv i hi).price.mono (by rlinear [nn])
  by_cases q : Price (-2*n) (v 0)
  · exact Tension.arc ⟨d,a,h, fun i hi => by simpa using (p i hi).add q,
      fun i hi => (dv i hi).mono (by rlinear [nn])⟩
  apply (Arc.const 0).congr
  intro i hi
  symm
  by_contra ne
  apply q
  simpa using ((d i hi).M_support ne).sub (p i hi)

theorem Dock.band (g : Dock r m n ℓ s c) :
    Band (10^16*n) (M n ℓ s c) :=
  ⟨g.M_lifts,fun _ h => (g.M_support h).mono (by rlinear [g.nn]),
    fun _ _ a h => joint (chord_const _) (fun _ _ => g) a
      (fun i hi => High.sub_trans (h hi) (High.sub_symm (h zero_mem_delta)))⟩

end

/-!
## Computing the mixer payment in polar coordinates

Match position and normalization before changing the integration variable.
-/

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

open Set KSpin

theorem norm_smul (t : K) (z : KC) : (t • z).normSq = t^2 * z.normSq := by
  simp only [KC.normSq_apply, KC.smul_re, KC.smul_im]; ring

theorem weight_smul (t : K) (x : Duo) : weight (t • x) = t^4 * weight x := by
  unfold weight detSq
  rw [Prod.smul_fst, Prod.smul_snd, free_spdet.smul_left, free_spdet.smul_right,
    norm_smul,norm_smul]
  ring

theorem cosHalf {θ} (h : θ ∈ Icc 0 half) : 0 < K.cos (θ/2) := by
  refine lt_of_le_of_ne (half_cos ⟨by linarith [h.1],by linarith [h.1,h.2]⟩) ?_
  have q := K.cos_two_mul (θ/2)
  rw [show 2 * (θ/2) = θ by ring] at q
  nlinarith [K.sin_sq_add_cos_sq (θ/2),half_cos h]

theorem sk_mul (t : K) (b : KC) (x : Duo) : sk (t • b) x = t • sk b x := by
  have e : conj (t • b) = t • conj b := by ext <;> simp
  apply Prod.ext
  · change spC _ _ = _ • spC _ _
    rw [e, ← smul_neg, free_spC.smul_left]
  · exact free_spC.smul_left ..

theorem mix_pos (θ φ : K) (x : Duo) :
    mixPt θ φ x = K.cos (θ/2) • x + sk (mixB θ φ) x := by
  apply Prod.ext <;>
    simp [mixPt,sk,spC,sub_eq_add_neg,← neg_smul,asReal_add,asReal_smul,add_comm]

def seat (ℓ : K) (c : Chord) (x : Duo) := ℓ⁻¹ • base c + x

def span (ℓ : K) (c : Chord) : K := 2 * K.sqrt c.ff / ℓ

def polar (ℓ : K) (c : Chord) (θ φ : K) : Y :=
  arr2 (span ℓ c * tanHalf θ * K.cos φ) (span ℓ c * tanHalf θ * K.sin φ)

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

structure Polar (ℓ s : K) (c : Chord) (v : Y) (θ φ : K) : Prop where
  a : latch ℓ c v = K.cos (θ/2)
  b : spring ℓ c v = mixB θ φ
  iris : χ ℓ s c v = stop s θ

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem ell : ℓ ≠ 0 := g.pitch.pos.ne'

theorem span_eq : span ℓ c = 2 * C c.x.p * C c.y.p / ℓ := by
  simp [span,C,Chord.ff,K.sqrt_mul g.x.mild.freq.pos.le, mul_assoc]

theorem span_pos : 0 < span ℓ c :=
  g.span_eq ▸ div_pos (mul_pos (mul_pos zero_lt_two (C_pos g.x.mild))
    (C_pos g.y.mild)) g.pitch.pos

theorem polar_coax (θ φ : K) :
    coax c (polar ℓ c θ φ) = (tanHalf θ / ℓ) • KC.phase φ := by
  have := C_pos g.x.mild
  have := C_pos g.y.mild
  ext <;> simp [coax,polar,g.span_eq,μ] <;> field_simp

theorem polar_ok {θ} (h : θ ∈ Icc 0 half) (φ : K) :
    Polar ℓ s c (polar ℓ c θ φ) θ φ := by
  have p := cosHalf h
  have ne := g.ell
  have e : N c (polar ℓ c θ φ) = (tanHalf θ / ℓ)^2 := by
    simp [N,g.polar_coax,norm_smul]
  have d : latch ℓ c (polar ℓ c θ φ) = K.cos (θ/2) := by
    have q : 1+ℓ^2 * N c (polar ℓ c θ φ) = (K.cos (θ/2))⁻¹ ^2 := by
      rw [e,tanHalf]
      field_simp
      linarith [K.sin_sq_add_cos_sq (θ/2)]
    rw [latch,stepD,q,K.sqrt_sq (by positivity),inv_inv]
  refine ⟨d, ?_, ?_⟩
  · rw [spring,d,g.polar_coax,smul_smul,tanHalf,mixB]
    congr 1
    field_simp
  · rw [χ,e,stop,iris]
    congr 2
    field_simp

variable {v : Y} {θ φ : K}
theorem seat_eq (x : Duo) : seat ℓ c x = ℓ⁻¹ • bed ℓ c x := by
  rw [seat,bed,smul_add,inv_smul_smul₀ g.ell]

theorem seat_pos (p : Polar ℓ s c v θ φ) (x : Duo) :
    mixPt θ φ (seat ℓ c x) = seat ℓ c (throughPos ℓ c v x) := by
  rw [mix_pos,g.seat_eq,g.seat_eq,pivot,← p.a,← p.b,spring,sk_mul,T,map_smul]
  module

end Dock

def song (ℓ : K) (d : Dyad) (y : Sp) :=
  -(d.p.L.τ*d.p.f/ℓ^2 + pairZ d.p.ζ y / ℓ)

def scale (ℓ : K) := 2*K.pi/ℓ^2

def bare (ℓ : K) (d : Dyad) (y : Sp) :=
  scale ℓ • (KC.phase (song ℓ d y) * ketRay ℓ d (ℓ⁻¹ • d.p.Z + y))

def chorus (ℓ : K) (c : Chord) (x : Duo) :=
  KC.phase (song ℓ c.x x.1 + song ℓ c.y x.2)

def braSeat (ℓ : K) (c : Chord) (z : Duo) :=
  lid ℓ c.x 0 z.1 * lid ℓ c.y 0 z.2

def ketSeat (ℓ : K) (c : Chord) (z : Duo) :=
  ketRay ℓ c.x z.1 * ketRay ℓ c.y z.2

theorem back_eq (x : Duo) :
    back ℓ c.x x.1 * back ℓ c.y x.2 =
      scale ℓ^2 • (chorus ℓ c x * braSeat ℓ c (seat ℓ c x)) := by
  rw [back,back,Post.blowup,Post.blowup,smul_mul_smul_comm,mul_mul_mul_comm
      (KC.phase _), chorus, KC.phase_add, pow_two (scale _)]
  rfl

theorem bare_eq (x : Duo) :
    bare ℓ c.x x.1 * bare ℓ c.y x.2 =
      scale ℓ^2 • (chorus ℓ c x * ketSeat ℓ c (seat ℓ c x)) := by
  rw [bare,bare,smul_mul_smul_comm,mul_mul_mul_comm
      (KC.phase _), chorus, KC.phase_add, pow_two (scale _)]
  rfl

def fanfare (ℓ : K) (c : Chord) (v : Y) := KC.phase (c.sep/ℓ * v 0)

theorem tone (x : Duo) :
    chorus ℓ c x = KC.phase ((song ℓ c.x 0+song ℓ c.y 0) - pairZ (mom c) x/ℓ) := by
  rw [chorus]
  congr 1
  simp only [song,pairZ_zero_right,mom,pairZ_prod]
  ring

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

variable {v : Y} {θ φ : K}

theorem tone_cancel (x : Duo) :
    fanfare ℓ c v * twine ℓ c v x * chorus ℓ c (throughPos ℓ c v x) *
      conj (chorus ℓ c x) = 1 := by
  rw [tone,tone,fanfare,twine,KC.conj_phase, ← KC.phase_add, ← KC.phase_add,
    ← KC.phase_add, ← KC.phase_zero]
  congr 1
  rw [throughPos,cross,pairZ_add_right,pairZ_add_right,pairZ_smul_right,g.action]
  have := g.ell
  field_simp
  ring

theorem unskirt {d : Dyad} (h : d.Good m n) {y : Sp} (hy : Price (-10000*n) y) :
    front n ℓ d y = bare ℓ d y := by
  let b := 10000*n
  have hp : WarpPitch r b ℓ :=
    ⟨g.warp.toPitch.move (by unfold b; rlinear [g.nn])
      (by unfold b; rlinear [g.facts,g.room]), by unfold b; rlinear [g.facts,g.room]⟩
  have k := (law hp).near_eye (h.mild.mono (by unfold b; rlinear [g.facts,g.room]))
    (z:=ℓ⁻¹ • d.p.Z+y) (by simpa [b] using hy)
  rw [front, blowup, shot, Pi.mul_apply, Post.shutter, sub_zero, skirt, selvage_eq
      ((k.div g.pitch.price.low).high (by unfold extra b; rlinear [g.nm,g.pitch.apart])),
      one_mul]
  rfl

theorem undress {v} (hv : Price (-2*n) v) (x : Duo) :
    fiber n ℓ c v x =
      let z := throughPos ℓ c v x
      spinWt ℓ c v * KC.ofK (weight (bed ℓ c x)) * twine ℓ c v x *
        (bare ℓ c.x z.1 * bare ℓ c.y z.2) *
        conj (back ℓ c.x x.1 * back ℓ c.y x.2) := by
  simp only [fiber]
  by_cases e : back ℓ c.x x.1 * back ℓ c.y x.2 = 0
  · simp [e]
  have h := ((g.stay hv).posB (x:=x) ⟨g.back_support g.x (left_ne_zero_of_mul e),
      g.back_support g.y (right_ne_zero_of_mul e)⟩).center
  rw [g.unskirt g.x h.1,g.unskirt g.y h.2]

theorem lid_pos (p : Polar ℓ s c v θ φ) (hv : Price (-2*n) v) (x : Duo) :
    charge ℓ ^ 4 • tiltFn ℓ c θ φ (seat ℓ c x) =
      fanfare ℓ c v * fiber n ℓ c v x := by
  have t : tiltFn ℓ c θ φ (seat ℓ c x) =
      spinWt ℓ c v * (weight (seat ℓ c x) •
        (conj (braSeat ℓ c (seat ℓ c x)) *
          ketSeat ℓ c (seat ℓ c (throughPos ℓ c v x)))) := by
    rw [tilt_eq,test,g.seat_pos p,spinWt,p.a,p.b]; rfl
  have w : (charge ℓ)^4 * weight (seat ℓ c x) = (scale ℓ)^4 * weight (bed ℓ c x) := by
    rw [g.seat_eq,weight_smul,← mul_assoc,← mul_pow]
    have j : charge ℓ * ℓ⁻¹ = scale ℓ := by rw [charge,scale]; ring
    rw [j]
  rw [t, mul_smul_comm, smul_smul, w, g.undress hv]
  conv_rhs => dsimp only
  rw [bare_eq,back_eq]
  conv_lhs => rw [← one_mul (_ • _), ← g.tone_cancel (v:=v) x]
  simp only [KC.smul_def, KC.ofK_mul, KC.ofK_pow, map_mul, map_pow, KC.conj_ofK]
  ring

theorem M_tilt (p : Polar ℓ s c v θ φ) :
    stop s θ • tilt ℓ c θ φ = fanfare ℓ c v * M n ℓ s c v := by
  rw [M,← p.iris,mul_smul_comm]
  by_cases h : χ ℓ s c v = 0
  · simp [h]
  congr 1
  rw [tilt,← volumeZ_translate (ℓ⁻¹ • base c) (g.tiltFn_int θ φ),
    ← integralZ_smul,← integralZ_const_mul_c]
  apply integralZ_congr
  intro x _
  dsimp only
  rw [add_comm]
  exact g.lid_pos p (g.cutoff h) x

theorem mass : M n ℓ s c 0 = c.detMass ℓ := by
  have p : Polar ℓ s c 0 0 0 := by
    convert g.polar_ok (θ:=0) ⟨le_rfl,half_mem.1⟩ 0
    ext i; fin_cases i <;> simp [polar,tanHalf]
  have q := g.M_tilt p
  rw [g.tilt_zero,← p.iris, g.hit .zero] at q
  simpa [fanfare] using q.symm

theorem at_θ (h : θ ∈ Icc 0 half) :
    priceAt ℓ s c θ = (K.sin θ)⁻¹ •
      ((∫ᶻ φ, fanfare ℓ c (polar ℓ c θ φ) * M n ℓ s c (polar ℓ c θ φ) ∂circleZ) -
        fanfare ℓ c 0 * M n ℓ s c 0) := by
  rw [priceAt,g.tilt_avg,g.mass,
    show fanfare ℓ c 0 = 1 by simp [fanfare],one_mul,← integralZ_smul]
  rw [integralZ_congr (fun φ _ => g.M_tilt (g.polar_ok h φ))]

end Dock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle
