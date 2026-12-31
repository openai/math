module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutVine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIWash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.Console

/-!
# Wash theorem

An exact through-ruling scalar transport property on raw waves.
Parts: the transportation mechanism; preservation and assembly.
-/

/-!
# I. Scalar transport for raw waves

First steps of transporting in position coordinates. ADS dann.

On a fixed color and fixed knot pattern (transportation parameters:
`Ferry`), take samples on chord rulings with the clocks tilted. The tilt
is supported on hard clocks of that color (not the mask); on a mode of
the sector, it produces exactly the change of song carrier.

* `haul`: sample using fixed unit integrals and affine motion to the
  hinge endpoint. `payload`: accrue samples using this, with child flare
  and root cut. `sail`: chart partition of unity back to positions.
* `sail_eq`: the exact sample formula through an attached chart root.
  Tilt invariance under deck duplication.
* `through`: slope formula through *any* lit chart point.
* Lifts and commutation with mode-taking in clocks and parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

section
variable [Zoom]

namespace Yard

/-- Transportation parameters: color, knots of the sector, and operation. -/
structure Ferry (m : Menu) where
  h : Hue m
  knots : Knots m K
  o : Axis.Use

namespace Ferry
variable (r : Ferry m)

/-- At fixed knots, the singular representative phase becomes linear. -/
def voice (b : Roll m K) (u : Roll.Packet K) : Hard m K →ₗ[K] K where
  toFun d := ∑ p, ∑ i ∈ vertexSet p,
    b.pen r.h p i ((r.knots p).fill (d.knot p) i) ((r.knots p).fill (d.tick p) i) u
  map_add' d e := by
    simp only [Hard.knot, Hard.tick, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Label.fill_add, Roll.pen_add, Finset.sum_add_distrib]
  map_smul' t d := by
    simp [Hard.knot, Hard.tick, Label.fill_smul, Roll.pen_mul, Finset.mul_sum]

theorem voice_song (b : Roll m K) {d : Hard m K} (k : d.knot = r.knots) (a) :
    r.voice b (b.packet r.h a) d = b.song r.h d a := by
  simp [voice, Roll.song, Roll.vertex, k]

/-- Take an increment on the ruling: only W matters. -/
theorem voice_step (b : Roll m K) (d : Hard m K) (z l w u) :
    r.voice b (z, l, w) d - r.voice b (z, l, u) d = r.voice b (z, 0, w - u) d := by
  simp only [voice, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  let L := penLinear b r.h z p i ((r.knots p).fill (d.knot p) i) ((r.knots p).fill (d.tick p) i)
  change L (l, w) - L (l, u) = L (0, w - u)
  rw [← map_sub, Prod.mk_sub_mk, sub_self]

def hard : (Pin m → K) →ₗ[K] Hard m K where
  toFun p := (Head.Row.read p).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hard_mask : hard (m := m) (Pi.single .mask 1) = 0 := by
  apply Prod.ext <;> funext p i
  · exact Pi.single_eq_of_ne (show Pin.knot p i ≠ .mask from nofun) _
  · exact Pi.single_eq_of_ne (show Pin.tick p i ≠ .mask from nofun) _

variable [E.Size]

/-- Tilt matches the song differences by transposition. -/
def tilt (b : Roll m K) (a d : Coord K) : Mode m K :=
  embed r.h fun i =>
    let j := hard (Pi.single i 1)
    (r.voice b (b.packet r.h a) j - r.voice b (b.packet r.h d) j) / (2 * K.pi)

theorem dot (b : Roll m K) (a d) (k : Mode m K)
    (kn : ((score k).hard r.h).knot = r.knots) :
    k ⬝ᵥ r.tilt b a d = (b.song r.h ((score k).hard r.h) a -
      b.song r.h ((score k).hard r.h) d) / (2 * K.pi) := by
  rw [tilt, dot_embed, ← r.voice_song _ kn, ← r.voice_song _ kn]
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
  have s : ∑ i, k (clock r.h i) • Pi.single i (1 : K) = fun i => k (clock r.h i) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, s]
  rfl

theorem tilt_law (s : Skin m) : s.Tilt r.h r.knots (r.tilt s.b) where
  hard _ _ := ⟨_, by simp [hard_mask], rfl⟩
  dot := r.dot _

theorem tilt_mask (b : Roll m K) (a d) :
    r.tilt b a d (clock r.h .mask) = 0 := by simp [tilt, embed_clock, hard_mask]

theorem tilt_step (b : Roll m K) (a : Coord K) (t) :
    r.tilt b a (a.1, t) = embed r.h fun i =>
      r.voice b ((b.spindle r.h).center a.1, 0,
        (b.wing r.h).w 0 a - (b.wing r.h).w 0 (a.1, t)) (hard (Pi.single i 1)) / (2 * K.pi) := by
  simp only [tilt, Roll.packet, voice_step]

variable {ρ : Type} {y : Yard m ρ}

variable [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] (hy : y.Proper)
include hy

theorem lifts_tilt : Lifts (fun z : Coord K × Coord K => r.tilt y.b z.1 z.2) := by
  have pen (p i k t) : Lifts (fun a => y.b.pen r.h p i k t (y.b.packet r.h a)) :=
    LiftsOn.comp ⟨_, hy.copy.pen _ _ _ (.rep k) (.rep t)⟩
      (hy.copy.packet r.h).lifts (Set.mapsTo_univ _ _)
  have v (d) : Lifts (fun a => r.voice y.b (y.b.packet r.h a) d) :=
    LiftsOn.sum (fun _ _ => LiftsOn.sum fun _ _ => pen ..)
  refine .pi fun i => ?_
  obtain ⟨⟨h, i⟩ | j, rfl⟩ := (dial m).surjective i
  · change Lifts (fun z : Coord K × Coord K => r.tilt y.b z.1 z.2 (clock h i))
    by_cases u : h = r.h
    · simp only [u, tilt, embed_clock, div_eq_mul_inv]
      exact (((v _).comp LiftsOn.id.fst (Set.mapsTo_univ _ _)).sub
        ((v _).comp LiftsOn.id.snd (Set.mapsTo_univ _ _))).mul (.const _)
    simp only [tilt, embed_ne _ u]
    exact .const _
  simp only [tilt, embed_extra]
  exact .const _

end Ferry

/-! ## Sampling from the hinge

A pair of unit-interval samples, on the way to right/left hinge
edges. Use these for ruling transport instead of integrating between
the ends of the slope domain. The Stream Channel law identifies this
with the standard formula.
-/

namespace Ferry
open ChirpPair (Side)

variable (r : Ferry m) (s : Skin m)

abbrev wing := s.b.wing r.h

def fare (side : Side) (a : Coord K) : K :=
  let w := r.wing s
  match side with
  | .minus => w.belowFactor a.1 r.o a.2
  | .plus => w.aboveFactor a.1 r.o a.2

def edge : Side → K
  | .minus => -s.edge r.h
  | .plus => s.edge r.h

abbrev child (a : Coord K) (side : Side) (u : K) := reach (r.edge s side) u a

def weight (a : Coord K) (side : Side) (u : K) : KC :=
  (↑(r.edge s side - a.2) : KC) * (r.fare s side (r.child s a side u) : KC)

/-- Difference of unit integrals, right and left samples. -/
def run (f : Side → K → KC) := integralZ unitZ (f .plus) - integralZ unitZ (f .minus)

def haul (a : Coord K) (f : Coord K → KC) : KC :=
  run fun i u => r.weight s a i u * f (r.child s a i u)

variable [IntegrationTheory]

/-- The sampler agrees with ring. -/
theorem haul_ring [Axis.RingTheory] (a : Coord K)
    (c : (s.perch r.h).Beam a.1) {f : Coord K → KC}
    (lf : Lifts (fun t => f (a.1, t))) :
    r.haul s a f = (r.wing s).ring a.1 r.o (fun t => f (a.1, t)) a.2 := by
  let w := r.wing s
  let R : Axis.Rail :=
    ⟨a.2, 0, r.edge s .minus, r.edge s .plus, w.latch a.1, Set.univ⟩
  let V : K → SW.Lane KC := fun t _ => f (a.1, t)
  have d : w.Channel a.1 := c.channel
  have l : w.Lined a.1 R := ⟨rfl, c.left, c.right⟩
  obtain ⟨C, T⟩ := d.carry_rail l (v := V) (.pi fun _ => lf) a.2
  let b (i) (t) := r.fare s i (a.1, t) • f (a.1, t)
  have lb (i) : Lifts (b i) := by
    apply LiftsOn.smul _ lf
    cases i <;> simp only [fare, Wing.aboveFactor, Wing.belowFactor] <;> cases r.o
    · exact d.tick
    · exact d.lifts.sub (.const _)
    · exact d.tick
    · exact d.lifts
  have val (i) : (∫ᶻ u, r.weight s a i u * f (r.child s a i u) ∂unitZ) =
      integralZ (boxZ a.2 (r.edge s i)) (b i) := by
    rw [boxZ_eq_unitZ ((lb i).mono (Set.subset_univ _)), ← integralZ_smul, Cart.content_k]
    apply congrArg
    funext u
    dsimp only [b]
    rw [show (a.1, Cart.boxMap a.2 (r.edge s i) u) = r.child s a i u from
        congrArg (Prod.mk a.1) (congrArg (a.2 + ·) (mul_comm _ u)),
      KC.smul_def, KC.smul_def, ← mul_assoc]
    rfl
  rw [haul, run, val, val, sub_eq_add_neg, add_comm,
    ← boxZ_symm_k ((lb .minus).mono (Set.subset_univ _))]
  cases o : r.o
  · refine Eq.trans ?_ (congrFun C.symm 0)
    have same (i) : b i = fun t => R.slope t • f (a.1, t) := by
      cases i <;> simp only [b, fare, o] <;> rfl
    rw [← show b .minus = b .plus by rw [same, same],
      boxZ_add_k ((lb .minus).mono (Set.subset_univ _)), Axis.Rail.average,
      l.left, l.right, sub_self, zero_smul, zero_smul, zero_add, zero_add, integralZ_apply, same]
    rfl
  · refine Eq.trans ?_ (congrFun T.symm 0)
    rw [boxZ_symm_k ((lb .plus).mono (Set.subset_univ _)), ← integralZ_neg,
      Axis.Rail.take, Pi.add_apply, integralZ_apply, integralZ_apply]
    simp only [b, fare, o, Wing.aboveFactor, ← neg_smul, neg_sub]
    rfl

section
omit [Request] [Design] [Forecast] [IntegrationTheory]

variable {f g : Side → K → KC}

theorem run_congr (h : ∀ i, Set.EqOn (f i) (g i) (Set.Icc 0 1)) : run f = run g := by
  rw [← unitZ_set_k] at h
  exact congrArg₂ _ (integralZ_congr (h _)) (integralZ_congr (h _))

theorem run_zero (h : ∀ i, ∀ u ∈ Set.Icc 0 1, f i u = 0) : run f = 0 := by
  rw [run_congr (g := fun _ _ => 0) (fun i u hu => h i u hu)]
  exact sub_self _

theorem run_mul (c : KC) (f) : c * run f = run (fun i u => c * f i u) := by
  rw [run, mul_sub]
  exact congrArg₂ (· - ·) (map_integralZ _ _ (LinearMap.mulLeft K c))
    (map_integralZ _ _ (LinearMap.mulLeft K c))

end
section
omit [Request] [Design] [Forecast]

theorem arc_run {f : K → Side → K → KC}
    (l : ∀ t ∈ delta, ∀ i, Lifts (f t i))
    (h : ∀ i, ∀ u ∈ Set.Icc 0 1, Arc (fun t => f t i u)) :
    Arc (fun t => run (f t)) := by
  rw [← unitZ_set_k] at h
  have v (i) := arc_integralZ_finite (h i) (fun t ht => (l t ht i).mono (Set.subset_univ _))
  exact (v _).sub (v _)

theorem lifts_run {X R : Type} [Reps X R] {f : X → Side → K → KC}
    (l : ∀ i, Lifts (fun z : X × K => f z.1 i z.2)) :
    Lifts (fun x => run (f x)) := by
  have v (i) : Lifts (fun x => integralZ unitZ (f x i)) :=
    liftsOn_boxZ (.const _) (.const _) ((l i).mono (Set.subset_univ _))
  exact (v _).sub (v _)
end

variable [E.Size]

theorem fourier_run [GenericTheory] {f : Mode m K → Side → K → KC}
    (l : ∀ i, Lifts (fun z : Mode m K × K => f z.1 i z.2)) (k) :
    fourierCoeffZ (fun θ => run (f θ)) k =
      run (fun i u => fourierCoeffZ (fun θ => f θ i u) k) := by
  simp only [fourierCoeffZ_apply, smul_eq_mul, run_mul]
  simp only [run, integralZ_sub]
  have p : Lifts (fun z : Mode m K × K => waveZ (-k) z.1) := by
    simp only [waveZ, pairZ_mode, dotProduct]
    zread
  exact congrArg₂ (· - ·)
    (integralZ_swap_finite ((p.mul (l _)).mono (Set.subset_univ _)))
    (integralZ_swap_finite ((p.mul (l _)).mono (Set.subset_univ _)))

end Ferry

/-! ## The transportation formula -/

open ChirpPair (Side)
variable [E.Size] {ρ : Type}

/-- Probe centered already; its clock argument means displacement. -/
abbrev Probe (m : Menu) := Mode m K × K4 → KC

namespace Ferry

variable (r : Ferry m) (y : Yard m ρ)

abbrev chart := y.b.chart r.h

abbrev cut (a : Coord K) : KC := y.kit.cut ((r.chart y).pos a)

def look (f : Probe m) (a d : Coord K) : KC :=
  flare 3 ((r.chart y).light d) *
    f (r.tilt y.b a d, (r.chart y).pos d)

def payload (f : Probe m) (a : Coord K) : KC :=
  r.cut y a * r.haul y.skin a (r.look y f a)

def sail (f : Probe m) : K4 → KC :=
  y.glue r.h (r.payload y f)

def ship (f : Surface m ρ) : Surface m ρ :=
  fun z => r.sail y (fun p => f (z.1 + p.1, z.2.1, p.2)) z.2.2

/-- Single-color support. -/
def Dry (f : Probe m) : Prop :=
  ∀ θ x, f (θ, x) ≠ 0 → x ∈ y.patch r.h

end Ferry

namespace Proper
variable [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] [CameraLaw] [Return] [Lyre.Theory]
variable {y : Yard m ρ} (hy : y.Proper)
include hy
open Ferry

-- Uniform internal context.

set_option linter.unusedSectionVars false

variable {r : Ferry m} {f : Probe m}

omit hy in
private theorem flare_three {u} (g : flare 3 u ≠ 0) : Stave.Bright u := by
  have p : 1 / 16 ≤ u := by
    by_contra! n
    apply g
    rw [flare, K.smoothTransition.zero_of_nonpos (by norm_num; linarith only [n])]
    simp
  exact ⟨1 / 16, by norm_num, by rw [map_div₀, map_one, map_ofNat]; exact p⟩

/-- Through light, nontrivial contributions (even individually)
require an attached parent in the shutter.
The shutter comes via cut; shine comes via child. -/
theorem land (p : r.Dry y f)
    {a} (ha : y.b.Lit r.h a) (c : r.cut y a ≠ 0) {t}
    (n : r.look y f a (a.1, t) ≠ 0) :
    (r.chart y).pos a ∈ y.patch r.h := by
  rw [look, ne_eq, mul_eq_zero, not_or] at n
  have d := p _ _ n.2
  have wa := hy.patch_of_lit d (flare_three n.1) rfl
  have mem := hy.skin.supp _ (hy.stage d.1 ha)
    (fun h => c (by unfold cut; rw [h]; simp))
  exact ⟨d.1, mem, a, ((hy.propels d.1).attach ⟨ha, mem⟩ wa.1.1).1, rfl⟩

theorem payload_support (p : r.Dry y f)
    {a} (ha : y.b.Lit r.h a) (n : r.payload y f a ≠ 0) :
    (r.chart y).pos a ∈ y.patch r.h := by
  rw [payload, ne_eq, mul_eq_zero, not_or] at n
  by_contra k
  exact n.2 (run_zero fun _ _ _ => mul_eq_zero_of_right _
    (by_contra fun b => k (hy.land p ha n.1 b)))

/-- Reach from an attached parent. -/
theorem arrive (r : Ferry m) {x a} (hx : x ∈ y.patch r.h) (ha : y.Witness r.h x a)
    (i : Side) {u} (hu : u ∈ Set.Icc 0 1) :
    let d := r.child y.skin a i u
    d ∈ (y.skin.perch r.h).tent := by
  rw [← ha.2] at hx
  have p := hy.propels hx.1
  refine p.span ⟨ha.1, hx.2.1⟩ ?_
  have seg (e) : a.2 + u * (e - a.2) ∈ Set.uIcc e a.2 := by
    rw [Set.mem_uIcc]
    rcases le_total e a.2 with h|h
    · left
      have d := sub_nonpos.mpr h
      constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos hu.1 d,
        mul_le_mul_of_nonpos_right hu.2 d]
    · right
      have d := sub_nonneg.mpr h
      constructor <;> linarith only [mul_nonneg hu.1 d,
        mul_le_mul_of_nonneg_right hu.2 d]
  cases i
  · exact Or.inr (seg _)
  · exact Or.inl (seg _)

theorem unflare {a d} (hd : Attached (y.b.wing r.h) d) :
    r.look y f a d = f (r.tilt y.b a d, (r.chart y).pos d) := by
  rw [look, (hy.coast _).light hd, flare, K.smoothTransition.one_of_one_le (by norm_num),
    KC.ofK_one, one_mul]

theorem payload_duplicate {x a a'} (hx : x ∈ y.patch r.h)
    (ha : y.Witness r.h x a) (ha' : y.Witness r.h x a') :
    r.payload y f a = r.payload y f a' := by
  rw [payload, payload, cut, cut, ha.2, ha'.2]
  refine congrArg₂ (· * ·) rfl (run_congr fun i u hu => ?_)
  have c := (hy.coast r.h).chart
  have s := hy.same ha ha'
  have t := c.deck_snd s
  obtain ⟨_, p⟩ := hy.related ha ha'
  rw [hy.unflare (hy.arrive r hx ha i hu).1, hy.unflare (hy.arrive r hx ha' i hu).1]
  have l := (hy.arrive r hx ha i hu).1
  have b := (hy.arrive r hx ha' i hu).1
  let j := a'.2 + u * (r.edge y.skin i - a'.2)
  dsimp only [weight, child, reach] at l b ⊢
  rw [t] at l ⊢
  have v : (r.chart y).pos (a.1, j) = (r.chart y).pos (a'.1, j) :=
    c.deck_pos s ((hy.coast _).lit l).light_pos
  obtain ⟨_, g⟩ := hy.related ⟨l, v⟩ ⟨b, rfl⟩
  have fe : r.fare y.skin i (a.1, j) = r.fare y.skin i (a'.1, j) := by
    cases i <;> simp only [fare, Wing.belowFactor, Wing.aboveFactor] <;> rw [p.tick, p.latch]
  rw [fe, v, tilt_step, tilt_step, p.center, p.w, g.w]

theorem seamless_payload (p : r.Dry y f) : y.Seamless r.h (r.payload y f) :=
  ⟨hy.payload_support p, hy.payload_duplicate⟩

theorem sail_support (p : r.Dry y f) {x} (n : r.sail y f x ≠ 0) : x ∈ y.patch r.h :=
  (hy.seamless_payload p).active hy n

theorem sail_lit (p : r.Dry y f) {a} (ha : y.b.Lit r.h a) :
    r.sail y f ((r.chart y).pos a) = r.payload y f a :=
  (hy.seamless_payload p).lit hy ha

/-- Sample formula through tent. -/
theorem sail_eq (p : r.Dry y f) {x a} (hx : x ∈ y.patch r.h)
    (ha : y.Witness r.h x a) :
    r.sail y f x =
      run fun i u =>
        let d := r.child y.skin a i u
        r.cut y a * r.weight y.skin a i u * f (r.tilt y.b a d, (r.chart y).pos d) := by
  rw [sail, (hy.seamless_payload p).on hy hx ha, payload, haul, run_mul]
  exact run_congr fun i u hu => by rw [hy.unflare (hy.arrive r hx ha i hu).1, mul_assoc]

variable [ArcTheory] [HullTheory]

omit hy in
private theorem lifts_speed {u : Coord K → K} {c}
    (q : UniformZ c (fun z : (Unit → K) × Coord K => u z.2)) :
    Lifts (fun a : Coord K => difZ (fun t => u (a.1, t)) a.2 1) := by
  let X := (Unit → K) × Coord K
  let h : X → KC := fun z => u z.2
  let v : X := (0, 0, 1)
  have uq : UniformZ c h :=
    ⟨q.lifts.ofK, fun z _ e d => ((q.hol z).arc e d).ofK⟩
  have l := ((Hull.stable_uniform c).normalOn_difZ v (w := c)
    (fun _ => id)).good (f := fun _ : Unit => h) (fun _ => uq) ()
  have pair : Lifts (fun a : Coord K => ((0, a) : X)) := (.pair (.const _) .id)

  refine ((l.comp pair (Set.mapsTo_univ _ _)).re).congr (fun a _ => ?_)
  have d := ((((uq.hol (0, a)).atZ (.disc ..)).hasDifZ v).linear KC.reₗ).difZ
  rw [show (fun x => KC.reₗ (h x)) = (fun x : X => u x.2) from funext fun x =>
    KC.ofK_re _] at d
  refine d.symm.trans ?_
  rw [← difZ_line, ← difZ_line (x := a.2)]
  change difZ (fun t : K => u (a.1 + t • 0, a.2 + t • 1)) _ _ = _
  simp

theorem lifts_fare (r : Ferry m) (i) : Lifts (r.fare y.skin i) := by
  let w := r.wing y.skin
  obtain ⟨g, _, q, _⟩ := (hy.coast r.h).equipped
  have tick : Lifts (fun a : Coord K => w.tick a.1 a.2) := lifts_speed q.hinge
  let X := (Unit → K) × Coord K
  have pair : Lifts (fun a : Coord K => ((0, a) : X)) := (.pair (.const _) .id)
  have h' : Lifts w.hinge := q.hinge.lifts.comp pair (Set.mapsTo_univ _ _)
  change Lifts (fun a => r.fare y.skin i a)
  cases i <;> simp only [fare, Wing.belowFactor, Wing.aboveFactor] <;> cases r.o
  · exact tick
  · exact h'.sub (.const _)
  · exact tick
  · exact h'

theorem lifts_weight (r : Ferry m) (i) :
    Lifts (fun z : Coord K × K => r.weight y.skin z.1 i z.2) := by
  unfold weight child reach
  zread [hy.lifts_fare r i]

theorem lifts_look (r : Ferry m) {f : Probe m} (l : Lifts f) (a) :
    Lifts (r.look y f a) := by
  unfold look flare
  have c := (hy.copy.wing r.h).chart
  zread [l, c.light, c.pos, r.lifts_tilt hy]

theorem lifts_sail [IntegrationTheory] (r : Ferry m) {X R : Type} [Reps X R] {f : X → Probe m}
    (l : Lifts (fun z : X × (Mode m K × K4) => f z.1 z.2))
    {x : X → K4} (lx : Lifts x) :
    Lifts (fun t => r.sail y (f t) (x t)) := by
  have c := (hy.copy.wing r.h).chart
  have v : Lifts (fun z : X × Coord K => r.payload y (f z.1) z.2) := by
    unfold payload cut haul
    refine .mul ?_ (lifts_run fun i => ?_)
    · zread [c.pos, hy.skin.lifts]
    have t : Lifts (fun z : (X × Coord K) × K => z) := .id
    have a := t.fst.snd
    have d := a.fst.pair (a.snd.add (t.snd.mul ((LiftsOn.const (r.edge y.skin i)).sub a.snd)))
    have g : Lifts (fun b => flare 3 ((r.chart y).light b)) := by unfold flare; zread [c.light]
    exact ((hy.lifts_weight r i).comp (a.pair t.snd) (Set.mapsTo_univ _ _)).mul
      ((g.comp d (Set.mapsTo_univ _ _)).mul (l.comp
        (t.fst.fst.pair (((r.lifts_tilt hy).comp (a.pair d) (Set.mapsTo_univ _ _)).pair
          (c.pos.lifts.comp d (Set.mapsTo_univ _ _)))) (Set.mapsTo_univ _ _)))
  unfold sail glue
  dsimp only
  refine .smul ?_ (.sum fun i _ => ?_)
  · unfold flare
    zread [c.pad, lx]
  exact ((c.share i).lifts.comp lx (Set.mapsTo_univ _ _)).ofK.smul
    (v.comp (LiftsOn.id.pair ((c.back i).lifts.comp lx (Set.mapsTo_univ _ _))) (Set.mapsTo_univ _ _))

variable [IntegrationTheory]

theorem lifts_step (r : Ferry m) {f : Probe m} (l : Lifts f) (a i) :
    Lifts (fun u =>
      let d := r.child y.skin a i u
      r.cut y a * r.weight y.skin a i u * f (r.tilt y.b a d, (r.chart y).pos d)) := by
  unfold child reach
  zread [l, (hy.copy.wing r.h).chart.pos, r.lifts_tilt hy, hy.lifts_weight r i]

/-- Strong fixed-position arc preservation. -/
theorem arc_sail (r : Ferry m) (x) {f : K → Probe m}
    (p : ∀ t ∈ delta, r.Dry y (f t))
    (l : ∀ t ∈ delta, Lifts (f t))
    (h : ∀ z, Arc (fun t => f t z)) :
    Arc (fun t => r.sail y (f t) x) := by
  by_cases hx : x ∈ y.patch r.h
  swap
  · exact (Arc.const 0).congr fun t ht =>
      Eq.symm (by_contra fun n => hx (hy.sail_support (p t ht) n))
  obtain ⟨a, ha⟩ := hx.2.2
  refine (arc_run (fun t ht => hy.lifts_step r (l t ht) a)
    (fun i u _ => ?_)).congr (fun t ht => (hy.sail_eq (p t ht) hx ha).symm)
  exact (Arc.const _).mul (h _)

/-! ## Through slope -/

omit hy in
private theorem box_right (x) {g : K → KC} (l : Lifts g) :
    integralZ (boxZ x (x + 3)) g =
      ∫ᶻ t in 0..3, g (x + Side.plus.sign * t) := by
  simp only [ChirpPair.Side.sign, one_mul, add_comm x]
  rw [boxZ_translate (l.mono (Set.subset_univ _)), zero_add]

omit hy in
private theorem box_left (x) {g : K → KC} (l : Lifts g) :
    integralZ (boxZ (x - 3) x) g =
      ∫ᶻ t in 0..3, g (x + Side.minus.sign * t) := by
  simp only [ChirpPair.Side.sign, neg_one_mul, ← sub_eq_add_neg]
  have l' : Lifts (fun t => g (x - t)) := by zread [l]
  rw [boxZ_symm_k (l.mono (Set.subset_univ _)),
    boxZ_eq_unitZ (l.mono (Set.subset_univ _)), boxZ_eq_unitZ (l'.mono (Set.subset_univ _)),
    Cart.content_k, Cart.content_k, show x - 3 - x = -3 by ring, sub_zero, neg_smul, neg_neg]
  congr 2
  funext t
  congr 1
  change x + (x - 3 - x) * t = x - (0 + (3 - 0) * t)
  ring

theorem bent (r : Ferry m) (l) : (r.wing y.skin).Bent l := by
  obtain ⟨g, _, q, _⟩ := (hy.coast r.h).equipped
  have e := q.warp.legal 0
  refine ⟨?_, e.aff_slope _, g.b, ?_, ?_⟩
  · intro x z h
    apply (e.strictMono_slope l).le_iff_le.mp
    rwa [e.slope_aff, e.slope_aff]
  · exact q.warp.aff.lifts.comp (.pair (.const 0) (.pair (.const _) .id)) (Set.mapsTo_univ _ _)
  · intro x z p h
    exact (q.warp.aff.hol (0, l, x)).arc ((Arc.const 0).pair ((Arc.const _).pair p))
      (fun _ ht => High.pair mem_disc_self (High.pair mem_disc_self (h ht)))

variable [Axis.RingTheory]

theorem through_bent (p : r.Dry y f) (l : Lifts f) {a} (ha : y.b.Lit r.h a) :
    let w := r.wing y.skin
    r.sail y f ((r.chart y).pos a) = r.cut y a *
      w.bentRing a.1 r.o (fun t => r.look y f a (a.1, t)) (w.warp.slope a) := by
  intro w
  rw [hy.sail_lit p ha]
  by_cases hx : (r.chart y).pos a ∈ y.patch r.h
  · obtain ⟨_, ap, _⟩ := (hy.coast r.h).equipped
    have b := (hy.propels hx.1).beam (hy.patch_of_lit hx ha rfl).1.shine_pos
    have t : Lifts _ := (hy.lifts_look r l a).comp (.pair (.const a.1) .id) (Set.mapsTo_univ _ _)
    rw [payload, haul_ring _ _ _ b t]
    exact congrArg₂ _ rfl (b.channel.ring_bent (hy.bent r _) (ap.slope ha) t (fun _ _ => rfl) _)
  rw [not_ne_iff.mp (mt (hy.payload_support p ha) hx)]
  by_cases c : r.cut y a = 0
  · rw [c, zero_mul]
  have z (t) : r.look y f a (a.1, t) = 0 := by_contra fun n => hx (hy.land p ha c n)
  simp [Wing.bentRing, Wing.bySlope, z]

theorem through (p : r.Dry y f) (l : Lifts f) {a} (ha : y.b.Lit r.h a) :
    let w := r.wing y.skin
    let J := fun i =>
      ∫ᶻ t in 0..3,
        let d := w.warp.unbend (a.1, w.warp.slope a + i.sign * t)
        (y.skin.factor r.h r.o i d : KC) * r.look y f a d
    r.sail y f ((r.chart y).pos a) = r.cut y a * (J .minus + J .plus) := by
  intro w J
  rw [hy.through_bent p l ha]
  obtain ⟨_, _, q, _⟩ := (hy.coast r.h).equipped
  let d (t) := w.warp.unbend (a.1, t)
  let V (i) (t) := (difZ (fun s => w.warp.aff (a.1, s)) t 1 * r.fare y.skin i (d t)) •
    r.look y f a (d t)
  have val (i t) : (y.skin.factor r.h r.o i (d t) : KC) * r.look y f a (d t) = V i t := by
    have b : w.warp.bend (d t) = (a.1, t) := Prod.ext rfl ((q.warp.legal 0).slope_aff _ _)
    have e : w.warp.stretch (w.warp.bend (d t)) = difZ (fun s => w.warp.aff (a.1, s)) t 1 := by
      rw [b, Warp.stretch, ← difZ_line, ← difZ_line (x := t)]
      change difZ (fun u : K => w.warp.aff (a.1 + u • 0, t + u • 1)) _ _ = _
      simp
    unfold V
    rw [← e, KC.smul_def]
    cases i <;> rfl
  have lifts (i) : Lifts (V i) := by
    have t : Lifts (fun u : K => (a.1, u)) := .pair (.const _) .id
    have ld : Lifts d := .pair (.const _) (q.warp.aff.lifts.comp
      (.pair (.const 0) t) (Set.mapsTo_univ _ _))
    exact (((lifts_speed q.warp.aff).comp t (Set.mapsTo_univ _ _)).mul
      ((hy.lifts_fare r i).comp ld (Set.mapsTo_univ _ _))).smul
        ((hy.lifts_look r l a).comp ld (Set.mapsTo_univ _ _))
  have eq (i) : J i = ∫ᶻ t in 0..3, V i (w.warp.slope a + i.sign * t) :=
    integralZ_congr fun _ _ => val _ _
  rw [eq, eq, ← box_left _ (lifts _), ← box_right _ (lifts _)]
  rfl

/-- Commutation with Fourier analysis in a parameter. -/
theorem sail_fourier [GenericTheory]
    {F : Mode m K → Probe m} (p : ∀ θ, r.Dry y (F θ))
    (l : Lifts (fun z : Mode m K × (Mode m K × K4) => F z.1 z.2)) (k x) :
    fourierCoeffZ (fun θ => r.sail y (F θ) x) k =
      r.sail y (fun z => fourierCoeffZ (fun θ => F θ z) k) x := by
  have p' : r.Dry y (fun z => fourierCoeffZ (fun θ => F θ z) k) := by
    intro g u n
    by_contra hu
    apply n
    have v (θ) : F θ (g, u) = 0 := by_contra fun c => hu (p _ _ _ c)
    simp [v, fourierCoeffZ_zero]
  by_cases hx : x ∈ y.patch r.h
  swap
  · have v (θ) : r.sail y (F θ) x = 0 := by_contra fun c => hx (hy.sail_support (p _) c)
    simp only [v, fourierCoeffZ_zero]
    exact Eq.symm (by_contra fun c => hx (hy.sail_support p' c))
  obtain ⟨a, ha⟩ := hx.2.2
  rw [hy.sail_eq p' hx ha]
  simp only [hy.sail_eq (p _) hx ha]
  rw [fourier_run]
  · exact run_congr fun i u _ => fourierCoeffZ_smul _ (fun θ => F θ _) k
  intro i
  unfold child reach
  refine LiftsOn.mul ?_ (l.comp (.pair LiftsOn.id.fst (.pair ?_ ?_)) (Set.mapsTo_univ _ _)) <;>
    zread [hy.lifts_weight r i, r.lifts_tilt hy, (hy.copy.wing r.h).chart.pos]

end Proper
end Yard

end

/-!
# II. Washing preserves the raw profile conditions

ADS dann F.C12, through kernels.
For a fixed knot sector in a single color, apply scalar ruling
transport to a field. See `Ferry` for the formula. We prove the
resulting field has the required behavior.

* Fourier/support: on a mode of that sector it has exactly the
  Carry formula, and there are no other modes.
* Weather: our clock tilt used the song convention, but we need
  weather in the music one. Here we use that payment for the
  phase difference works along all the way to the hinge!
* Full fields: transport preserves joint width at any cost at
  least the raw-width cost of the yard.

Completes `Wash`.
-/

section

-- Uniform internal signatures.

set_option linter.unusedSectionVars false

namespace Yard.Ferry

variable [Zoom] [E.Size] {ρ : Type} [Finite ρ]

section
variable (r : Ferry m) (y : Yard m ρ)

/-- Eligible for this wash. -/
structure Load (f : Surface m ρ) : Prop where
  grows : y.Grows f
  support (θ σ x) : f (θ, σ, x) ≠ 0 → x ∈ y.patch r.h
  tunes {k σ x} : CartInt k → Clock.mode f k (σ, x) ≠ 0 →
    ((score k).hard r.h).knot = r.knots ∧ ∀ h, h ≠ r.h → score k h = 0

end

variable {r : Ferry m} {y : Yard m ρ} {f : Surface m ρ}

/-- Voice probe: single field mode. -/
def mono (f : Surface m ρ) (k : Mode m K) (σ : ρ → K) : Probe m :=
  fun z => waveZ k z.1 * Clock.mode f k (σ, z.2)

namespace Load
variable [Flute] [Pen.Press] [Camera] [Heads] [CameraLaw] [Return] [Lyre.Theory]
  [ArcTheory] [HullTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
  [ClockTheory] [Axis.RingTheory]

variable (hy : y.Proper) (s : r.Load y f)
include hy s

theorem lifts : Lifts (r.ship y f) := by
  unfold ship
  apply hy.lifts_sail <;> zread [s.grows.lifts]

theorem periodic : Clock.Periodic (r.ship y f) := by
  intro x θ i hi
  dsimp only [ship]
  congr 1
  funext p
  rw [add_right_comm]
  exact s.grows.periodic _ _ _ hi

theorem active (θ σ x) (n : r.ship y f (θ, σ, x) ≠ 0) : x ∈ y.patch r.h :=
  hy.sail_support (fun _ _ => s.support _ _ _) n

theorem mode {k} (ik : CartInt k) (σ x) :
    Clock.mode (r.ship y f) k (σ, x) = r.sail y (mono f k σ) x := by
  unfold Clock.mode ship
  dsimp only
  rw [hy.sail_fourier]
  · congr 1
    funext z
    exact fourierCoeffZ_translate (lifts_clock s.grows.lifts _) (s.grows.periodic _) _ ik
  · exact fun _ _ _ => s.support _ _ _
  zread [s.grows.lifts]

theorem dry (k σ) : r.Dry y (mono f k σ) := by
  intro θ x n
  by_contra p
  have g (η) : f (η, σ, x) = 0 := by_contra fun c => p (s.support _ _ _ c)
  exact n (by simp [mono, Clock.mode, g, fourierCoeffZ_zero])

theorem lifts_mono (k σ) : Lifts (mono f k σ) := by
  unfold mono
  simp only [waveZ, pairZ_mode, dotProduct]
  zread [Clock.lifts_mode s.grows.lifts k]

section
variable {k : Mode m K} {σ : ρ → K} {x : K4}
  (ik : CartInt k) (n : Clock.mode (r.ship y f) k (σ, x) ≠ 0)
include ik n

theorem harbor : x ∈ y.patch r.h :=
  hy.sail_support (s.dry hy k σ) (by rwa [← s.mode hy ik])

/-- Witness in input every time a mode contributes to output. -/
theorem witness {a} (ha : y.Witness r.h x a) :
    ∃ t, let d := (a.1, t)
      y.Witness r.h ((r.chart y).pos d) d ∧
      Clock.mode f k (σ, (r.chart y).pos d) ≠ 0 := by
  have p := s.harbor hy ik n
  by_contra! e
  apply n
  rw [s.mode hy ik, hy.sail_eq (s.dry hy k σ) p ha]
  apply run_zero
  intro i u hu
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  exact by_contra fun h => e (r.child y.skin a i u).2 ⟨⟨(hy.arrive r p ha i hu).1, rfl⟩, h⟩

theorem witness_x : ∃ x', Clock.mode f k (σ, x') ≠ 0 := by
  obtain ⟨a, ha⟩ := (s.harbor hy ik n).2.2
  obtain ⟨_, _, h⟩ := s.witness hy ik n ha
  exact ⟨_, h⟩

theorem tuned : ((score k).hard r.h).knot = r.knots ∧
    ∀ h, h ≠ r.h → score k h = 0 := by
  obtain ⟨_, e⟩ := s.witness_x hy ik n
  exact s.tunes ik e

theorem has : y.Has x k := by
  obtain ⟨_, e⟩ := s.witness_x hy ik n
  have t := (s.grows.has k ik _ _ e)
  have hue (h) (a : score k h ≠ 0) : h = r.h := by_contra fun w => a ((s.tunes ik e).2 _ w)
  refine ⟨t.extras, t.knot, t.tick, t.mask, ?_, ?_⟩
  · intro h v
    rw [hue _ v]; exact s.harbor hy ik n
  · intro h w
    obtain rfl := hue h (fun e => w (by rw [Score.hard, e]; rfl))
    intro a ha
    obtain ⟨b, hd, q⟩ := s.witness hy ik n ha
    exact (s.grows.has k ik _ _ q).shiny _ w (a.1, b) hd

end

theorem diced (k θ σ x) :
    slice r.h (r.ship y f) k (θ, σ, x) =
      r.sail y (fun z => slice r.h f k (θ + z.1, σ, z.2)) x := by
  unfold slice ship
  dsimp only
  rw [hy.sail_fourier]
  · simp only [add_right_comm θ (trim r.h _)]
  · exact fun _ _ _ => s.support _ _ _
  zread [s.grows.lifts, lifts_trim r.h]

theorem sat (h) {k} (ik : CartInt k) (θ σ x)
    (n : slice h (r.ship y f) k (θ, σ, x) ≠ 0) (a) (ha : y.Witness h x a) :
    y.Orbit h ((score k).hard h) θ σ a := by
  obtain ⟨j, ij, kj, m⟩ := slice_ne_mode h (lifts_clock (s.lifts hy) _) (s.periodic hy _) ik n
  by_cases e : h ≠ r.h
  · rw [kj, hard_trim, Score.hard, (s.tuned hy ij m).2 h e]
    exact hy.orbit_zero ..
  obtain rfl := not_ne_iff.mp e
  have p := s.harbor hy ij m
  rw [s.diced hy, hy.sail_eq _ p ha] at n
  · by_contra d
    apply n
    refine run_zero fun i u hu => mul_eq_zero_of_right _ (by_contra fun a' => ?_)
    have b := s.grows.sat r.h k ik _ _ _ a' _ ⟨(hy.arrive r p ha i hu).1, rfl⟩
    simp only [Orbit, Pi.add_apply, tilt_mask, add_zero] at b
    exact d b
  intro z x' b
  by_contra g
  have v (t) : f (t, σ, x') = 0 := by_contra fun c => g (s.support _ _ _ c)
  exact b (by simp [slice, v, fourierCoeffZ_zero])

/-! ## Weather and payment -/

section
variable {k : Mode m K} (ik : CartInt k) (live : ∃ z, Clock.mode f k z ≠ 0)
include ik live

theorem match_gear {z a} (g : y.Flight r.h z a) {q} (o : y.Outfit z q)
    {t} (ht : t ∈ delta) :
    waveZ k (-q t) = waveZ k (-y.gear r.h (z t).1 (a t)) := by
  obtain ⟨⟨_, _⟩, n⟩ := live
  obtain ⟨b, h, v⟩ := o.match_shift t ht r.h (g.patch t ht)
  simp only [waveZ, pairZ_mode, KC.wave_eq_wave_iff, dotProduct_neg, neg_sub_neg, ←dotProduct_sub]
  refine Proper.int_sum _ fun i => ?_
  obtain ⟨⟨h', j⟩|e, rfl⟩ := (dial m).surjective i
  · by_cases e : h' = r.h
    · subst h'
      apply (cartInt_k.mp (cartInt_pi.mp ik _)).mul
      change IntK (y.gear r.h (z t).1 (a t) (clock r.h j) - q t (clock r.h j))
      rw [v, gear, embed_clock]
      exact hy.shift_jump (g.witness t ht) h _ _
    have zero := Octave.Console.row_eq_zero.mp ((s.tunes ik n).2 h' e) j
    simp [Octave.pin] at zero
    simp [zero]
  simp [(s.grows.has k ik _ _ n).extras]

/-- Cashing out the tilt in the gear convention. -/
theorem charge (σ) (a : Coord K) (t) :
    let d := (score k).hard r.h
    let j := y.cash r.h d.knot d
    waveZ k (-y.gear r.h σ a) * waveZ k (r.tilt y.b a (a.1, t)) =
      KC.phase (j a) * KC.phase (-j (a.1, t)) * waveZ k (-y.gear r.h σ (a.1, t)) := by
  intro d j
  obtain ⟨⟨_, _⟩, n⟩ := live
  have u := ((hy.score_range s.grows ik n).hard r.h).2
  have song (b) : y.b.song r.h d b = y.b.music r.h d b + j b :=
    hy.well.ink.balanced.song_pay r.h u b
  have p := mul_ne_zero two_ne_zero K.pi_pos.ne'
  have e := (eq_div_iff_mul_eq p).mp (y.music_gear r.h σ a t k)
  rw [dotProduct_sub] at e
  simp only [waveZ, pairZ_mode, KC.wave, dotProduct_neg, ←KC.phase_add]
  rw [r.dot _ _ _ _ (s.tunes ik n).1, mul_div_cancel₀ _ p, song, song]
  congr 1
  linear_combination e

variable [ElemTheory] {z a} (g : y.Mile r.h z a)
include g

theorem step {q} (o : y.Outfit z q) (i) {u} (hu : u ∈ Set.Icc 0 1) :
    Arc (fun t =>
      let c := r.child y.skin (a t) i u
      waveZ k (-q t) *
        (r.cut y (a t) * r.weight y.skin (a t) i u *
          mono f k (z t).1 (r.tilt y.b (a t) c, (r.chart y).pos c))) := by
  let c t := r.child y.skin (a t) i u
  let z' t := ((z t).1, (r.chart y).pos (c t))
  have h : y.Flight r.h z' c := g.taxi _ _ (by cases i <;> simp [edge]) hu
  obtain ⟨q', o'⟩ := hy.outfit h.pose

  have fee : Arc (fun t => r.fare y.skin i (c t)) := by
    cases i <;> simp only [fare, Wing.belowFactor, Wing.aboveFactor] <;> cases r.o
    · exact h.tick
    · exact h.hinge.sub (.const _)
    · exact h.tick
    · exact h.hinge

  have cut : Arc (fun t => r.cut y (a t)) :=
    ((hy.arc_cut g.pose r.h (g.patch _ zero_mem_delta)).congr
      (fun t ht => congrArg _ (g.witness t ht).2.symm)).ofK
  have weight : Arc (fun t => r.weight y.skin (a t) i u) :=
    ((Arc.const _).sub g.arc.snd).ofK.mul fee.ofK
  let d := (score k).hard r.h
  have tight : y.b.Tight r.h d := by
    obtain ⟨⟨_, _⟩, n⟩ := live
    exact ((hy.score_range s.grows ik n).hard r.h).1

  have p := hy.cash_arc g.toFlight tight d.knot
  have p' : Arc (fun t => KC.phase (-y.cash r.h d.knot d (c t))) := by
    simp only [← KC.conj_phase]
    exact (hy.cash_arc h tight d.knot).linear (starLinearEquiv K (A:=KC)).toLinearMap
  refine ((cut.mul weight).mul ((p.mul p').mul (s.grows.mode h.pose o' ik))).congr ?_
  intro t ht
  dsimp only
  rw [s.match_gear hy ik live h o' ht, s.match_gear hy ik live g.toFlight o ht,
    ← mul_assoc (_ * _) (waveZ k _) (Clock.mode _ _ _)]
  have eq := s.charge hy ik live (z t).1 (a t) (c t).2
  erw [← eq, mul_assoc (waveZ k _), mul_left_comm]
  rfl

end

variable [ElemTheory]

/-- Preservation of the raw certificate. -/
theorem transported : r.Load y (r.ship y f) where
  support := s.active hy
  tunes := s.tuned hy
  grows := {
    lifts := s.lifts hy
    periodic := s.periodic hy
    has := fun _ i _ _ n => s.has hy i n
    sat := fun h _ => s.sat hy h
    weather := by
      intro z hz q o
      rw [weather_mode (s.lifts hy) (s.periodic hy)]
      intro k ik
      by_cases n : ∀ t ∈ delta, Clock.mode (r.ship y f) k (z t) = 0
      · exact (Arc.const 0).congr fun t ht => by rw [n t ht, mul_zero]
      push Not at n
      obtain ⟨t, ht, n⟩ := n
      obtain ⟨_, e⟩ := s.witness_x hy ik n
      obtain ⟨a, g⟩ := hy.day.kin hz ht (s.harbor hy ik n)
      refine (arc_run ?_ (fun i u => s.step hy ik ⟨_, e⟩ g o i)).congr ?_
      · intro w hw i
        exact (LiftsOn.const _).mul
          (hy.lifts_step _ (s.lifts_mono hy k (z w).1) (a w) i)
      · intro w hw
        dsimp only
        rw [show z w = ((z w).1, (z w).2) from rfl, s.mode hy ik,
          hy.sail_eq (s.dry hy _ _) (g.patch w hw) (g.witness w hw), run_mul]
  }

theorem carried {k} (hk : y.skin.plan.Has k) (ac : (score k).anchor = r.h)
    (kn : ((score k).hard r.h).knot = r.knots)
    {a} (ha : a ∈ y.skin.patches (score k) (whistle k)) (σ) :
    Clock.mode (r.ship y f) k (σ, y.kit.atCoord k a) =
      y.kit.carry (score k) r.o (fun d => Clock.mode f k (σ, y.kit.atCoord k d)) a := by
  have p := face_patch hk ha.2 (row_nonzero _ (Cipher.anchor_play hk.mem.play))
  have w := ha.1
  simp only [Kit.carry, Kit.atCoord, Kit.wing, ac] at w p ⊢
  let v (d) := mono f k σ (r.tilt y.b a d, (r.chart y).pos d)
  have eq : Clock.mode (r.ship y f) k (σ, (r.chart y).pos a) =
      r.cut y a * r.haul y.skin a v := by
    rw [s.mode hy hk.int, hy.sail_eq (s.dry hy _ _) p ⟨w, rfl⟩, haul, run_mul]
    exact run_congr fun _ _ _ => mul_assoc ..
  have lv : Lifts (fun t => v (a.1, t)) := by
    unfold v
    zread [(hy.copy.wing r.h).chart.pos, r.lifts_tilt hy, s.lifts_mono hy k σ]
  rw [eq, haul_ring _ _ _ ((hy.propels p.1).beam w.shine_pos) lv]
  let e := y.b.sing (score k) true r.h
  let g t := star (e (a.1, t)) * Clock.mode f k (σ, (r.chart y).pos (a.1, t))
  refine congrArg₂ (· * ·) rfl ?_
  have h : (fun t => v (a.1, t)) = e a • g := by
    funext t
    dsimp only [v, g, e, mono, Pi.smul_apply, smul_eq_mul, Roll.sing]
    rw [← mul_assoc, waveZ, pairZ_mode, r.dot _ _ _ _ kn, KC.wave,
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'),
      sub_eq_add_neg, KC.phase_add, ← KC.conj_phase]
    rfl
  rw [h, (Wing.ring_linear ..).map_smul]
  rfl

end Load
end Yard.Ferry

/-! ## Washing full fields -/

namespace Octave.Console
open Yard

variable [Zoom] [E.Size] {α β ρ : Type} {ι : α → Type} [LinearOrder α]

section
variable (c : Console m β ρ) (u : Stop m ι) (l : Sleeve β ι ρ)
  (yards : β → Yard m ρ) (r : Ferry m)

def peer (f : Sheet β ι ρ) (b : β) (θ : Clocks ι) (v : ρ → K) : Probe m :=
  fun z => f b (θ + u.point z.1, v, z.2)

def wash (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b z => r.sail (yards b) (peer u f b z.1 z.2.1) z.2.2

theorem focus_wash (f) (b θ) :
    u.focus (wash u yards r f) b θ = r.ship (yards b) (u.focus f b θ) := by
  funext z
  simp only [Stop.focus, wash, Ferry.ship, u.set_add_right]
  rfl

structure Voyage [Flute] [Finite ρ] (k : Tone m) (f : Sheet β ι ρ) : Prop where
  fits : c.Fits u l yards
  raw : c.VRaw u l r.h f
  sector : Sector u k f
  pure : Pure k
  anchor : (score k).anchor = r.h
  knots : ((score k).hard r.h).knot = r.knots

end

variable [Flute] [Pen.Press] [Camera] [Heads] [CameraLaw] [Return] [Lyre.Theory] [Lawn]
  [ArcTheory] [ElemTheory] [HullTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
  [ClockTheory] [Axis.RingTheory]
variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable {c : Console m β ρ} {u : Stop m ι} {l : Sleeve β ι ρ}
  {yards : β → Yard m ρ}

namespace Voyage

variable {r : Ferry m} {k} {f} (s : c.Voyage u l yards r k f)
include s

theorem dry (b θ v) : r.Dry (yards b) (peer u f b θ v) := by
  intro δ x n
  rw [s.fits.patch]
  exact s.raw.support _ _ n

theorem lifted (b θ v) : Lifts (peer u f b θ v) := by
  unfold peer
  zread [(s.raw.uniform b).lifts, show Lifts u.point from u.liftsOn_point LiftsOn.id]

theorem load (b θ) : r.Load (yards b) (u.focus f b θ) where
  grows := (s.fits.breeze_iff.mp s.raw.mild.breeze).grows _ _
  support _ _ _ n := by rw [s.fits.patch]; exact s.raw.support _ _ n
  tunes := by
    intro j σ x i n
    have ne : u.coeff f j ≠ 0 := fun z => n (congrFun (congrFun z b) (θ, σ, x))
    have like := s.sector.like i ne
    refine ⟨(like.knots _).trans s.knots, fun h t => ?_⟩
    apply ((s.fits.coat s.raw.mild.breeze).active s.sector s.pure.plays _ i ne).muted
    rw [like.play]
    exact s.pure.solo (s.anchor.symm ▸ t)

theorem arrived (b θ) : r.Load (yards b) (u.focus (wash u yards r f) b θ) := by
  rw [focus_wash]
  exact (s.load b θ).transported (s.fits.proper b)

theorem wide (b) : UniformZ l.fee (wash u yards r f b) where
  lifts := by
    unfold wash
    refine (s.fits.proper b).lifts_sail r ?_ LiftsOn.id.snd.snd
    unfold peer
    zread [(s.raw.uniform b).lifts, show Lifts u.point from u.liftsOn_point LiftsOn.id]
  hol z a g h := by
    apply arc_diag (fun i t => wash u yards r f b ((a i).1, (a i).2.1, (a t).2.2))
    · intro i _
      have v := s.arrived b (a i).1
      have width := (s.fits.proper b).x_width v.grows
        (u.dialAt (a i).1) (a i).2.1 z.2.2 (v.support _ _)
      simp only [Stop.focus, Stop.set_dialAt, s.fits.skin] at width
      exact width.arc g.snd.snd (fun t ht => disc_anti s.fits.cost (h ht).snd.snd)
    · intro t _
      refine (s.fits.proper b).arc_sail _ _
        (fun _ _ => s.dry _ _ _) (fun _ _ => s.lifted _ _ _) ?_
      rintro ⟨δ, x⟩
      refine ((s.raw.uniform b).hol (z.1 + u.point δ, z.2.1, x)).arc
        ((g.fst.add (.const _)).pair (g.snd.fst.pair (.const _))) ?_
      intro i hi
      simpa [disc] using High.pair (h hi).fst ((h hi).snd.fst.pair (mem_disc_self (x:=x)))

theorem raw_out : c.VRaw u l r.h (wash u yards r f) := by
  apply s.fits.make s.wide (fun _ _ => (s.arrived _ _).grows)
  · intro b i hi θ t z
    dsimp only [wash]
    congr 1
    ext1 p
    have add (g : Clocks ι) :
        Function.update θ i t + g = Function.update (θ + g) i (t + g i) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      simp [Function.update_of_ne h]
    rw [peer, add, s.raw.free b i hi]
    rfl
  · intro ξ
    funext b z
    dsimp only [Stop.turn, wash]
    congr 1
    ext1 p
    dsimp only [peer]
    rw [add_right_comm]
    exact congrFun (congrFun (s.raw.uses ξ) b) (z.1 + u.point p.1, z.2.1, p.2)
  · intro b z n
    exact (s.fits.proper b).sail_support (s.dry _ _ _) n

theorem sector_out : Sector u k (wash u yards r f) := by
  intro j i n
  apply s.sector j i
  intro e
  apply n
  funext b z
  change Clock.mode (u.focus _ _ _) j z.2 = 0
  rw [focus_wash]
  by_contra g
  obtain ⟨x, t⟩ := (s.load b z.1).witness_x (s.fits.proper b) i g
  exact t (congrFun (congrFun e b) (z.1, z.2.1, x))

theorem carries : c.Carries u k r.o f (wash u yards r f) := by
  intro j hj _ like a ha b θ v
  change Clock.mode (u.focus _ _ _) j (v, c.skin.kit.atCoord j a) =
    c.skin.kit.carry (score j) r.o
      (fun d => Clock.mode (u.focus f b θ) j (v, c.skin.kit.atCoord j d)) a
  rw [focus_wash, ←s.fits.skin b]
  exact (s.load b θ).carried (s.fits.proper b) (by rw [s.fits.skin]; exact hj)
    (like.anchor.trans s.anchor) ((like.knots _).trans s.knots)
    (by rw [s.fits.skin]; exact ha) v

theorem rinsed : c.Rinse u r.h k r.o f (wash u yards r f) := by
  refine ⟨r.tilt c.b, by rw [s.knots]; exact r.tilt_law c.skin, ?_⟩
  intro b θ v a ha
  unfold branch atChart Console.b Console.kit
  rw [←s.fits.skin b]
  exact (s.fits.proper b).through (s.dry _ _ _) (s.lifted _ _ _)
    (by unfold Yard.b; rw [s.fits.skin]; exact ha)

end Voyage

theorem Fits.wax_all [ChirpPair.CloudTheory] [Sprig] (h : c.Fits u l yards) :
    c.Wax u l yards where
  calm := h.calm
  coeffs := h.calm.coeffs_mild
  mild_star := h.mild_star
  mild_dx := h.mild_dx
  mild_panel := h.mild_panel
  stable := h.stable
  mul := h.mul
  star := h.raw_star
  dx := h.raw_dx
  panel := h.panel
  marker := h.marker
  pure := h.pure
  wash := by
    intro g k _ p a f hf sec o
    let r : Ferry m := ⟨g, ((score k).hard g).knot, o⟩
    have s : c.Voyage u l yards r k f := ⟨h, hf, sec, p, a, rfl⟩
    exact ⟨_, s.raw_out, s.sector_out, s.carries, s.rinsed⟩

end Octave.Console

theorem makeWash [E.Size] [Flute] [Pen.Press] [Camera] [Heads] [CameraLaw] [Return] [Lyre.Theory] [Lawn]
  [ArcTheory] [ElemTheory] [HullTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
  [ClockTheory] [Axis.RingTheory] [ChirpPair.CloudTheory] [Sprig] : Wash where
  wax := Octave.Console.Fits.wax_all

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeWash

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
