module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDSlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDLead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Residual operators

Split a lane operator into a plane symbol for Q (total momentum P, or a
nearby null one) and a tail. Factoring at the jet level will let us see
all cancellations directly against remainders with their prices. We
totalize the tail, and in particular its linearity in the unknown.

See also `ED.Pit` on the gauge and frozen linear algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith

open ZoomCalc T.Glide EE Spool
open SW hiding Slice Lane
open scoped Matrix ComplexConjugate

attribute [local irreducible] HolAt

variable [Request] [Design] [Forecast] [Zoom]

abbrev Tape := Place → Amp

/-- The operator data for a lane. Only using the normalization τ in
the resonant case. -/
structure Motor (c : Chance) where
  Λ : KC
  p : Chance.Covector
  τ : Place → KC
  side : Bool
  resonates : Bool

section
variable (c : Chance)
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Total-linear version of `dp`. -/
def diff (i : Fin 4) (f : Place → A) (q : Place) : A :=
  Total.diff f q (c.velocity i)

end

namespace Motor
variable {c : Chance} (m : Motor c)

def P (q : Place) : Vec KC := fun i => m.p q i

def G (q : Place) : Gauge := gauge c m.side q

def B (q : Place) : KC := Pit.gain (m.G q).E (m.P q)

def normed (q : Place) : Vec KC := Pit.normalized (m.G q).E (m.P q)

def Q (q : Place) : Vec KC :=
  if m.resonates then
    m.B q • Pit.nullify (m.G q).g (m.G q).u (m.G q).E (m.P q)
  else m.P q

def speed (q : Place) : Vec KC :=
  fun i => ((m.G q).u *ᵥ m.P q) i / m.τ q

def d (q : Place) : KC := (m.G q).μ * m.B q ^ 2

def gain (q : Place) : KC := (m.G q).gain (m.τ q)

def shift (i : Fin 4) (h : Lane) (q : Place) : KM :=
  diff c i h q + (KC.I * m.P q i) • h q

def jet (h : Lane) (q : Place) : Bare.Jet :=
  (h q, fun i => m.shift i h q, fun i j => m.shift i (m.shift j h) q)

def sheet (h : Lane) (q : Place) : Bare.Jet :=
  (0, 0, plane (m.Q q) (h q))

def linear (q : Place) : Bare.Jet → KM :=
  Bare.linear m.Λ (c.volume q) (c.spot q)

/-- Remainder after subtracting plane action. -/
def tail (h : Lane) (q : Place) : KM :=
  m.linear q (m.jet h q - m.sheet h q)

def read (h : Lane) (q : Place) : Amp := (m.G q).read (h q)

def write (a : Tape) (q : Place) : KM := (m.G q).write (m.P q) (a q)

def off (b : Lane) (q : Place) : KM :=
  Pit.off (m.d q) (m.G q).g (m.G q).u (m.G q).E (m.P q) (b q)

def compress (b : Lane) (q : Place) : KM :=
  Pit.compress (m.d q) (m.G q).g (m.G q).u (m.G q).E (m.P q) (b q)

def ears (b : Lane) (q : Place) : Amp :=
  (m.G q).ears (m.P q) (m.τ q) (b q)

def feed (a : Tape) (q : Place) : KM :=
  (m.G q).feed (m.P q) (m.τ q) (a q)

/-- Retained first-order operator in the polarizations. -/
def wind (a : Tape) (q : Place) : Amp :=
  m.speed q 2 • diff c 2 a q +
    if m.side then m.speed q 3 • diff c 3 a q else 0

/-- Lower-order part in the polarizations. -/
def gust (a : Tape) : Tape := m.ears (m.tail (m.write a)) - m.wind a

def chamber (h b : Lane) : Lane := m.compress (b + m.tail h)

def source (h b : Lane) : Tape :=
  -(m.ears b + m.ears (m.tail (m.chamber h b)) + m.gust (m.read h))

end Motor

/-! ## Linearity -/
section
omit [Request] [Design] [Forecast]
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module KC A] [Module KC B] [Module KC C]

abbrev Lin (f : A → B) := IsLinearMap KC f

namespace Lin
variable {f g : A → B}

theorem id : Lin (fun x : A => x) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem zero : Lin (fun _ : A => (0 : B)) := ⟨by simp, by simp⟩

theorem comp {b : B → C} (k : Lin b) (h : Lin f) : Lin (fun x => b (f x)) :=
  ⟨by intros; rw [h.map_add, k.map_add], by intros; rw [h.map_smul, k.map_smul]⟩

theorem add (h : Lin f) (k : Lin g) : Lin (fun x => f x + g x) :=
  ⟨by intros; rw [h.map_add, k.map_add, add_add_add_comm],
   by intros; rw [h.map_smul, k.map_smul, smul_add]⟩

theorem neg (h : Lin f) : Lin (fun x => -f x) :=
  ⟨by intros; rw [h.map_add, neg_add], by intros; rw [h.map_smul, smul_neg]⟩

theorem sub (h : Lin f) (k : Lin g) : Lin (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg

theorem smul (h : Lin f) (a : KC) : Lin (fun x => a • f x) :=
  ⟨by intros; rw [h.map_add, smul_add], by intros; rw [h.map_smul, smul_comm]⟩

theorem pi {ι : Type} {p : A → ι → B} (h : ∀ i, Lin (fun x => p x i)) : Lin p :=
  ⟨fun _ _ => funext fun i => (h i).map_add .., fun _ _ => funext fun i => (h i).map_smul ..⟩

theorem eval {ι : Type} (i : ι) : Lin (fun x : ι → A => x i) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem app {ι : Type} {p : A → ι → B} (h : Lin p) (i) : Lin (fun x => p x i) :=
  (eval i).comp h

theorem pair {c : A → C} (h : Lin f) (k : Lin c) : Lin (fun x => (f x, c x)) :=
  ⟨fun _ _ => Prod.ext (h.map_add ..) (k.map_add ..),
   fun _ _ => Prod.ext (h.map_smul ..) (k.map_smul ..)⟩

theorem fst : Lin (fun x : A × B => x.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem snd : Lin (fun x : A × B => x.2) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end Lin
end

variable {c : Chance}

theorem lin_diff {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Module KC A] [SMulCommClass K KC A] (i) : Lin (diff (A := A) c i) :=
  ⟨fun _ _ => funext fun _ => Total.diff_add .., fun _ _ => funext fun _ => Total.diff_smul ..⟩

namespace Motor
variable (m : Motor c)

theorem lin_shift (i) : Lin (m.shift i) :=
  .pi fun q => ((lin_diff i).app q).add ((Lin.eval q).smul _)

theorem lin_jet : Lin m.jet :=
  .pi fun q => .pair (.eval q) (.pair (.pi fun i => (m.lin_shift i).app _)
    (.pi fun i => .pi fun j => ((m.lin_shift i).comp (m.lin_shift j)).app _))

theorem lin_sheet : Lin m.sheet :=
  .pi fun q => .pair .zero (.pair .zero (.pi fun _ => .pi fun _ => (Lin.eval q).smul _))

theorem lin_linear (q) : Lin (m.linear q) :=
  ⟨fun _ _ => (linDensity_linear ..).add .., fun _ _ => (linDensity_linear ..).smul ..⟩

theorem lin_tail : Lin m.tail :=
  .pi fun q => (m.lin_linear q).comp ((m.lin_jet.app q).sub (m.lin_sheet.app q))

theorem lin_read : Lin m.read :=
  .pi fun q => .comp (Pit.linear_read ..) (.eval q)

theorem lin_write : Lin m.write :=
  .pi fun q => .comp (Pit.linear_write ..) (.eval q)

theorem lin_off : Lin m.off :=
  .pi fun q => .comp (Pit.linear_off ..) (.eval q)

theorem lin_compress : Lin m.compress :=
  .pi fun q => .comp (Pit.linear_compress ..) (.eval q)

theorem lin_ears : Lin m.ears :=
  .pi fun q => .comp (Pit.linear_ears ..) (.eval q)

theorem lin_feed : Lin m.feed :=
  .pi fun q => .comp (Pit.linear_feed ..) (.eval q)

theorem lin_wind : Lin m.wind := by
  refine .pi fun q => .add (((lin_diff 2).app q).smul _) ?_
  by_cases e : m.side = true
  · simp only [e, ↓reduceIte]; exact ((lin_diff 3).app q).smul _
  · simp only [e]; exact .zero

theorem lin_gust : Lin m.gust :=
  .sub (m.lin_ears.comp (m.lin_tail.comp m.lin_write)) m.lin_wind

theorem lin_chamber : Lin (Function.uncurry m.chamber) :=
  m.lin_compress.comp (.add .snd (m.lin_tail.comp .fst))

theorem lin_source : Lin (Function.uncurry m.source) :=
  .neg (.add (.add (m.lin_ears.comp .snd) (m.lin_ears.comp (m.lin_tail.comp m.lin_chamber)))
    (m.lin_gust.comp (m.lin_read.comp .fst)))

end Motor

/-! ## Symbol and equation -/

theorem diff_eq [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] {f : Place → A} {q} (h : HolAt f q) (i) : diff c i f q = c.dp i f q :=
  Total.diff_eq (h.hasDifZ _)

namespace Motor
variable (m : Motor c) {q : Place}

section
variable [ArcTheory]

theorem shift_eq {h : Lane} (hh : HolAt h q) (i) :
    m.shift i h q = c.der m.p i h q := by
  unfold shift
  rw [diff_eq hh]
  rfl

theorem jet_eq {h : Lane} (hh : HolAt h q) (hp : HolAt m.p q) :
    m.jet h q = c.pack m.p h q := by
  refine Prod.ext rfl (Prod.ext (funext (m.shift_eq hh))
    (funext fun i => funext fun j => ?_))
  change m.shift i (m.shift j h) q = c.der m.p i (c.der m.p j h) q
  have e := hh.eventually.mono fun x hx => m.shift_eq hx j
  exact (m.shift_eq ((c.holAt_der hh hp j).congr (Filter.EventuallyEq.symm e)) i).trans
    (c.der_congr e rfl i)

theorem lin_eq {h : Lane} (hh : HolAt h q) (hp : HolAt m.p q) :
    c.lin m.Λ m.p h q = m.linear q (m.sheet h q) + m.tail h q := by
  rw [tail, ← (m.lin_linear q).map_add, add_sub_cancel, m.jet_eq hh hp]
  rfl

end

/-- Algebraic assumptions needed at a cell. -/
structure FrameAt (q : Place) : Prop where
  gram : Pit.Gram (m.G q).g (m.G q).u (m.G q).E
  vol : (m.G q).μ ≠ 0
  back : m.B q ≠ 0

namespace FrameAt
variable {m} (a : m.FrameAt q)
include a

theorem linear_eq (j : Bare.Jet) :
    m.linear q j = linDensity m.Λ (m.G q).μ (m.G q).g (m.G q).u
      (c.spot q).2.1 (c.spot q).2.2 j.1 j.2.1 j.2.2 := by
  unfold linear Bare.linear
  rw [show (c.spot q).1⁻¹ = (m.G q).u from Matrix.inv_eq_right_inv a.gram.inv]
  rfl

theorem sheet_eq {h : Lane} (xs : (h q).IsSymm) {p} (hp : m.Q q = m.B q • p) :
    m.linear q (m.sheet h q) = m.d q • symbol (m.G q).g (m.G q).u p (h q) := by
  rw [a.linear_eq, sheet, hp]
  exact Pit.principal a.gram.symm' xs ..

theorem denom_eq :
    m.d q * SW.sq (m.G q).u (m.normed q) = (m.G q).μ * SW.sq (m.G q).u (m.P q) :=
  Pit.square_normalized a.back ..

theorem d_ne : m.d q ≠ 0 := mul_ne_zero a.vol (pow_ne_zero _ a.back)

theorem gain_ne (ht : m.τ q ≠ 0) : m.gain q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) KC.I_ne_zero) a.vol) ht

variable [SW.Theory]

theorem read_write (y) : m.read (m.write y) q = y q := a.gram.read_write a.back _

theorem slice_off (b) : (m.G q).slice (m.off b q) := Pit.slice_off a.back ..

theorem compose (h b y) :
    (m.G q).slice (m.chamber h b q + m.write y q) ∧
      m.read (m.chamber h b + m.write y) q = y q := by
  refine ⟨SW.Slice.add (a.gram.slice_compress a.back ..) (a.gram.tt a.back _).1, ?_⟩
  have z : m.read (m.chamber h b) q = 0 := a.gram.read_compress a.back ..
  rw [m.lin_read.map_add, Pi.add_apply, z, zero_add, a.read_write]

variable [ArcTheory]

theorem off_test (e : m.resonates = false) {h : Lane}
    (ns : SW.sq (m.G q).u (m.P q) ≠ 0)
    (xs : (m.G q).slice (h q)) (hh : HolAt h q) (hp : HolAt m.p q) (b : Lane) :
    (m.G q).test (c.lin m.Λ m.p h q + b q) = 0 ↔
    h q = m.off (b + m.tail h) q := by
  have eq : m.Q q = m.B q • m.normed q := by
    rw [normed, Pit.normalized, ← B, smul_smul, mul_inv_cancel₀ a.back, one_smul]
    simp [Q, e]
  rw [m.lin_eq hh hp, a.sheet_eq xs.1 eq, add_assoc, add_comm _ (b q)]
  have den := a.denom_eq.trans_ne (mul_ne_zero a.vol ns)
  exact a.gram.test_off_iff a.back den xs _

theorem compress_test (e : m.resonates = true) {h : Lane}
    (ht : m.τ q ≠ 0)
    (xs : (m.G q).slice (h q)) (hh : HolAt h q) (hp : HolAt m.p q) (b : Lane) (t : Tape) :
    (m.G q).test (c.lin m.Λ m.p h q + b q - m.feed t q) = 0 ↔
    h q = m.chamber h b q + m.write (m.read h) q ∧ m.ears (b + m.tail h) q = t q := by
  rw [m.lin_eq hh hp, a.sheet_eq xs.1 (ite_eq_left e), add_assoc, add_comm _ (b q)]
  exact a.gram.test_compress_iff a.back a.d_ne (a.gain_ne ht) xs _ _

end FrameAt

/-- Rewrite the ears equation given a splitting. -/
theorem mix (b h x y) (e : h = x + m.write y) :
    m.ears (b + m.tail h) =
      m.ears b + m.ears (m.tail x) + m.gust y + m.wind y := by
  rw [e, m.lin_tail.map_add, m.lin_ears.map_add, m.lin_ears.map_add, ← add_assoc,
    add_assoc _ (m.gust y), gust, sub_add_cancel]

theorem mix_chamber (b h) (e : h = m.chamber h b + m.write (m.read h)) :
    m.ears (b + m.tail h) = m.wind (m.read h) - m.source h b := by
  rw [m.mix _ _ _ _ e, source]; abel

/-! ### Pointwise pricing data

ν is a nominal *fee*. It can substantially overestimate even the
back component, for instance after high-frequency cancellations. On
resonances it is very accurate.
-/

def ν : ℝ := if m.side then brassFee c else c.ω

def bend : ℝ := if m.resonates then 0.031 * c.ω else 0.1 * c.ω

structure BaseAt (q : Place) : Prop extends m.FrameAt q where
  pos : 0 < c.ω
  high : c.ω ≤ m.ν
  hol : HolAt m.p q
  ground : Bare.Ground 0 (0.00001 * c.ω) m.Λ (m.G q).μ (c.spot q)
  ivol : Price 0 (m.G q).μ⁻¹
  frame : Price 0 (m.G q).E
  size : Price (-m.ν - 0.0001 * c.ω) (m.P q)
  direction : Price 0 (m.normed q)
  offset : Price (-0.002 * c.ω) (m.P q - m.Q q)
  force (i) : Price (-m.ν - m.bend) (c.dp i m.p q)

structure MixedAt (q : Place) : Prop extends m.BaseAt q where
  mode : m.resonates = false
  transverse : Low (-m.ν - 0.98 * c.ω) (SW.sq (m.G q).u (m.P q))

structure PureAt (q : Place) : Prop extends m.BaseAt q where
  mode : m.resonates = true
  momentum : Low (-m.ν + 0.0001 * c.ω) (m.B q)
  time : Price (-m.ν - 0.0001 * c.ω) (m.τ q)
  fast : Low (-m.ν + 0.0001 * c.ω) (m.τ q)
  g (i) : Pit.Glide q (c.velocity i) (-0.032 * c.ω) (fun x => (m.G x).g)
  E (i) : Pit.Glide q (c.velocity i) (-0.032 * c.ω) (fun x => (m.G x).E)

namespace BaseAt
variable {m} (a : m.BaseAt q)
include a

theorem met : Price 0 (m.G q).g := by
  exact a.ground.jet.zero.mono (by simp)

theorem inv : Price 0 (m.G q).u := by
  rw [← Matrix.inv_eq_right_inv a.gram.inv]
  exact a.ground.inv.mono (by simp)

theorem volume : Price 0 (m.G q).μ := by simpa using a.ground.vol

theorem Q : Price (-m.ν - 0.0001 * c.ω) (m.Q q) :=
  by simpa using a.size.sub (a.offset.mono (by karith [a.high, a.pos]))

theorem B : Price (-m.ν - 0.0001 * c.ω) (m.B q) := by
  unfold Motor.B Pit.gain dotProduct
  exact Price.sum fun i _ => ((a.size.apply i).mul ((Pit.price_back a.frame).apply i)).mono (by simp)

theorem bend_lo : 0.031 * c.ω ≤ m.bend := by
  unfold bend; split <;> karith [a.pos]

theorem bend_hi : m.bend ≤ 0.1 * c.ω := by
  unfold bend; split <;> karith [a.pos]

theorem read {h p} (hh : Price p (h q)) : Price p (m.read h q) :=
  Pit.price_read a.frame hh

theorem write {y p} (hy : Price p (y q)) : Price p (m.write y q) :=
  Pit.price_write a.met a.frame a.direction hy

theorem off {s} (hs : Low s (SW.sq (m.G q).u (m.P q))) {b p}
    (hb : Price p (b q)) : Price (-s + p) (m.off b q) := by
  refine Pit.price_off a.met a.frame a.direction ?_ hb
  rw [← normed, a.toFrameAt.denom_eq, mul_inv]
  exact (a.ivol.mul hs.inv).mono (zero_add _).ge

variable [Bare.Theory]

/-- Applying the residual linear map to a jet, given price componentwise. -/
theorem linear {j p} (h : Price p j) :
    Price (p - 2 * (0.00001 * c.ω)) (m.linear q j) := by
  have js : Bare.Count (0.00001 * c.ω) p j :=
    ⟨h.1, h.2.1.mono (by karith [a.pos]), h.2.2.mono (by karith [a.pos])⟩
  have e := Bare.Theory.vertex_price (n := 1) (r := fun _ => p) (h := fun _ => j)
    a.ground (fun _ => js)
  rw [Bare.Theory.vertex_one _ _ a.ground.metric] at e
  exact e.mono (by simp)

end BaseAt

def stripe (q : Place) (D : Fin 4 → KM) : Bare.Jet :=
  (0, 0, Pit.strand KC.I (m.Q q) D)

@[simp] theorem stripe_zero : m.stripe q 0 = 0 :=
  Prod.ext rfl (Prod.ext rfl (by funext i j; simp [stripe, Pit.strand]))

namespace BaseAt
variable [ArcTheory] {m} (a : m.BaseAt q)
include a

/-- Raw remainder estimate, optionally subtracting a frozen cross term.
The first derivative bound only matters on the difference after matching
that cross term. -/
theorem remainder [Bare.Theory] {h : Lane} {t} (hh : HolAt h q)
    (val : Price (t + m.bend) (h q))
    (D : Fin 4 → KM) (vec : Price (t - m.ν + 0.002 * c.ω) D)
    (der : ∀ i, Price t (c.dp i h q - D i))
    (dd : ∀ i j, Price (t - m.ν) (c.dp i (c.dp j h) q)) :
    Price (t - m.ν - 0.0005 * c.ω) (m.tail h q - m.linear q (m.stripe q D)) := by
  rw [tail, m.jet_eq hh a.hol, ← (m.lin_linear q).map_sub]
  refine (a.linear (p := t - m.ν - 0.0001 * c.ω) ?_).mono (by karith [a.pos])
  have hn := a.high; have ho := a.pos; have hb := a.bend_lo
  refine ⟨?_, price_pi_iff.mpr ?_, price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_⟩
  · simp only [Prod.fst_sub, Chance.pack, sheet, stripe, sub_zero]
    exact val.mono (by karith [ho, hb, hn])
  · intro i
    change Price _ (c.der m.p i h q - 0 - 0)
    rw [sub_zero, sub_zero, Chance.der, ← sub_add_cancel (c.dp i h q) (D i)]
    exact (((der i).mono (by karith [ho, hn])).add ((vec.apply i).mono (by karith [ho]))).add
      (((Price.I.mul (a.size.apply i)).smul val).mono (by karith [hb, ho]))
  · let u := t - m.ν - 0.0001 * c.ω
    have cross k l : Price u (m.P q k • c.dp l h q - m.Q q k • D l) := by
      unfold u
      rw [← sub_add_sub_cancel (m.P q k • _) (m.P q k • D l), ← smul_sub, ← sub_smul]
      exact (((a.size.apply k).smul (der l)).mono (by karith)).add
        (((a.offset.apply k).smul (vec.apply l)).mono (by karith [ho]))
    change Price u ((c.pack m.p h q).2.2 i j - plane (m.Q q) (h q) i j -
      Pit.strand KC.I (m.Q q) D i j)
    rw [c.pack_dd hh a.hol, plane, Pit.strand]
    have e : c.dp i (fun x => m.p x j) q = c.dp i m.p q j := by
      exact a.hol.difZ_apply j _
    rw [e]
    have force : Price u ((c.dp i m.p q j : KC) • h q) :=
      (((a.force i).apply j).ofK.smul val).mono (by unfold u; karith [ho])
    have rearrange (x a₁ a₂ b v w e₁ e₂ : KM) :
        x + KC.I • (a₁ + a₂ + b) - v - -w - KC.I • (e₁ + e₂) =
        x + KC.I • (a₁ - e₁ + (a₂ - e₂) + b) - (v - w) := by
      simp only [smul_add, smul_sub]
      abel
    rw [neg_smul, rearrange]
    refine (((dd i j).mono (by unfold u; karith [ho])).add
      ((Price.I.smul (((cross i j).add (cross j i)).add force)).mono (zero_add _).ge)).sub ?_
    rw [← smul_assoc, smul_eq_mul, ← sub_smul]
    change Price _ ((m.P q i * m.P q j - _) • _)
    rw [← sub_add_sub_cancel (_ * _) (m.P q i * m.Q q j), ← mul_sub, ← sub_mul, add_smul]
    exact ((((a.size.apply i).mul (a.offset.apply j)).smul val).mono
      (by unfold u; karith [ho, hb])).add
      ((((a.offset.apply i).mul (a.Q.apply j)).smul val).mono (by unfold u; karith [ho, hb]))

theorem tail [Bare.Theory] {h : Lane} {t} (hh : HolAt h q)
    (val : Price (t + m.bend) (h q))
    (der : ∀ i, Price t (c.dp i h q))
    (dd : ∀ i j, Price (t - m.ν) (c.dp i (c.dp j h) q)) :
    Price (t - m.ν - 0.0005 * c.ω) (m.tail h q) := by
  simpa [m.lin_linear, (m.lin_linear q).map_zero] using
    a.remainder hh val 0 .zero (by simpa) dd

end BaseAt

namespace PureAt
variable {m} (a : m.PureAt q)
include a

theorem coef : Price (2 * m.ν - 0.0002 * c.ω) (m.d q)⁻¹ := by
  rw [d, mul_inv, pow_two, mul_inv]
  exact (a.ivol.mul (a.momentum.inv.mul a.momentum.inv)).mono (by karith)

theorem compress {b p} (h : Price p (b q)) :
    Price (p + 2 * m.ν - 0.0002 * c.ω) (m.compress b q) :=
  (Pit.price_compress a.coef a.toBaseAt.met a.toBaseAt.inv a.frame a.direction h).mono
    (by karith)

theorem gain : Price (-m.ν - 0.0001 * c.ω) (m.gain q) :=
  ((((show Price 0 (-2 : KC) from .neg (.ofNat _)).mul Price.I).mul
    a.toBaseAt.volume).mul a.time).mono (by simp)

theorem inverse_gain : Price (m.ν - 0.0001 * c.ω) (m.gain q)⁻¹ := by
  rw [Motor.gain, Gauge.gain, mul_inv, mul_inv, mul_inv, inv_neg]
  rw [show KC.I⁻¹ = -KC.I from inv_eq_of_mul_eq_one_right (by simp)]
  have h : Price 0 (2⁻¹ : KC) := by rw [← Pit.half_eq]; exact Pit.price_half
  exact (((h.neg.mul Price.I.neg).mul a.ivol).mul a.fast.inv).mono (by karith)

theorem ears' {b p} (h : Price p b) :
    Price (p + m.ν - 0.0001 * c.ω) ((m.G q).ears (m.P q) (m.τ q) b) :=
  (Pit.price_ears a.inverse_gain a.toBaseAt.met a.frame a.direction h).mono (by karith)

theorem ears {b p} (h : Price p (b q)) :
    Price (p + m.ν - 0.0001 * c.ω) (m.ears b q) := a.ears' h

theorem speed : Price (-0.0002 * c.ω) (m.speed q) := by
  refine price_pi_iff.mpr fun i => ?_
  rw [Motor.speed, div_eq_mul_inv]
  exact (((a.toBaseAt.inv.mulVec a.size).apply i).mul a.fast.inv).mono (by karith)

variable [ArcTheory]

theorem glide (i) : Pit.Glide q (c.velocity i) (-0.032 * c.ω) m.normed := by
  have h : HasDifZ m.P q (c.velocity i) (fun j => c.dp i m.p q j) :=
    hasDifZ_pi_iff.mpr fun j => ((a.hol.hasDifZ _).apply j).linear (Algebra.linearMap K KC)
  refine (a.E i).normalized (by rw [h.difZ]; exact h) a.back a.direction ?_
  rw [h.difZ]
  have hfee := a.force i
  rw [bend, ite_eq_left a.mode] at hfee
  exact (a.momentum.inv.smul
    (price_pi_iff.mpr fun j => (hfee.apply j).ofK)).mono (by karith [a.pos])

theorem dwrite (i) {y : Tape} {p} (h : HolAt y q) (val : Price p (y q)) :
    Price (p - 0.032 * c.ω) (c.dp i (m.write y) q - m.write (c.dp i y) q) := by
  rw [sub_eq_add_neg p, ← neg_mul]
  exact (a.g i).dwrite (a.E i) (a.glide i) (h.hasDifZ _) val

theorem dwrite_plain (i) {y : Tape} {p} (h : HolAt y q)
    (val : Price (p + 0.032 * c.ω) (y q))
    (der : Price p (c.dp i y q)) : Price p (c.dp i (m.write y) q) := by
  have u := a.dwrite i h val
  rw [add_sub_cancel_right] at u
  simpa using u.add (a.toBaseAt.write der)

variable [SW.Theory]

omit [ArcTheory] in
private theorem ears_stripe (dy : Fin 4 → Amp) :
    (m.G q).ears (m.P q) (m.τ q)
        (m.linear q (m.stripe q (fun i => (m.G q).write (m.P q) (dy i)))) =
      ∑ i, (((m.G q).u *ᵥ m.Q q) i / m.τ q) • dy i := by
  rw [a.toFrameAt.linear_eq, stripe, Q, ite_eq_left a.mode, Gauge.ears, Gauge.gain]
  simp only [neg_mul]
  exact a.gram.ears_strand a.back KC.I_ne_zero a.vol a.fast.ne_zero ..

variable [Bare.Theory]

private theorem all {y : Tape} {t} (h : HolAt y q) (hw : HolAt (m.write y) q)
    (val : Price (t + 0.032 * c.ω) (y q))
    (der : ∀ i, Price (t - m.ν + 0.002 * c.ω) (c.dp i y q))
    (dd : ∀ i j, Price (t - m.ν) (c.dp i (c.dp j (m.write y)) q)) :
    Price (t - 0.0006 * c.ω)
      (m.ears (m.tail (m.write y)) q - ∑ i, m.speed q i • c.dp i y q) := by
  let D i := m.write (c.dp i y) q
  have hr := a.toBaseAt.remainder (t := t) hw
    (a.toBaseAt.write (val.mono (by rw [bend, ite_eq_left a.mode]; karith [a.pos])))
    D (price_pi_iff.mpr (fun i => a.toBaseAt.write (der i)))
    (fun i => (a.dwrite i h val).mono (by karith)) dd
  have hb := (a.ears' hr).mono (q := t - 0.0006 * c.ω) (by karith)
  have lin : Lin ((m.G q).ears (m.P q) (m.τ q)) := Pit.linear_ears ..
  rw [lin.map_sub] at hb
  have e := a.ears_stripe (fun i => c.dp i y q)
  change (m.G q).ears _ _ (m.linear q (m.stripe q D)) = _ at e
  rw [e] at hb
  refine hb.sub_trans (Price.sub_symm ?_)
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [← sub_smul, Motor.speed, ← sub_div, div_eq_mul_inv, ← Pi.sub_apply, ← Matrix.mulVec_sub]
  exact ((((a.toBaseAt.inv.mulVec a.offset).apply i).mul a.fast.inv).smul (der i)).mono
    (by karith [a.pos])

theorem gust {y : Tape} {p} (h : HolAt y q) (hw : HolAt (m.write y) q)
    (val : Price (p + 0.033 * c.ω) (y q))
    (der : ∀ i, Price (p - m.ν + 0.003 * c.ω) (c.dp i y q))
    (dd : ∀ i j, Price (p - m.ν + 0.001 * c.ω) (c.dp i (c.dp j (m.write y)) q))
    (j) (time : Price (p + 0.0002 * c.ω) (c.dp 0 y q j))
    (angle : m.side = false → Price (p + 0.0002 * c.ω) (c.dp 3 y q j)) :
    Price p (m.gust y q j) := by
  have r := a.all (t := p + 0.001 * c.ω) h hw (val.mono (by karith))
    (fun i => (der i).mono (by karith)) (fun i k => (dd i k).mono (by karith))
  have z : c.dp 1 y q = 0 := by simp [Chance.dp, Chance.velocity_eq]
  rw [Fin.sum_univ_four, z, smul_zero, add_zero, add_assoc] at r
  rw [Motor.gust, Pi.sub_apply, wind, diff_eq h, diff_eq h, Pi.sub_apply]
  refine ((r.apply j).mono (by karith [a.pos])).sub_trans ?_
  rw [← Pi.sub_apply, add_sub_assoc, add_sub_add_left_eq_sub, Pi.add_apply]
  refine (((a.speed.apply 0).smul time).mono (by karith)).add ?_
  split
  · simp [Price.zero]
  · rw [sub_zero]
    exact ((a.speed.apply 3).smul (angle (by simp_all only [Bool.not_eq_true]))).mono (by karith)

end PureAt

end Motor

/-! ## Estimates on a box -/

def Paid {A : Type} [Prices A] (S : Set Place) (p : ℝ) (f : Place → A) : Prop :=
  ∀ q ∈ S, Price p (f q)

omit [Request] [Design] [Forecast] in
theorem Paid.mono {A : Type} [Prices A] {S} {p r} {f : Place → A}
    (h : Paid S p f) (le : r ≤ p) : Paid S r f :=
  fun q i => (h q i).mono le

/-- Radial worst-case directional fee 0.6005 ω, through boxes. -/
structure Room (c : Chance) (S : Set Place) : Prop where
  pos : 0 < c.ω
  wide : WideZ S
  rise {q} : q ∈ S → ∀ i (t : K), High (0.6005 * c.ω) t → q + t • c.velocity i ∈ S

namespace Room
variable [ArcTheory] {S : Set Place} (h : Room c S)
include h

omit [ArcTheory] in
theorem spot {A : Type} [Arcs A] {f : Place → A} (hf : Hol f S)
    {q} (hq : q ∈ S) : HolAt f q := by
  obtain ⟨_, b⟩ := h.wide
  unfold HolAt
  exact ⟨_, hf.mono (b q hq)⟩

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Place → A} {p}

theorem dp (hf : Hol f S) (val : Paid S p f) (i) :
    Paid S (p - 0.6005 * c.ω) (c.dp i f) := fun _ hq =>
  price_difZ hf val (h.rise hq i)

theorem dd (hf : Hol f S) (j) (der : Paid S p (c.dp j f)) (i) :
    Paid S (p - 0.6005 * c.ω) (c.dp i (c.dp j f)) :=
  h.dp (hf.hol_difZ_const h.wide _) der i

end

variable [Bare.Theory] {m : Motor c}

theorem tail_sharp {q} (a : m.BaseAt q) (hq : q ∈ S)
    {f} (hf : Hol f S) {t} (val : Price (t + m.bend) (f q))
    (der : ∀ i, Paid S t (c.dp i f)) :
    Price (t - m.ν - 0.0005 * c.ω) (m.tail f q) :=
  a.tail (h.spot hf hq) val (fun i => der i _ hq)
    fun i j => (h.dd hf j (der j) i _ hq).mono (by karith [a.high, h.pos])

theorem tail {q} (a : m.BaseAt q) (hq : q ∈ S)
    {f p} (hf : Hol f S) (val : Paid S p f) :
    Price (p - m.ν - 0.601 * c.ω) (m.tail f q) :=
  (h.tail_sharp a hq hf
    ((val q hq).mono (by karith [a.bend_hi, h.pos])) (h.dp hf val)).mono (by karith)

theorem mixed_step {q} (a : m.MixedAt q) (hq : q ∈ S)
    {f p} (hf : Hol f S) (val : Paid S p f) {b} (hb : Price p (b q)) :
    Price (p + 0.37 * c.ω) (m.off (b + m.tail f) q) :=
  (a.toBaseAt.off a.transverse ((hb.mono (by karith [a.high, h.pos])).add
    (h.tail a.toBaseAt hq hf val))).mono (by karith [h.pos])

end Room

namespace Motor
variable (m : Motor c)

/-- `k` is a drag allowance for `source` (including the trip via the
recomputed chamber). We use 0.034 on pure D, 0.266 on E, 0.205 on E
near the cuts, times ω. -/
structure Box (S : Set Place) (k : ℝ) : Prop extends Room c S where
  rate (q) : q ∈ S → m.PureAt q
  read {f} : Hol f S → Hol (m.read f) S
  write {y} : Hol y S → Hol (m.write y) S
  drag : 0.033 * c.ω ≤ k
  twice : 1.205 * c.ω ≤ k + m.ν
  time {q} : q ∈ S → ∀ t : K, High (0.001 * c.ω) t → q + t • c.velocity 0 ∈ S
  angle : m.side = false → ∀ q ∈ S, ∀ t : K, High (k - 0.0002 * c.ω) t →
    q + t • c.velocity 3 ∈ S

namespace Box
variable [ArcTheory] [SW.Theory] [Bare.Theory]
variable {m S k} (r : m.Box S k)
include r

omit [SW.Theory] [Bare.Theory] in
theorem dwrite {y t} (hy : Hol y S) (val : Paid S (t + 0.032 * c.ω) y)
    (der : ∀ i, Paid S t (c.dp i y)) (j) :
    Paid S t (c.dp j (m.write y)) :=
  fun q hq => (r.rate q hq).dwrite_plain j (r.toRoom.spot hy hq) (val q hq) (der j q hq)

theorem gust_row {y : Tape} {p} (hy : Hol y S) (val : Paid S (p + 0.033 * c.ω) y)
    (der : ∀ i, Paid S (p - m.ν + 0.602 * c.ω) (c.dp i y))
    (j) (row : m.side = false → Paid S (p + k) (fun q => y q j)) (q) (hq : q ∈ S) :
    Price p (m.gust y q j) := by
  have a := r.rate q hq
  have wr := r.dwrite hy (val.mono (by karith [a.pos, a.high])) der
  refine a.gust (r.toRoom.spot hy hq) (r.toRoom.spot (r.write hy) hq) (val q hq)
    (fun i => (der i q hq).mono (by karith [a.pos]))
    (fun i j => (r.toRoom.dd (r.write hy) j (wr j) i q hq).mono (by karith [a.pos])) j ?_ ?_
  · exact ((price_difZ hy val (r.time hq)).apply j).mono (by karith [a.pos])
  · intro e
    rw [Chance.dp, ← (r.toRoom.spot hy hq).difZ_apply]
    exact (price_difZ (hy.apply j) (row e) (r.angle e q hq)).mono (by karith)

theorem gust {y p} (hy : Hol y S) (val : Paid S p y) :
    Paid S (p - k) (m.gust y) :=
  fun q hq => price_pi_iff.mpr fun j => r.gust_row hy (val.mono (by karith [r.drag]))
    (fun i => (r.toRoom.dp hy val i).mono (by karith [r.twice, r.pos]))
    j (fun _ _ hz => ((val _ hz).apply j).mono (by karith)) q hq

omit [SW.Theory] in
theorem chamber {f b p} (hf : Hol f S)
    (val : Paid S (p - m.ν + 0.6012 * c.ω) f)
    (hb : Paid S (p - 2 * m.ν + 0.0002 * c.ω) b) :
    Paid S p (m.chamber f b) := by
  intro q hq
  have a := r.rate q hq
  exact (a.compress ((hb q hq).add
    ((r.toRoom.tail a.toBaseAt hq hf val).mono (by karith)))).mono (by karith)

omit [SW.Theory] in
theorem via {x p} (hx : Hol x S)
    (val : Paid S (p + 0.602 * c.ω) x) : Paid S p (m.ears (m.tail x)) :=
  fun q hq =>
    ((r.rate q hq).ears (r.toRoom.tail (r.rate q hq).toBaseAt hq hx val)).mono
      (by karith [r.pos])

/-- Estimate the charge via the chamber first. -/
theorem charge {f b p} (hf : Hol f S) (hx : Hol (m.chamber f b) S)
    (val : Paid S (p + k) f)
    (hb : Paid S (p - m.ν + 0.0001 * c.ω) b) :
    Paid S (p + 0.602 * c.ω) (m.chamber f b) ∧ Paid S p (m.source f b) := by
  by_cases hs : S.Nonempty
  · have hi := (r.rate _ hs.some_mem).high
    have u := r.chamber (p := p + 0.602 * c.ω) hf
      (val.mono (by karith [r.twice, r.pos])) (hb.mono (by karith [hi, r.pos]))
    refine ⟨u, fun q hq => ?_⟩
    have g := r.gust (r.read hf) (fun _ hz => (r.rate _ hz).toBaseAt.read (val _ hz)) q hq
    exact ((((r.rate q hq).ears (hb q hq)).mono (by karith)).add (r.via hx u q hq)
      |>.add (g.mono (by karith))).neg
  · exact ⟨fun q hq => (hs ⟨q, hq⟩).elim, fun q hq => (hs ⟨q, hq⟩).elim⟩

/-- Error against negative density-pairing of the source defect. -/
theorem source_error {f b p} (hf : Hol f S) (hx : Hol (m.chamber f b) S)
    (val : Paid S (p + k) f)
    (hb : Paid S (p - 2 * m.ν + 0.603 * c.ω) b) :
    Paid S p (m.source f b + m.ears b) := by
  have x := r.chamber (p := p + 0.602 * c.ω) hf
    (val.mono (by karith [r.twice, r.pos])) (hb.mono (by karith [r.pos]))
  rw [source, add_assoc, neg_add, neg_add_cancel_comm]
  intro q hq
  have g := r.gust (r.read hf) (fun _ hz => (r.rate _ hz).toBaseAt.read (val _ hz)) q hq
  exact ((r.via hx x q hq).add (g.mono (by karith))).neg

/-- Upgrade `source_error` for a polarization which is already weaker.
Use a once-improved radial derivative instead of charging the full box
width. Here with the numbers needed on an E slab. -/
theorem upgrade {f b p} (hf : Hol f S) (hx : Hol (m.chamber f b) S)
    (e : m.side = false) (hk : k ≤ 0.205 * c.ω)
    (decomp : f = m.chamber f b + m.write (m.read f))
    (val : Paid S (p + 0.395 * c.ω) f) (hb : Paid S (p - c.ω) b)
    (radial : Paid S (p - 0.015 * c.ω) (c.dp 2 (m.read f)))
    (j) (row : Paid S (p + 0.56 * c.ω) (fun q => m.read f q j)) :
    Paid S (p + 0.34 * c.ω) (fun q => (m.source f b + m.ears b) q j) := by
  have ho := r.pos
  have nu : m.ν = c.ω := by simp [Motor.ν, e]
  have hy := r.read hf
  have y : Paid S _ (m.read f) := fun _ h => (r.rate _ h).toBaseAt.read (val _ h)
  have x := r.chamber (p := p + 0.79 * c.ω) hf
    (val.mono (by karith [nu, ho])) (hb.mono (by karith [nu, ho]))
  have dy (i) : Paid S (p - 0.015 * c.ω) (c.dp i (m.read f)) := by
    intro q hq
    fin_cases i
    · exact (price_difZ hy y (r.time hq)).mono (by karith [ho])
    · simp [Chance.dp, Chance.velocity_eq]
    · exact radial q hq
    · exact (price_difZ hy y (r.angle e q hq)).mono (by karith [ho, hk])
  have df (i) : Paid S (p - 0.015 * c.ω) (c.dp i f) := by
    intro q hq
    rw [Chance.dp, decomp, Pi.add_def, (r.toRoom.spot hx hq).difZ_add (r.toRoom.spot (r.write hy) hq)]
    exact ((r.toRoom.dp hx x i q hq).mono (by karith [ho])).add
      (r.dwrite hy (y.mono (by karith [ho])) dy i q hq)
  have better : Paid S (p + 0.98 * c.ω) (m.chamber f b) := by
    intro q hq
    have a := r.rate q hq
    have t := r.toRoom.tail_sharp a.toBaseAt hq hf
      ((val q hq).mono (by karith [a.toBaseAt.bend_hi, ho])) df
    exact (a.compress (((hb q hq).mono (by karith [nu, ho])).add t)).mono (by karith [nu, ho])
  rw [source, add_assoc, neg_add, neg_add_cancel_comm]
  intro q hq
  exact (((r.via hx (better.mono (by karith [ho])) q hq).apply j).add (r.gust_row hy
    (y.mono (by karith [ho])) (fun i => (dy i).mono (by karith [nu, ho])) j
    (fun _ => row.mono (by karith [ho, hk])) q hq)).neg

end Box
end Motor

/-! ## Sharp single-leaf estimates on boxes -/

namespace Gauge
omit [Request] [Design] [Forecast]
variable (G : Gauge)

theorem pols_smul {a : KC} (ha : a ≠ 0) (P) : G.pols (a • P) = G.pols P := by
  unfold pols Pit.pol
  congr 1
  funext i
  simp [Pit.co, Pit.wing, Pit.pitch, Pit.gain, smul_dotProduct, mul_div_mul_left _ _ ha]

theorem write_smul {a : KC} (ha : a ≠ 0) (P) : G.write (a • P) = G.write P := by
  change writeTT (G.pols _) = writeTT (G.pols _)
  rw [G.pols_smul ha]

def top (P : Vec KC) := virtualTop G.g (Pit.normalized G.E P) (Pit.back G.E)

theorem top_null [SW.Theory] {P}
    (g : Pit.Gram G.g G.u G.E) (gain : Pit.gain G.E P ≠ 0) (null : SW.sq G.u P = 0) (b) :
    G.top P b = G.write P (fun j => half * EE.pair (G.pols P j) b) := by
  have z := Pit.square_normalized gain G.u 1
  rw [null, one_mul, one_mul] at z
  have u := (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ gain)
  have e : Pit.normalized G.E P = Pit.nullify G.g G.u G.E P := by
    rw [Pit.nullify, u, mul_zero, zero_smul, sub_zero]
  rw [top, e]
  exact SW.Theory.virtualTop_null (g.setup gain) (g.nullify_sq gain) (g.frame gain) _

end Gauge

namespace Motor
variable {m : Motor c} {q : Place}

/-- For single-leaf pricing we will use `1000 ω ≤ ν`. -/
theorem BaseAt.approach (a : m.BaseAt q) {R t u}
    (back : Low t (m.B q)) (gap : t < u) (near : Price u (m.P q - R)) :
    Pit.gain (m.G q).E R ≠ 0 ∧
      Price (-t + u) (m.normed q - Pit.normalized (m.G q).E R) := by
  let v := Pit.gain (m.G q).E R
  have d : Price u (m.B q - v) := by
    unfold v Motor.B Pit.gain
    rw [← sub_dotProduct]
    exact Price.sum fun i _ =>
      ((near.apply i).mul ((Pit.price_back a.frame).apply i)).mono (by simp)
  have lv : Low t v := by simpa using back.sub (d.high gap)
  refine ⟨lv.ne_zero, ?_⟩
  have da := (d.smul a.direction).mono (add_zero _).ge
  have e : m.B q • m.normed q = m.P q := by
    rw [normed, Pit.normalized, ← Motor.B, smul_smul, mul_inv_cancel₀ back.ne_zero, one_smul]
  have f := lv.inv.smul (near.sub da)
  rw [sub_smul, e, sub_sub_sub_cancel_left, smul_sub,
    inv_smul_smul₀ lv.ne_zero] at f
  exact f

/-- Hypothesis at a single place for a given polarization momentum. -/
structure Tests (m : Motor c) (q) (R : Vec KC) (h b : Lane) (p : ℝ) : Prop where
  slice : (m.G q).slice (h q)
  test : (m.G q).test (c.lin m.Λ m.p h q + b q) = 0
  price : Price (p - 1.55 * m.ν) (b q)
  pair (j) : Price (p - 0.994 * m.ν) (EE.pair ((m.G q).pols R j) (b q))

variable [ArcTheory] [Bare.Theory] [SW.Theory]
variable {S : Set Place}

theorem MixedAt.sharp (a : m.MixedAt q) (hi : 1000 * c.ω ≤ m.ν)
    (r : Room c S) (hq : q ∈ S)
    (gain : Low (-m.ν + 0.1 * c.ω) (m.B q)) {R}
    (near : Price (-1.1 * c.ω) (m.P q - R)) (null : SW.sq (m.G q).u R = 0)
    {p h b} (hh : Hol h S)
    (val : Paid S (p - 0.001 * c.ω) h) (tests : m.Tests q R h b p) :
    Price p (h q) ∧ Price (p + 0.4 * m.ν) (h q - (m.G q).write R (m.read h q)) := by
  let G := m.G q
  have ho := a.pos
  have b₀ := a.toBaseAt
  obtain ⟨gv, dist⟩ := b₀.approach gain (by karith [hi, ho]) near
  have dir : Price 0 (Pit.normalized G.E R) := by
    simpa using a.direction.sub (dist.mono (by karith [hi, ho]))
  have tail := r.tail b₀ hq hh val
  let f := b q + m.tail h q
  have cheap : Price (p - 1.55 * m.ν) f := tests.price.add (tail.mono (by karith [hi, ho]))
  let d := -(m.d q * SW.sq (m.G q).u (m.normed q))⁻¹
  have eq : h q = d • G.top (m.P q) f :=
    (a.toFrameAt.off_test a.mode a.transverse.ne_zero tests.slice
      (r.spot hh hq) a.hol b).mp tests.test
  have pd : Price (m.ν + 0.98 * c.ω) d := by
    unfold d
    rw [a.toFrameAt.denom_eq, mul_inv]
    exact ((a.ivol.mul a.transverse.inv).mono (by karith)).neg
  have back := Pit.price_back a.frame
  have err : Price (p + 0.4 * m.ν) (h q - d • G.top R f) := by
    rw [eq, ← smul_sub]
    exact (pd.smul (Pit.price_virtualTop_sub b₀.met back a.direction dir dist cheap)).mono
      (by karith [hi, ho])
  constructor
  · have t : Price (p - 0.994 * m.ν) (G.top R (b q)) := by
      rw [G.top_null a.gram gv null]
      refine Pit.price_write b₀.met a.frame dir (price_pi_iff.mpr fun j => ?_)
      exact (Pit.price_half.mul (tests.pair j)).mono (zero_add _).ge
    have u := Pit.price_virtualTop b₀.met dir back tail
    have lt : Lin (G.top R) := lin_virtualTop ..
    have ft : Price p (d • G.top R f) := by
      unfold f
      rw [lt.map_add]
      exact (pd.smul ((t.mono (by karith [hi, ho])).add u)).mono (by karith [ho])
    simpa using (err.mono (by karith [hi, ho])).add ft
  · have wr : Lin (G.write R) := Pit.linear_write ..
    have rd : Lin G.read := Pit.linear_read ..
    rw [G.top_null a.gram gv null, ← wr.map_smul] at err
    have pr : Price _ (G.read _) := Pit.price_read a.frame err
    have id (y) : G.read (G.write R y) = y := a.gram.read_write gv _
    rw [rd.map_sub, id] at pr
    refine err.sub_trans ?_
    rw [← wr.map_sub]
    exact Pit.price_write b₀.met a.frame dir pr.sub_symm

theorem Box.sharp (r : m.Box S (0.034 * c.ω)) (hi : 1000 * c.ω ≤ m.ν)
    {p h b} (hh : Hol h S)
    (val : Paid S (p - 0.001 * c.ω) h)
    (tests : ∀ q ∈ S, m.Tests q (m.P q) h b p) :
    Paid S (p + 0.4 * m.ν) (h - m.write (m.read h)) ∧
      Paid S (p - 0.035 * c.ω) (m.wind (m.read h)) := by
  let x := h - m.write (m.read h)
  have ho := r.pos
  have eq (z) (hz : z ∈ S) : x z = m.chamber h b z ∧ m.ears (b + m.tail h) z = 0 := by
    have a := r.rate z hz
    have t := tests z hz
    have u := (a.toFrameAt.compress_test a.mode a.fast.ne_zero t.slice (r.toRoom.spot hh hz)
      a.hol b 0).mp (by rw [m.lin_feed.map_zero, Pi.zero_apply, sub_zero]; exact t.test)
    exact ⟨sub_eq_iff_eq_add.mpr u.1, u.2⟩
  have u := r.chamber (p := p + 0.4 * m.ν) (b := b) hh (val.mono (by karith [hi, ho]))
    (fun z hz => (tests z hz).price.mono (by karith [hi, ho]))
  have px : Paid S _ x := fun z hz => (eq z hz).1 ▸ u z hz
  refine ⟨px, fun z hz => ?_⟩
  have hx : Hol x S := hh.sub (r.write (r.read hh))
  have zero := (eq z hz).2
  rw [m.mix _ _ x (m.read h) (sub_add_cancel ..).symm, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    add_comm, add_eq_zero_iff_eq_neg] at zero
  rw [zero]
  have g := r.gust (r.read hh)
    (fun t ht => (r.rate t ht).toBaseAt.read (val t ht)) z hz
  refine ((Price.add ?_ (r.via hx (px.mono (by karith [hi, ho])) z hz)).add
    (g.mono (by karith))).neg
  refine price_pi_iff.mpr fun j => ?_
  rw [ears, Gauge.ears, Pit.ears, div_eq_mul_inv]
  exact ((Pit.price_half.mul (r.rate z hz).inverse_gain).mul
    ((tests z hz).pair j)).mono (by karith [hi, ho])

end Motor

omit [Request] [Design] [Forecast] [Zoom] in
theorem run_up {H : ℝ → Prop} {e p}
    (mono : ∀ ⦃a b⦄, H a → b ≤ a → H b) (init : ∃ r, H r) (gain : 0 < e)
    (step : ∀ r ≤ p, H (r - e) → H r) : H p := by
  obtain ⟨a, ha⟩ := init
  obtain ⟨n, hn⟩ := Picard.some_gain gain a p
  suffices ∀ i : ℕ, ∀ r ≤ p, r ≤ a + i * e → H r from this n p le_rfl hn
  intro i
  induction i with
  | zero => exact fun _ _ h => mono ha (by simpa using h)
  | succ i ih =>
    intro r h k
    rw [Nat.cast_succ, add_mul] at k
    exact step _ h (ih _ (by linarith) (by linarith))

omit [Request] [Design] [Forecast] in
theorem Paid.boost {A : Type} [Prices A] {S e p} {f : Place → A}
    (init : ∃ r, Paid S r f) (gain : 0 < e)
    (step : ∀ r ≤ p, Paid S (r - e) f → Paid S r f) : Paid S p f :=
  run_up (H := fun r => Paid S r f) (fun _ _ h => h.mono) init gain step

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED
