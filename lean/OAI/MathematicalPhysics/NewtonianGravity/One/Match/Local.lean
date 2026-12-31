module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Bare

/-!
# The primitive and local estimates

For half-line propagation we re-center the roll state: we use a
bounded, blockwise primitive approximating cumulative roll.
Importantly it uses only local data and may be evaluated even on
approximate masses; we take sums of **dummy solves**, not of
the bare twist constants of the tests (which need not be computable).

Here we define the Atlas, and prove estimates on the increments and
tip readout. Then we solve the state equations on each half by the
predictor library's half-line solver, and show exact sewing there.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Filter Set NC Predict
open Three (Dim)
open scoped RealInnerProductSpace Topology FastNormed FastBox FastBoxCLM FastCoord FastMatch

variable {D : Dim} {r : ℕ} {B : Study D r}

namespace Block

variable (K : ℕ)

def start (i : ℕ) := i / K * K

def primitive (f : ℕ → ℝ) (i : ℕ) :=
  -∑ j ∈ Finset.range (i % K), f (start K i + j)

def total (f : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range K, f (start K i + j)

theorem plus (i) : start K i + i % K = i := by
  rw [start, mul_comm, Nat.div_add_mod]

variable {K}

theorem step (h : 0 < K) (f : ℕ → ℝ) (i : ℕ) :
    |f i + primitive K f (i+1) - primitive K f i| ≤ |total K f i| := by
  have hi := Nat.mod_lt i h
  have hm : (i+1) % K = (i % K + 1) % K := (Nat.mod_add_mod ..).symm
  unfold primitive
  rcases (show i % K + 1 ≤ K from hi).lt_or_eq with lt|eq
  · rw [Nat.mod_eq_of_lt lt] at hm
    have hs : start K (i+1) = start K i := by
      have := plus K i
      have := plus K (i+1)
      omega
    rw [hs, hm, Finset.sum_range_succ, plus]
    ring_nf
    simp
  · have ht : total K f i = (∑ j ∈ Finset.range (i % K), f (start K i + j)) + f i := by
      simpa only [total, plus, eq] using
        Finset.sum_range_succ (fun j => f (start K i + j)) (i % K)
    rw [ht, hm, eq, Nat.mod_self, Finset.sum_range_zero, neg_zero, add_zero, sub_neg_eq_add, add_comm]

end Block

/-- Which slot at side s of flight on half b? -/
def slot (b s : Side) : Slot := if s = b then .near else .far

@[simp] theorem slot_side (b : Side) (s : Slot) : slot b (s.side b) = s := by
  cases s <;> cases b <;> rfl

@[simp] theorem side_slot (b s : Side) : (slot b s).side b = s := by
  cases b <;> cases s <;> rfl

namespace Stage
variable (g : Stage B)

def dummyW (e : Edge) : Both (Wide D) :=
  both fun s => g.page.dummy (B.site e s)

def dummy (e : Edge) (m : Mass D.Body) : Bare D :=
  ((m, 0), g.dummyW e, 0, 0)

def drift (m : Mass D.Body) (e : Edge) := g.ψ e (g.dummy e m)

def prim (m : Mass D.Body) (s : Side) :=
  Block.primitive B.t.K fun i => g.drift m ⟨s, i⟩

def clip (x : ℝ) := max (min x g.σ) (-g.σ)

def offset (s : Side) (v : ℝ) := if s = .future then g.σ * v else 0

/-- Roll angle from the primitive, pose coordinate v, state component y. -/
def angle (m : Mass D.Body) (s : Side) (i : ℕ) (v y : ℝ) :=
  g.offset s v + g.prim m s i + g.clip y

/-- Bare input for a flight. -/
def input (e : Edge) (x : Local D) : Bare D :=
  ((x.1.1, x.2.1.2), x.1.2,
    g.angle x.1.1 e.side (e.i+1) x.2.1.1 x.2.2.1,
    g.clip x.2.2.2)

def inc (e : Edge) (x : Local D) : Duo :=
  (g.ψ e (g.input e x) + g.prim x.1.1 e.side (e.i+1) - g.prim x.1.1 e.side e.i,
    g.zerr e (g.input e x))

def read (e : Edge) (x : Local D) (s : Side) := g.tip e (g.input e x) (slot e.side s)

def scale (s : Side) (i : ℕ) := (weight g.w s i * (B.ρ ^ i)^2)⁻¹

/-- Probe at center. Only some fields used; use dummy placement to fit the bare API. -/
def probe (x : Central D) (s : Side) : Bare D :=
  ((x.1, x.2.1.2), g.dummyW ⟨s, 0⟩,
    g.offset s x.2.1.1 + g.clip (x.2.2 s).1,
    g.clip (x.2.2 s).2)

def action (x : Central D) (s : Side) := g.A ⟨s, 0⟩ (g.probe x s) .near

def measure (x : Central D) (s : Side) :=
  (g.U ⟨s, 0⟩ (g.probe x s), (g.probe x s).φ,
    g.zeroRate ^ 2 * ((g.probe x s).z / g.action x s))

def pole (x : Central D) (s : Side) := B.gauge.pose (g.measure x s)
def roll (x : Central D) (s : Side) := B.gauge.roll (g.pole x s)
def axisVal (x : Central D) (s : Side) :=
  ⟪g.action x s • B.gauge.proj (g.pole x s), axis D.d 0⟫

def center (x : Central D) : Duo :=
  if D.d = 3 then (
    g.σ⁻¹ * (g.roll x .future - g.roll x .past),
    (B.I.scale * g.scene.h⁻¹ : ℝ) * (g.axisVal x .future - g.axisVal x .past))
  else (x.2.1.1, 4 * x.2.1.2)

end Stage

/-- The assignment on one page. -/
def Study.atlas (B : Study D r) (k : ℕ) : Atlas D r where
  row := (B.I.y, B.I.v)
  J := (B.page k).J
  flip := flips B.t
  table i s := ((B.page k).table i).acc (slot i.1 s)
  axes i s := ((B.page k).table i).axes (slot i.1 s)
  read w := Stage.read (B := B) ⟨k, w⟩
  U w := Stage.scale (B := B) ⟨k, w⟩
  inc w := Stage.inc (B := B) ⟨k, w⟩
  center w := Stage.center (B := B) ⟨k, w⟩

theorem duo_box {x : Duo} {r : ℝ} (h : ‖x‖ ≤ r) : |x.1| ≤ r ∧ |x.2| ≤ r :=
  max_le_iff.mp h

namespace Stage
variable (g : Stage B)

abbrev atlas := B.atlas g.k
abbrev model := g.atlas.model B.toRig

abbrev Admits := g.model.Admits g.w B.m g.δ
abbrev AtCenter := Model.AtCenter B.m g.δ

theorem dummyW_ok (e : Edge) (s : Slot) :
    ‖s.get (g.dummyW e) - B.band (s.enc e)‖ ≤ g.δ := by
  rw [dummyW, Slot.get_both]
  exact g.pageValid.dummy _

theorem dummyFits (e) {m} (hm : ‖m - B.m‖ ≤ g.δ) :
    g.Fits e (g.dummy e m) :=
  ⟨hm, ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩, g.dummyW_ok e,
    (abs_zero).le.trans (mul_nonneg (by norm_num) g.sig.le), abs_zero.le.trans g.sig.le⟩

@[simp] theorem prim_zero (m s) : g.prim m s 0 = 0 := by
  simp [prim, Block.primitive]

theorem clip_le (x) : |g.clip x| ≤ g.σ :=
  abs_le.mpr ⟨le_max_right .., max_le (min_le_right ..) (neg_le_self g.sig.le)⟩

theorem clip_eq {x} (hx : |x| ≤ g.σ) : g.clip x = x := by
  obtain ⟨a, b⟩ := abs_le.mp hx
  rw [clip, min_eq_left b, max_eq_left a]

theorem clip_lip (x y) : dist (g.clip x) (g.clip y) ≤ dist x y :=
  (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans
    (max_le le_rfl (by rw [sub_self, abs_zero]; exact abs_nonneg _)))

theorem offset_le (s) {x} (hx : |x| ≤ 1) : |g.offset s x| ≤ g.σ := by
  unfold offset
  split
  · rw [abs_mul, abs_of_pos g.sig]
    exact mul_le_of_le_one_right g.sig.le hx
  · exact abs_zero.le.trans g.sig.le

theorem offset_lip (s x y) : dist (g.offset s x) (g.offset s y) ≤ dist x y := by
  unfold offset
  split
  · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos g.sig]
    exact mul_le_of_le_one_left (abs_nonneg _) g.small
  · exact (dist_self _).le.trans dist_nonneg

theorem inputFits {e x} (hx : g.Admits e x)
    (hp : |g.prim x.1.1 e.side (e.i+1)| ≤ g.σ) :
    g.Fits e (g.input e x) := by
  obtain ⟨h₁, h₂⟩ := duo_box hx.pose
  refine ⟨hx.mass, abs_le.mp h₂, ?_, ?_, g.clip_le _⟩
  · rintro (_|_)
    · rw [Slot.near_enc]
      exact hx.near
    · rw [Slot.far_enc]
      exact hx.far
  · exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
      (add_le_add (g.offset_le _ h₁) hp)) (g.clip_le _)).trans (by linarith [g.sig]))

end Stage

/-! ## Primitive estimates -/

namespace Sample
variable {E : Echo} (g : Sample B E)

theorem primitive {m : E → Mass D.Body} {d : E → ℝ}
    (hm : ∀ᶠ a in E.l, ‖m a - B.m‖ ≤ (g a).δ) (hf : E.Fee m d)
    (s : E.Base → Side) (i : E.Base → ℕ) :
    E.Small (fun a => (g a).prim (m a) (s a) (i a)) (fun a => (g a).σ ^ 4) ∧
    E.Fee (fun a => (g a).prim (m a) (s a) (i a)) (fun a => (g a).M * d a) := by
  let t (j : ℕ) (a : E) := (g a).drift (m a) ⟨s a, Block.start B.t.K (i a) + j⟩
  have ht (n : ℕ) :
      E.Small (fun a => ∑ j ∈ Finset.range n, t j a) (fun a => (g a).σ ^ 4) ∧
      E.Fee (fun a => ∑ j ∈ Finset.range n, t j a) (fun a => (g a).M * d a) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨by growth, .const _⟩
    | succ n ih =>
      let e (a : E.Base) := Edge.mk (s a) (Block.start B.t.K (i a) + n)
      have hp := g.general (e := e) (x := fun a => (g a).dummy (e a) (m a))
        (hm.mono fun a ha => (g a).dummyFits _ ha) (hf.pair (.const _))
        (.fixed (fun a => (g a).dummyW (e a))) (.const _) (.const _)
      simp only [Finset.sum_range_succ]
      exact ⟨ih.1.add hp.ψ, ih.2.add hp.ψFee⟩
  obtain ⟨n, hn⟩ := E.finite (fun a => (⟨i a % B.t.K, Nat.mod_lt _ B.period⟩ : Fin B.t.K))
  have he : ∀ᶠ (a : E) in E.l, -(∑ j ∈ Finset.range n.val, t j a) =
      (g a).prim (m a) (s a) (i a) :=
    hn.mono fun _ h => by rw [← h]; rfl
  exact ⟨by growth [he, (ht n).1], (ht n).2.neg.cong he⟩

variable {g} {e : E.Base → Edge} {x : E → Bare D}

theorem twistNear (hf : ∀ᶠ (a : E) in E.l, (g a).Fits (e a) (x a))
    (hm : ∀ᶠ a in E.l, (x a).m = B.m) :
    E.Near (fun a => (g a).ψ (e a) (x a)) (fun a => ((g a).test (e a)).twist)
      (fun a => (g a).σ ^ 4 * B.ρ ^ (e a).i) := by
  obtain ⟨_, _, _, hp⟩ := g.somePace hf
  refine hp.ψNear.weaken ?_
  unfold Stage.err
  growth [hm]

variable (g)

theorem driftNear (e : E.Base → Edge) :
    E.Near (fun a => (g a).drift B.m (e a)) (fun a => ((g a).test (e a)).twist)
      (fun a => (g a).σ ^ 4 * B.ρ ^ (e a).i) :=
  twistNear (.of_forall fun a => (g a).dummyFits _ (by simpa using (g a).delta.le))
    (.of_forall fun _ => rfl)

/-- Block totals are small with exponential decay, since the test
assignment has this property and the dummy solves perturb per
edge by such an amount. -/
theorem block (s : E.Base → Side) (i : E.Base → ℕ) :
    E.Small (fun a => Block.total B.t.K (fun j => (g a).drift B.m ⟨s a, j⟩) (i a))
      (fun a => (g a).σ ^ 4 * B.ρ ^ i a) := by
  let k a := Block.start B.t.K (i a)
  let e a j := Edge.mk (s a) (k a + j)
  have hn (n : ℕ) :
      E.Near (fun a => ∑ j ∈ Finset.range n, (g a).drift B.m (e a j))
        (fun a => ∑ j ∈ Finset.range n, ((g a).test (e a j)).twist)
        (fun a => (g a).σ ^ 4 * B.ρ ^ k a) := by
    unfold Echo.Near
    simp only [← Finset.sum_sub_distrib]
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; growth
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      refine ih.add ((g.driftNear fun a => e a n).weaken ?_)
      change E.Small (fun a => (g a).σ ^ 4 * B.ρ ^ (k a + n)) _
      simp only [pow_add]
      growth
  have ht : ∀ᶠ (a : E) in E.l,
      |∑ j ∈ Finset.range B.t.K, ((g a).test (e a j)).twist| ≤ (g a).σ ^ 4 * B.ρ ^ k a :=
    g.good.mono fun a h => h.fits.block (s a) _
  have hp (a : E) : B.ρ ^ k a * B.ρ ^ B.t.K ≤ B.ρ ^ i a := by
    rw [← pow_add]
    refine pow_le_pow_of_le_one B.rate.le B.rate_lt.le ?_
    exact (Block.plus B.t.K (i a)).ge.trans (Nat.add_le_add_left (Nat.mod_lt _ B.period).le _)
  change E.Small (fun a => ∑ j ∈ Finset.range B.t.K, (g a).drift B.m (e a j)) _
  growth [hn B.t.K, ht, hp, g.decay k, pow_pos B.rate B.t.K]

variable {g}

/-- Cancellation gives decay of the increment on true mass,
including at the block boundary where the primitive resets. -/
theorem cancel (hf : ∀ᶠ (a : E) in E.l, (g a).Fits (e a) (x a))
    (hm : ∀ᶠ a in E.l, (x a).m = B.m) :
    E.Small (fun a => (g a).ψ (e a) (x a) + (g a).prim B.m (e a).side ((e a).i+1) -
        (g a).prim B.m (e a).side (e a).i)
      (fun a => (g a).σ ^ 4 * B.ρ ^ (e a).i) := by
  have hs : E.Small (fun a => (g a).drift B.m (e a) +
        (g a).prim B.m (e a).side ((e a).i+1) - (g a).prim B.m (e a).side (e a).i)
      (fun a => (g a).σ ^ 4 * B.ρ ^ (e a).i) :=
    (Asymptotics.isBigO_of_le _ fun a : E => Block.step B.period
      (fun j => (g a).drift B.m ⟨(e a).side, j⟩) (e a).i).trans
      (g.block (fun a => (e a).side) (fun a => (e a).i))
  have hn := twistNear hf hm
  have hd := g.driftNear e
  unfold Echo.Near at hn hd
  apply ((hn.sub hd).add hs).congr_left
  intro a
  abel

end Sample

/-! ## Local estimates -/

namespace Sample
variable {E : Echo} (g : Sample B E)

theorem clip {x d} (hx : E.Fee x d) : E.Fee (fun a => (g a).clip (x a)) d :=
  hx.of_dist (C := 1) (.of_forall fun _ => by rw [one_mul]; exact Stage.clip_lip ..)

theorem offset {x d} (s : E.Base → Side) (hx : E.Fee x d) :
    E.Fee (fun a => (g a).offset (s a) (x a)) d :=
  hx.of_dist (C := 1) (.of_forall fun _ => by rw [one_mul]; exact Stage.offset_lip ..)

variable {e : E.Base → Edge} {x : E → Local D} {d b p : E → ℝ}
variable (hx : ∀ᶠ (a : E) in E.l, (g a).Admits (e a) (x a))

include hx

theorem inputFits : ∀ᶠ (a : E) in E.l, (g a).Fits (e a) ((g a).input (e a) (x a)) := by
  have hp := g.primitive (hx.mono fun _ h => h.mass) (.refl _) (fun a => (e a).side)
    (fun a => (e a).i+1)
  have hp' : ∀ᶠ (a : E) in E.l, |(g a).prim (x a).1.1 (e a).side ((e a).i+1)| ≤ (g a).σ := by
    growth [hp.1, g.rates]
  exact (hx.and hp').mono fun a h => (g a).inputFits h.1 h.2

theorem inputGeneral (hd : E.Fee x d) :
    g.Pace e (fun a => (g a).input (e a) (x a))
      (fun a => (g a).M * d a) (fun a => (g a).M * d a) d := by
  refine g.general (g.inputFits hx) (hd.fst.fst.pair hd.snd.fst.snd) hd.fst.snd ?_
    (g.clip hd.snd.snd.snd)
  have hf := hd.weaken (v := fun a => (g a).M * d a) (by growth [g.high])
  exact ((g.offset (fun a => (e a).side) hf.snd.fst.fst).add
    (g.primitive (hx.mono fun _ h => h.mass) hd.fst.fst (fun a => (e a).side)
      (fun a => (e a).i+1)).2).add (g.clip hf.snd.snd.fst)

/-- Given pace at input, increments have the fine fee `M p`. -/
theorem inc (hp : g.Pace e (fun a => (g a).input (e a) (x a)) d b p) :
    E.Fee (fun a => (g a).inc (e a) (x a)) (fun a => (g a).M * p a) := by
  have h := g.primitive (hx.mono fun _ h => h.mass) hp.m (fun a => (e a).side)
  exact ((hp.ψFee.add (h (fun a => (e a).i+1)).2).sub (h (fun a => (e a).i)).2).pair
    (hp.zerr.2.weaken (by growth [hp.pre, g.high]))

variable (hm : ∀ᶠ a in E.l, (x a).1.1 = B.m)
include hm

theorem inputGenuine
    (hW : ∀ᶠ a in E.l, (x a).1.2 = (x a.alt).1.2)
    (hd : E.Fee (fun a => (x a).2) d)
    (hv : E.Fee (fun a => (x a).2.1.1) b)
    (hy : E.Fee (fun a => (x a).2.2.1) b)
    (hb : E.Small b d) (hl : E.Small (fun a => (g a).zeroRate * d a) b) :
    g.Pace e (fun a => (g a).input (e a) (x a)) d b
      (fun a => (g a).eps (e a).i ^ 2 * d a) := by
  refine g.genuine (g.inputFits hx) hm hW hd.fst.snd ?_ (g.clip hd.snd.snd) hb hl
  have hp : E.Fee (fun a => (g a).prim (x a).1.1 (e a).side ((e a).i+1)) b :=
    (Echo.Fee.fixed (fun a => (g a).prim B.m (e a).side ((e a).i+1))).cong
      (hm.mono fun _ h => by rw [h])
  exact ((g.offset (fun a => (e a).side) hv).add hp).add (g.clip hy)

theorem small :
    E.Small (fun a => (g a).inc (e a) (x a)) (fun a => (g a).σ ^ 4 * B.ρ ^ (e a).i) := by
  obtain ⟨_, _, _, hp⟩ := g.somePace (g.inputFits hx)
  unfold Stage.inc
  refine Echo.Small.pair ((cancel hp.fits hm).congr' ?_ (.refl ..))
    (hp.zerr.1.trans (by growth [g.rates, g.epsLim e, g.eps_mul (fun a => (e a).i)]))
  filter_upwards [hm] with a ha
  rw [ha]

end Sample

namespace Stage
variable (g : Stage B)

/-- Uniform estimates on a stage, giving in particular the
Lipschitz control for contraction at true mass. -/
structure Stable : Prop where
  good : g.Good
  laws (e x) : g.Fits e x → g.Laws e x
  input {e x} : g.Admits e x → g.Fits e (g.input e x)
  decay {e x} : g.Admits e x → x.1.1 = B.m → ‖g.inc e x‖ ≤ g.σ ^ 3 * B.ρ ^ e.i
  trueLip {e x y} : g.Admits e x → g.Admits e y → x.1.1 = B.m → x.1 = y.1 →
    dist (g.inc e x) (g.inc e y) ≤ g.eps e.i * dist x y
  lip {e x y} : g.Admits e x → g.Admits e y →
    dist (g.inc e x) (g.inc e y) ≤ g.M / g.σ * dist x y
  read {e x y} : g.Admits e x → g.Admits e y →
    dist (g.read e x) (g.read e y) ≤ g.tax e.near ^ 5 * dist x y

end Stage

theorem Sample.taxSlot {E : Echo} (g : Sample B E) (e : E.Base → Edge) (s : Slot) :
    E.Small (fun a => (g a).tax (s.enc (e a))) (fun a => (g a).tax (e a).near) := by
  cases s
  · simp only [Slot.near_enc]
    growth
  · simp only [Slot.far_enc]
    growth [g.good.mono fun a h => h.tax_far (e a)]

theorem Study.stable (B : Study D r) : ∀ᶠ g in B.late, g.Stable := by
  have hall : ∀ᶠ g in B.late, ∀ e x y, g.Admits e x ∧ g.Admits e y →
      g.Fits e (g.input e x) ∧
      dist (g.inc e x) (g.inc e y) ≤ g.M / g.σ * dist x y ∧
      dist (g.read e x) (g.read e y) ≤ g.tax e.near ^ 5 * dist x y := by
    refine Study.two (fun _ _ _ _ h => h.symm) ?_
    intro E g e x h
    have hx := h.mono fun _ h => h.1
    have hp := g.inputGeneral hx (.refl x)
    refine hp.fits.and (((g.inc hx hp).upgrade fun z hz => by growth [hz, g.rates]).and ?_)
    have ht : ∀ᶠ (a : E) in E.l, ∀ s,
        dist ((g a).tip (e a) ((g a).input (e a) (x a)) s)
          ((g a).tip (e a) ((g a).input (e a) (x a.alt)) s) ≤
            (g a).tax (e a).near ^ 5 * dist (x a) (x a.alt) :=
      eventually_all.mpr fun s => (hp.tip s).2.upgrade fun z hz => by
        growth [hz, g.rates, g.taxSlot e s, g.tax (fun a => (e a).near)]
    exact ht.mono fun a h => (dist_pi_le_iff
      (mul_nonneg (pow_nonneg ((g a).tax_pos _).le _) dist_nonneg)).mpr fun s =>
        h (slot (e a).side s)
  have ht : ∀ᶠ g in B.late, ∀ e x y, g.Admits e x ∧ g.Admits e y ∧ x.1.1 = B.m ∧ x.1 = y.1 →
      ‖g.inc e x‖ ≤ g.σ ^ 3 * B.ρ ^ e.i ∧
      dist (g.inc e x) (g.inc e y) ≤ g.eps e.i * dist x y := by
    refine Study.two (fun _ _ _ _ ⟨hx, hy, hm, he⟩ => ⟨hy, hx, by rwa [← he], he.symm⟩) ?_
    intro E g e x h
    have hx := h.mono fun _ h => h.1
    have hm := h.mono fun _ h => h.2.2.1
    have hd := (Echo.Fee.refl x).snd
    have hp := g.inputGenuine hx hm (h.mono fun _ h => congrArg Prod.snd h.2.2.2) hd
      hd.fst.fst hd.snd.fst (by growth) (by growth [g.zeroRate])
    refine Eventually.and ?_ ((g.inc hx hp).upgrade fun z hz => by
      growth [hz, g.rates, g.eps (fun a => (e a).i)])
    growth [g.small hx hm, g.rates, g.decay (fun a => (e a).i)]
  filter_upwards [B.good, B.laws, hall, ht] with g hg hl ha ht
  exact ⟨hg, hl, fun hx => (ha _ _ _ ⟨hx, hx⟩).1,
    fun hx hm => (ht _ _ _ ⟨hx, hx, hm, rfl⟩).1,
    fun hx hy hm he => (ht _ _ _ ⟨hx, hy, hm, he⟩).2,
    fun hx hy => (ha _ _ _ ⟨hx, hy⟩).2.1,
    fun hx hy => (ha _ _ _ ⟨hx, hy⟩).2.2⟩

/-!
## Exact half solutions

Now apply the infinite half-line solver (`Green`). The scale for
linear transfer is chosen to transport axial momentum in encounter
units with the additional rescaling by epsilon-squared. The small
increments give a contracting problem while the relative scale in
the coordinate change keeps the poles close to the ideal seeds.
-/

namespace Stage

variable (g : Stage B)

structure Calm : Prop extends g.Stable where
  drift : g.zeroRate * (1 - B.ρ)⁻¹ ≤ 1 / 2
  size : g.σ ^ 3 * (1 - B.ρ)⁻¹ ≤ g.σ ^ 2

def Band (W : ℤ → Wide D) := ∀ i, ‖W i - B.band i‖ ≤ g.δ

def state (W : ℤ → Wide D) (p : Duo) := g.model.states g.w B.m W p

/-- Exact center inputs. -/
def middle (W : ℤ → Wide D) (p : Duo) : Central D := (B.m, p, fun s => g.state W p s 0)

def discrepancy (W : ℤ → Wide D) (p : Duo) := g.center (g.middle W p)

/-- Exact inputs. -/
def actual (W : ℤ → Wide D) (p : Duo) (e : Edge) :=
  arg e B.m W p (g.state W p e.side (e.i+1))

def flight (W : ℤ → Wide D) (p : Duo) (e : Edge) := g.input e (g.actual W p e)

variable {W : ℤ → Wide D} {p p' : Duo}

theorem usual (hW : g.Band W) (hp : ‖p‖ ≤ 1) (e y) : g.Admits e (arg e B.m W p y) :=
  ⟨by simpa only [arg, sub_self, norm_zero] using g.delta.le, hp, hW _, hW _⟩

theorem actual_ok (hW : g.Band W) (hp : ‖p‖ ≤ 1) (e) :
    g.Admits e (g.actual W p e) :=
  g.usual hW hp _ _

theorem middle_ok (hp : ‖p‖ ≤ 1) : g.AtCenter (g.middle W p) :=
  ⟨by simpa only [middle, sub_self, norm_zero] using g.delta.le, hp⟩

theorem budget : Green.Cost 0 g.eps (g.zeroRate * (1 - B.ρ)⁻¹) := by
  rw [show g.eps = (fun i => g.zeroRate * B.ρ ^ i) from funext g.eps_mul]
  exact (Green.Cost.geometric B.rate.le B.rate_lt).mul_left (g.eps_pos 0).le

namespace Good

variable {g} (h : g.Good)
include h

theorem decay : Decay g.w.toTheme B.ρ := h.theme.symm ▸ B.valid.decay

theorem scale_pos (s i) : 0 < g.scale s i :=
  inv_pos.mpr (mul_pos (h.decay.weight_pos ..) (pow_pos (pow_pos B.rate _) _))

theorem ratio (s i) : g.scale s i / g.scale s (i+1) = g.mu ⟨s, i⟩ := by
  have hp := h.decay.weight_pos s i
  have hp' := pow_pos B.rate i
  have hg : 0 < (g.w.out ⟨s, i⟩).2 := h.decay.pos _
  rw [scale, scale, weight_succ, pow_succ B.ρ i, mu]
  field_simp

theorem monotone (s) : Monotone (g.scale s) := by
  refine monotone_nat_of_le_succ fun i => (div_le_one (h.scale_pos s (i+1))).mp ?_
  rw [h.ratio, mu, div_eq_mul_inv]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (h.decay.pos _).le)
    (pow_le_one₀ B.rate.le B.rate_lt.le)).trans ((h.decay.bound _).trans B.rate_lt.le)

/-- Action magnitude is common to both sides of an encounter. -/
theorem same_A {e e' : Edge} {s s' : Slot} {x x' : Bare D} {u : ℝ}
    (he : s.enc e = s'.enc e')
    (hx : x.1 = (B.m, u)) (hx' : x'.1 = (B.m, u)) (hu : u ∈ Icc (-1) 1) :
    g.A e x s = g.A e' x' s' := by
  unfold A Study.site wish
  rw [he, hx, hx']
  have hi := h.scene.action u hu (s.enc e) (s.side e.side) (s'.side e'.side)
  have hl : edgeAt (s.enc e) (s.side e.side) = e := e.edgeAt_enc _
  have hr : edgeAt (s'.enc e') (s'.side e'.side) = e' := e'.edgeAt_enc _
  rw [hl, he, hr] at hi
  rw [hi]

end Good

theorem dist_arg (e m) (W : ℤ → Wide D) (p p' x y) :
    dist (arg e m W p x) (arg e m W p' y) = max (dist p p') (dist x y) := by
  rw [arg, arg, Prod.dist_eq]
  dsimp only
  rw [dist_self, max_eq_right dist_nonneg]
  exact Prod.dist_eq

namespace Calm

variable {g} (h : g.Calm) (hW : g.Band W) (hp : ‖p‖ ≤ 1)
include h hW hp

theorem fit (e) : g.Fits e (g.flight W p e) := h.input (g.actual_ok hW hp e)

theorem law (e) : g.Laws e (g.flight W p e) := h.laws _ _ (h.fit hW hp e)

theorem increment (hp' : ‖p'‖ ≤ 1) (s i x y) :
    ‖g.model.increments g.w B.m W p s i x - g.model.increments g.w B.m W p' s i y‖ ≤
      g.eps i * max (dist p p') (dist x y) := by
  have hi := h.trueLip (g.usual hW hp ⟨s, i⟩ x) (g.usual hW hp' ⟨s, i⟩ y) rfl rfl
  rw [dist_arg] at hi
  rw [← dist_eq_norm_sub]
  exact hi

theorem bounds (s) :
    Green.Bounds (g.scale s) (g.model.increments g.w B.m W p s) (g.σ ^ 2) g.eps := by
  refine ⟨h.good.scale_pos s, h.good.monotone s, ?_, fun i => (g.eps_pos i).le, ?_,
    g.budget.weaken h.drift⟩
  · intro x
    exact (((Green.Cost.geometric B.rate.le B.rate_lt).mul_left
      (pow_nonneg g.sig.le 3)).mono fun i _ => h.decay (g.usual hW hp ⟨s, i⟩ _) rfl).weaken h.size
  · intro i x y
    have hi := h.increment hW hp hp s i x y
    rwa [dist_self, max_eq_right dist_nonneg, dist_eq_norm_sub] at hi

theorem state_le (s i) : ‖g.state W p s i‖ ≤ g.σ ^ 2 :=
  (h.bounds hW hp s).norm_le i

theorem unclipped (s i) :
    g.clip (g.state W p s i).1 = (g.state W p s i).1 ∧
      g.clip (g.state W p s i).2 = (g.state W p s i).2 := by
  have hb : g.σ ^ 2 ≤ g.σ := by
    rw [sq]
    exact mul_le_of_le_one_right g.sig.le g.small
  obtain ⟨ha, hb⟩ := duo_box ((h.state_le hW hp s i).trans hb)
  exact ⟨g.clip_eq ha, g.clip_eq hb⟩

theorem state_lip (hp' : ‖p'‖ ≤ 1) (s i) :
    dist (g.state W p s i) (g.state W p' s i) ≤
      2 * (g.zeroRate * (1 - B.ρ)⁻¹ * dist p p') := by
  rw [dist_eq_norm_sub]
  refine (h.bounds hW hp s).compare (h.bounds hW hp' s) (fun x =>
    ((g.budget.tail i).mul_right dist_nonneg).mono fun j _ => ?_)
  have hi := h.increment hW hp hp' s j (x (j+1)) (x (j+1))
  rwa [dist_self, max_eq_left dist_nonneg] at hi

theorem step (e : Edge) :
    g.state W p e.side e.i =
      ((g.state W p e.side (e.i+1)).1, g.mu e * (g.state W p e.side (e.i+1)).2) +
      g.inc e (g.actual W p e) := by
  have hs := (h.bounds hW hp e.side).step e.i
  rw [Green.transfer, h.good.ratio] at hs
  exact hs

/-- Near-end pole expressed via the state there. -/
theorem pole (e : Edge) :
    (g.tip e (g.flight W p e) .near).pole =
      B.gauge.pose (g.U e (g.flight W p e),
        g.angle B.m e.side e.i p.1 (g.state W p e.side e.i).1,
        g.eps e.i ^ 2 * (g.clip (g.state W p e.side e.i).2 /
          g.A e (g.flight W p e) .near)) := by
  let x := g.flight W p e
  obtain ⟨hn₁, hn₂⟩ := h.unclipped hW hp e.side e.i
  obtain ⟨hf₁, hf₂⟩ := h.unclipped hW hp e.side (e.i+1)
  have hφ : g.angle B.m e.side e.i p.1 (g.state W p e.side e.i).1 =
      x.φ + g.ψ e x := by
    change _ = g.angle B.m e.side (e.i+1) p.1 (g.state W p e.side (e.i+1)).1 + _
    rw [angle, angle, hn₁, hf₁, h.step hW hp e, Prod.fst_add]
    change _ + ((g.state W p e.side (e.i+1)).1 +
      (g.ψ e x + g.prim B.m e.side (e.i+1) - g.prim B.m e.side e.i)) = _
    abel
  have hz : (g.state W p e.side e.i).2 = g.mu e * x.z + g.zerr e x := by
    change _ = _ * g.clip (g.state W p e.side (e.i+1)).2 + _
    rw [hf₂, h.step hW hp e]
    rfl
  rw [hφ, hn₂, hz]
  exact (h.law hW hp e).near h.good (h.fit hW hp e) rfl

theorem sew (e : Edge) :
    let n : Edge := ⟨e.side, e.i+1⟩
    (g.tip e (g.flight W p e) .far).pole = (g.tip n (g.flight W p n) .near).pole ∧
      g.J e (g.flight W p e) .far = g.J n (g.flight W p n) .near := by
  intro n
  have ha : g.A e (g.flight W p e) .far = g.A n (g.flight W p n) .near :=
    h.good.same_A (by rw [Slot.far_enc, Slot.near_enc]; rfl)
      rfl rfl (h.fit hW hp e).u
  have he : (g.tip e (g.flight W p e) .far).pole = (g.tip n (g.flight W p n) .near).pole := by
    rw [(h.law hW hp e).far, ha, h.pole hW hp]
    rfl
  exact ⟨he, congrArg₂ (· • ·) ha (congrArg _ he)⟩

theorem central (s : Side) :
    (g.tip ⟨s, 0⟩ (g.flight W p ⟨s, 0⟩) .near).pole = g.pole (g.middle W p) s := by
  rw [h.pole hW hp]
  dsimp only
  rw [angle, g.prim_zero, add_zero]
  rfl

theorem central_axis (s : Side) :
    ⟪g.J ⟨s, 0⟩ (g.flight W p ⟨s, 0⟩) .near, axis D.d 0⟫ = g.axisVal (g.middle W p) s := by
  rw [axisVal, ← h.central hW hp]
  rfl

end Calm
end Stage

theorem Study.calm (B : Study D r) : ∀ᶠ g in B.late, g.Calm := by
  have ht : Tendsto Stage.zeroRate B.late (𝓝 0) := by
    growth [B.absorbs (fun _ => 1)]
  have hs : ∀ᶠ g in B.late, g.zeroRate * (1 - B.ρ)⁻¹ ≤ 1 / 2 ∧
      g.σ ^ 3 * (1 - B.ρ)⁻¹ ≤ g.σ ^ 2 := by growth [ht, B.sigma_late]
  exact (B.stable.and hs).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

namespace Sample
variable {E : Echo} (g : Sample B E)

theorem calm : ∀ᶠ (a : E) in E.l, (g a).Calm := g.late.eventually B.calm

theorem mu (e : E.Base → Edge) : E.Bdd (fun a => (g a).mu (e a)) := by
  unfold Stage.mu
  simp only [div_eq_mul_inv]
  have he : ∀ᶠ (a : E) in E.l, 0 < ((g a).w.out (e a)).2 ∧ ((g a).w.out (e a)).2⁻¹ ≤ B.ρ :=
    g.good.mono fun _ h => ⟨h.decay.pos _, h.decay.bound _⟩
  growth [he]

variable {g}

theorem Pace.pole {e x d b p} (h : g.Pace e x d b p)
    (hm : ∀ᶠ a in E.l, (x a).m = B.m) (s : Slot) :
    E.Lim (fun a => ((g a).decor (e a) (x a)).pole s) (poleSeed D.d) := by
  rw [← B.valid.gauge.pose_seed]
  have ht := B.valid.gauge.pose.analyticAt.continuousAt.tendsto
  cases s with
  | near =>
    obtain ⟨_, ha, ha'⟩ := h.A .near
    have hφ : E.Lim (fun a => (x a).φ + (g a).ψ (e a) (x a)) 0 := by
      growth [h.farRoll.lim, h.ψ, g.sig]
    have hz : E.Lim (fun a => (g a).eps (e a).i ^ 2 *
        (((g a).mu (e a) * (x a).z + (g a).zerr (e a) (x a)) / (g a).A (e a) (x a) .near)) 0 := by
      growth [h.axial.lim, h.zerr.1, g.mu e, g.epsLim e, ha, ha'.lim]
    apply (ht.comp (h.U.lim.prodMk_nhds (hφ.prodMk_nhds hz))).congr'
    filter_upwards [g.good, h.laws, h.fits, hm] with a hg hl hf hm
    exact (hl.near hg hf hm).symm
  | far =>
    exact (ht.comp (h.U.lim.prodMk_nhds
      (h.farRoll.lim.prodMk_nhds h.thinTrack.snd.lim))).congr'
        (h.laws.mono fun _ hl => hl.far.symm)

/-- Admissible route inputs sampled with the placement stable
across change. -/
structure Route (g : Sample B E) (W : E.Base → ℤ → Wide D) (p : E → Duo) : Prop where
  band : ∀ᶠ (a : E) in E.l, (g a).Band (W a)
  pose : ∀ᶠ a in E.l, ‖p a‖ ≤ 1

namespace Route
variable {W : E.Base → ℤ → Wide D} {p : E → Duo} {d b : E → ℝ} (h : g.Route W p)
include h

theorem state_small (s : E.Base → Side) (i : E.Base → ℕ) :
    E.Small (fun a => (g a).state (W a) (p a) (s a) (i a)) (fun a => (g a).σ ^ 2) := by
  growth [(g.calm.and (h.band.and h.pose)).mono fun a h => h.1.state_le h.2.1 h.2.2 (s a) (i a)]

theorem state (hp : E.Fee p d) (s : E.Base → Side) (i : E.Base → ℕ) :
    E.Fee (fun a => (g a).state (W a) (p a) (s a) (i a)) (fun a => (g a).zeroRate * d a) := by
  unfold Echo.Fee
  change E.Small (fun a => dist ((g a).state (W a) (p a) (s a) (i a))
    ((g a).state (W a) (p a.alt) (s a) (i a))) _
  growth [hp, ((g.calm.and h.band).and (h.pose.and (E.alt.eventually h.pose))).mono fun a h =>
    h.1.1.state_lip h.1.2 h.2.1 h.2.2 (s a) (i a)]

theorem pace (hp : E.Fee p d) (hv : E.Fee (fun a => (p a).1) b)
    (hb : E.Small b d) (hl : E.Small (fun a => (g a).zeroRate * d a) b)
    (e : E.Base → Edge) :
    g.Pace e (fun a => (g a).flight (W a) (p a) (e a)) d b
      (fun a => (g a).eps (e a).i ^ 2 * d a) := by
  have hs := (h.state hp (fun a => (e a).side) (fun a => (e a).i + 1)).weaken hl
  exact g.inputGenuine ((h.band.and h.pose).mono fun a h => (g a).actual_ok h.1 h.2 (e a))
    (.of_forall fun _ => rfl)
    -- Explicit common value to avoid a defeq exploring unrelated state fields.
    (.of_forall fun a => Eq.refl (W a (e a).near, W a (e a).far))
    (hp.pair (hs.weaken hb)) hv hs.fst hb hl

theorem ordinary (hp : E.Fee p d) (e : E.Base → Edge) :
    g.Pace e (fun a => (g a).flight (W a) (p a) (e a)) d d
      (fun a => (g a).eps (e a).i ^ 2 * d a) :=
  h.pace hp hp.fst (by growth) (by growth [g.zeroRate]) e

end Route
end Sample
end OAI.MathematicalPhysics.NewtonianGravity.One.Match
