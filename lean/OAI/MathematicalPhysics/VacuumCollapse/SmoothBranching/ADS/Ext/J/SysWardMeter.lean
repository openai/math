module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pay.SysWardVoyage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerCard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Dispatch

/-!
# Physical delivery through the junction

Having prepared the data and obtained the Ward gain (`Voyage`),
we must still relate the physical densities and currents to what
we computed *in* the raw solve.

* III: general purpose calculation — formal evaluation of density
  and current; derivative error formula `over_cap`.
* IV: endgame. We isolate needed transmission accuracies as
  `Clockwork`, and modulo these finish delivery (notably quiet-edge
  constraint matching).
* V: apply III to get `Clockwork` in the voyage, hence
  unconditionally under the warm solution and pay hypotheses we get
  delivery (`WardLow`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section
open scoped XPay ZoomCalc.ZMove ZoomCalc.ZMove.Side

/-!
## III. Physical series for delivery

In the raw solve the graded density etc. are computed *before*
physical transmission (`Recovery.send`). To evaluate them, we
introduce a formal jet sheet at each point, keeping grades but
summing out frequencies with modulation. Compare:

* station series (`Wire`) -> this physical series, exactly through
  the degree cap, by the mont circuit;
* physical series -> actual field jet operations, up to evaluation
  errors, by the matching calculus.

The second step will require estimates on the graded jet coefficients;
we'll also have to check that the derivatives themselves match (some
off-diagonal phase terms can run over the cap). Here we prepare both
comparisons.
-/

section

open ZoomCalc

namespace Pay
open Pod Series Logic EE

/-! ### Evaluating ordinary sheets -/

section
variable [Zoom] {σ : Type} [Finite σ]
variable {n : ℕ} {q r w : ℝ}

/-- Anchoring the square root. Also the reference for ratio inversion. -/
structure Rooted (w : ℝ) (a : Sheet (Series σ KC)) (Λ : KC) (b : KM) : Prop where
  head : a.g.map (fun f => f 0) = b
  di : a.di = C b.det⁻¹
  base : a.base = C (KC.sqrt (-b.det))
  lam : a.lam = C Λ
  bg : Background w b
  lam_price : Price (-w) Λ

lemma Rooted.head_det {a : Sheet (Series σ KC)} {Λ b} (h : Rooted w a Λ b) :
    a.g.det 0 = b.det :=
  (det_zero _).trans (congrArg Matrix.det h.head)

lemma Rooted.good {a : Sheet (Series σ KC)} {Λ b} (h : Rooted w a Λ b) :
    a.Good := by
  rw [Sheet.Good, h.head_det, h.di, C_zero, inv_mul_cancel₀ h.bg.det_ne]

/-- The comparison required of the physical metric jet. -/
abbrev Jets (n : ℕ) (q r w : ℝ) (a : MJ (Series σ KC)) (g : MF) (X : K4) :=
  a.Pairs (Matches n q r w) (spotJet g X)

namespace Rooted
variable {a : Sheet (Series σ KC)} {Λ : KC} {b : KM} {X : K4} {g : MF}
  (h : Rooted w a Λ b) (k : Cutoff q r w)
  (m : Jets n q r w a.toMJ g X)

include k m

lemma rel : (k.rel n).mat 1 a.g (g X) := by
  intro i j
  change Matches _ _ _ (↑(1:ℕ)*w) _ _
  rw [Nat.cast_one, one_mul]
  exact m.g i j

lemma det : Matches n q r (4*w) a.g.det (g X).det := by
  have d := (k.rel n).det (rel k m)
  rw [Fintype.card_fin, mul_one] at d
  exact d

include h

lemma up : (k.rel n).mat 10 a.up (g X)⁻¹ := by
  have adj := (k.rel n).adjugate (rel k m)
  rw [Fintype.card_fin, mul_one] at adj
  rw [Sheet.up, invM, h.di, Matrix.inv_def, Ring.inverse_eq_inv]
  exact (k.rel n).smul_mat (p := 6) (k.inv (det k m) h.bg h.head_det) adj

lemma vol : (k.rel n).r 10 a.vol (KC.sqrt (-(g X).det)) := by
  rw [Sheet.vol, volM, h.di, h.base, ← map_half (C (σ := σ) (R := KC))]
  exact (k.rel n).mono (p := 7) (k.vol (det k m) h.bg h.head_det) (by decide)

omit h m [Zoom] in
private theorem ten : w ≤ 10*w := by linarith only [k.width]

lemma density :
    ∀ i j, Matches n q r (90*w) (a.density i j) (Raw.E Λ g X i j) := by
  have L := ten k
  have l : (k.rel n (σ := σ)).r 10 a.lam Λ := by
    rw [h.lam]; exact Matches.const (h.lam_price.mono (neg_le_neg L))
  rw [Sheet.density_eq]
  exact (k.rel n).density l (h.vol k m)
    (fun i j => (m.g i j).mono L) (h.up k m)
    (fun i j l => (m.dg i j l).mono L)
    (fun i j l l' => (m.ddg i j l l').mono L)

lemma current {v : MJ (Series σ KC)} {h' : MF}
    (j : Jets n q r w v h' X) :
    ∀ i, Matches n q r (60*w) (a.current v i)
      (Spot.boundary (Raw.vol g) g h' X i) := by
  rw [Sheet.current_eq]
  have L := ten k
  exact (k.rel n).boundary (h.vol k m) (h.up k m)
    (fun i j l => (m.dg i j l).mono L)
    (fun i k => (j.g i k).mono L) (fun i k l => (j.dg i k l).mono L)

end Rooted
end

/-! ### Realizing an encoded sheet -/

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {σ : Type} [Finite σ]

open Recovery (plume hoist)
open scoped ZoomCalc.Tablet FastAdd

/-- Physical realization as a series. Metric entry sheets are built by
mapping this over the jet. -/
def live (s : Stage) (n : ℕ) (v : Speed b) (X : K4) (f : Wick σ b) :
    Series (Tag σ) KC :=
  ⟨fun d => hoist s n v (f d) X⟩

variable {n : ℕ} {v : Speed b} {X : K4}

section

def Split (s : Stage) (n : ℕ) (v : Speed b) (X : K4) :=
  s.Valid ∧ n ≤ s.shelves ∧ Splitter b (plume s v · X)

variable (hs : Split s n v X)

variable [GenericTheory]

include hs

lemma mont_hoist {d : ℕ} {x : Coil} (hd : d ≤ n) (sp : Spun s b d x) :
    mont s b (plume s v · X) x X = hoist s n v (monitor s b x) X := by
  refine Ink.limit_countZ hs.2.1 ?_ ?_
  · have h := sp.stocked.lifts
    have hp := hs.2.2.lifts
    apply LiftsOn.integralZ_finite
    zmove [h, hp] <;> zside
  · intro m _ h
    rw [sp.stocked.vanish (not_le.mpr (hd.trans_lt h))]
    simp

namespace Split
variable [RecipeTheory]

def rel := (mont_circuit (X := X) (σ := Tag σ) hs.1 hs.2.2 hs.2.1).rel (.refl _)

lemma entries {f : Wick σ b} (h : ReadyToShip s f) :
    hs.rel.r 0 (send s f) (live s n v X f) := by
  intro d hd
  have d' := hd.trans hs.2.1
  have sp := h.shipped hs.1 _ d'
  refine ⟨sp, (mont_hoist hs hd sp).trans ?_⟩
  exact congrArg (hoist s n v · X) (h.read hs.1 d')

lemma eval {x : Wire σ} {y : Series (Tag σ) KC} {p : ℕ} (h : hs.rel.r p x y) :
    Series.eval n y = Recovery.send s n v (unspool s b x) X :=
  Finset.sum_congr rfl fun d h' =>
    let hd := MI.mem_cap.mp h'
    (h d hd).2.symm.trans (mont_hoist hs hd (h d hd).1)

variable {a : Sheet (Wick σ b)} (ha : a.Stamped s)
       (good : (a.map (live s n v X)).Good)
include ha good

lemma booklet :
    Trench.Booklet hs.rel 0 (a.encode s) (a.map (live s n v X)) where
  ga := ha.good
  gb := good
  di := hs.entries ha.di
  base := hs.entries ha.base
  lam := hs.entries ha.lam
  g i j := hs.entries (ha.g i j)
  dg i j k := hs.entries (ha.dg i j k)
  ddg i j k l := hs.entries (ha.ddg i j k l)

omit good ha [GenericTheory] in
lemma trench : Trench (hs.rel (σ := σ)) :=
  Circuit.trench _ _

lemma den (i j) :
    Series.eval n ((a.map (live s n v X)).density i j) =
      Recovery.send s n v (a.decodeDen s i j) X := by
  apply hs.eval (p := 90 * 0)
  have h := Trench.den (p := 0) (hs.trench (σ := σ)) (rebate_zero _) (hs.booklet ha good)
  rw [← Sheet.density_eq, ← Sheet.density_eq] at h
  exact h i j

lemma theta {j : MJ (Wick σ b)} (hj : j.Every (ReadyToShip s)) (i) :
    Series.eval n ((a.map (live s n v X)).current (j.map (live s n v X)) i) =
      Recovery.send s n v (a.decodeTheta s j i) X := by
  apply hs.eval (p := 60 * 0)
  have h := Trench.theta (p := 0) (hs.trench (σ := σ)) (rebate_zero _) (hs.booklet ha good)
    (v := j.map (send s)) (w := j.map (live s n v X))
    (fun k l => hs.entries (hj.g k l))
    (fun k l l' => hs.entries (hj.dg k l l'))
  rw [← Sheet.current_eq, ← Sheet.current_eq] at h
  exact h i

end Split
end

section
variable [GenericTheory] {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V]
  [Cart V] [Module KC V]

lemma hoist_empty {f : Ink b.Wave → Beat → K4 → V}
    (h : ∀ m, m ≠ 0 → ∀ i, f m i X = 0) :
    hoist s n v f X = ∫ᶻ i, f 0 i X ∂s.beats := by
  unfold hoist Recovery.total
  rw [Ink.counts_countZ.single (a := 0) (by simp)]
  · simp [Recovery.plume_zero]
  · intro m _ hm; simp [h m hm]

lemma hoist_origin {f : Ink b.Wave → Beat → K4 → V}
    (h : ∀ m i, ¬ (m = 0 ∧ i = 0) → f m i X = 0) :
    hoist s n v f X = f 0 0 X :=
  (hoist_empty (fun _ hm _ => h _ _ (fun eq => hm eq.1))).trans
    (s.counts_beats.single (s.allows_zero.mem_beats le_rfl)
      (fun _ _ hi => h _ _ (fun eq => hi eq.2)))

lemma live_unit (s : Stage) (n : ℕ) (v : Speed b) (X : K4) (x : K4 → KC) :
    live s n v X (unit b (σ := σ) x) = C (x X) := by
  ext1 d
  classical
  change hoist _ _ v (unit b x d) X = _
  rw [hoist_origin]
  · by_cases h : d = 0 <;> simp [unit, Resting, C_apply, h]
  · intro m i h
    simp [unit, Resting, h]

end

omit [Request] [Design] [Forecast] in
private lemma mu_match {G : Rest} {w} (bg : Background w (G.gc X)) :
    KC.sqrt (-(G.gc X).det) = G.mu X := by
  have d : (G.gc X).det = ((G.g X).det : KC) :=
    ((algebraMap K KC).map_det _).symm
  have neg := bg.negative
  rw [d] at neg ⊢
  have hn : (G.g X).det < 0 := by simpa using neg
  rw [← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr hn), ← abs_of_neg hn]
  rfl

section
variable (R : Drive s b)
variable {e : ℤˣ} {g : Shelf σ b MF} {q r w : ℝ}

def booth (n : ℕ) (v : Speed b) (X : K4) (g : Shelf σ b MF) : Sheet (Series (Tag σ) KC) :=
  (R.slate g).map (live s n v X)

variable [GenericTheory]

lemma booth_root (bg : Background w (R.pen.gc X)) (l : Price (-w) R.pen.lam)
    (base : g 0 = R.constant e (0 : Degree σ)) :
    Rooted w (booth R n v X g) R.pen.lam (R.pen.gc X) where
  di := live_unit ..
  lam := live_unit ..
  bg := bg
  lam_price := l.ofK
  head := by
    ext1 i j
    change hoist _ _ v (fun m k X => g 0 m k X i j) X = _
    rw [base, hoist_origin]
    · rw [Drive.constant_zero]
    · intro m k h
      rw [Drive.constant_def, ite_eq_right (fun he => h he.2)]
      rfl
  base := by
    refine (live_unit ..).trans (congrArg C ?_)
    exact (mu_match bg).symm

variable [RecipeTheory]
variable {R} (hs : Split s n v X) (k : Cutoff q r w)
         (bg : Rooted w (booth R n v X g) R.pen.lam (R.pen.gc X))
         (mg : Jets n q r w (booth R n v X g).toMJ (Recovery.send s n v g) X)
         (ha : (R.slate g).Stamped s)

include hs k bg mg ha

lemma send_density :
    Price (q * (n + 1) + r - 90*w)
      (Recovery.send s n v (R.den g) X - Raw.E R.pen.lam (Recovery.send s n v g) X) := by
  intro i j
  rw [Matrix.sub_apply]
  have h := (bg.density k mg i j).err
  unfold booth at h
  rw [hs.den ha bg.good] at h
  have e : Recovery.send s n v (R.den g) X i j =
      Recovery.send s n v ((R.slate g).decodeDen s i j) X :=
    Recovery.map_send s n v X (R.den g) (Matrix.entryLinearMap KC KC i j)
  rw [e]; exact h

/-- Termwise infinitesimal phase shift. -/
def tilt (l : b.Wave → K) (g : Shelf σ b MF) : Shelf σ b MF :=
  fun d m => rollBy b l m • g d m

lemma send_current {l : b.Wave → K} (hj : (R.turn l g).Every (ReadyToShip s))
    (mv : Jets n q r w ((R.turn l g).map (live s n v X))
      (Recovery.send s n v (tilt l g)) X) :
    let h := Recovery.send s n v g
    Price (q * (n + 1) + r - 60*w)
      (Recovery.send s n v (R.bare (fun _ => g) l 1) X -
        Spot.boundary (Raw.vol h) h (Recovery.send s n v (tilt l g)) X) := by
  intro _ i
  rw [Pi.sub_apply]
  have h := (bg.current k mg mv i).err
  unfold booth at h
  rw [hs.theta ha bg.good hj] at h
  have e : Recovery.send s n v (R.bare (fun _ => g) l 1) X i =
      Recovery.send s n v ((R.slate g).decodeTheta s (R.turn l g) i) X :=
    Recovery.map_send s n v X (R.bare (fun _ => g) l 1) (LinearMap.proj (φ := fun _ => KC) i)
  rw [e]; exact h

end

/-! ### Transmitting derivatives

We give the exact boundary term from moving grades across the cap.
Assume speed decomposition. The velocity is

```
rho + Σ e, ∫ velocity e * pulse
```

(ink by ink). After beat summation, inserting the missing terms from
tag shifts exactly replaces the diagonal correction by a full rate
correction. Thus the error for the derivative is the price of the
missing terms *of the correction*, at the cap.
-/

structure Fueled (R : Drive s b) (v : Speed b) : Prop where
  speed m X :
    (v.rate s m.word (s.frame.t X) : KC) =
      (m.word.dot R.rho : K) + ∑ e, ∫ᶻ i, R.velocity e m i * pulse s i X ∂s.beats
  lifts e m : Lifts (R.velocity e m)
  allows e m i : R.velocity e m i ≠ 0 → s.Allows s.fullWidth i

section
variable (R : Drive s b) (f : Wick σ b)

private def offDiag : Wick σ b :=
  (fun d m i => (R.tail (lens s d) m i : KC) • f d m i) +
    ∑ e, fun d m => R.propel e m (f d m)

omit [Zoom] [Request] [Design] [Forecast] in
private lemma sum_tag {A : Type} [AddCommMonoid A] (t : Token) (x : Degree σ → A) (n : ℕ) :
    ∑ d ∈ MI.cap n, tag t x d =
      ∑ d ∈ MI.cap n with d.size < n, x d := by
  symm
  apply Finset.sum_of_injOn (· + Degree.ofToken t) (add_left_injective _).injOn
  · intro d hd
    have h := (Finset.mem_filter.mp hd).2
    exact MI.mem_cap.mpr (by rw [MI.size_add, Degree.ofToken, MI.size_basis]; exact h)
  · intro d hd h
    rcases tag_cases t x d with z | ⟨k, rfl, _⟩
    · exact z
    · have hk : k.size < n := by simpa [Degree.ofToken] using MI.mem_cap.mp hd
      exact (h ⟨k, Finset.mem_filter.mpr ⟨MI.mem_cap.mpr hk.le, hk⟩, rfl⟩).elim
  · exact fun _ _ => (tag_ofToken ..).symm

private lemma sum_fringe (n : ℕ) :
    ∑ d ∈ MI.cap n, R.fringe f d =
      ∑ d ∈ MI.cap n with d.size < n, offDiag R f d := by
  simp only [Drive.fringe, offDiag, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  rw [sum_tag]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [sum_tag]

/-- Difference to the diagonal correction. -/
def makeup (v : Speed b) (d : Degree σ) (m : Ink b.Wave) (i : Beat) (X : K4) : KC :=
  (v.rate s m.word (s.frame.t X) - R.damp (lens s d) m i : K)

variable [GenericTheory]
variable {R f}
variable (hv : Fueled R v) {d : Degree σ} {m : Ink b.Wave} (hf : Stocked s b d.size (f d))

include hv hf

private lemma propel (e) :
    (∫ᶻ i, R.propel e m (f d m) i X ∂s.beats) =
     (∫ᶻ i, f d m i X ∂s.beats) * ∫ᶻ i, R.velocity e m i * pulse s i X ∂s.beats := by
  have lifts : Lifts (fun i => f d m i X) :=
    (LiftsOn.pair (.const m) (.pair .id (.const X))).post hf.lifts
  unfold Drive.propel
  rw [integralZ_swap_finite, ← integralZ_mul_l]
  · refine integralZ_congr fun i _ => ?_
    rw [integralZ_mul_l]
    by_cases hi : R.velocity e m i = 0
    · rw [hi, zero_mul, zero_mul, mul_zero]
    · have sh := Stage.beats_add (hv.allows _ _ _ hi).neg (lifts.mono (Set.subset_univ _))
        (fun k h => hf.width (fun he => h (congrFun he X)))
      rw [← sh, mul_comm]
      simp only [sub_eq_add_neg]
  · have lt := hv.lifts e m
    unfold pulse
    zmove [lt, s.lifts_sound, hf.lifts] <;> zside

private lemma sum_makeup :
    (∫ᶻ i, makeup R v d m i X * f d m i X ∂s.beats) =
      (∫ᶻ i, offDiag R f d m i X ∂s.beats) := by
  have point (i : Beat) : makeup R v d m i X =
      (R.tail (lens s d) m i : KC) + ∑ e, ∫ᶻ j, R.velocity e m j * pulse s j X ∂s.beats := by
    rw [makeup, Prism.tail, KC.ofK_sub, KC.ofK_sub, hv.speed]; abel
  simp only [point, add_mul, offDiag, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    integralZ_add, Finset.sum_apply]
  congr 1
  rw [integralZ_mul_l, integralZ_sum]
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (propel hv hf _).symm
end

section
variable (R : Drive s b)
variable (n) (v) (f : Wick σ b)
variable (a : Ink b.Wave → KC) (X)
variable (j : Fin 4)

/-- Would-be derivative on each cell, per the physical phases. -/
def advancing (s : Stage) (v : Speed b) (j : Fin 4) (f : Wick σ b) : Wick σ b :=
  fun d m i X => Cal.D j (f d m i) X +
    dt s j * KC.I * ((v.rate s m.word (s.frame.t X) : KC) * f d m i X)

def missed (v : Speed b) (j : Fin 4) (f : Wick σ b) : Wick σ b :=
  fun d m i X => dt s j * KC.I * (makeup R v d m i X * f d m i X)

/-- Ink weight in transmission. -/
def setWeight (a : Ink b.Wave → KC) (f : Wick σ b) : Wick σ b :=
  fun d m => a m • f d m

private def liftOne (s : Stage) (n : ℕ) (v : Speed b) (a : Ink b.Wave → KC) (X : K4) :
    Cellar b →ₗ[KC] KC where
  toFun F := hoist s n v (fun m => a m • F m) X
  map_add' F G := by
    simp only [Pi.add_apply, smul_add]
    exact Recovery.hoist_add _ _ _ _ (fun m => a m • F m) (fun m => a m • G m)
  map_smul' z F := by
    simp only [Pi.smul_apply, smul_comm _ z]
    exact Recovery.hoist_smul _ _ _ _ (fun m => a m • F m) z

variable {R n v f}
variable [GenericTheory]
variable (hv : Fueled R v)
variable (hf : ∀ d, d.size ≤ n → Stocked s b d.size (f d))
include hv hf

set_option backward.isDefEq.respectTransparency.types false in
private lemma lift_missed {d : Degree σ} (hd : d.size ≤ n) :
    liftOne s n v a X (missed R v j f d) =
      dt s j * KC.I * liftOne s n v a X (offDiag R f d) := by
  unfold liftOne hoist Recovery.total missed
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [← integralZ_mul_l (Ink.countZ ..)]
  refine integralZ_congr fun m _ => ?_
  rw [integralZ_mul_l, integralZ_mul_l, integralZ_mul_l, sum_makeup hv (hf d hd),
    integralZ_mul_l, integralZ_mul_l]
  ring

/-- Transmission defect of the formal derivative. The weights let us
also apply this to rotated cells. -/
lemma over_cap :
    Recovery.send s n v (setWeight a (advancing s v j f)) X -
      Recovery.send s n v (setWeight a (R.D j f)) X =
    ∑ d ∈ MI.cap n with n ≤ d.size, hoist s n v (setWeight a (missed R v j f) d) X := by
  let t := dt s j * KC.I
  let L := liftOne s n v a X
  let U := missed R v j f
  have pt (d) : advancing s v j f d - R.D j f d = U d - t • R.fringe f d := by
    funext m i Y
    simp only [advancing, Drive.D, Drive.diagonal, U, missed, makeup, t, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, KC.ofK_sub]
    ring
  have low :
      ∑ d ∈ MI.cap n with d.size < n, L (U d) =
        ∑ d ∈ MI.cap n, t • L (R.fringe f d) := by
    conv_rhs => rw [← Finset.smul_sum, ← map_sum, sum_fringe, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ h => lift_missed _ _ _ hv hf
      (MI.mem_cap.mp (Finset.mem_filter.mp h).1)
  change (∑ d ∈ MI.cap n, L (advancing s v j f d)) -
    (∑ d ∈ MI.cap n, L (R.D j f d)) =
    ∑ d ∈ MI.cap n with n ≤ d.size, L (U d)
  rw [← Finset.sum_sub_distrib]
  simp_rw [← map_sub, pt]
  simp_rw [map_sub, map_smul]
  rw [Finset.sum_sub_distrib, ← low, sub_eq_iff_eq_add]
  simpa using (Finset.sum_filter_add_sum_filter_not (MI.cap n) (n ≤ MI.size ·)
    (fun d => L (U d))).symm
end

end Pay
end

/-!
## IV. Testing the defects

Finish delivery in `WardLow`, modulo an explicit transmission
accuracy (`Clockwork` here) proved separately. Here we compare
on the two halves and evaluate at the quiet edge. There
we have the assembled `Glow`; we apply the same match
calculus also to the radial constraint.

Some landmarks:
* `test`: the **sent defect** (on each side): change in sent
  density plus sent spill (see also `Pay.defect`).
* `eff`: effective density from the studio, in Penrose
  coordinates; calculated as bare density up to error plus
  the studio load `gel` (`buckle`).
* `hook`: on the active half, the lead studio load essentially
  cancels the reference Einstein density.
* `gap`: on each half the discrepancy between sent defect and
  effective density is essentially a difference of Einstein
  densities (for the sent-side metric `windward` and the
  pulled and thus spliced metric `cloth`, respectively).
* Quiet-edge evaluation: `wick` fills the metric series with
  the transmitted reference metric at degree 0 and the transmitted coal thereafter.
  This simplifies both differentiated matching at the edge
  (`wick_jets`) and checking what we actually need:
  `radial`, matching the constrained row (computed as
  `barometer` with `flame`).
* `opening`, `delivery`: last steps.

ADS `jbelt`, quiet edge through recovery.
-/

section

open ZoomCalc D

namespace Pay
open Pod Recovery
open scoped Matrix ZoomCalc.Tablet FastAdd Classical

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {R : Drive s b} {c : Chamber} {T : Tree (Stamp c) b}
variable {z : ℝ} {j : Metric}

abbrev discFee (s : Stage) := s.fy (s.v 203)
abbrev fee (s : Stage) := s.fy (s.v 208)
abbrev reserve (s : Stage) := s.fy (s.v 210)
abbrev slope (c : Chamber) := heat c / 4

lemma cutoff (s : Stage) (c : Chamber) : Logic.Cutoff (slope c) (reserve s) (fee s) :=
  ⟨by xpay c.z.pos [], by xpay s.weight_pos [], by xpay s.weight_pos []⟩

lemma Voyage.high (v : Voyage R c T z j) :
    110 * c.p ≤ slope c * (cap c + 1) + reserve s - 100 * fee s := by
  rw [v.depth]
  spend v

abbrev EEop (R : Drive s b) := Raw.E (R.pen.lam : KC)

section
variable (R c T)

structure DensityCheck (g : Parcels c b KM) : Prop where
  wide : UniformZ (discFee s) (sent R c g)
  patch (u) : Raw.Patch (discFee s) (sent R c g) u
  match_send : Price (110 * c.p) (sent R c (R.den g) - EEop R (sent R c g))

abbrev coalHead := R.ringOut c (coal R c T)
abbrev spillHead := R.ringOut c (spill R c T)

/-- Usable accuracy of the send calculation. -/
structure Clockwork : Prop where
  sail {l} : Rot s b l → Sail R c T l
  here (e) : DensityCheck R c (T.g e)
  there (e) : DensityCheck R c (throne R c e)
  head : coalHead R c T 0 = 0
  wide {d} : d.size ≤ cap c → UniformZ (discFee s) (coalHead R c T d)
  lump {d} : d.size ≤ cap c → d ≠ 0 →
    Price (slope c * d.size + reserve s) (coalHead R c T d)
  spark {d} : d.size ≤ cap c →
    Price (slope c * d.size + reserve s) (spillHead R c T d)

end

/-! ### Bare comparisons -/

open Cal Filter EE.Spot

variable {u : K4} {e : ℤˣ}

section
variable (R c T)
abbrev cloth (t : Bool) := c.pullG s (take R c T t).g0
abbrev gel (t : Bool) := c.carry s ((take R c T t).corr.eval (cap c))
abbrev eff (t : Bool) := c.carry s (take R c T t).F
abbrev test (e : ℤˣ) := sent R c (defect R c T e)
abbrev mantel (e : ℤˣ) := sent R c (throne R c e)
end

namespace Voyage
variable [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory]
variable [ZoomTheory] [ArcTheory] [EE.Theory]
variable (v : Voyage R c T z j)
include v

lemma buckle [Logic.Theory] (t) (hu : u ∈ s.U) : Price (110 * c.p)
    (eff R c T t u - gel R c T t u - EEop R (cloth R c T t) u) := by
  unfold EEop cloth
  have p := v.studio_patch t (c.pen s u)
  rw [v.decks.lambda, carry_E v.decks.kit hu (sign_patch p) (metric_patch p)]
  unfold eff gel Chamber.carry
  rw [← map_sub, ← map_sub]
  have d := v.dry t
  have a := v.ready.mint.bare d.fine d.warm (c.pen s u)
  rw [v.ready.mint.F_eq d.fine, Series.eval_add, Pi.add_apply, add_sub_cancel_right]
  exact (v.decks.kit.toPenD_price hu a).mono (by spend v)

variable (k : Clockwork R c T)
include k

omit [IntegrationTheory] [RawTheory] [GhostTheory] in
lemma quiet (hu : u ∈ half s c 1) : EEop R (mantel R c 1) u = 0 :=
  (v.decks.half_E (fun _ _ => (metric_patch ((k.there _).patch _)).nice)
    (fun _ _ => v.decks.wash_nice) (fun _ hx => v.quiet_sent hx) _ hu).trans
    (v.decks.vacuum hu.1)

variable [RoomTheory] [Logic.Theory]

lemma hook (hu : u ∈ half s c (-1)) :
    Price (40.84 * c.p) (gel R c T false u + EEop R (mantel R c (-1)) u) := by
  have eq : EEop R (mantel R c (-1)) u = EEop R (cloth R c T false) u := by
    rw [cloth, v.lead]
    exact v.decks.half_E (fun _ _ => (metric_patch ((k.there _).patch _)).nice)
      (fun _ h => Recoil.nice_at
        (v.run.grant.pulled (V := Set.univ) v.run.grant.wears) ⟨h.1.1, trivial⟩)
      (fun _ hx => v.lead_sent hx) _ hu
  rw [eq, ← sub_sub_cancel (eff R c T false u) (_ + _), ← sub_sub]
  refine Price.sub ?_ ((v.buckle false hu.1.1).mono (by spend v))
  exact (v.decks.kit.toPenD_price hu.1.1
    (v.run.grant.entrance _ (v.dry _) v.lead _ (v.decks.active_trail hu))).mono (by spend v)

end Voyage

abbrev windward (R : Drive s b) (c : Chamber) (T : Tree (Stamp c) b) (e) := sent R c (T.g e)

lemma Clockwork.judge (k : Clockwork R c T) (e u) :
    Price (110 * c.p) (test R c T e u - (EEop R (windward R c T e) u -
      EEop R (mantel R c e) u + sent R c (spill R c T e) u)) := by
  have eq : test R c T e u = sent R c (R.den (T.g e)) u -
      sent R c (R.den (throne R c e)) u + sent R c (spill R c T e) u :=
    (Recovery.send_add ..).trans (congrArg (· + _) (Recovery.send_sub ..))
  rw [eq, add_sub_add_right_eq_sub, sub_sub_sub_comm]
  exact ((k.here e).match_send u).sub ((k.there e).match_send u)

section
omit [Request] [Design] [Forecast]

lemma jets_congr {f g : MF} (h : f =ᶠ[hood u] g) :
    f u = g u ∧ dm f u = dm g u ∧ ddm f u = ddm g u := by
  obtain ⟨p, hp⟩ := h
  have d (i j k) (x) (hx : x ∈ disc p u) : dm f x i j k = dm g x i j k :=
    difZ_congr ⟨p, fun _ hy => congrArg (fun M : KM => M j k)
      (hp ((disc_eq hx) ▸ hy))⟩ _
  exact ⟨hp mem_disc_self, funext fun _ => Matrix.ext fun _ _ => d _ _ _ _ mem_disc_self,
    funext fun _ => funext fun _ => Matrix.ext fun _ _ =>
      difZ_congr ⟨p, fun _ => d _ _ _ _⟩ _⟩

end

lemma E_congr {f g : MF} (h : f =ᶠ[hood u] g) : EEop R f u = EEop R g u := by
  obtain ⟨h₀, h₁, h₂⟩ := jets_congr h
  simp only [EEop, Raw.E, density, Raw.vol, h₀, h₁, h₂]

lemma Voyage.active [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [HullTheory]
    (v : Voyage R c T z j) (k : Clockwork R c T) (hu : u 2 = left s) :
    Price (40.84 * c.p) (test R c T (-1) u) := by
  have h := k.judge (-1) u
  rw [E_congr (v.left_sent hu _), sub_self, zero_add,
    (jets_congr (v.left_spill hu _)).1, Pi.zero_apply, sub_zero] at h
  exact h.mono (by spend v)

namespace Voyage

variable [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [HullTheory]
variable [ZoomTheory] [ArcTheory] [EE.Theory] [RoomTheory] [Logic.Theory]

lemma gap (v : Voyage R c T z j) (k : Clockwork R c T) (hu : u ∈ half s c e) :
    Price (40.84 * c.p)
      (test R c T e u - eff R c T true u -
        (EEop R (windward R c T e) u - EEop R (cloth R c T true) u)) := by
  have h : Price (40.84 * c.p)
      (sent R c (spill R c T e) u - EEop R (mantel R c e) u - gel R c T true u) := by
    rw [v.sent_spill hu]
    dsimp only
    split
    · subst e
      rw [map_sub]
      change Price _ (gel R c T true u - gel R c T false u - _ - _)
      convert (v.hook k hu).neg using 1
      abel
    · rename_i ne
      have one := (Int.units_eq_one_or e).resolve_right ne
      subst e
      rw [v.quiet k hu, sub_zero, gel, Chamber.carry, sub_self]
      exact Price.zero
  have a := ((k.judge e u).sub (v.buckle true hu.1.1))
  convert ((a.mono (by spend v)).add h) using 1
  abel

end Voyage

/-! ### Constraint evaluation -/

open Series

section
variable {p w : ℝ}

omit [Request] [Design] [Forecast] in
lemma diff_price [ArcTheory] {f : K4 → KC}
    (h : UniformZ w f) (pay : Price p f) (i : Fin 4) :
    Price (p-w) (Cal.D i f) := by
  intro x
  rw [← add_zero p]
  exact (h.hol x).price_difZ_disc (fun y _ => pay y) mem_disc_self
    (price_pi_iff.mpr fun k => by by_cases k=i <;> simp [*, Price.one])

/-- Exact evaluation of a priced scalar series. -/
structure Reads (s : Stage) (c : Chamber) (p : ℝ)
    (f : Degree (Stamp c) → K4 → KC) (g : K4 → KC) : Prop where
  wide {d} : d.size ≤ cap c → UniformZ (discFee s) (f d)
  head : Price (-p) (f 0)
  tail {d} : d.size ≤ cap c → d ≠ 0 → Price (slope c * d.size + reserve s - p) (f d)
  eval x : ∑ d ∈ MI.cap (cap c), f d x = g x

abbrev marks (s : Stage) (c : Chamber) :=
  Matches (σ := Tag (Stamp c)) (A := KC) (cap c) (slope c) (reserve s) (fee s)

variable {f : Degree (Stamp c) → K4 → KC} {g : K4 → KC}

lemma Reads.mark (h : Reads s c p f g) (hp : p ≤ fee s)
    {a : Series (Tag (Stamp c)) KC} (ha : ∀ d, a d = f d u) :
    marks s c a (g u) where
  head := by rw [ha]; exact (h.head _).mono (neg_le_neg hp)
  tail nd hd := by rw [ha]; exact (h.tail hd nd _).mono (by gcongr)
  err := by simp [Series.eval, ha, h.eval]

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma Reads.diff (h : Reads s c p f g) (i) :
    Reads s c (p + discFee s) (fun d => Cal.D i (f d)) (Cal.D i g) where
  wide hd := (h.wide hd).difZ_dir _
  head := by
    rw [neg_add, ← sub_eq_add_neg]
    exact diff_price (h.wide (by simp)) h.head i
  tail hd nd := by
    rw [sub_add_eq_sub_sub]
    exact diff_price (h.wide hd) (h.tail hd nd) i
  eval x := by
    rw [← funext h.eval]
    exact (HolAt.difZ_sum (fun _ hd => (h.wide (MI.mem_cap.mp hd)).holAt x) _).symm

end

section
variable (R c T)
abbrev flame := R.flame c (coal R c T)
abbrev sparks := R.sparks c (spill R c T)
abbrev soot := sent R c (spill R c T 1)

def wick (d : Degree (Stamp c)) : MF :=
  if d = 0 then mantel R c 1 else coalHead R c T d

end

namespace Clockwork
variable (k : Clockwork R c T)
include k

lemma wick_eval (x) : ∑ d ∈ MI.cap (cap c), wick R c T d x = windward R c T 1 x := by
  have pt d : wick R c T d x = coalHead R c T d x + if d = 0 then mantel R c 1 x else 0 := by
    by_cases h : d = 0 <;> simp [wick, h, k.head]
  simp_rw [pt, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (by simp)]
  change sent R c (coal R c T 1) x + mantel R c 1 x = _
  rw [Voyage.sent_coal, sub_add_cancel]

lemma reads (i j) : Reads s c (discFee s) (fun d x => wick R c T d x i j) (fun x => windward R c T 1 x i j) where
  wide {d} hd := by
    apply UniformZ.entry (h := wick R c T d)
    unfold wick; split
    · exact (k.there _).wide
    · exact k.wide hd
  head x := by
    rw [wick, ite_eq_left rfl]
    exact ((k.there _).patch _).price _ mem_disc_self i j
  tail hd nd x := by
    rw [wick, ite_eq_right nd]
    exact (k.lump hd nd x i j).mono (sub_le_self _ (by xpay s.weight_pos []))
  eval x := by rw [← k.wick_eval, Matrix.sum_apply]

lemma sparks_match (i j) : marks s c (sparks R c T u i j) (soot R c T u i j) where
  head := (k.spark (d := 0) (by simp) u i j).mono (by simp; xpay s.weight_pos [])
  tail _ hd := (k.spark hd u i j).mono (sub_le_self _ (cutoff s c).width)
  err := by
    rw [soot, sent, Recovery.send, Matrix.sum_apply]
    erw [sub_self]; exact Price.zero

end Clockwork

omit [Request] [Design] [Forecast] in
lemma bg {g : MF} {w w'} (h : Raw.Patch w g u) (le : w ≤ w') :
    Logic.Background w' (g u) where
  symmetric := h.symm _ mem_disc_self
  price := (h.price _ mem_disc_self).mono (neg_le_neg le)
  negative := sign_patch h
  lower := by
    have a := h.low
    rw [KC.neg_re] at a
    simpa using a.neg.mono le

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma lambda : Price (-fee s) R.pen.lam := by
  have a : Price 0 s.α := (Price.mon _).mono (by xpay s.weight_pos [])
  exact ((a.pow 2).mul v.run.grant.eligible.trains.timber.lam_price).mono
    (by simpa using (cutoff s c).width)

variable [PlaneTheory] [GenericTheory] [ArcTheory] [ZoomTheory]
variable (k : Clockwork R c T) (hu : u 2 = right s)
include hu

lemma wick_coef (d) : ((flame R c T u).map (fun x => x d)).toMJ = spotJet (wick R c T d) u := by
  rw [flame, R.flame_coef, wick]
  split
  · change spotJet (s.wash c.b) u = _
    obtain ⟨a, b, j⟩ := jets_congr (v.right_sent hu)
    rw [spotJet, spotJet, mantel, a, b, j]
  · rfl

include k

lemma rooted : Rooted (fee s) (flame R c T u) R.pen.lam ((R.beacon c).gc u) := by
  let G := R.beacon c
  have back : Logic.Background (fee s) (G.gc u) := by
    change Logic.Background _ (s.wash c.b u)
    rw [← (jets_congr (v.right_sent hu)).1]
    exact bg ((k.there _).patch _) (by xpay s.weight_pos [])
  have mu := mu_match back
  refine ⟨?_, ?_, ?_, ?_, back, v.lambda.ofK⟩
  · change ((flame R c T u).map (fun x => x 0)).g = _
    rw [flame, R.flame_coef, ite_eq_left rfl]
    rfl
  · ext1 d
    change ((flame R c T u).map (fun x => x d)).di = _
    rw [flame, R.flame_coef, C_apply]; split <;> rfl
  · ext1 d
    change ((flame R c T u).map (fun x => x d)).base = _
    rw [flame, R.flame_coef, C_apply, mu]; split <;> rfl
  · ext1 d
    change ((flame R c T u).map (fun x => x d)).lam = _
    rw [flame, R.flame_coef, C_apply]; split <;> rfl

variable [TransferTheory] [FilterTheory]

lemma wick_jets : Jets (cap c) (slope c) (reserve s) (fee s) (flame R c T u).toMJ (windward R c T 1) u where
  g i j := (k.reads i j).mark (by xpay s.weight_pos []) fun d =>
    congrArg (fun a => a.g i j) (v.wick_coef hu d)
  dg q i j := ((k.reads i j).diff q).mark (by xpay s.weight_pos []) fun d =>
    congrArg (fun a => a.dg q i j) (v.wick_coef hu d)
  ddg q p i j := (((k.reads i j).diff p).diff q).mark (by xpay s.weight_pos []) fun d =>
    congrArg (fun a => a.ddg q p i j) (v.wick_coef hu d)

lemma barometer (i) :
    Price (110 * c.p)
      ((Sheet.barometer (flame R c T u) (sparks R c T u) i).eval (cap c) -
        2 * (((EEop R (windward R c T 1) u + soot R c T u) * windward R c T 1 u) 2 i)) := by
  let d := cutoff s c
  let P := d.rel (cap c) (σ := Tag (Stamp c))
  have m := v.wick_jets k hu
  have a := (v.rooted k hu).density d m
  have b : P.mat 90 ((flame R c T u).density + sparks R c T u) (EEop R (windward R c T 1) u + soot R c T u) :=
    P.add_mat a (fun p q => (k.sparks_match p q).mono (show fee s ≤ 90 * fee s by xpay s.weight_pos []))
  have g : Matches (cap c) (slope c) (reserve s) (91 * fee s) (Sheet.barometer (flame R c T u) (sparks R c T u) i)
      (2 * (((EEop R (windward R c T 1) u + soot R c T u) * windward R c T 1 u) 2 i)) :=
    P.mul P.two (P.mul_mat b (Rooted.rel d m) 2 i)
  exact g.err.mono (v.high.trans (sub_le_sub_left (by xpay s.weight_pos []) _))

lemma radial [EE.Theory] (i) :
    Price (40.84 * c.p)
      (2 * ((test R c T 1 u * cloth R c T true u) 2 i) -
        (Sheet.barometer (flame R c T u) (sparks R c T u) i).eval (cap c)) := by
  have far := v.right_far hu
  have low := v.decks.right_low hu
  have h := k.judge 1 u
  rw [v.quiet k ⟨low, half_of_far far⟩, sub_zero] at h
  rw [cloth, v.post_final low far]

  refine Price.sub_trans ?_ (((v.barometer k hu i).mono (by spend v)).sub_symm)
  rw [← mul_sub, ← Matrix.sub_apply, ← sub_mul]
  have g := ((k.here 1).patch u).price _ mem_disc_self
  have two : Price 0 (2:KC) := Price.natCast 2
  exact (two.mul (h.mul g 2 i)).mono (by spend v)

end Voyage

/-! ### Delivery -/

variable [PlaneTheory] [GenericTheory] [ArcTheory] [ZoomTheory]
variable [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [HullTheory] [GhostTheory] [RawTheory] [Logic.Theory]
variable [EE.Theory] [RoomTheory]
variable (v : Voyage R c T z j) (k : Clockwork R c T)
include v k

theorem Voyage.opening :
    Opening s R.G c (cloth R c T true) (eff R c T true) (windward R c T) (test R c T) where
  splice := fun _ h => v.splice h
  gap _ := fun _ h => v.gap k h
  active _ := v.active k
  quiet := by
    choose! L formula using v.glow
    refine ⟨∑ d ∈ MI.cap (cap c), L d, fun x hx i => ?_⟩
    have eq : ((flame R c T x).barometer (sparks R c T x) i).eval (cap c) =
        if i = 1 then ∑ d ∈ MI.cap (cap c), L d else 0 := by
      calc
        _ = ∑ d ∈ MI.cap (cap c), if i = 1 then L d else 0 :=
          Finset.sum_congr rfl fun _ hd => formula _ (MI.mem_cap.mp hd) _ hx _
        _ = _ := by split <;> simp [*]
    rw [← eq]
    exact v.radial k hx i

theorem Voyage.delivery [WardTool] [BookTheory] [ElemTheory] :
    ∃ t : c.silent.Take Token, c.Dry t ∧ c.Doze s R.G t.g0 ∧
      c.Cargo s R.speed (s.m.v 241.26) (0.343 * s.w) s.lastBand (t.g0 - c.lead.g 0) ∧
      Delivery s R.G c (cap c) R.speed T (defect R c T) t.g0 t.F :=
  ⟨_, v.dry true, v.doze, v.cargo, v.opening k,
    fun hl _ hp hf => v.gain hl (k.sail hl) hp hf⟩

end Pay
end

/-!
## V. Tension and velocity

Clockwork and delivery of the warm solve (makes
`WardLow`; ADS jbelt).
For transmission of a raw slate — both the edited one and
the reference — we use the following budgets:

* **tension** keeps the important terms of postage for physical
  accuracy: degree and ink costs. Here on the jet
  we can afford a few fees (`toll`, `tax`); we use the wear
  guarantee (including derivative hits), charging at least
  degree cost for moving tokens too.
* **velocity**. Pay for the correction beyond the cap. Just
  the fee-adjusted price at the top suffices; a first derivative
  error also gets differentiated once. See Part III for the exact
  over-cap formula itself, also the encoded-vs-physical
  series comparison.
* So we match all jet entries at speed `slope` plus a reserve.
  Thus also the density and current as needed. Sent metric
  remains near its leading value everywhere. Finally we supply
  the same type of costs for the lamp reading.

See Part IV where these meter guarantees are consumed.
-/

open ZoomCalc D

namespace Pay
open Pod Recovery
open scoped Matrix ZoomCalc.Tablet FastAdd Classical

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {R : Drive s b} {c : Chamber} {T : Tree (Stamp c) b}
variable {z : ℝ} {j : Metric} {e : ℤˣ}
variable {d : Degree (Stamp c)} {m : Ink b.Wave}

abbrev torque (c : Chamber) (n : ℕ) := 0.97 * heat c * n

abbrev tension (s : Stage) (c : Chamber) (d : Degree (Stamp c)) (m : Ink b.Wave) :=
  torque c d.size + s.volume * m.card

lemma tension_le_post : tension s c d m ≤ post s c d m :=
  add_le_add_left (le_add_of_nonneg_right (mul_nonneg (by norm_num) (tip_nonneg d))) _

abbrev toll (s : Stage) := s.fy (s.v 204)

def Tense (s : Stage) (c : Chamber) (f : Wick (Stamp c) b) : Prop :=
  ∀ {d}, d.size ≤ cap c → ∀ m, Price (tension s c d m - toll s) (f d m)

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma valid : R.Valid s.lastBand := v.run.valid

lemma law [PrismTheory] : R.toPrism.Laws := v.valid.toValid.laws

lemma token {t} (ht : Token.Moving t) :
    torque c 1 ≤ (W s b).sum s (σ := Stamp c) (Degree.ofToken t) 0 := by
  cases t <;> try contradiction
  all_goals simp [Wage.sum, Wage.token]
  · simp [W, basicWage]; spend v
  · spend v

lemma tick {k : Degree (Stamp c)} (hk : TickCost k) :
    torque c k.size ≤ (W s b).sum s k 0 := by
  rcases hk with ⟨t, ht, rfl | ⟨u, hu, rfl⟩⟩
  · simpa [Degree.ofToken] using v.token ht
  · rw [← add_zero (0 : Ink b.Wave), Wage.sum_add]
    exact le_trans (by simp [torque, Degree.ofToken, mul_two]) (add_le_add (v.token ht) (v.token hu))

variable {g : Parcels c b KM} (h : Clearance R c e g)
include h

lemma price (hd : d.size ≤ cap c) (m) : Price (tension s c d m - s.fy 10) (g d m) := by
  intro i
  by_cases hi : g d m i = 0
  · rw [hi]; exact Price.zero
  exact (h.pay hd m i).mono (sub_le_sub_right (tension_le_post.trans
    (post_le v.ready.currency ((h.plate d).stock m i hi).count)) _)

variable [CargoTheory]

lemma manifest : R.Manifest s.lastBand e g :=
  v.valid.cargo.manifest h.plate h.base

lemma wears (hd : d.size ≤ cap c) (m i) : R.Wears g d m i (tension s c d m - toll s) := by
  refine v.valid.cargo.wears h.plate _ _ _ _ (hd.trans v.shelves) v.wages ?_
  intro a k eq hk
  subst d
  refine (v.price h (le_trans (by simp) hd) m).mono ?_
  rw [show tension s c (a+k) m = tension s c a m + torque c k.size by
    simp [tension, torque, mul_add]; abel]
  linarith only [v.tick hk, show s.fy 10 + s.fy (s.v 100) ≤ toll s by spend v]

variable [PrismTheory] [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory]

open EE.Spot
lemma fit (hd : d.size ≤ cap c) (m i) :
    let a := fun X => (R.jet g).readJet d m i X
    let p := tension s c d m - toll s
    (∀ k, Price p (fun X => (a X).dg k)) ∧
    (∀ k l, Price p (fun X => (a X).ddg k l)) := by
  let f := R.dress (lens s d) m i (g d m i)
  let r := tension s c d m - s.fy 10
  have pr : Price r f := Frame.price_modulate _ _ (v.price h hd m i)
  have wide : UniformZ (era s) f := by
    by_cases zero : g d m i = 0
    · unfold f Prism.dress Frame.modulate
      simp only [zero, Pi.zero_apply, smul_zero]; exact UniformZ.const _
    have live := (h.plate d).live v.valid.row.width (hd.trans v.shelves) zero
    exact (uniform_phase v.valid.stage (v.law.price_damp _ live)
      (by spend v)).smul ((h.plate d).uniform m i)
  have entry (k a b) : Price (r-era s) (fun x => dm f x k a b) :=
    diff_price (wide.entry a b) (fun x => pr x a b) k
  have wk := v.wears h hd m i
  intro a p
  have give {x y : MF} (e : Price p (x-y)) (b : Price p y) : Price p x := by
    simpa using e.add b
  constructor
  · intro k
    have b : Price p (fun x => dm f x k) :=
      fun x u v' => (entry k u v' x).mono (by
        dsimp only [p, r]; rw [sub_sub]; gcongr; spend v)
    exact give (wk.dg k) (Frame.price_modulate _ _ b)
  · intro k l
    have b : Price (r-era s-era s) (fun x => ddm f x k l) :=
      fun x u v' => diff_price ((wide.entry u v').difZ_dir _) (entry l u v') k x
    exact give (wk.ddg k l) (Frame.price_modulate _ _ (b.mono (by
      dsimp only [p, r]; rw [sub_sub, sub_sub]; gcongr; spend v)))

lemma tense : (R.jet g).Every (Tense s c) where
  g a b _ hd m i x := ((v.price h hd m i x).mono (sub_le_sub_left (show s.fy 10 ≤ toll s by spend v) _)) a b
  dg k a b _ hd m i x := (v.fit h hd m i).1 k x a b
  ddg k l a b _ hd m i x := (v.fit h hd m i).2 k l x a b

end Voyage

/-! ### Velocity decomposition -/

lemma speed_part (R : Drive s b) (m i) :
    R.speed.part m.word i = (if i = 0 then ((m.word.dot R.rho : K) : KC) else 0) +
      ∑ e, R.velocity e m i := by
  let dot : (b.Wave → KC) →+ KC := ⟨⟨m.word.dot, Word.dot_zero _⟩, Word.dot_add _⟩
  have a : (if i = 0 then ((m.word.dot R.rho : K) : KC) else 0) =
      dot (if i = 0 then fun a => R.rho a else 0) := by
    split
    · exact m.word.map_dot (algebraMap K KC).toAddMonoidHom _
    · simp
  rw [a]
  change dot (fun a => R.row.pace a i + _) = _ + ∑ e, dot (fun a => if b.side a = e then _ else _)
  rw [← map_sum, ← map_add]
  congr 1
  funext k
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  by_cases i = 0 <;> simp [*, add_comm]

namespace Voyage
variable (v : Voyage R c T z j)

lemma back : s.lastBand ≤ s.fullWidth := by xpay s.weight_pos []

include v
variable [FaintTheory]

lemma motion : R.speed.Motion s s.lastBand :=
  FaintTheory.motion v.valid.stage v.run.speed back

lemma fueled [GenericTheory] : Fueled R R.speed where
  lifts e m := (LiftsOn.pair (.const m) .id).post (v.valid.lifts_velocity e)
  allows _ _ _ h := (v.valid.velocity_support h).1.mono back
  speed m X := by
    rw [v.motion.rate_real, Stage.synth]
    simp_rw [speed_part, smul_eq_mul, mul_add, Finset.mul_sum, integralZ_add, integralZ_sum]
    congr 1
    · rw [s.counts_beats.single (s.allows_zero.mem_beats le_rfl)]
      · simp [Stage.sound_zero]
      · intro i _ hi; simp [hi]
    · simp [mul_comm, Pod.pulse]

lemma rate_price (m : Word b.Wave) (t) : Price 0 (R.speed.rate s m t) := by
  have h : Price 0 (R.speed.part m 0) := by
    rw [Speed.part, Word.dot_def]
    exact Price.sum fun a _ => by
      rw [zsmul_eq_mul]
      exact ((Price.intCast _).mul (v.run.speed.mean a)).mono (by spend v)
  have q : Price 0 (R.speed.dc m) := h.re
  simpa using ((v.motion.weak m t).mono (show 0 ≤ _ by spend v)).add q

lemma makeup_price [PrismTheory] {i} (live : Live s b m i) (X : K4) :
    Price 0 (makeup R R.speed d m i X) :=
  ((v.rate_price _ _).sub ((v.law.price_damp _ live).mono (by spend v))).ofK

lemma lifts_makeup [PrismTheory] (d : Degree (Stamp c)) (X : K4) :
    Lifts (fun y : Ink b.Wave × Beat => makeup R R.speed d y.1 y.2 X) := by
  unfold makeup
  zmove [v.motion.lifts_rate, v.law.lifts_damp (lens s d)] <;> first | zside | exact LiftsOn.id.fst.ink_word

end Voyage

structure Scaled (s : Stage) (a : Ink b.Wave → KC) : Prop where
  lifts : Lifts a
  pay : Price (-toll s) a

lemma unit_scale (s : Stage) (b : Book) : Scaled s (fun _ : Ink b.Wave => 1) :=
  ⟨.const _, fun _ => Price.one.mono (by xpay s.weight_pos [])⟩

lemma rot_scale {l : b.Wave → K} (hl : Rot s b l) : Scaled s (rollBy b l) where
  lifts := by
    unfold rollBy
    have d : Lifts (fun m : Ink b.Wave => m.word.dot l) :=
      LiftsOn.id.ink_word.word_dot (LiftsOn.id.snd.post hl.lifts)
    zmove [d]
  pay m := by
    have p : Price (-toll s) (m.word.dot l) := by
      rw [Word.dot_def]
      exact Price.sum fun a _ => by
        rw [zsmul_eq_mul]
        exact ((Price.intCast _).mul (hl.price a)).mono (by xpay s.weight_pos [])
    exact (Price.I.mul p.ofK).mono (zero_add _).symm.le

namespace Voyage

variable (v : Voyage R c T z j)
variable [FaintTheory] [ArcTheory] [ElemTheory]
include v

omit v [FaintTheory] [ArcTheory] [ElemTheory] in
private lemma axis (s : Stage) (i : Fin 4) :
    s.frame.tLin (Pi.single i 1) = dt s i := by
  change s.frame.t _ = _
  simp only [Frame.t, Pi.single_apply, dt, Stage.frame, eq_comm (b := i)]
  split_ifs <;> simp_all

lemma D_plume (X : K4) (m i) :
    Cal.D i (plume s R.speed m) X =
      plume s R.speed m X * (dt s i * KC.I * (R.speed.rate s m.word (s.frame.t X) : KC)) := by
  have h := (v.motion.uniform_phase m.word).holAt (s.frame.tLin X)
  refine (((HasDifZ.id.linear s.frame.tLin).comp h).phase.difZ).trans ?_
  rw [h.difZ_eq_smul, axis, v.motion.slope, smul_eq_mul, KC.ofK_mul]
  unfold plume
  ring!

end Voyage

/-! ### Transmission tools -/

abbrev tax (s : Stage) := s.fy (s.v 205)

namespace Voyage

section
variable (v : Voyage R c T z j)
include v

lemma tail_bound {n : ℕ} (hn : 1 ≤ n) :
    slope c * (n + 1) + reserve s + discFee s ≤ torque c n - tax s := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have mul := (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 0.97 * heat c - slope c by spend v))
  have room : 0 ≤ 0.97 * heat c - 2 * slope c - reserve s - discFee s - tax s := by spend v
  unfold torque
  linarith only [mul, room]

lemma main_bound (nd : d ≠ 0) :
    slope c * d.size + reserve s ≤ torque c d.size - tax s := by
  refine le_trans ?_ (v.tail_bound (MI.size_pos.mpr nd))
  rw [mul_add, add_right_comm _ (_ * _) (reserve s), add_assoc (_ + _)]
  exact le_add_of_nonneg_right (by spend v)

variable [GenericTheory] [FaintTheory]
variable {V S : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V S] [AddCommGroup S] [Module ℝ S] [RepsCart V S]
  [Module KC V] [SMul ℂ S] [RepsSMul KC ℂ V S]

abbrev winch (R : Drive s b) (c : Chamber) := hoist (V := V) s (cap c) R.speed

variable {f : Ink b.Wave → Beat → K4 → V}

lemma charge [PriceSMul KC V]
    (hf : ∀ X, Lifts (fun y : Ink b.Wave × Beat => f y.1 y.2 X))
    (hp : ∀ m, Price (tension s c d m - 3 * toll s) (f m)) :
    Price (torque c d.size - tax s) (winch R c f) := by
  intro X
  refine (price_hoist v.valid.book v.motion ((hf X).mono (Set.subset_univ _))
    (p := torque c d.size - 3 * toll s) ?_).mono ?_
  · intro m _ i _
    rw [mul_comm _ s.volume, sub_add_eq_add_sub]
    exact hp m i X
  · rw [sub_sub]
    gcongr; spend v

variable [IsScalarTower K KC V] [IntegrationTheory]

lemma site
    (hf : Lifts (fun y : Ink b.Wave × Beat × K4 => f y.1 y.2.1 y.2.2))
    (hw : ∀ m i, UniformZ (discFee s) (f m i)) :
    UniformZ (discFee s) (winch R c f) :=
  uniform_hoist v.valid.stage v.motion (by spend v)
    ((LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.pair LiftsOn.id.fst)).post hf)
    (fun _ _ _ _ => hw ..)

end
end Voyage

/-! ### Advancing the sheet along the page integral -/

structure Taut (R : Drive s b) (c : Chamber) (e : ℤˣ) (f : Wick (Stamp c) b) : Prop where
  paint : Paint s R.row s.lastBand e f
  tense : Tense s c f

variable {f : Wick (Stamp c) b} {a : Ink b.Wave → KC}

section
variable (R c)
abbrev headSend (a) (f : Wick (Stamp c) b) := sent R c (setWeight a f)
abbrev meter (X : K4) (a) (f : Wick (Stamp c) b) :=
  live s (cap c) R.speed X (setWeight a f)
end

namespace Voyage

variable (v : Voyage R c T z j) (h : Taut R c e f) (ha : Scaled s a)
include v h

lemma picture (hd : d.size ≤ cap c) : Canvas s R.row s.lastBand e d (f d) :=
  h.paint d (hd.trans v.shelves)

variable [GenericTheory] [FaintTheory]

include ha

lemma heads (hd : d.size ≤ cap c) :
    Price (torque c d.size - tax s) (winch R c (setWeight a f d)) := by
  apply v.charge
  · intro X
    unfold setWeight
    simp only [Pi.smul_apply]
    zmove [ha.lifts, (v.picture h hd).lifts] <;> zside
  · intro m i X
    exact ((ha.pay m).mul (h.tense hd m i X)).mono (by
      linarith only [show 0 ≤ toll s by spend v])

lemma shortfall [PrismTheory] (k) (hd : d.size ≤ cap c) :
    Price (torque c d.size - tax s) (winch R c (setWeight a (missed R R.speed k f) d)) := by
  apply v.charge
  · intro X
    unfold setWeight missed
    simp only [Pi.smul_apply]
    zmove [ha.lifts, (v.picture h hd).lifts, v.lifts_makeup d X] <;> zside
  · intro m i X
    by_cases hi : f d m i = 0
    · simp [setWeight, missed, hi]
    have live := (v.picture h hd).live v.valid.row.width (hd.trans v.shelves) hi
    have ti := (price_dt v.valid.stage k).ofK.mul Price.I
    exact ((ha.pay m).mul (ti.mul
      ((v.makeup_price live X).mul (h.tense hd m i X)))).mono
      (by linarith only [show s.fy s.geom ≤ toll s by spend v])

variable [RawTheory] [IntegrationTheory]

lemma smooth (hd : d.size ≤ cap c) : UniformZ (discFee s) (winch R c (setWeight a f d)) := by
  apply v.site
  · unfold setWeight
    simp only [Pi.smul_apply]
    zmove [ha.lifts, (v.picture h hd).lifts]; zside
  · exact fun m i => (UniformZ.const _).mul (((v.picture h hd).uniform m i).mono (by spend v))

lemma wide : UniformZ (discFee s) (headSend R c a f) :=
  UniformZ.sum' fun _ hd => v.smooth h ha (MI.mem_cap.mp hd)

variable [ArcTheory] [ElemTheory]

lemma speed (hd : d.size ≤ cap c) (X k) :
    Cal.D k (winch R c (setWeight a f d)) X =
      winch R c (setWeight a (advancing s R.speed k f) d) X := by
  let p := plume s R.speed
  let G (X : K4) (y : Ink b.Wave × Beat) := p y.1 X * (a y.1 * f d y.1 y.2 X)
  have pp (m) : UniformZ (era s) (p m) := uniform_plume v.valid.stage v.motion (by spend v) m
  have reg (y) : Hol (G · y) (disc (era s) X) :=
    ((pp _).mul ((UniformZ.const _).mul ((v.picture h hd).uniform _ _))).hol X
  have lifts (u) : Lifts (G u) := by
    unfold G p
    zmove [lifts_plume v.motion, ha.lifts, (v.picture h hd).lifts] <;> zside

  let dir : K4 := Pi.single k 1
  unfold winch hoist
  simp only [total_eq_integral]
  refine (hasDifZ_integralZ_finite_hol (f := G) (μ := pageZ s b (cap c))
    (fun y _ => reg y) (fun u _ => (lifts u).mono (Set.subset_univ _))
    (NearZ.disc _ X) dir).difZ.trans ?_
  apply integralZ_congr
  rintro ⟨m, i⟩ _
  have A := HolAt.const (x := X) (a m)
  have B := ((v.picture h hd).uniform m i).holAt X
  have P := (pp m).holAt X
  change difZ (fun u => p m u * (a m * f d m i u)) X dir =
    p m X * (a m * advancing s R.speed k f d m i X)
  rw [P.difZ_mul (A.mul B), A.difZ_mul B, difZ_const, show difZ (p m) X dir =
    p m X * _ from v.D_plume X m k]
  unfold advancing
  ring!

lemma advance (k X) :
    Cal.D k (headSend R c a f) X = headSend R c a (advancing s R.speed k f) X :=
  (HolAt.difZ_sum (fun d hd => (v.smooth h ha (d := d) (MI.mem_cap.mp hd)).holAt X) _).trans
    (Finset.sum_congr rfl fun _ hd => v.speed h ha (MI.mem_cap.mp hd) X k)

variable [PrismTheory] [CargoTheory]

abbrev top (s : Stage) (c : Chamber) := torque c (cap c) - tax s

lemma error (k) : Price (top s c) (Cal.D k (headSend R c a f) - headSend R c a (R.D k f)) := by
  intro X
  have stock := v.valid.cargo.ship h.paint
  rw [Pi.sub_apply, v.advance h ha]
  unfold headSend sent
  rw [over_cap X a k v.fueled (fun d hd => stock d (hd.trans v.shelves))]
  apply Price.sum
  intro d hd
  obtain ⟨hd, ge⟩ := Finset.mem_filter.mp hd
  have hd := MI.mem_cap.mp hd
  simpa only [hd.antisymm ge] using v.shortfall h ha k hd X

variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable (dh : ∀ k, Taut R c e (R.D k f))
include dh

lemma error_twice (i k X) :
    Price (top s c - discFee s)
      (Cal.D i (Cal.D k (headSend R c a f)) X - headSend R c a (R.D i (R.D k f)) X) := by
  have A : UniformZ (discFee s) (Cal.D k (headSend R c a f)) := (v.wide h ha).difZ_dir _
  have B := v.wide (dh k) ha
  refine Price.sub_trans ?_ ((v.error (dh k) ha i X).mono
    (sub_le_self _ (by spend v)))
  rw [← Cal.D_sub (A.holAt X) (B.holAt X)]
  exact diff_price (A.sub B) (v.error h ha k) i X

lemma error_dd (i k X) :
    Price (top s c - discFee s) (Cal.D i (Cal.D k (headSend R c a f)) X - headSend R c a (R.DD i k f) X) := by
  let g i k := R.D i (R.D k f)
  have value : headSend R c a (R.DD i k f) X = EE.half * (headSend R c a (g i k) X + headSend R c a (g k i) X) := by
    have step : setWeight a (R.DD i k f) =
        (EE.half : KC) • (setWeight a (g i k) + setWeight a (g k i)) := by
      funext d m
      rw [setWeight, Drive.DD, Pi.smul_apply, Pi.smul_apply, smul_comm (a m)]
      simp only [setWeight, Pi.smul_apply, Pi.add_apply, smul_add, g]
    unfold headSend sent
    rw [step, ← send_add]
    exact send_smul s (cap c) R.speed X (setWeight a (g i k) + setWeight a (g k i)) (EE.half : KC)
  have p := v.error_twice h ha dh i k X
  have q := v.error_twice h ha dh k i X
  rw [Cal.D_comm ((v.wide h ha).holAt X)] at q
  rw [value]
  convert ((Logic.price_half.mul (p.add q)).mono (zero_add _).symm.le) using 1
  simp [EE.half, g]
  ring

end Voyage

/-! ### The jet of the physical metric -/

namespace Voyage

variable {X : K4}
variable [GenericTheory] [FaintTheory]
variable (v : Voyage R c T z j)
include v

lemma see (h : Taut R c e f) (ha : Scaled s a)
    {x} (hp : Price (top s c - discFee s) (x - headSend R c a f X)) :
    marks s c (meter R c X a f) x where
  head := (v.heads h ha (d := 0) (by simp) X).mono (by simp [torque]; spend v)
  tail nd hd := (v.heads h ha hd X).mono
    ((sub_le_self _ (cutoff s c).width).trans (v.main_bound nd))
  err := hp.sub_symm.mono <|
    (sub_le_self _ (cutoff s c).width).trans (le_sub_iff_add_le.mpr (v.tail_bound v.one_le))

variable [RawTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [TransferTheory]
  [FilterTheory] [PrismTheory] [CargoTheory] [Cal.ZoomTheory]
variable {g : Parcels c b KM} (h : Clearance R c e g)
include h

omit [GenericTheory] [FaintTheory] [RawTheory] [IntegrationTheory] [Cal.ZoomTheory] in
lemma tuned : (R.jet g).Every (Taut R c e) where
  g i j := ⟨(v.manifest h).paint.g i j, (v.tense h).g i j⟩
  dg k i j := ⟨(v.manifest h).paint.dg k i j, (v.tense h).dg k i j⟩
  ddg k l i j := ⟨(v.manifest h).paint.ddg k l i j, (v.tense h).ddg k l i j⟩

lemma seen (ha : Scaled s a) {g' : MF}
    (eq : ∀ i j, (fun u => g' u i j) = headSend R c a ((R.jet g).g i j)) :
    Jets (cap c) (slope c) (reserve s) (fee s)
      ((R.jet g).map (meter R c X a)) g' X where
  g i j := v.see ((v.tuned h).g i j) ha (by change Price _ (g' X i j - _); rw [← eq, sub_self]; exact Price.zero)
  dg k i j := v.see ((v.tuned h).dg k i j) ha (by
    change Price _ (Cal.D k (fun u => g' u i j) X - _)
    rw [eq]; exact (v.error ((v.tuned h).g i j) ha k X).mono (sub_le_self _ (by spend v)))
  ddg k l i j := v.see ((v.tuned h).ddg k l i j) ha (by
    change Price _ (Cal.D k (Cal.D l (fun u => g' u i j)) X - _)
    rw [eq]
    exact v.error_dd ((v.tuned h).g i j) ha (fun _ => (v.tuned h).dg _ i j) k l X)

abbrev frame (R : Drive s b) (c : Chamber) := booth (σ := Stamp c) R (cap c) R.speed

lemma pivot (X) :
    Jets (cap c) (slope c) (reserve s) (fee s) (frame R c X g).toMJ (sent R c g) X := by
  have plain (w : Wick (Stamp c) b) : setWeight (fun _ => 1) w = w := by
    funext d m
    simp [setWeight]
  have matchJet := v.seen h (unit_scale s b) (X := X) (g' := sent R c g) (fun i j => by
    rw [headSend, plain]
    exact funext (fun x => map_send s _ _ x g (Matrix.entryLinearMap KC KC i j)))
  have map : meter R c X (fun _ => 1) = live s (cap c) R.speed X :=
    funext fun w => by rw [meter, plain]
  rw [map] at matchJet
  exact matchJet

lemma tilt_ok {l} (hl : Rot s b l) (X) :
    Jets (cap c) (slope c) (reserve s) (fee s)
      ((R.turn l g).map (live s (cap c) R.speed X)) (sent R c (tilt l g)) X := by
  have map {A B C : Type} (s : MJ A) (f : A → B) (g : B → C) :
      (s.map f).map g = s.map (g ∘ f) := rfl
  rw [Drive.turn, map]
  exact v.seen h (rot_scale hl) fun i j => funext fun x =>
    map_send s (cap c) R.speed x (tilt l g) (Matrix.entryLinearMap KC KC i j)

end Voyage

lemma splits (v : Voyage R c T z j) [FaintTheory] (X) :
    Split s (cap c) R.speed X :=
  ⟨v.valid.stage, v.shelves, Recovery.plume_zero .., fun _ _ => plume_add ..,
    liftsOn_plume v.motion .id (.const _)⟩

lemma symmetry {g : Parcels c b KM} (h : Clearance R c e g) (X) : (sent R c g X).IsSymm :=
  (map_send s (cap c) _ _ g (Matrix.transposeLinearEquiv _ _ KC KC).toLinearMap).trans
    (send_congr fun d _ m _ i _ => (h.plate d).sym m i X)

namespace Voyage
variable (v : Voyage R c T z j) {g : Parcels c b KM} (h : Clearance R c e g)
include v h
variable [GenericTheory]

lemma hub [RecoveryKit] (X) : Rooted (fee s) (frame R c X g) R.pen.lam (R.pen.gc X) :=
  booth_root R (bg (v.pilot_patch X) (by spend v)) v.lambda h.base

variable [FaintTheory] [RawTheory] [IntegrationTheory]

lemma wide_heads (d) : UniformZ (discFee s) (winch R c (g d)) :=
  v.site (h.plate d).lifts (fun _ _ => ((h.plate d).uniform _ _).mono (by spend v))

lemma even : UniformZ (discFee s) (sent R c g) :=
  UniformZ.sum' fun _ _ => v.wide_heads h _

variable [RecoveryKit] [PrismTheory] [ElemTheory] [Cal.ZoomTheory] [ArcTheory]
  [TransferTheory] [FilterTheory] [CargoTheory]

lemma close (X) :
    Price (slope c + reserve s - fee s) (sent R c g X - R.pen.gc X) := by
  rw [← (v.hub h X).head]
  exact fun i j => ((v.pivot h X).g i j).delta (cutoff s c).slope

variable [RecipeTheory]

lemma running : DensityCheck R c g where
  wide := v.even h
  patch X := by
    refine (RecoveryKit.near v.valid.stage v.run.grant.eligible.trains.timber
      (by spend v) ?_ (fun _ _ => Set.subset_univ _)
      ⟨(v.even h).lifts, fun _ _ => (v.even h).hol _⟩
      (fun _ _ => symmetry h _) (fun _ _ => v.close h _)).patch X trivial
    spend v
  match_send X :=
    (send_density (splits v X) (cutoff s c) (v.hub h X) (v.pivot h X)
      (v.manifest h).toStamped).mono
      (v.high.trans (sub_le_sub_left (by spend v) _))

lemma blown {l} (hl : Rot s b l) :
    Price (110 * c.p)
      (sent R c (R.bare (fun _ => g) l 1) - billow (sent R c g) (sent R c (tilt l g))) := by
  intro X
  have m := v.manifest h
  have t := v.tilt_ok h hl X
  exact (send_current (splits v X) (cutoff s c) (v.hub h X) (v.pivot h X)
    m.toStamped (v.valid.turn m hl) t).mono
      (v.high.trans (sub_le_sub_left (by spend v) _))

omit h in
lemma sail {l} (hl : Rot s b l) : Sail R c T l where
  bare e := by
    rw [show tint s (cap c) R.speed T l e = sent R c (tilt l (T.g e)) from rfl,
      show R.bare T.g l e = R.bare (fun _ => T.g e) l 1 from rfl]
    exact v.blown (v.cleared _) hl
  wide e := by
    apply UniformZ.sum'
    intro d hd
    have hd := MI.mem_cap.mp hd
    have t := v.tables hl
    exact (v.site (t.lifts e _ hd) (fun _ _ => (t.width e _ hd _ _).mono (by spend v))).mono (by spend v)

end Voyage

/-! ### Right-edge sheet supply -/

lemma head_zero {f : Data c b} (h : f 1 0 = 0) : R.ringOut c f 0 = 0 := by
  rw [Drive.ringOut, h]
  exact funext fun _ => hoist_zero ..

namespace Voyage

variable [GenericTheory] [FaintTheory]
variable (v : Voyage R c T z j)
include v

lemma chipped {f : Data c b} (k : Amber.Bundle s c (range s) s.lastBand f)
    (hd : d.size ≤ cap c) (p : ∀ m, Price (post s c d m) (f 1 d m)) :
    Price (slope c * d.size + reserve s) (R.ringOut c f d) := by
  by_cases h : d = 0
  · rw [h, head_zero (k.zero _)]; exact Price.zero
  refine (v.charge ?_ ?_).mono (v.main_bound h)
  · intro X
    exact (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const X))).post (k.lifts 1 _ hd)
  · exact fun m => (p m).mono ((sub_le_self _ (by spend v)).trans tension_le_post)

variable [RecoveryKit] [IntegrationTheory] [RawTheory] [GhostTheory] [HullTheory]
  [PrismTheory] [ElemTheory] [Cal.ZoomTheory] [ArcTheory]
  [TransferTheory] [FilterTheory] [CargoTheory] [RecipeTheory]

lemma clockwork : Clockwork R c T where
  sail := v.sail
  here _ := v.running (v.cleared _)
  there _ := v.running (v.reference _)
  head := head_zero (v.ready.bundle.zero _)
  wide {d} _ := by
    rw [show coalHead R c T d = winch R c (T.g 1 d) - winch R c (throne R c 1 d)
      from funext fun X => hoist_sub _ _ _ X (T.g 1 d) (throne R c 1 d)]
    exact (v.wide_heads (v.cleared _) d).sub (v.wide_heads (v.reference _) d)
  lump hd _ := v.chipped v.ready.bundle hd fun m =>
    (v.prize_coal hd m 1).mono
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (v.prize_nonneg _)) (by spend v))
  spark hd := v.chipped v.ready.spill hd (v.post_spill 1 hd)

end Voyage
end Pay

open Pod Recovery

public theorem makeWardLow [Request] [Design] [Forecast]
    [GenericTheory] [FaintTheory] [RecoveryKit] [IntegrationTheory] [RawTheory]
    [GhostTheory] [HullTheory] [PrismTheory] [ElemTheory] [Cal.ZoomTheory] [ArcTheory]
    [TransferTheory] [FilterTheory] [CargoTheory] [∀ [Zoom], RecipeTheory] [PlaneTheory]
    [Logic.Theory] [EE.Theory] [RoomTheory] [WardTool] [BookTheory] [LoaderTheory] [PodTheory] :
    WardLow where
  delivery hr p :=
    have v := Pay.voyage hr p
    v.delivery v.clockwork

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeWardLow

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
