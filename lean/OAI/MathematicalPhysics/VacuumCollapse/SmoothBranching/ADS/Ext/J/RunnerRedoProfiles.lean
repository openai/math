module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadTrellisProofProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadArmor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRedoGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Solving residual tables

First build the relevant trellis calculus:

* Interchange API for derivatives and sums.
* `rack_L`: on a trellis, apply linearization.
* `fill`: complete an aperture demand off the tested slots to
  take care of divergence through high precision, maintaining
  trellis, reality and support.

Then:

Apply the station solvers for each slot of a decoded residual.
The hard lanes (nonzero ink) use hard inversion with a possible
isolated slot; the zero ink uses the soft solver. Keep the given
sparse cover and use extension through zero for liftability. Keep
conjugation by averaging **before** divergence completion.

See ADS jbelt, high rescue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Interchange

Operators commute with superposition; used after freezing an outer modulation. -/

public section

variable {T R B S : Type} [Reps T R]
  [Reps B S] [Arcs B]

namespace Roll
open Set
section

variable {w : ℝ} {f : T → K4 → B}

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem dif (h : Roll w f) (v) : Roll w (fun t x => difZ (f t) x v) :=
  ⟨LiftsOn.difZ_family ((LiftsOn.id.fst.fst.pair (.snd .id)).post h.lifts)
    (fun z _ => (h.width z.1).hol z.2) (.snd .id) (.const v),
    fun t => (h.width t).difZ_dir v⟩

variable [IntegrationTheory]

theorem dif_sum (h : Roll w f) (μ : MeasureZ T) [μ.Finite] (x v) :
    difZ (fun y => ∫ᶻ t, f t y ∂μ) x v = ∫ᶻ t, difZ (f t) x v ∂μ := by
  have lu : LiftsOn (fun z : K × T => (z.2, x + z.1 • v)) (univ ×ˢ μ.set) :=
    LiftsOn.id.snd.pair (.add (.const x) (.smul (.fst .id) (.const v)))
  have d := hasDifZ_integralZ (μ := μ) (t := 0)
    (f := fun z t => f t (x + z • v)) (g := fun z t => difZ (f t) (x + z • v) v)
    .univ (lu.post h.lifts) (lu.post (h.dif v).lifts)
    (fun z _ t _ => (((h.width t).holAt (x + z • v)).hasDifZ v).congr_line
      (.of_forall fun _ => by rw [smul_eq_mul, mul_one, add_smul, add_assoc]))
  rw [zero_smul, add_zero] at d
  rw [← difZ_line]
  exact d.difZ

end

variable {w : ℝ} {A : T → MF}

theorem entry (h : Roll w A) (i j) : Roll w (fun t x => A t x i j) :=
  ⟨h.lifts.entry i j, fun t => (h.width t).entry i j⟩

theorem matrix (h : ∀ i j, Roll w (fun t x => A t x i j)) : Roll w A :=
  ⟨.matrix fun i j => (h i j).lifts, fun t => .matrix fun i j => (h i j).width t⟩

theorem smul (h : Roll w A) {c} (hc : Roll w (c : T → K4 → KC)) :
    Roll w (fun t x => c t x • A t x) :=
  ⟨hc.lifts.smul h.lifts, fun t => (hc.width t).smul (h.width t)⟩

theorem scale (h : Roll w A) {c : T → KC} (hc : Lifts c) :
    Roll w (fun t => c t • A t) :=
  h.smul (c := fun t _ => c t) ⟨LiftsOn.id.fst.post hc, fun _ => .const _⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem dm (h : Roll w A) (a) : Roll w (fun t x => EE.Spot.dm (A t) x a) :=
  matrix fun i j => (h.entry i j).dif _

variable [IntegrationTheory]

theorem dm_sum (h : Roll w A) (μ : MeasureZ T) [μ.Finite] (x) :
    EE.Spot.dm (fun y => ∫ᶻ t, A t y ∂μ) x = ∫ᶻ t, EE.Spot.dm (A t) x ∂μ := by
  funext a
  apply Matrix.ext
  intro i j
  simp only [integralZ_apply, EE.Spot.dm, Matrix.of_apply, sum_entry]
  exact (h.entry i j).dif_sum μ x (Pi.single a 1)

theorem ddm_sum (h : Roll w A) (μ : MeasureZ T) [μ.Finite] (x) :
    EE.Spot.ddm (fun y => ∫ᶻ t, A t y ∂μ) x = ∫ᶻ t, EE.Spot.ddm (A t) x ∂μ := by
  funext a b
  simp only [EE.Spot.ddm, h.dm_sum μ, integralZ_apply, (h.dm b).dm_sum μ]

theorem div_sum (h : Roll w A) (μ : MeasureZ T) [μ.Finite] (g : MF) (x) :
    EE.Spot.divDen g (fun y => ∫ᶻ t, A t y ∂μ) x =
      ∫ᶻ t, EE.Spot.divDen g (A t) x ∂μ := by
  unfold EE.Spot.divDen
  rw [h.dm_sum μ]
  have e := map_integralZ μ (fun t => (A t x, EE.Spot.dm (A t) x))
    ((EE.divDen_linear (EE.Spot.christ g x)).toLinearMap.restrictScalars K)
  rw [integralZ_pair] at e
  exact e

theorem L_sum (h : Roll w A) (μ : MeasureZ T) [μ.Finite] (G : Rest) (x) :
    G.L (fun y => ∫ᶻ t, A t y ∂μ) x =
      ∫ᶻ t, G.L (A t) x ∂μ := by
  unfold Rest.L EE.Spot.linDensity
  rw [h.dm_sum μ, h.ddm_sum μ]
  have lin := EE.linDensity_linear (G.lam : KC) (G.mu x) (G.gc x) (G.gc x)⁻¹
    (EE.Spot.dm G.gc x) (EE.Spot.ddm G.gc x)
  have e := map_integralZ μ (fun t => (A t x, EE.Spot.dm (A t) x, EE.Spot.ddm (A t) x))
    (lin.toLinearMap.restrictScalars K)
  rw [integralZ_pair, integralZ_pair] at e
  exact e

end Roll

end

/-! ## Completing hard demands

Fill a hard load off the light slots, making the divergence very small.
Use triangular filling in the flat divergence followed by iteration,
gaining on the connection with a U-slot. Abstracted over any
differential space of fields (or families thereof) where the
U-derivative has an exact primitive. All iteration is finite. -/

namespace Redo.Fill

variable {T : Type}

/-- Families of scalar fields. -/
abbrev Family (T : Type) := T → K4 → KC

def D (i : Fin 4) (f : Family T) : Family T :=
  fun t => Cal.D i (f t)

def christ (g : MF) (i a b : Fin 4) (f : Family T) : Family T :=
  fun t x => EE.Spot.christ g x i a b * f t x

/-- A differential space for filling, with fee `w` for a derivative
or connection coefficient, getting price `2*w` on a connection coefficient
with U-slot. -/
structure Kit (g : MF) (w : ℝ) (S : Family T → Prop) : Prop where
  pos : 0 < w
  zero : S 0
  sub {f h} : S f → S h → S (f - h)
  width {f} (hf : S f) (t) : UniformZ w (f t)
  diff {f} (hf : S f) (i) : S (D i f)
  conn {f} (hf : S f) (i a b) : S (christ g i a b f)
  cheap {f} (hf : S f) {t x} (h : f t x ≠ 0) : Price (-w) (EE.Spot.christ g x)
  light {f} (hf : S f) {t x} (h : f t x ≠ 0)
      {a b : Fin 4} (hu : a = 1 ∨ b = 1) (i) :
    Price (2 * w) (EE.Spot.christ g x i a b)
  primitive {p f} : S f → Price p f → ∃ h, S h ∧ Price p h ∧ D 1 h = f

variable {g : MF} {w : ℝ} {S : Family T → Prop}

/-- Entry of a tensor family. -/
def slot (A : T → MF) (i j : Fin 4) : Family T := fun t x => A t x i j

/-- Component of divergence. -/
def flux (g : MF) (A : T → MF) (i : Fin 4) : Family T :=
  fun t x => EE.Spot.divDen g (A t) x i

theorem flux_eq (A : T → MF) (i : Fin 4) :
    flux g A i = ∑ a, D a (slot A a i) + ∑ a, ∑ b, christ g i a b (slot A a b) := by
  funext t x
  simp only [Pi.add_apply, Finset.sum_apply]
  rfl

section
variable [ArcTheory] {A B : MF} {x : K4}

omit [ArcTheory] in
private theorem entry (hA : HolAt A x) (i j) : HolAt (fun y => A y i j) x :=
  hA.linear (Matrix.entryLinearMap K KC i j)

theorem div_sub (hA : HolAt A x) (hB : HolAt B x) :
    EE.Spot.divDen g (A - B) x = EE.Spot.divDen g A x - EE.Spot.divDen g B x := by
  have dm (a i j) :
      EE.Spot.dm (A - B) x a i j = EE.Spot.dm A x a i j - EE.Spot.dm B x a i j :=
    (entry hA i j).difZ_sub (entry hB i j) _
  funext i
  simp only [EE.Spot.divDen, EE.divDen, dm, Pi.sub_apply, Matrix.sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  abel

public theorem div_smul (hA : HolAt A x) (c : KC) :
    EE.Spot.divDen g (c • A) x = c • EE.Spot.divDen g A x := by
  have dm (a i j) : EE.Spot.dm (c • A) x a i j = c * EE.Spot.dm A x a i j := by
    have d := (entry hA i j).difZ_linear (c • LinearMap.id : KC →ₗ[K] KC) (Pi.single a 1)
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul] at d
    exact d
  funext i
  simp only [EE.Spot.divDen, EE.divDen, dm, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_left_comm _ c, ← Finset.mul_sum, ← mul_add]
end

namespace Kit

variable (k : Kit g w S)
include k

theorem neg {f} (hf : S f) : S (-f) := by simpa using k.sub k.zero hf
theorem add {f h} (hf : S f) (hh : S h) : S (f + h) := by simpa using k.sub hf (k.neg hh)

theorem sum {ι} {I : Finset ι} {f : ι → Family T} (hf : ∀ i ∈ I, S (f i)) :
    S (∑ i ∈ I, f i) :=
  Finset.sum_induction f S (fun _ _ => k.add) k.zero hf

theorem div {A : T → MF} (hA : ∀ i j, S (slot A i j)) (i) : S (flux g A i) := by
  rw [flux_eq]
  exact k.add (k.sum fun a _ => k.diff (hA a i) _) (k.sum fun a _ => k.sum fun b _ =>
    k.conn (hA a b) ..)

variable [ArcTheory] {p : ℝ}

theorem D_price {f} (hf : S f) (pf : Price p f) (i) : Price (p - w) (D i f) := by
  have pi : Price 0 (Pi.single i 1 : K4) := fun j => by
    rw [Pi.single_apply]; split
    · exact .one
    exact .zero
  exact fun t => ((k.width hf t).price_difZ (pf.apply t) pi).mono (by simp)

theorem div_price {A : T → MF} (hA : ∀ i j, S (slot A i j))
    (pA : ∀ i j, Price p (slot A i j)) (i) :
    Price (p - w) (flux g A i) := by
  rw [flux_eq]
  refine .add (.sum fun a _ => k.D_price (hA a i) (pA a i) _) (.sum fun a _ => .sum fun b _ => ?_)
  intro t x
  by_cases h : slot A a b t x = 0
  · rw [christ, h, mul_zero]
    exact .zero
  exact (((((k.cheap (hA ..) h).apply i).apply a).apply b).mul (((pA a b).apply t).apply x)).mono
    (by linarith)

theorem D_sub {f h} (hf : S f) (hh : S h) (i) : D i (f - h) = D i f - D i h := by
  funext t x
  exact ((k.width hf t).holAt x).difZ_sub ((k.width hh t).holAt x) _

theorem flux_sub {A B : T → MF} (hA : ∀ i j, S (slot A i j)) (hB : ∀ i j, S (slot B i j)) (i) :
    flux g (A - B) i = flux g A i - flux g B i := by
  funext t x
  have a : UniformZ w (A t) := .matrix fun i j => k.width (hA i j) t
  have b : UniformZ w (B t) := .matrix fun i j => k.width (hB i j) t
  exact congrFun (div_sub (g := g) (a.holAt x) (b.holAt x)) i

/-- Flat divergence has an exact triangular right inverse. Its error as
a curved divergence inverse is small. -/
private theorem step (r : Fin 4 → Family T) (hr : ∀ i, S (r i)) (pr : ∀ i, Price p (r i)) :
    ∃ M : T → MF, (∀ i j, S (slot M i j)) ∧
      (∀ i j, Price (p - w) (slot M i j)) ∧
      (∀ t, SymF (M t)) ∧
      (∀ i j, i ≠ 1 → j ≠ 1 → slot M i j = 0) ∧
      ∀ i, Price (p + w) (r i - flux g M i) := by
  classical
  -- UU component updated after integrating the other rows
  choose R hR pR dR using fun i => k.primitive (hr i) (pr i)
  let off := Finset.univ.erase (1 : Fin 4)
  let a := r 1 - ∑ i ∈ off, D i (R i)
  have ha : S a := k.sub (hr _) (k.sum fun i _ => k.diff (hR i) _)
  have le : p - w ≤ p := by linarith [k.pos]
  have pa : Price (p - w) a := ((pr _).mono le).sub (.sum fun i _ => k.D_price (hR i) (pR i) i)
  obtain ⟨b, hb, pb, db⟩ := k.primitive ha pa
  let m (i j : Fin 4) :=
    if i = 1 then (if j = 1 then b else R j)
    else if j = 1 then R i else 0
  have hm (i j) : S (m i j) := by unfold m; split_ifs <;> first | assumption | apply hR | exact k.zero
  have pm (i j) : Price (p - w) (m i j) := by
    unfold m
    split_ifs
    · exact pb
    · exact (pR j).mono le
    · exact (pR i).mono le
    · exact .zero
  have zero (i j) (hi : i ≠ 1) (hj : j ≠ 1) : m i j = 0 := by simp [m, hi, hj]
  have flat (i) : ∑ j, D j (m j i) = r i := by
    by_cases hi : i = 1
    · subst i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), show m 1 1 = b by simp [m], db]
      have e : ∑ j ∈ off, D j (m j 1) = ∑ j ∈ off, D j (R j) :=
        Finset.sum_congr rfl fun j hj => by simp [m, (Finset.mem_erase.mp hj).1]
      rw [e]
      exact sub_add_cancel _ _
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · simpa [m, hi] using dR i
    intro j _ hj
    rw [zero _ _ hj hi]
    simpa using k.D_sub k.zero k.zero j

  let M : T → MF := fun t x => Matrix.of fun i j => m i j t x
  have me (i j) : slot M i j = m i j := rfl
  refine ⟨M, hm, pm, ?_, zero, ?_⟩
  · exact fun t => SymF.iff.mpr fun x i j => by
      change m j i t x = m i j t x
      unfold m
      split_ifs <;> rfl
  intro i
  simp only [flux_eq, me, flat, sub_add_eq_sub_sub, sub_self, zero_sub]
  refine .neg (.sum fun j _ => .sum fun l _ => ?_)
  intro t x
  by_cases h : m j l t x = 0
  · rw [christ, h, mul_zero]
    exact .zero
  have u : j = 1 ∨ l = 1 := by
    by_contra! huv
    rw [zero _ _ huv.1 huv.2] at h
    exact h rfl
  exact ((k.light (hm j l) h u i).mul (((pm j l).apply t).apply x)).mono (by linarith)

theorem complete {A : T → MF} (hA : ∀ i j, S (slot A i j))
    (sA : ∀ t, SymF (A t)) (pA : Price p A) (q : ℝ) :
    ∃ B : T → MF, (∀ i j, S (slot B i j)) ∧ (∀ t, SymF (B t)) ∧
      (∀ i j, i ≠ 1 → j ≠ 1 → slot B i j = slot A i j) ∧
      Price (p - 2 * w) B ∧ (∀ i, Price q (flux g B i)) := by
  let good (B : T → MF) :=
    (∀ i j, S (slot B i j)) ∧ (∀ t, SymF (B t)) ∧
    (∀ i j, i ≠ 1 → j ≠ 1 → slot B i j = slot A i j) ∧ Price (p - 2 * w) B
  have iter (n : ℕ) : ∃ B, good B ∧ (∀ i, Price (p - w + n * w) (flux g B i)) := by
    induction n with
    | zero =>
      refine ⟨A, ⟨hA, sA, by simp, pA.mono (by linarith [k.pos])⟩, ?_⟩
      push_cast; rw [zero_mul, add_zero]
      exact k.div_price hA fun i j t x => pA t x i j
    | succ n ih =>
      obtain ⟨B, ⟨hB, sB, eB, pB⟩, ih⟩ := ih
      obtain ⟨M, hM, pM, sM, eM, hi⟩ := k.step _ (k.div hB) ih
      have pm : Price (p - w + n * w - w) M := fun t x i j => pM i j t x
      have le : p - 2 * w ≤ p - w + n * w - w := by nlinarith [k.pos]
      refine ⟨B - M, ⟨fun i j => k.sub (hB i j) (hM i j),
        fun t => (sB t).sub (sM t), ?_, pB.sub (pm.mono le)⟩, ?_⟩
      · intro i j hi hj
        change slot B i j - slot M i j = _
        rw [eB _ _ hi hj, eM _ _ hi hj, sub_zero]
      · intro i
        rw [k.flux_sub hB hM]
        exact (hi i).mono (by push_cast; linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((q - p + w) / w)
  rw [div_lt_iff₀ k.pos] at hn
  obtain ⟨B, ⟨hB, sB, eB, pB⟩, hi⟩ := iter n
  exact ⟨B, hB, sB, eB, pB, fun i => (hi i).mono (by linarith)⟩

end Kit

end Redo.Fill

/-! ## Trellis operations -/

namespace Redo

open Chamber (Tassel)
open Fill
open Filter

variable [Request] [Design] [Forecast]

public abbrev pilot (s : Stage) (G : Rest) := G.pen s.α

public abbrev T (b : Book) := Ink b.Wave × Beat
public abbrev Table (b : Book) := Ink b.Wave → Beat → MF

variable {s : Stage} {b : Book} {v : Speed b} {k : ℕ} {r : ℝ} {G : Rest} {f : Table b}

-- Use explicit T args to avoid inference issues

def flip {b : Book} (t : T b) : T b := (t.1.flip, -t.2)

/-- Fields restricted to hard lanes, with an angular aperture. -/
@[expose] public def Aperture (s : Stage) (σ : K) (z : Table b) : Prop :=
  ∀ m i u, z m i u ≠ 0 → (b.charge m.word).2 ≠ 0 ∧ Tassel s σ (u 3)

/-- Support grade and valid inputs. -/
public structure Rack (s : Stage) {b : Book} (v : Speed b) (G : Rest)
    (k : ℕ) (r : ℝ) : Prop extends Stand s v where
  timber : s.Timber G
  tier : s.Tier k r s.lastBand

namespace Rack
variable (h : Rack s v G k r)
include h

public theorem shelves : k ≤ s.shelves :=
  h.tier.count.trans (by eprice [])

public theorem garth : 0.1 * s.w ≤ r :=
  le_trans (by eprice []) h.tier.lower

public theorem roll [BarkTheory] (hf : v.Trellis s k r f) :
    Roll s.bandR (Function.uncurry f) :=
  h.toRoll hf h.garth h.shelves

end Rack

public theorem coat [ProfileTheory] (hs : s.Valid) (hg : s.Timber G) :
    (pilot s G).Coat s.sill s.bandN :=
  (hs.fieldStage.plane.fieldTape.coat_pen hg
    (show ExactPrice s.peel s.α from ExactPrice.mon _)).mono
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos])

theorem cane_of_sleeve (hb : b.Bark s) {a : K4 → KC}
    (ha : Sleeve s.sill s.bandN a) : b.Cane s 0 0 a := by
  refine ⟨?_, fun _ => (hb.wave (δ := 0) .zero).sector ?_⟩
  · have e : b.tine s 0 0 = 0 := by
      simp [Book.tine, Book.strand, Book.charge]
      simpa using! s.frame.lab_add 0 0
    rw [e]
    refine ⟨ha.reg, ha.still.flo, fun n => (n rfl).elim, ?_⟩
    intro _ d r hd hr
    exact hb.stage.of_shell (fun x u _ => ha.hol x u) d r hd hr.sill
  · intro e
    simpa using congrFun e 0

/-- Reuse support and sparsity. -/
theorem trellis {r' : ℝ} (hf : v.Trellis s k r f) {z : T b → MF}
    (hl : Lifts (Function.uncurry z))
    (cane : ∀ t, b.Cane s t.1 (v.dent s t.1 t.2) (z t))
    (mist : ∀ t, s.Misted r' (z t))
    (support : ∀ t, z t ≠ 0 → f t.1 t.2 ≠ 0)
    (re : ∀ t, bar (z t) = z (flip t))
    (sym : ∀ t, SymF (z t)) :
    v.Trellis s k r' (Function.curry z) where
  lifts := ((LiftsOn.id.fst.pair (.fst (.snd .id))).pair (.snd (.snd .id))).post hl
  cane m i := cane (m, i)
  stored m i := mist (m, i)
  support m i hn := hf.support m i (support _ hn)
  real m i := re (m, i)
  sym m i := sym (m, i)
  sparse := hf.sparse.mono fun m e => funext fun i =>
    of_not_not fun n => support (m, i) n (congrFun e i)

/-! ## Families in a differential space -/

structure Load (s : Stage) {b : Book} (v : Speed b) (G : Rest) (k : ℕ) (r : ℝ)
    (f : Table b) (P : T b → K4 → Prop) : Prop extends Rack s v G k r where
  trellis : v.Trellis s k r f
  support (t x) : f t.1 t.2 x ≠ 0 → P t x
  stable (t x) : ∀ᶠ y in nhdsZ x, P t y → P t x

variable {P : T b → K4 → Prop}

namespace Load

structure Fleet (_ : Load s v G k r f P) (a : Family (T b)) : Prop where
  lifts : Lifts (Function.uncurry a)
  cane (t) : b.Cane s t.1 (v.dent s t.1 t.2) (a t)
  support (t x) : a t x ≠ 0 → f t.1 t.2 ≠ 0 ∧ Price (s.fy r) (s.α * x 2) ∧ P t x

variable (H : Load s v G k r f P)

theorem matrix {z : T b → MF} (ha : ∀ i j, H.Fleet (slot z i j)) (re : ∀ t, bar (z t) = z (flip t))
    (sym : ∀ t, SymF (z t)) [BarkTheory] :
    v.Trellis s k r (Function.curry z) ∧ ∀ t x, z t x ≠ 0 → P t x := by
  have h t x (n : z t x ≠ 0) : f t.1 t.2 ≠ 0 ∧ Price (s.fy r) (s.α * x 2) ∧ P t x := by
    by_contra hn
    exact n (Matrix.ext fun i j => of_not_not fun e => hn ((ha i j).support t x e))
  refine ⟨Redo.trellis H.trellis (.matrix fun i j => (ha i j).lifts) ?_
    (fun t x n => (h t x n).2.1) ?_ re sym, fun t x n => (h t x n).2.2⟩
  · exact fun t => H.bark.matrix.mpr fun i j => (ha i j).cane t
  · exact fun t n e => n (funext fun x => of_not_not fun nx => (h t x nx).1 e)

theorem entry [BarkTheory] (i j) : H.Fleet (slot (Function.uncurry f) i j) where
  lifts := ((H.toRack.roll H.trellis).entry i j).lifts
  cane t := H.bark.matrix.mp (H.trellis.cane ..) i j
  support t x n := by
    have n' : f t.1 t.2 x ≠ 0 := fun e => n (congrArg (· i j) e)
    exact ⟨fun e => n' (congrFun e x), H.trellis.stored _ _ _ n', H.support t x n'⟩

theorem zero [BarkTheory] : H.Fleet 0 :=
  ⟨.const _, fun _ => H.bark.zero .., fun _ _ n => (n rfl).elim⟩

namespace Fleet

variable {H} {a d : Family (T b)}

theorem mist (ha : H.Fleet a) (t) : s.Misted r (a t) :=
  fun x n => (ha.support t x n).2.1

theorem size (ha : H.Fleet a) (t) (n : a t ≠ 0) :
    s.seed (v.dent s t.1 t.2) ∧ t.1.card ≤ s.shelves := by
  have h := H.trellis.support t.1 t.2 fun e =>
    n (funext fun x => of_not_not fun nx => (ha.support t x nx).1 e)
  exact ⟨H.dent _ h.2.2.2, h.1.trans H.shelves⟩

variable [BarkTheory]

theorem width (ha : H.Fleet a) (t) : UniformZ s.bandR (a t) := by
  by_cases n : a t = 0
  · rw [n]; exact .const _
  exact H.bark.uniform (ha.cane t) (ha.size _ n).1 (ha.size _ n).2 ((ha.mist t).stored H.garth)

theorem sub (ha : H.Fleet a) (hd : H.Fleet d) : H.Fleet (a - d) := by
  refine ⟨ha.lifts.sub hd.lifts, fun t => H.bark.sub (ha.cane t) (hd.cane t), ?_⟩
  intro t x n
  by_cases e : a t x = 0
  · exact hd.support t x fun g => n (by simp [e, g])
  exact ha.support t x e

theorem scale (ha : H.Fleet a) {c : T b → KC} (hc : Lifts c) :
    H.Fleet (fun t x => c t * a t x) :=
  ⟨(LiftsOn.id.fst.post hc).mul ha.lifts, fun t => H.bark.smul _ (ha.cane t),
    fun t x n => ha.support t x (right_ne_zero_of_mul n)⟩

theorem add (ha : H.Fleet a) (hd : H.Fleet d) : H.Fleet (a + d) := by
  simpa using ha.sub (H.zero.sub hd)

theorem sum {ι} {I : Finset ι} {g : ι → Family (T b)} (hg : ∀ i ∈ I, H.Fleet (g i)) :
    H.Fleet (fun t x => ∑ i ∈ I, g i t x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction g H.Fleet (fun _ _ => add) H.zero hg

theorem mul (ha : H.Fleet a) {c : K4 → KC} (hc : Sleeve s.sill s.bandN c) :
    H.Fleet (fun t x => c x * a t x) := by
  refine ⟨(LiftsOn.id.snd.post hc.lifts).mul ha.lifts, ?_,
    fun t x n => ha.support t x (right_ne_zero_of_mul n)⟩
  intro t
  by_cases n : a t = 0
  · simp only [n, Pi.zero_apply, mul_zero]
    exact H.bark.zero ..
  obtain ⟨seed, size⟩ := ha.size t n
  simpa only [zero_add] using
    H.bark.mul (cane_of_sleeve H.bark hc) (ha.cane t) .zero seed (by rwa [zero_add])

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem diff (ha : H.Fleet a) (i) : H.Fleet (D i a) := by
  have h : Roll s.bandR a := ⟨ha.lifts, ha.width⟩
  refine ⟨(h.dif _).lifts, fun t => H.bark.diff _ (ha.cane t), ?_⟩
  intro t x n
  by_contra hn
  have : a t =ᶠ[nhdsZ x] (fun _ => 0) := by
    filter_upwards [H.stable t x, disc_mem_nhdsZ (s.fy r - s.peel)] with y h hy
    by_contra ny
    obtain ⟨ne, u, p⟩ := ha.support t y ny
    apply hn
    refine ⟨ne, ?_, h p⟩
    have α : Price s.peel s.α := .mon _
    rw [← sub_sub_self (y 2) (x 2), mul_sub]
    exact u.sub ((α.mul ((mem_disc.mp hy).apply 2).price).mono (by linarith only))
  exact n ((difZ_congr this _).trans (difZ_const ..))

end Fleet

variable [BarkTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]

theorem lin (i j) :
    H.Fleet (fun t x => (pilot s G).L (f t.1 t.2) x i j) := by
  have hc := coat H.hs H.timber
  simp only [hc.toValid.expand_L]
  refine Fleet.sum fun a _ => Fleet.mul ?_ ((Invoice.kernel_L a i j).recipe.sleeve hc.field.base)
  cases a with
  | v i j => exact H.entry i j
  | d k i j => exact (H.entry i j).diff k
  | dd k l i j => exact ((H.entry i j).diff l).diff k

end Load

public theorem rack_L [BarkTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
    (h : Rack s v G k r) (hf : v.Trellis s k r f) :
    v.Trellis s k r (fun m i => (pilot s G).L (f m i)) := by
  let H : Load s v G k r f (fun _ _ => True) := ⟨h, hf, by simp, by simp⟩
  have g := (coat h.hs h.timber).toValid.fieldLive
  refine (H.matrix (z := fun t => (pilot s G).L (f t.1 t.2)) H.lin ?_ ?_).1
  · intro t
    rw [← g.L_bar (hf.cane ..).reg, hf.real]
    rfl
  · exact fun t => g.sym_L (hf.cane ..).reg (hf.sym _ _)

theorem christ_sleeve [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (hs : s.Valid) (hg : s.Timber G) (i j k) :
    Sleeve s.sill s.bandN (fun x => EE.Spot.christ (pilot s G).gc x i j k) := by
  have hc := (coat hs hg).field
  have d (i j k) : Sleeve s.sill s.bandN
      (fun x => EE.Spot.dm (pilot s G).gc x i j k) :=
    (hc.gc.entry j k).D i
  unfold EE.Spot.christ EE.christ
  exact .mul (.const _) (.sum fun a _ => .mul (hc.inv.entry i a)
    (((d ..).add (d ..)).sub (d ..)))

public abbrev tag (s : Stage) (v : Speed b) (t : T b) : Label :=
  b.tine s t.1 (v.dent s t.1 t.2)

public theorem tag_q (s : Stage) (v : Speed b) (t : T b) :
    (tag s v t).q = (s.frame.lab (b.charge t.1.word)).q := by
  simp [tag, Book.tine, Frame.lab, Label.q, Book.strand]

public theorem Rack.low (h : Rack s v G k r) (hf : v.Trellis s k r f)
    (t : T b) (hf' : f t.1 t.2 ≠ 0) (n : (b.charge t.1.word).2 ≠ 0) :
    Low 0 (tag s v t).q := by
  rw [tag_q]
  obtain ⟨hm, loc, _⟩ := hf.support _ _ hf'
  have cap : k ≤ s.storeCap := h.tier.count.trans (by eprice [])
  rcases (h.hb.q_band (hm.trans cap) loc n).1 with g|g
  · exact g.low.mono (by eprice [s.weight_pos])
  exact g.low

theorem lifts_charge (hb : b.Valid s) : Lifts (fun t : T b => b.charge t.1.word) :=
  LiftsOn.id.fst.ink_word.word_dot (LiftsOn.id.snd.post hb.lifts_freq)

theorem lifts_q (hb : b.Valid s) : Lifts (fun t => (tag s v t).q) := by
  simp only [tag_q]
  exact .mul (.const _) (lifts_charge hb).snd

theorem q_flip (t : T b) : (tag s v (flip t)).q = -(tag s v t).q := by
  simp only [tag_q, flip, Book.charge, Ink.word_flip, Word.neg_dot, Frame.lab_neg]
  rfl

section
omit [Request] [Design] [Forecast]

/-- Horizontal primitive multiplier (regularize the inverse, only
hard entries will matter). -/
def β (q : K) : KC :=
  -KC.I * (↑(q * (max (mon 1) (q ^ 2))⁻¹) : KC)

theorem lifts_β : Lifts β :=
  .mul (.const _) (.ofK (.mul .id (.inv (.max (.const _) (.pow .id 2))
    (fun _ _ => ((mon_pos _).trans_le (le_max_left _ _)).ne'))))

theorem β_neg (q : K) : β (-q) = conj (β q) := by simp [β]

theorem β_props {q} (h : Low 0 q) : Price 0 (β q) ∧ KC.I * (q : KC) * β q = 1 := by
  have le : mon 1 ≤ q ^ 2 := by
    by_contra! lt
    have p := (Price.mon 1).of_le (sq_nonneg q) lt.le
    exact (h.pow 2) (p.high (by norm_num))
  rw [β, max_eq_right le, show q * (q ^ 2)⁻¹ = q⁻¹ by field_simp [h.ne_zero]]
  refine ⟨(Price.I.neg.mul h.inv.ofK).mono (by norm_num), ?_⟩
  rw [mul_mul_mul_comm, mul_neg, KC.I_mul_I, ← KC.ofK_mul, mul_inv_cancel₀ h.ne_zero]
  simp

end

/-! ## Hard filling -/

namespace Load

def Paired (H : Load s v G k r f P) (a : Family (T b)) : Prop :=
  H.Fleet a ∧ ∀ t x, conj (a t x) = a (flip t) x

abbrev through (s : Stage) (σ : K) (t : T b) (x : K4) :=
  (b.charge t.1.word).2 ≠ 0 ∧ Tassel s σ (x 3)

abbrev fee (s : Stage) := s.fy 0.02

variable {σ : K} {H : Load s v G k r f (through s σ)} {a : Family (T b)}

theorem Paired.low (ha : H.Paired a) {t x} (h : a t x ≠ 0) : Low 0 (tag s v t).q :=
  H.low H.trellis t (ha.1.support t x h).1 (ha.1.support t x h).2.2.1

variable [BarkTheory]

theorem Paired.radius (ha : H.Paired a) {t x} (h : a t x ≠ 0) :
    Price (-Recoil.radius s) (x 2) := by
  obtain ⟨seed, size⟩ := ha.1.size t fun e => h (congrFun e x)
  exact ((H.bark.near (ha.1.cane t) seed size (ha.low h).ne_zero).2 x h).mono (by eprice [s.weight_pos])

variable [RawTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [ProfileTheory] [RecoveryKit]

theorem kit (H : Load s v G k r f (through s σ)) :
    Kit (pilot s G).gc (fee s) H.Paired where
  pos := by eprice [s.weight_pos]
  zero := ⟨H.zero, by simp⟩
  sub ha hd := ⟨ha.1.sub hd.1, by simp [ha.2, hd.2]⟩
  width ha t := (ha.1.width t).mono (by eprice [s.weight_pos])
  diff {a} ha i := by
    refine ⟨ha.1.diff i, fun t x => ?_⟩
    unfold D
    rw [← show (fun y => conj (a t y)) = a (flip t) from funext (ha.2 t)]
    exact (((ha.1.width t).holAt x).difZ_linear
      (starLinearEquiv K (A := KC)).toLinearMap _).symm
  conn ha i j k := by
    refine ⟨ha.1.mul (christ_sleeve H.hs H.timber i j k), fun t x => ?_⟩
    have hc := (coat H.hs H.timber).toValid.fieldLive
    simp only [christ, map_mul, ha.2, ← hc.christ_cast]
    congr 1
    exact KC.conj_ofK _
  cheap ha _ _ h := (RecoveryKit.light H.hs H.timber (ha.radius h)).1.mono (by eprice [s.weight_pos])
  light ha _ _ h _ _ hu i := by
    have l := (RecoveryKit.light H.hs H.timber (ha.radius h)).2 i
    have le : 2 * fee s ≤ s.fy 0.40 := by eprice [s.weight_pos]
    rcases hu with rfl|rfl
    · exact (l _).1.mono le
    exact (l _).2.mono le
  primitive {p a} ha pa := by
    let c (t : T b) := β (tag s v t).q
    have w := ha.1.scale (c := c) ((lifts_q H.hb).post lifts_β)
    refine ⟨_, ⟨w, fun t x => by simp only [c, map_mul, q_flip, β_neg, ha.2]⟩, ?_, ?_⟩
    · intro t x
      by_cases h : a t x = 0
      · beta_reduce; rw [h, mul_zero]; exact .zero
      exact ((β_props (ha.low h)).1.mul ((pa.apply t).apply x)).mono (by simp)
    · funext t x
      rw [D, (w.cane t).flo.D_U x, smul_eq_mul, ← mul_assoc]
      by_cases h : a t x = 0
      · rw [h, mul_zero]
      exact (congrArg (· * a t x) (β_props (ha.low h)).2).trans (one_mul _)

end Load

variable [RawTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
  [BarkTheory] [ProfileTheory] [RecoveryKit]

theorem fill {σ p} (h : Rack s v G k r)
    (hf : v.Trellis s k r f) (ha : Aperture s σ f) (hp : Price p f) (q : ℝ) :
    ∃ z, v.Trellis s k r z ∧ Aperture s σ z ∧ Price (p - s.fy 1) z ∧
      Price q (fun m i => Raw.div (pilot s G).gc (z m i)) ∧
      ∀ m i, keepOff 1 (z m i) = keepOff 1 (f m i) := by
  have H : Load s v G k r f (Load.through s σ) := by
    refine ⟨h, hf, fun _ x => ha _ _ x, fun _ x => ?_⟩
    filter_upwards [disc_mem_nhdsZ (s.fy s.w)] with y hy
    rintro ⟨hard, u, turn, price⟩
    refine ⟨hard, u, turn, ?_⟩
    rw [show x 3 - σ - u = y 3 - σ - u - (y 3 - x 3) by abel]
    exact price.sub ((mem_disc.mp hy).apply 3).price
  have entry i j : H.Paired (slot (Function.uncurry f) i j) :=
    ⟨H.entry .., fun t x => congrArg (fun g => g x i j) (hf.real t.1 t.2)⟩
  obtain ⟨B, V, S, E, P, Q⟩ := H.kit.complete entry (fun t => hf.sym t.1 t.2)
    (p := p) (fun t => hp t.1 t.2) q
  obtain ⟨T, A⟩ := H.matrix (fun i j => (V i j).1)
    (fun t => funext fun x => Matrix.ext fun i j => (V i j).2 t x) S
  refine ⟨_, T, fun m i => A (m, i), fun m i => ?_, fun m i x a => Q a (m, i) x, ?_⟩
  · exact (P.apply (m, i)).mono (by eprice [s.weight_pos])
  · intro m i
    funext x
    apply Matrix.ext
    intro a b
    simp only [keepOff, Matrix.of_apply]
    split
    · rfl
    next h => exact congrFun (congrFun (E a b (not_or.mp h).1 (not_or.mp h).2) (m, i)) x

end Redo

end

namespace Redo

open ZoomCalc Set
open scoped ComplexConjugate
open Chamber (Tassel)

variable [Zoom] [Request] [Design] [Forecast]

public abbrev inner (c : Chamber) (s : Stage) := c.Cradle s (0.9 * s.front)

open Classical in
/-- Slot off which we test the equation. -/
@[expose] public def omitRow {A : Type} (m : Ink A) : Fin 4 :=
  if m = 0 then 2 else 1

omit [Zoom] [Request] [Design] [Forecast] in
public theorem omit_flip {A : Type} (m : Ink A) : omitRow m.flip = omitRow m := by
  have e : m.flip = 0 ↔ m = 0 :=
    ⟨fun h => by rw [← m.flip_flip, h, Ink.flip_zero], fun h => by rw [h, Ink.flip_zero]⟩
  unfold omitRow
  classical
  exact if_congr e rfl rfl

/-!
## Rescue of the hard light equation

For a hard-band source at a label with an assigned isolated slot
(or with a gap), solve after allowing an error supported through an
angular aperture. See ADS jbelt.

Specifically run the restricted inversions twice, once on the source
and once on the aperture-localized pin. The second scalar residual
is a unit, by listening. Combining therefore kills the scalar
residual with controlled costs. This method also gives liftability
in families by the liftability property of the field solver.
-/

section
variable {s : Stage}

/-- Aperture bump. -/
public structure Hatch (s : Stage) (χ : K → K) : Prop where
  width : UniformZ s.bandN χ
  price : Price (-s.bandN) χ
  nonneg (u) : 0 ≤ χ u
  mean : (∫ᶻ t, χ (2 * K.pi * t) ∂unitZ) = 1
  periodic (u k) : IntK k → χ (u + 2 * K.pi * k) = χ u

structure Slot (s : Stage) (k : Keyboard) (l : Label) (Y : MF) : Prop where
  aud : s.Audible l
  pin : (s.Gap l s.rawGap ∧ Y = 0) ∨
    ∃ i : Voice, i.Valid l ∧ s.Tuned (l.note i) ∧ Y = k.pin (l.note i)

structure SlotKit (s : Stage) (k : Keyboard) : Prop where
  band : WF.HardLaws s k
  board : Mode.Board s k
  law : k.G.SlotLaw
  rate (u) : ExactPrice 0 (s.clockRate u)
  box {l} (aud : s.Audible l) :
    Rest.Boxed (-s.pitchR) (8 * s.pitchR) (s.hard l)

/-- Answer with an aperture error. -/
structure Won (s : Stage) (k : Keyboard) (χ : K → K)
    (l : Label) (f h Z : MF) : Prop where
  hard : s.hard l h
  hardZ : s.hard l Z
  sym : SymF h
  symZ : SymF Z
  support {x} : χ (x 3) = 0 → Z x = 0
  price {p} : Price p f → Price (p - s.fy 1) h ∧ Price (p - s.fy 1) Z
  eqn : keepOff 1 (k.G.L h + f + Z) = 0

namespace Slot

variable {k : Keyboard} {χ : K → K} {l : Label} {Y f : MF}

local notation "cost" => s.fy 0.01

omit [Request] [Design] [Forecast] in
private theorem pass_mono {G : Rest} {S : MF → Prop} {b c : ℝ}
    (p : G.Pass l Y S b) (h : b ≤ c) : G.Pass l Y S c :=
  { p with price := fun _ _ _ hf sf ha pf pa => (p.price hf sf ha pf pa).mono (by gcongr) }

private theorem pass (hy : Slot s k l Y) (kit : SlotKit s k) :
    k.G.Pass l Y (s.hard l) cost := by
  rcases hy.pin with ⟨gap, rfl⟩ | ⟨i, v, t, rfl⟩
  · apply pass_mono (kit.band.vacant hy.aud _ _ gap) <;> eprice [s.weight_pos]
  · exact pass_mono (kit.band.pinned v t) (by eprice [s.weight_pos])

private theorem y_price (hy : Slot s k l Y) (kit : SlotKit s k) :
    Price (-cost) Y := by
  rcases hy.pin with ⟨_, rfl⟩ | ⟨_, _, t, rfl⟩
  · exact .zero
  exact (kit.board.playing t).pin_price.mono (by eprice [s.weight_pos])

private def mask (χ : K → K) (Y : MF) : MF := fun x => χ (x 3) • Y x

private theorem mask_hard (ap : Hatch s χ) (hy : s.hard l Y) :
    s.hard l (mask χ Y) := by
  have supp (x) : mask χ Y x ≠ 0 → Y x ≠ 0 := by simp [mask]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine Reg.smul ⟨s.bandN, ?_⟩ hy.reg
    exact ⟨(LiftsOn.id.apply 3).post ap.width.lifts,
      fun x => (ap.width.hol (x 3)).comp (.apply .id 3) fun _ h =>
        mem_disc.mpr ((mem_disc.mp h).apply 3)⟩
  · obtain ⟨p, h⟩ := hy.short
    exact ⟨p, fun x hx => h x (supp x hx)⟩
  · intro x y u k hk
    change χ (x 3 + 2 * K.pi * k) • _ = _ • (χ _ • _)
    rw [ap.periodic _ k hk, hy.flo _ _ _ k hk, smul_comm]
  · exact fun x hx => hy.within x (supp _ hx)
  · exact fun x a => ((ap.width.hol a).comp (.snd .id) (fun _ h => h.2)).smul (hy.hol x a)

private def den (G : Rest) (χ : K → K) (Y : MF) : KC :=
  (G.answer Y (mask χ Y) 0).2

variable [IntegrationTheory] [GenericTheory]

/-- The residual returned by solving on the localized pin is unit in the
pinned case. -/
private theorem den_unit (hy : Slot s k l Y) (kit : SlotKit s k)
    (ap : Hatch s χ) (hn : Y ≠ 0) : ExactPrice 0 (den k.G χ Y) := by
  have p := hy.pass kit
  have v := p.solves (a := 0) (mask_hard ap p.slot) (p.slot_light.sym.smul _) (fun _ => rfl)
  have w := p.solves (a := 1) (kit.box hy.aud).zero .zero fun h => (hn h).elim
  rw [den, kit.law.sec_solution v.toSolution w.toSolution, mul_zero, add_zero]
  refine exactPrice_pocketDen w.profile v.slot kit.rate ?_ ap.width.lifts ap.nonneg ap.mean
  rcases hy.pin with ⟨_, h⟩ | ⟨i, _, t, rfl⟩
  · contradiction
  exact fun u => ((kit.board.playing t).meter u).high (by eprice [s.weight_pos])

private theorem den_cases (hy : Slot s k l Y) (kit : SlotKit s k)
    (ap : Hatch s χ) : Low 0 (den k.G χ Y) ∨ den k.G χ Y = 0 := by
  by_cases h : Y = 0
  · have p := hy.pass kit
    exact Or.inr ((p.solves (mask_hard ap p.slot) (p.slot_light.sym.smul _) (fun _ => rfl)).noSlot h)
  exact Or.inl (hy.den_unit kit ap h).low

private def coef (G : Rest) (χ : K → K) (Y f : MF) : KC :=
  -(G.answer Y f 0).2 * (den G χ Y)⁻¹

private theorem won (hy : Slot s k l Y) (kit : SlotKit s k)
    (ap : Hatch s χ) (hf : s.hard l f) (sf : SymF f) :
    Won s k χ l f
      ((k.G.answer Y f 0).1 + coef k.G χ Y f • (k.G.answer Y (mask χ Y) 0).1)
      (coef k.G χ Y f • mask χ Y) := by
  let c := coef k.G χ Y f
  have p := hy.pass kit
  have mh := mask_hard ap p.slot
  have ms : SymF (mask χ Y) := p.slot_light.sym.smul _
  have a : Y = 0 → (0 : KC) = 0 := fun _ => rfl
  have mix := kit.law.clean_add (p.solves hf sf a)
    (kit.law.clean_smul (p.solves mh ms a) c)
  refine ⟨(p.maps hf sf a).add ((p.maps mh ms a).const_smul _),
    mh.const_smul _, mix.light.sym, ms.const_smul _, ?_, ?_, ?_⟩
  · intro x h
    simp [mask, h]
  · intro q pf
    have mp : Price (-s.bandN + -cost) (mask χ Y) :=
      fun x => (ap.price.apply _).smul ((hy.y_price kit).apply x)
    have dp : Price (-0) (den k.G χ Y)⁻¹ := by
      rcases hy.den_cases kit ap with h | h
      · exact h.inv
      rw [h, inv_zero]
      exact .zero
    have b := p.price hf sf a pf .zero
    have cp : Price (q - cost + -0) c := b.snd.neg.mul dp
    refine ⟨.add (b.fst.mono ?_) ((cp.smul (p.price mh ms a mp .zero).fst).mono ?_),
      (cp.smul mp).mono ?_⟩ <;> eprice [s.weight_pos]
  · rw [add_assoc, mix.eqn]
    by_cases h : Y = 0
    · exact (congrArg (_ • ·) h).trans (smul_zero _)
    change (_ + c * den k.G χ Y) • Y = 0
    unfold c coef
    rw [mul_assoc, inv_mul_cancel₀ (hy.den_unit kit ap h).low.ne_zero, mul_one,
      add_neg_cancel, zero_smul]

variable {A R : Type} [Reps A R] {U : Set A}

omit [Request] [Design] [Forecast] [IntegrationTheory] [GenericTheory] in
private theorem inv_lifts {d : A → KC} (ld : LiftsOn d U)
    (gap : ∀ t ∈ U, Low 0 (d t) ∨ d t = 0) :
    LiftsOn (fun t => (d t)⁻¹) U := by
  apply LiftsOn.glue₂ (.ne ld (.const 0)) (.high ld 0)
  · intro t _
    by_cases h : d t = 0
    · right; rw [h]; exact .zero
    exact .inl h
  · exact (ld.mono (fun _ h => h.1)).inv fun _ h => h.2
  · refine (LiftsOn.const 0).congr ?_
    intro t ht
    rcases gap t ht.1 with h | h
    · exact (h ht.2).elim
    simp [h]

theorem solve (kit : SlotKit s k) (ap : Hatch s χ)
    {l : A → Label} {Y f : A → MF}
    (slots : ∀ t ∈ U, Slot s k (l t) (Y t))
    (hf : ∀ t ∈ U, s.hard (l t) (f t))
    (sf : ∀ t ∈ U, SymF (f t))
    (ll : LiftsOn l U)
    (yl : LiftsOn (Function.uncurry Y) (U ×ˢ univ))
    (fl : LiftsOn (Function.uncurry f) (U ×ˢ univ)) :
    ∃ h Z : A → MF,
      LiftsOn (Function.uncurry h) (U ×ˢ univ) ∧ LiftsOn (Function.uncurry Z) (U ×ˢ univ) ∧
        ∀ t ∈ U, Won s k χ (l t) (f t) (h t) (Z t) := by
  have ml : LiftsOn (Function.uncurry fun t => mask χ (Y t)) (U ×ˢ univ) :=
    ((LiftsOn.id.snd.apply 3).post ap.width.lifts).smul yl
  have box (t) (ht : t ∈ U) := kit.box (slots t ht).aud
  have passes (t) (ht : t ∈ U) := (slots t ht).pass kit
  obtain ⟨h₀, d₀⟩ := kit.law.liftsOn_answer box passes ll yl fl (.const 0) hf sf (by simp)
  obtain ⟨h₁, d₁⟩ := kit.law.liftsOn_answer box passes ll yl ml (.const 0)
    (fun t ht => mask_hard ap (passes t ht).slot)
    (fun t ht => (passes t ht).slot_light.sym.smul _) (by simp)
  have cl : LiftsOn (fun t => coef k.G χ (Y t) (f t)) U :=
    d₀.neg.mul (inv_lifts d₁ fun t ht => (slots t ht).den_cases kit ap)
  have cl' := cl.comp (.fst (U := U ×ˢ (univ : Set K4)) .id) mapsTo_fst_prod
  let c t := coef k.G χ (Y t) (f t)
  exact ⟨fun t => (k.G.answer (Y t) (f t) 0).1 +
        c t • (k.G.answer (Y t) (mask χ (Y t)) 0).1,
    fun t => c t • mask χ (Y t),
    h₀.add (cl'.smul h₁), cl'.smul ml, fun t ht => (slots t ht).won kit ap (hf t ht) (sf t ht)⟩

end Slot
end

/-! ## Projection and extension -/

namespace Repair

variable (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (G : Rest)
  (σ : K) (r : ℝ)

structure Entry (t : T b) (h : MF) : Prop where
  cane : b.Cane s t.1 (v.dent s t.1 t.2) h
  mist : s.Misted r h
  sym : SymF h

abbrev loss (s : Stage) := s.fy (SmoothBranching.ADS.c 100)

structure Hit (t : T b) (f h z : MF) : Prop where
  hgood : Entry s v r t h
  zgood : Entry s v r t z
  support (x) : z x ≠ 0 → (b.charge t.1.word).2 ≠ 0 ∧ Tassel s σ (x 3)
  test : ∀ x ∈ inner c s, keepOff (omitRow t.1) ((pilot s G).L h + f + z) x = 0
  price {p} : Price p f → Price (p - loss s) h ∧ Price (p - loss s) z

/-- Solve on a subset. -/
def Win (f : T b → MF) (I : Set (T b)) : Prop :=
  ∃ h z : T b → MF,
    LiftsOn (Function.uncurry h) (I ×ˢ univ) ∧
    LiftsOn (Function.uncurry z) (I ×ˢ univ) ∧
    ∀ t ∈ I, Hit c s v G σ r t (f t) (h t) (z t)

variable {c s v G σ r} {t : T b}

section
omit [Request] [Design] [Forecast]

theorem flip_flip (t : T b) : flip (flip t) = t := by simp [flip]

def avg (h k : MF) : MF := (2 : KC)⁻¹ • (h + k)

theorem price_avg {h k : MF} {p} (x : Price p h) (y : Price p k) : Price p (avg h k) :=
  let h : Price 0 (2 : KC)⁻¹ := by simpa [map_ofNat] using (Price.real (2⁻¹)).ofK
  (h.smul (x.add y)).mono (by simp)

theorem price_bar {h : MF} {p} (x : Price p h) : Price p (bar h) :=
  fun y i j => ((x.apply y).entry i j).conj

theorem source_bar {h : MF} {x} (n : bar h x ≠ 0) : h x ≠ 0 :=
  fun e => n (Matrix.ext fun i j => by simp [bar_apply, e])

theorem source_avg {h k : MF} {x} (n : avg h k x ≠ 0) : h x ≠ 0 ∨ k x ≠ 0 :=
  or_iff_not_imp_left.mpr fun e g => n (by simp [avg, not_not.mp e, g])

end

theorem dent_flip : v.dent s t.1.flip (-t.2) = -v.dent s t.1 t.2 := by
  simp only [Speed.dent, Ink.word_flip, Speed.dc_neg, Stage.sound_neg]
  abel

section
variable {f h z h' z' : MF}
variable (a : b.Bark s)
include a

theorem Entry.zero : Entry s v r t 0 :=
  ⟨a.matrix.mpr (fun _ _ => a.zero ..), fun _ n => (n rfl).elim, .zero⟩

theorem Entry.back (x : Entry s v r t h) : Entry s v r (flip t) (bar h) := by
  refine ⟨?_, fun y n => x.mist _ (source_bar n), x.sym.bar⟩
  rw [flip, dent_flip]
  exact a.matrix.mpr fun i j => a.star (a.matrix.mp x.cane i j)

theorem Entry.blend (x : Entry s v r t h) (y : Entry s v r t h') :
    Entry s v r t (avg h h') where
  cane := a.matrix.mpr fun i j => a.smul _ (a.add (a.matrix.mp x.cane i j) (a.matrix.mp y.cane i j))
  mist u n := (source_avg n).elim (x.mist u) (y.mist u)
  sym := (x.sym.add y.sym).const_smul _

variable (g : (pilot s G).LiveLaw)
include g

theorem Hit.zero : Hit c s v G σ r t 0 0 0 :=
  ⟨.zero a, .zero a, fun _ n => (n rfl).elim,
    by simp [g.L_zero, keepOff_zero], fun _ => ⟨.zero, .zero⟩⟩

theorem Hit.back (x : Hit c s v G σ r t f h z) : Hit c s v G σ r (flip t) (bar f) (bar h) (bar z) where
  hgood := x.hgood.back a
  zgood := x.zgood.back a
  support y n := by
    simpa [flip, Book.charge] using x.support _ (source_bar n)
  price hp := by
    obtain ⟨u, v⟩ := x.price (by simpa only [bar_bar] using price_bar hp)
    exact ⟨price_bar u, price_bar v⟩
  test y hy := by
    rw [flip, omit_flip, g.L_bar x.hgood.cane.reg, ← bar_add, ← bar_add, ← bar_keepOff]
    exact Matrix.ext fun i j => by simp [bar_apply, x.test y hy]

theorem Hit.blend (x : Hit c s v G σ r t f h z) (y : Hit c s v G σ r t f h' z') :
    Hit c s v G σ r t f (avg h h') (avg z z') where
  hgood := x.hgood.blend a y.hgood
  zgood := x.zgood.blend a y.zgood
  support u n := (source_avg n).elim (x.support u) (y.support u)
  price hp := ⟨price_avg (x.price hp).1 (y.price hp).1, price_avg (x.price hp).2 (y.price hp).2⟩
  test u hu := by
    have xr := x.hgood.cane.reg
    have yr := y.hgood.cane.reg
    have e : (pilot s G).L (avg h h') + f + avg z z' =
        avg ((pilot s G).L h + f + z) ((pilot s G).L h' + f + z') := by
      unfold avg
      rw [g.L_smul (xr.add yr), g.L_add xr yr]
      module
    rw [e, avg, keepOff_smul, keepOff_add, Pi.smul_apply, Pi.add_apply, x.test u hu, y.test u hu,
      add_zero, smul_zero]

omit a g in
theorem Hit.silent (x : Hit c s v G σ r t 0 h z) : h = 0 ∧ z = 0 := by
  have hi (p : ℝ) : Price p h ∧ Price p z := by simpa using x.price (p := p + loss s) .zero
  exact ⟨zero_of_price (fun p => (hi p).1), zero_of_price (fun p => (hi p).2)⟩

end

variable {F : T b → MF}

theorem win_by_cases {I : Set (T b)} {P : T b → Prop} (d : Lifts P)
    (Y : Win c s v G σ r F {t ∈ I | P t}) (N : Win c s v G σ r F {t ∈ I | ¬P t}) :
    Win c s v G σ r F I := by
  classical
  obtain ⟨h, z, hl, zl, w⟩ := Y
  obtain ⟨h', z', hl', zl', w'⟩ := N
  let mix (a b : T _ → MF) t := if P t then a t else b t
  have l {a b} (x : LiftsOn (Function.uncurry a) ({t ∈ I | P t} ×ˢ univ))
      (y : LiftsOn (Function.uncurry b) ({t ∈ I | ¬P t} ×ˢ univ)) :
      LiftsOn (Function.uncurry (mix a b)) (I ×ˢ univ) := by
    refine .glue₂ ((LiftsOn.id.fst.post d).detect)
      ((LiftsOn.id.fst.post d.not).detect) (fun _ _ => em _) ?_ ?_
    · exact (x.mono (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)).congr
        (fun t ht => by simp [Function.uncurry, mix, ht.2])
    · exact (y.mono (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)).congr
        (fun t ht => by simp [Function.uncurry, mix, ht.2])
  refine ⟨mix h h', mix z z', l hl hl', l zl zl', ?_⟩
  intro t ht
  unfold mix
  split
  · exact w t ⟨ht, ‹_›⟩
  exact w' t ⟨ht, ‹_›⟩

theorem extend {d : ℝ} (Y : Win c s v G σ r F {t | F t ≠ 0})
    (a : b.Bark s) (g : (pilot s G).LiveLaw) (short : Glue.ShortRows d F univ) :
    Win c s v G σ r F univ := by
  classical
  obtain ⟨h, z, lh, lz, w⟩ := Y
  let save (h : T b → MF) t := if F t = 0 then 0 else h t
  have total t : Hit c s v G σ r t (F t) (save h t) (save z t) := by
    unfold save; split
    next e => rw [e]; exact .zero a g
    exact w t (show F t ≠ 0 from ‹_›)
  have lift {k} (hl : LiftsOn (Function.uncurry k) ({t | F t ≠ 0} ×ˢ univ))
      (pay : ∀ t p, Price p (F t) → Price (p - loss s) (save k t)) :
      LiftsOn (Function.uncurry (save k)) (univ ×ˢ univ) := by
    refine Glue.extend_rows short (.const 0) ?_ _ (fun t _ p x _ => pay t p x)
    simp only [mem_univ, true_and, ne_eq, not_true_eq_false, or_false]
    exact hl.congr fun t ht => by simp [Function.uncurry, save, (show F t.1 ≠ 0 from ht.1)]
  exact ⟨_, _, lift lh (fun t _ p => ((total t).price p).1),
    lift lz (fun t _ p => ((total t).price p).2), fun t _ => total t⟩

section
omit [Request] [Design] [Forecast]

def project (F : T b → MF) (t) := avg (F t) (bar (F (flip t)))

theorem real (F : T b → MF) (t) : bar (project F t) = project F (flip t) := by
  simp [project, avg, bar_smul, map_ofNat, bar_add, bar_bar, add_comm, flip_flip]

theorem lift (hl : LiftsOn (Function.uncurry F) (univ ×ˢ univ)) :
    Lifts (Function.uncurry (project F)) := by
  rw [univ_prod_univ] at hl
  have fl : Lifts (flip (b := b)) := .pair LiftsOn.id.fst.ink_flip LiftsOn.id.snd.neg
  exact .smul (.const (2 : KC)⁻¹) (.add hl (.matrix fun i j =>
    ((((LiftsOn.id.fst.post fl).pair LiftsOn.id.snd).post hl).entry i j).conj))

end

end Repair

/-- Modal tests. `h` is a metric correction; `z` a density demand; `f`
the residual. -/
@[expose] public def Tests (c : Chamber) (s : Stage) (G : Rest) {b : Book} (f h z : Table b) :=
  ∀ m i, ∀ x ∈ inner c s, keepOff (omitRow m)
    ((pilot s G).L (h m i) + f m i + z m i) x = 0

/-- Solvability as two matching trellises. -/
def Soluble (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (G : Rest)
    (σ : K) (k : ℕ) (r price : ℝ) (f : Table b) :=
  ∃ h z, v.Trellis s k r h ∧ v.Trellis s k r z ∧
    Aperture s σ z ∧ Tests c s G f h z ∧ Price price h ∧ Price price z

namespace Repair

variable {c : Chamber} {s : Stage} {b : Book} {v : Speed b} {G : Rest} {σ : K} {k : ℕ}
  {r r' p : ℝ} {f : Table b}

variable [BarkTheory] [ProfileTheory]

theorem pack (R : Rack s v G k r) (hf : v.Trellis s k r f) (hp : Price p f)
    (Y : Win c s v G σ r' (Function.uncurry f) {t | f t.1 t.2 ≠ 0}) :
    Soluble c s v G σ k r' (p - loss s) f := by
  have law := (coat R.hs R.timber).toValid.fieldLive
  have sh : Glue.ShortRows (s.fy r - s.peel) (Function.uncurry f) univ := by
    refine ⟨(R.roll hf).lifts.restrict _, fun t _ => ⟨_, (hf.cane ..).flo⟩, ?_⟩
    intro t _ x n
    have lo : Low s.peel s.α := (ExactPrice.mon _).low
    simpa [inv_mul_cancel_left₀ lo.ne_zero, sub_eq_add_neg, add_comm] using
      lo.inv.mul (hf.stored _ _ x n)
  obtain ⟨h, z, lh, lz, w⟩ := extend Y R.bark law sh
  have hit t : Hit c s v G σ r' t (f t.1 t.2) (project h t) (project z t) := by
    apply Hit.blend R.bark law (w t trivial)
    have u := (w (flip t) trivial).back R.bark law
    have e t : bar (Function.uncurry f t) = Function.uncurry f (flip t) := hf.real ..
    rwa [e, flip_flip] at u
  have zero (t : T b) (e : f t.1 t.2 = 0) : project h t = 0 ∧ project z t = 0 := by
    have x := hit t
    rw [e] at x
    exact x.silent
  refine ⟨Function.curry (project h), Function.curry (project z), ?_, ?_,
    fun m i => (hit (m, i)).support, fun m i => (hit (m, i)).test,
    fun m i => ((hit (m, i)).price (hp m i)).1,
    fun m i => ((hit (m, i)).price (hp m i)).2⟩
  · exact trellis hf (lift lh) (fun t => (hit t).hgood.cane)
      (fun t => (hit t).hgood.mist) (fun t n e => n (zero t e).1) (real _)
      (fun t => (hit t).hgood.sym)
  · exact trellis hf (lift lz) (fun t => (hit t).zgood.cane)
      (fun t => (hit t).zgood.mist) (fun t n e => n (zero t e).2) (real _)
      (fun t => (hit t).zgood.sym)

omit [BarkTheory] in
theorem kit [PlaneTheory] [ModeTheory] [WF.HardTheory]
    (R : Rack s v G k r) : SlotKit s (s.keys G) where
  band := WF.HardTheory.actual R.hs R.timber
  board := (ModeTheory.ensemble R.hs).keys R.timber
  law := (coat R.hs R.timber).toValid.field.toSlotLaw
  rate u := by
    have H := R.hs.fieldStage.plane.bounds
    rw [Plane.clockRate, one_div]
    exact (H.Φ.mul ((H.ρ_unit u).pow 2)).inv.exactPrice
  box := R.hs.fieldStage.boxed

abbrev loud (f : Table b) : Set (T b) := {t | f t.1 t.2 ≠ 0 ∧ t.1 ≠ 0}

section

variable [PlaneTheory] [ModeTheory] [WF.HardTheory] [IntegrationTheory] [GenericTheory]

theorem hard (R : Rack s v G k r) (hf : v.Trellis s k r f) (rr : r' < r)
    {χ} (ap : Hatch s χ) (supp : ∀ x, χ x ≠ 0 → Tassel s σ x)
    {Y : T b → MF} (slots : ∀ t ∈ loud f, Slot s (s.keys G) (tag s v t) (Y t))
    (ll : Lifts (tag s v))
    (yl : LiftsOn (Function.uncurry Y) (loud f ×ˢ univ)) :
    Win c s v G σ r' (Function.uncurry f) (loud f) := by
  have n t ht := (slots t ht).aud.low.ne_zero
  obtain ⟨h, z, hl, zl, w⟩ := Slot.solve (f := Function.uncurry f) (kit R) ap slots
    (fun t ht => (hf.cane _ _).hard (n t ht))
    (fun t _ => hf.sym _ _) (ll.restrict _) yl ((R.roll hf).lifts.restrict _)
  refine ⟨h, z, hl, zl, ?_⟩
  intro t ht
  have ent {g} (hard : s.hard (tag s v t) g) (sym : SymF g) : Entry s v r' t g := by
    refine ⟨⟨Stage.lit_of_hard hard (n t ht), fun _ => (hf.cane ..).sector ht.1⟩, ?_, sym⟩
    intro x nx
    have α : Price s.peel s.α := .mon _
    have px := R.hs.fieldStage.support (slots t ht).aud hard x nx
    exact (α.mul px).mono (by eprice [s.weight_pos, R.tier.upper, rr])
  have won := w t ht
  refine ⟨ent won.hard won.sym, ent won.hardZ won.symZ, fun x nx => ?_, ?_, ?_⟩
  · exact ⟨mt (hf.support _ _ ht.1).2.2.1 ht.2, supp _ (mt won.support nx)⟩
  · intro x _
    rw [omitRow, ite_eq_right ht.2]
    exact congrFun won.eqn x
  · intro q h
    have le : q - loss s ≤ q - s.fy 1 := by eprice [s.weight_pos]
    exact ⟨(won.price h).1.mono le, (won.price h).2.mono le⟩

end

/-! ### Soft lanes -/

omit [BarkTheory] [ProfileTheory] in
theorem calm {w} (e : Trainer.Eligible s G w) : Soft.Calm s G :=
  ⟨e.trains.timber, e.trains.reversible, e.trains.transverse,
    fun x n => e.trains.vacuum x
      (n.mono (e.bound.trans (by eprice [s.weight_pos])))⟩

abbrev soft (f : Table b) : Set (T b) := {t | f t.1 t.2 ≠ 0 ∧ t.1 = 0}

section

omit [ProfileTheory]
variable (R : Rack s v G k r) (hf : v.Trellis s k r f)
include R hf

omit R hf [BarkTheory] in
theorem soft_tag {t : T b} (zero : t.1 = 0) :
    b.tine s t.1 (v.dent s t.1 t.2) = Soft.lab s t.2 := by
  simp [zero, Book.tine, Book.strand, Book.charge, Speed.dent, Soft.lab]

/-- Tug at an active zero-ink slot. -/
theorem soft_in (t) (ht : t ∈ soft f) :
    Soft.TugIn s r t.2 (-f t.1 t.2) ∧
      ∀ d w, s.Rad (b.sites s) d w → Soft.Fine s (-f t.1 t.2) d w := by
  have ca := hf.cane t.1 t.2
  have neg : b.Cane s t.1 (v.dent s t.1 t.2) (-f t.1 t.2) :=
    R.bark.matrix.mpr fun i j => R.bark.neg (R.bark.matrix.mp ca i j)
  have gap : s.Misted r (-f t.1 t.2) := fun x n => hf.stored _ _ x (by simpa using n)
  obtain ⟨_, _, _, tick⟩ := hf.support _ _ ht.1
  have ⟨prof, fine⟩ := R.bark.stage.full neg.toLit (gap.stored R.garth)
  have lab : b.tine s t.1 (v.dent s t.1 t.2) = Soft.lab s t.2 := soft_tag ht.2
  rw [lab] at prof fine
  specialize fine (by simp [Soft.lab, Label.q, Frame.lab])
  refine ⟨⟨⟨⟨prof, fun d => fine d _ (R.bark.stage.wide _ d)⟩, fun x n => gap x n⟩,
    ⟨tick.1, tick.2.mono (by eprice [s.weight_pos])⟩, (hf.sym _ _).neg⟩, fine⟩

variable [Soft.Sew]

theorem soft_win (g : Soft.Calm s G) (e : Soft.Ease s r r')
    (side : inner c s ⊆ Soft.verge s (-1) ∪ Soft.gap s r) :
    Win c s v G σ r' (Function.uncurry f) (soft f) := by
  have law := Soft.Sew.tug_spec R.hs (.inr rfl) e
  have inp := soft_in R hf
  refine ⟨fun t => Soft.tug s (-1) r r' G t.2 (-f t.1 t.2), 0,
    (law.linear g).rows (.snd .id) ((R.roll hf).lifts.neg.restrict _)
      (fun t ht => .inl (inp t ht).1), .const _, ?_⟩
  intro t ht
  obtain ⟨h, n, w, test⟩ := law.solves g (inp t ht).1
  refine ⟨⟨⟨?_, fun _ => (hf.cane ..).sector ht.1⟩, fun _ n => h.support n, n.sym⟩,
    .zero R.bark, fun _ n => (n rfl).elim, ?_, ?_⟩
  · have lab : b.tine s t.1 (v.dent s t.1 t.2) = Soft.lab s t.2 := soft_tag ht.2
    rw [lab]
    exact ⟨h.reg, h.flo, fun q => (q (by simp [Soft.lab, Label.q, Frame.lab])).elim,
      fun _ d l _ a => w d l (R.bark.stage.easing a) ((inp t ht).2 d l a)⟩
  · intro x hx
    have := test (side hx)
    rw [omitRow, ite_eq_left ht.2]
    change keepOff 2 ((pilot s G).L _ + f t.1 t.2 + 0) x = 0
    rw [add_zero, keepOff_add, Pi.add_apply]
    rw [Soft.surface, keepOff_neg, Pi.neg_apply] at this
    exact add_eq_zero_iff_eq_neg.mpr this
  · intro p pf
    exact ⟨((law.linear g).price (inp t ht).1 pf.neg).mono (by eprice [s.weight_pos]), .zero⟩

end

end Repair

/-- Two trellis solutions; second a localized, very low divergence demand. -/
@[expose] public def Cured (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (G : Rest)
    (σ : K) (k : ℕ) (r price : ℝ) (f : Table b) :=
  ∃ h z, v.Trellis s k r h ∧ v.Trellis s k r z ∧
    Aperture s σ z ∧ Tests c s G f h z ∧ Price price h ∧ Price price z ∧
      Price (price + s.fy (s.v 231.28))
        (fun m i => Raw.div (pilot s G).gc (z m i))

namespace Repair

variable {c : Chamber} {s : Stage} {b : Book} {v : Speed b} {G : Rest} {σ : K} {k : ℕ}
  {r r' p : ℝ} {f : Table b}

theorem zero {z : Table b} (ha : Aperture s σ z) : z 0 = 0 := by
  funext i x
  exact of_not_not fun n => (ha 0 i x n).1 (by simp [Book.charge])

variable [BarkTheory] [ProfileTheory] [Soft.Sew]
  [RawTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [RecoveryKit]

theorem cure (R : Rack s v G k r) (hf : v.Trellis s k r f) (hp : Price p f)
    (tier : s.Tier k r' s.lastBand) (rr : r' < r)
    (hardWin : Win c s v G σ r' (Function.uncurry f) (loud f))
    (g : Soft.Calm s G) (side : inner c s ⊆ Soft.verge s (-1) ∪ Soft.gap s r) :
    Cured c s v G σ k r' (p - s.fy (SmoothBranching.ADS.c 110)) f := by
  have e : Soft.Ease s r r' := ⟨by eprice [tier.lower], rr, by eprice [R.tier.upper]⟩
  obtain ⟨h, z, hh, hz, ha, test, ph, pz⟩ :=
    pack R hf hp (win_by_cases (.eq (.fst .id) (.const 0)) (soft_win R hf g e side) hardWin)
  have R' : Rack s v G k r' := { R with tier }
  obtain ⟨z', hz', ha', pz', div, keep⟩ :=
    fill R' hz ha pz (p - s.fy (SmoothBranching.ADS.c 110) + s.fy (s.v 231.28))
  refine ⟨_, _, hh, hz', ha', ?_, ph.mono (by eprice [s.weight_pos]),
    pz'.mono (by eprice [s.weight_pos]), div⟩
  intro m i x hx
  have same : keepOff (omitRow m) (z' m i) = keepOff (omitRow m) (z m i) := by
    by_cases n : m = 0
    · rw [n, zero ha', zero ha]
    rw [omitRow, ite_eq_right n, keep]
  rw [keepOff_add, same, ← keepOff_add]
  exact test m i x hx

end Repair

/-- Repair for a fixed aperture. -/
@[expose] public def Cures (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (G : Rest)
    (σ : K) :=
  ∀ {k r f p r'}, Rack s v G k r → v.Trellis s k r f → Price p f →
    s.Tier k r' s.lastBand → r' < r →
    Cured c s v G σ k r' (p - s.fy (SmoothBranching.ADS.c 110)) f

/-! ## Slot selection -/

omit [Zoom] [Request] [Design] [Forecast] in
theorem eliminate {A B C R S V : Type} [Reps A R] [Reps B S] [Reps C V]
    {U : Set A} {f : A → Option B} {d : A → C} {g : A → B → C}
    (hf : LiftsOn f U) (hd : LiftsOn d U)
    (hg : LiftsOn (Function.uncurry g) {x | x.1 ∈ U ∧ f x.1 = some x.2}) :
    LiftsOn (fun a => (f a).elim (d a) (g a)) U := by
  refine ⟨fun a => (hf.model a).elim (hd.model a) (fun b => hg.model (a, b)), ?_⟩
  intro a ha x hx
  have h := hf.models ha hx
  beta_reduce
  cases e : f a with
  | none =>
    rw [e] at h
    exact (hd.models ha hx).congr ((reads_none_iff.mp h).mono fun eq => by beta_reduce at eq; rw [eq]; rfl)
  | some b =>
    rw [e] at h
    obtain ⟨y, hy, ev⟩ := reads_some_iff.mp h
    exact (hg.models ⟨ha, e⟩ (hx.pair hy)).congr (ev.mono fun eq => by beta_reduce at eq; rw [eq]; rfl)

variable {c : Chamber} {s : Stage} {b : Book} {v : Speed b} {G : Rest} {σ : K}

namespace Repair

theorem tag_lifts [FaintTheory] (S : Stand s v) : Lifts (tag s v) := by
  have h := (lifts_charge S.hb).add ((((LiftsOn.id.fst.post S.lifts_dc).add
    (s.lifts_sound (.snd .id)))).pair (.const (0 : K)))
  exact .pair (.pair (.mul (.const _) (.add (.mul (.const _) h.fst) (.mul (.const _) h.snd)))
    (.mul (.const _) h.snd)) (.add (.mul (.const _) h.fst) (.mul (.const _) h.snd))

def cursor (s : Stage) (t : T b) :=
  b.slot s (b.charge t.1.word + (s.sound t.2, 0))

def tuned (s : Stage) (v : Speed b) (t : T b) (i : b.Letter × Beat) : Note :=
  s.frame.slide (v.dc t.1.word + s.sound i.2) (b.letterNote s i.1)

theorem dc_price (S : Stand s v) (t : T b) : Price (s.fy 0.2) (v.dc t.1.word) :=
  (S.hv.price_dc t.1.word).mono (by eprice [s.weight_pos])

variable [BookTheory]

theorem cursor_lifts (S : Stand s v) : Lifts (cursor (b := b) s) :=
  let j := S.hb.laws S.hs
  j.lifts_slot.comp ((lifts_charge S.hb).add ((s.lifts_sound (.snd .id)).pair (.const 0)))
    (fun _ _ => j.charge_sound_mesh _ _)

theorem tuned_spec (S : Stand s v) {t : T b} {i} (e : cursor s t = some i) :
    let n := tuned s v t i
    s.Tuned n ∧ n.2.Valid (tag s v t) ∧ n = (tag s v t).note n.2 := by
  have h := (S.hb.laws S.hs).slot_tuned e (dc_price S t)
  simpa only [tag, Book.tine, Book.strand, Speed.dent, tuned, add_assoc, Prod.mk_add_mk, add_zero,
    add_comm (s.sound _)] using h

def pin (s : Stage) (v : Speed b) (G : Rest) (t : T b) : MF :=
  fun x => (cursor s t).elim 0 (fun i => (s.keys G).pin (tuned s v t i) x)

section
variable [FaintTheory]

theorem tuned_lifts (S : Stand s v) : Lifts (Function.uncurry (tuned s v)) := by
  have hn : Lifts (fun z : T b × (b.Letter × Beat) => b.letterNote s z.2.1) :=
    LiftsOn.id.snd.fst.post (S.hb.laws S.hs).lifts_letterNote
  have hd : Lifts (fun z : T b × (b.Letter × Beat) => v.dc z.1.1.word + s.sound z.2.2) :=
    (LiftsOn.id.fst.fst.post S.lifts_dc).add (s.lifts_sound (.snd (.snd .id)))
  exact ((hn.fst.fst.add (.mul (.const _) hd)).pair hn.fst.snd).pair (hn.snd.fst.pair
    (hn.snd.snd.fst.pair (hn.snd.snd.snd.add (.mul (.const _) hd))))

theorem pin_lifts (S : Stand s v) (board : Mode.Board s (s.keys G)) :
    Lifts (Function.uncurry (pin s v G)) := by
  apply eliminate (g := fun z i => (s.keys G).pin (tuned s v z.1 i) z.2)
    (LiftsOn.id.fst.post (cursor_lifts S)) (.const 0)
  unfold Function.uncurry
  refine board.liftable.pin.comp
    (f := fun z : (T b × K4) × (b.Letter × Beat) => (tuned s v z.1.1 z.2, z.1.2)) ?_ ?_
  · exact .pair ((LiftsOn.id.fst.fst.pair (.snd .id)).post (p := Function.uncurry _)
      (tuned_lifts S)) (.snd (.fst .id))
  · exact fun _ h => (tuned_spec S h.2).1
end

theorem slot {k r f} (R : Rack s v G k r) (hf : v.Trellis s k r f)
    (t) (ht : t ∈ loud f) :
    Slot s (s.keys G) (tag s v t) (pin s v G t) := by
  have j := R.hb.laws R.hs
  obtain ⟨card, _, axial, i⟩ := hf.support _ _ ht.1
  have c : t.1.card < s.storeCap := (card.trans R.shelves).trans_lt (by eprice [])
  have hard := mt axial ht.2
  have sector := (hf.cane _ _).sector ht.1
  constructor
  · exact (j.shift c.le sector hard
      ((R.dent t.1 i).mono (by eprice [s.weight_pos]))).1
  · unfold pin
    cases e : cursor s t with
    | none => exact .inl ⟨j.gap c sector (i.mono (by eprice [s.weight_pos])) hard e
        (dc_price R.toStand t), rfl⟩
    | some x =>
      obtain ⟨tune, valid, label⟩ := tuned_spec R.toStand e
      refine .inr ⟨_, valid, ?_, ?_⟩
      · rwa [← label]
      · rw [← label]; rfl
end Repair

open Repair

/-- Slot selection and cure for a ticket. -/
public theorem cures [RoomTheory] [BarkTheory] [FaintTheory] [ProfileTheory] [Soft.Sew]
  [RawTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [RecoveryKit]
  [PlaneTheory] [ModeTheory] [WF.HardTheory] [IntegrationTheory] [GenericTheory] [BookTheory]
    {w j χ} (t : c.Ticket s G w j) (ap : Hatch s χ)
    (supp : ∀ x, χ x ≠ 0 → Tassel s σ x) :
    Cures c s v G σ := by
  intro k r f p r' R hf hp tier rr
  have S := R.toStand
  refine cure R hf hp tier rr ?_ (calm t.eligible) ?_
  · exact hard R hf rr ap supp (slot R hf) (tag_lifts S)
      ((pin_lifts S (kit R).board).restrict _)
  · intro x hx
    rcases le_total (x 2) 0 with h|h
    · exact .inl (le_trans (by norm_num) (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg h (R.hs.fieldStage.plane.ξ_pos _).le)))
    · have d := hx.2.2.nonneg (mul_nonneg (by norm_num) (mon_pos _).le)
      exact .inr ((t.proper.quarter hx.1 d h).mono (by eprice [s.weight_pos, R.tier.upper]))

end Redo

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
