module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimFrames
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadBark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.LongTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimMaster
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Totals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismShape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.FieldKeyCap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysDigits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Pricing sources and responses for the long-word argument

This file puts the wavefront wallet onto formal series of a
junction solve (ADS jbelt). The raw source, transformed by a
change of frame, obeys our "pre" (stricter) price rule at the top
degree if generated from solutions that obey even just the ordinary
(post-inversion) rule in lower degrees. In particular, when the
degree is very large, no penalty need accumulate in vertices of
high valence or for the expansion of the inverse metric.

The first part uses the spectral algebra interface:
we do not need product rules for formal derivatives. We slot in
the metric jet and use algebraic identities and estimates.

Then we spend this credit on responses, using both wavefront propagation and
crude prices, including special treatment of strikes on marked leaves. Here
we'll use the orientation and geometry of a probe to prepare the budget.
Finally we combine these rules to prove the long-word estimate (`Prim.long`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc Pod WF
open scoped ZoomCalc.Tablet FastAdd Matrix

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}

/-- Pricing data for long words; the probe, when relevant, determines
the place `P`. -/
structure Budget (s : Stage) (b : Book) where
  P : Place (Atom b)
  note : Atom b → Note
  gain : ℝ
  wage : Wage b
  stage : s.Valid
  fit : P.Fit s note
  ready : P.Ready s

abbrev Deg := Degree Empty

/-- Bonus needed at nonzero beats. -/
abbrev beatBonus (s : Stage) := 100 * s.fy s.b'

theorem bonus_nonneg (s : Stage) : 0 ≤ beatBonus s := by eprice [s.weight_pos]

section
variable [GenericTheory]

theorem atoms (s : Stage) : Window.Atoms s.beats where
  lift j _ := by
    let : DecidableEq Beat := fun _ _ => Classical.propDecidable _
    exact (LiftsOn.id.eq (.const j)).if_then_else (.const (1 : K)) (.const 0)
  mass j hj := by
    rw [s.counts_beats.single hj, ite_eq_left rfl]
    exact fun _ _ e => ite_eq_right e

theorem fuse_ac {F : Bin} (h : ∀ i, i ≠ 0 → F i = 0)
    (G : Bin) (s : Stage) (i) : fuse s F G i = F 0 * G i := by
  funext x
  rw [fuse, s.counts_beats.single (Stage.Allows.zero.mem_beats le_rfl), sub_zero]
  · rfl
  · intro j _ e; simp [h j e]

theorem fuse_ca {F G : Bin} (g : ∀ i, i ≠ 0 → G i = 0)
    (h : Binned s F) (i) : fuse s F G i = G 0 * F i := by
  rw [mul_comm]
  funext x
  have e j (ne : j ≠ i) : F j x * G (i - j) x = 0 := by
    simp [g (i - j) (sub_ne_zero.mpr ne.symm)]
  by_cases a : i ∈ s.beats.set
  · rw [fuse, s.counts_beats.single a (fun j _ => e j), sub_self]
    rfl
  have z : F i = 0 := of_not_not fun nz => a ((h.width nz).mem_beats le_rfl)
  rw [fuse, z, zero_mul, Pi.zero_apply, ← integralZ_zero s.beats]
  exact integralZ_congr fun j hj => e j (ne_of_mem_of_not_mem hj a)

end

/-! ## Paying for products

The `Wallet` associated to one cell (ink, degree, beat), a mark
set, a window seat and a window center is a pointed price rule:
sensitive to momentum and position, and requiring good bandwidth
as well. We impose it on every scalar component we use and at
every marking. We thus obtain a scalar rate `Fair`, handling fees
for differentiated components of the field as well as beat bonuses.
By the packet calculus and wallet geometry (see `Prim.Wallet`)
this is enough to work through the beat convolution algebra. The
result is `booth`.

At degree zero there is only a single beat, so that importantly we
pay nothing when multiplying by background fields.
-/

namespace Budget

variable (B : Budget s b)

abbrev award := B.P.award s B.note B.gain

abbrev ticket (d : Deg) := B.award.ticket d.size
abbrev window := B.P.window s
abbrev Marks := B.award.Marks

abbrev salary (d : Deg) (m : Ink b.Wave) := B.wage.sum s d m
abbrev beat (s : Stage) (i : Beat) := Window.bonus (beatBonus s) i

theorem beat_zero : beat s 0 = 0 := ite_eq_left rfl

theorem beat_lo (i) : 0 ≤ beat s i := by
  unfold beat Window.bonus; split <;> first | exact le_rfl | exact bonus_nonneg _

theorem beat_hi (i) : beat s i ≤ beatBonus s := by
  unfold beat Window.bonus; split <;> first | exact le_rfl | exact bonus_nonneg _

/-- Packet price before packet-specific adjustments. -/
def target (d : Deg) (m : Ink b.Wave) (S) (i : Beat) :=
  B.award.pot d.size S (B.salary d m) + beat s i

abbrev atSeat (t : Seat) := t.target s B.P.y
abbrev frame (t : Seat) := t.frame s B.P.y

/-- Scalar rate, measured in one seat. `k` is the top size (pre tax rate). -/
structure Fair (t : Seat) (k : ℕ) (loss : ℝ) (d : Deg) (m : Ink b.Wave) (i : Beat)
    (f : X4 → KC) : Prop where
  levy {X} : X ∈ center →
    B.award.Levy (B.window X) (d.size = k) d.size m (B.salary d m - loss + beat s i)
      (fun Y => f (B.atSeat t Y))
  head : d = 0 → i ≠ 0 → f = 0

variable {B} {t : Seat} {k : ℕ} {L L' : ℝ} {d d' : Deg} {m n : Ink b.Wave}
  {i : Beat} {f g : X4 → KC}

theorem fair_pos (hd : d ≠ 0) :
    B.Fair t k L d m i f ↔ ∀ X ∈ center, ∀ S, B.Marks m S →
      (B.window X).Wallet (B.ticket d S) (d.size = k)
        (B.target d m S i - L) (fun Y => f (B.atSeat t Y)) := by
  have eq S : B.target d m S i - L = B.award.pot d.size S (B.salary d m - L + beat s i) := by
    unfold target Award.pot; rarith
  simp only [eq]
  have ne : d.size ≠ 0 := by simpa
  exact ⟨fun h _ hx _ => (h.levy hx).at_marks ne, fun h =>
    ⟨fun hx => (Award.levy_pos ne).mpr (h _ hx), fun z => (hd z).elim⟩⟩

theorem fair_rest :
    B.Fair t k L 0 0 0 f ↔ ∀ X ∈ center,
      (B.window X).Slow (-L) (fun Y => f (B.atSeat t Y)) := by
  have r : B.Fair t k L 0 0 0 f ↔ ∀ X ∈ center,
      B.award.Levy (B.window X) ((0 : Deg).size = k) (0 : Deg).size 0
        (B.salary 0 0 - L + beat s 0) (fun Y => f (B.atSeat t Y)) :=
    ⟨fun h _ hx => h.levy hx, fun h => ⟨fun hx => h _ hx, fun _ e => (e rfl).elim⟩⟩
  simp only [r, MI.size_zero, Award.levy_zero, salary, Wage.sum_zero, beat_zero, add_zero, zero_sub]

theorem Fair.mono (h : B.Fair t k L d m i f) (e : L ≤ L') :
    B.Fair t k L' d m i f :=
  ⟨fun hx => (h.levy hx).mono (by rarith [e]), h.head⟩

section

variable [PacketTheory]

theorem fair_zero : B.Fair t k L d m i 0 :=
  ⟨fun _ => .zero, fun _ _ => rfl⟩

theorem fair_const {z : KC} (hz : Price (-L) z) :
    B.Fair t k L 0 0 0 (fun _ => z) :=
  fair_rest.mpr (fun _ _ => .const hz)

theorem Fair.add (h : B.Fair t k L d m i f) (h' : B.Fair t k L d m i g) :
    B.Fair t k L d m i (f + g) :=
  ⟨fun hx => (h.levy hx).add (h'.levy hx),
   fun hd hi => by rw [h.head hd hi, h'.head hd hi, zero_add]⟩

theorem Fair.slow (h : B.Fair t k L 0 0 0 f) (g' : B.Fair t k L' d m i g) :
    B.Fair t k (L + L') d m i (f * g) := by
  refine ⟨fun hx => ((g'.levy hx).slow (fair_rest.mp h _ hx)).mono (by rarith),
    fun hd hi => by rw [g'.head hd hi, mul_zero]⟩

theorem Fair.neg (h : B.Fair t k L d m i f) :
    B.Fair t k L d m i (-f) := by
  have one : B.Fair t k 0 0 0 0 (-1) :=
    fair_const (by rw [neg_zero]; exact Price.one.neg)
  simpa only [neg_one_mul, zero_add] using one.slow h

variable [IntegrationTheory] [GenericTheory]

theorem fuse {F G : Bin}
    (hf : ∀ i, B.Fair t k L d m i (F i)) (hg : ∀ i, B.Fair t k L' d' n i (G i))
    (hm : m.card ≤ d.size) (hn : n.card ≤ d'.size)
    (bf : Binned s F) (bg : Binned s G) (i) :
    B.Fair t k (L + L') (d + d') (m + n) i (Pod.fuse s F G i) := by
  by_cases d0 : d = 0
  · subst d
    obtain rfl : m = 0 := by simpa using hm
    rw [zero_add, zero_add, fuse_ac (fun j => (hf j).head rfl)]
    exact (hf 0).slow (hg i)
  by_cases d'0 : d' = 0
  · subst d'
    obtain rfl : n = 0 := by simpa using hn
    rw [add_zero, add_zero, add_comm L, fuse_ca (fun j => (hg j).head rfl) bf]
    exact (hg 0).slow (hf i)
  have nd : d.size ≠ 0 := by simpa
  have nd' : d'.size ≠ 0 := by simpa
  refine ⟨?_, ?_⟩
  · intro X hx
    have ok := B.ready.ok X
    rw [show B.salary (d + d') (m + n) - (L + L') = B.salary d m - L + (B.salary d' n - L') by
      unfold salary; rw [Wage.sum_add]; rarith]
    apply Award.Levy.weaken _ ok
    rw [MI.size_add]
    refine Award.Levy.convolution i (fun j => (hf j).levy hx) (fun j => (hg j).levy hx)
      nd nd' hm hn B.fit.good ok (atoms _) (bonus_nonneg _) (s.price_beats_mass.mono ?_) ?_
    · eprice [s.weight_pos]
    · refine LiftsOn.mul ?_ ?_
      · exact (LiftsOn.id.fst.pair (.post LiftsOn.id.snd (B.ready.laws t).target)).post bf.lifts
      · exact (((LiftsOn.const i).sub LiftsOn.id.fst).pair
          (.post LiftsOn.id.snd (B.ready.laws t).target)).post bg.lifts
  · intro e
    exact (d0 ((add_eq_zero.mp e).1)).elim

variable (B t k)

/-- Working range of formal series. -/
def range (s : Stage) (k : ℕ) : Set Deg :=
  {d | d.size ≤ min k s.shelves}

def rate (a : ℝ) : Rate (Tag Empty) b :=
  fun j => B.Fair t k (j * a)

theorem booth {a} (ha : 0 ≤ a) : Booth s (range s k) (B.rate t k a) where
  down := MI.down_size _
  cap hd := le_trans hd (min_le_right ..)
  zero _ := fair_zero
  one := fair_const (by rw [Nat.cast_zero, zero_mul, neg_zero]; exact .one)
  half := fair_const (z := EE.half) (by
    rw [Nat.cast_zero, zero_mul, neg_zero, EE.half, map_inv₀, map_ofNat]
    simpa [map_ofNat] using (Price.real 2⁻¹).ofK)
  add _ := Fair.add
  neg _ := Fair.neg
  mono _ h e := Fair.mono h (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) ha)
  merge _ := fun hf hg hm hn bf bg i =>
    Fair.mono (fuse hf hg hm hn bf bg i) (by rw [Nat.cast_add, add_mul])

end

end Budget

/-! ## Feeding the scalar passes through the algebra

We price the transformed density at loss `2 * bandN` under
input bounds at derivative order costs. For density this precise
cost is important; the order bound uses `EE.Rel.density_order`.
For boundary expressions the point is that we pay the more
liberal cost only at the final step.

First a generic ring lemma, combining covariance with these bounds.
-/

section

omit [Zoom] [Request] [Design] [Forecast]
variable {σ R : Type} [Finite σ] [CommRing R] [Algebra ℚ R] [EE.Theory]

/-- Relation expenses in a frame, on a sheet. -/
structure Freight (P : EE.Rel (Series σ R) (Series σ R))
    (J : MJ (Series σ R)) (u : Sheet (Series σ R)) : Prop where
  trench : Trench P
  unimod : Unimod J
  good : u.Good
  metric : EE.IsMetricJet u.g u.dg u.ddg
  di : P.r 0 u.di u.di
  base : P.r 0 u.base u.base
  lam : P.r 0 u.lam u.lam
  jet (c : Comp) : P.r c.order
    (c.val (J.pull u.toMJ)) (c.val (J.pull u.toMJ))

namespace Freight

variable {P : EE.Rel (Series σ R) (Series σ R)}
  {J : MJ (Series σ R)} {u : Sheet (Series σ R)} (h : Freight P J u)
include h

attribute [local irreducible] Matrix.det Series.invM Series.volM MJ.pull
omit [EE.Theory] in
theorem inverse :
    P.mat 0 (J.pull u.toMJ).g⁻¹ (J.pull u.toMJ).g⁻¹ ∧
    P.r 0 u.vol u.vol := by
  let g := J.pull u.toMJ
  let b : Sheet (Series σ R) := ⟨g, u.di, u.base, u.lam⟩
  have gb : b.Good := by
    change u.di 0 * (J.pull u.toMJ).g.det 0 = 1
    rw [h.unimod.det_pull]
    exact h.good
  have inv : (J.pull u.toMJ).g⁻¹ = b.up := inv_series gb
  have vol : b.vol = u.vol := h.unimod.volume u.toMJ _ _ _
  rw [inv, ← vol]
  exact Trench.invvol h.trench (p := 0) (rebate_zero P) gb gb
    (fun i j => h.jet (.g i j)) h.di h.base

theorem den :
    P.mat 2 (J.g⁻¹ * u.density * J.g⁻¹ᵀ) (J.g⁻¹ * u.density * J.g⁻¹ᵀ) := by
  have e : u.up = u.g⁻¹ := (inv_series h.good).symm
  rw [Sheet.density_eq, Sheet.den, e, h.unimod.density h.metric]
  exact P.density_order (p := 1) (P.mono h.lam (Nat.zero_le _)) h.inverse.2
    (fun i j => h.jet (.g i j)) h.inverse.1 (fun k i j => h.jet (.d k i j))
    (fun k l i j => h.jet (.dd k l i j))

theorem current {v : MJ (Series σ R)}
    (hv : EE.IsSymmJet v.g v.dg v.ddg)
    (g : P.mat 2 (J.pull v).g (J.pull v).g)
    (d : ∀ k, P.mat 2 ((J.pull v).dg k) ((J.pull v).dg k)) :
    P.vec 12 (J.g⁻¹ *ᵥ u.current v) (J.g⁻¹ *ᵥ u.current v) := by
  have e : u.up = u.g⁻¹ := (inv_series h.good).symm
  rw [Sheet.current_eq, Sheet.theta, e, h.unimod.boundary h.metric hv]
  exact P.boundary (P.mono h.inverse.2 (Nat.zero_le _))
    (P.mono_mat h.inverse.1 (Nat.zero_le _))
    (fun k i j => P.mono (h.jet (.d k i j)) (Nat.le_succ 1)) g d

end Freight
end

/-! ## Viewing a cell after the frame change

When decoding, even if the frame varies in spacetime, it is
constant on the coding dials and uses only the unit monomial. Thus
we can commute decoding through this purely algebraic change.
-/

namespace Dial

def basic : (X4 → KC) →+* Wire Empty :=
  Series.C.comp (Pi.constRingHom _ _)

def view (s : Stage) (b : Book) (d : Deg) (m : Ink b.Wave) (i : Beat) :
    View basic Lifts where
  Shows X u z :=
    Spun s b d.size (u d) ∧ unspool s b u d m i X = z
  zero _ := ⟨.zero, by rw [unspool, Series.zero_apply, monitor_zero]; rfl⟩
  add := by
    rintro X _ _ _ _ ⟨h, rfl⟩ ⟨g, rfl⟩
    exact ⟨h.add g, by rw [unspool, Series.add_apply, monitor_add]; rfl⟩
  mul := by
    rintro X u z f hf ⟨h, rfl⟩
    have e : (basic f * u) d = (fun _ => f) * u d := Series.C_mul_apply _ _ _
    refine ⟨e.symm ▸ h.mul_left hf, ?_⟩
    rw [unspool, e, monitor_mul_left]
    rfl

variable [RecipeTheory] (hs : s.Valid) {d : Deg} (hd : d.size ≤ s.shelves)
  (m : Ink b.Wave) (i : Beat)
include hs hd

theorem read {f : Wick Empty b} (hf : ReadyToShip s f) (X) :
    (view s b d m i).Shows X (send s f) (f d m i X) :=
  ⟨hf.shipped hs _ hd, by rw [hf.read hs hd]⟩

theorem field {v : MJ (Wick Empty b)} (hv : v.Every (ReadyToShip s))
    {J : X4 → MJ KC} (hJ : Suited Lifts J) (c : Comp) (X) :
    (view s b d m i).Shows X
      (c.val ((rise basic J).pull (v.map (send s))))
      (c.val ((J X).pull (v.readJet d m i X))) :=
  ((view ..).pull hJ
    ⟨fun _ _ => read hs hd m i (hv.g _ _) X,
     fun _ _ _ => read hs hd m i (hv.dg _ _ _) X,
     fun _ _ _ _ => read hs hd m i (hv.ddg _ _ _ _) X⟩).val c

theorem spin {l : b.Wave → K} {v : MJ (Wick Empty b)}
    (hv : (v.map (roll l)).Every (ReadyToShip s))
    {J : X4 → MJ KC} (hJ : Suited Lifts J) (c : Comp) (X) :
    (view s b d m i).Shows X
      (c.val ((rise basic J).pull ((v.map (roll l)).map (send s))))
      (rollBy b l m * c.val ((J X).pull (v.readJet d m i X))) :=
  (((view s b d m i).scaled (rollBy b l m)).pull
      (g := (v.map (roll l)).map (send s)) (g' := v.readJet d m i X) (x := X) hJ
    ⟨fun _ _ => read hs hd m i (hv.g _ _) X,
     fun _ _ _ => read hs hd m i (hv.dg _ _ _) X,
     fun _ _ _ _ => read hs hd m i (hv.ddg _ _ _ _) X⟩).val c

end Dial

/-! ## Main price rules -/

namespace Budget

open Dial

variable (B : Budget s b)

def EntryFee (c : Comp) := c.order * s.bandN

/-- In a given cell (with the Jacobian jet at the evaluation point). -/
structure Purchase (k : ℕ) (d : Deg) (m : Ink b.Wave) (i : Beat)
    (u : X4 → Sheet KC) : Prop where
  di (t : Seat) : t.Used s B.P.y → B.Fair t k 0 d m i (fun X => (u X).di)
  base (t : Seat) : t.Used s B.P.y → B.Fair t k 0 d m i (fun X => (u X).base)
  lam (t : Seat) : t.Used s B.P.y → B.Fair t k 0 d m i (fun X => (u X).lam)
  jet (t : Seat) : t.Used s B.P.y → ∀ c : Comp,
    B.Fair t k (EntryFee (s := s) c) d m i (fun X => c.val ((B.frame t X).pull (u X).toMJ))

abbrev cell (u : Sheet (Wick Empty b)) (d m i) (X : X4) :=
  u.map (fun f => f d m i X)

/-- Expenses in the working range. -/
structure Funded (k : ℕ) (u : Sheet (Wick Empty b)) : Prop where
  stamp : u.Stamped s
  metric : EE.IsMetricJet (u.encode s).g (u.encode s).dg (u.encode s).ddg
  purchase {d} : d ∈ range s k → ∀ m i, B.Purchase k d m i (cell u d m i)

variable [PacketTheory] [IntegrationTheory] [GenericTheory] [RecipeTheory]

def rel (t : Seat) (k) {a : ℝ} (ha : 0 ≤ a) :=
  ((B.booth t k ha).circuit B.stage).rel (.refl (Tag Empty))

variable {B} {t : Seat} {k : ℕ} {a : ℝ} {ha : 0 ≤ a}

attribute [local irreducible] MJ.pull View.bridge rise
theorem rel_rate {d : Deg} {j : ℕ} {x y} (g : (B.rel t k ha).r j x y)
    (hd : d ∈ range s k) (m) (i) :
    B.Fair t k (j * a) d m i (unspool s b x d m i) :=
  (g _ hd).2 m i

theorem from_view {x : Wire Empty} {j : ℕ}
    (h : ∀ d ∈ range s k, ∀ m i, ∃ f, B.Fair t k (j * a) d m i f ∧
      ∀ X, (view s b d m i).Shows X x (f X)) :
    (B.rel t k ha).r j x x := by
  intro d hd
  constructor
  · obtain ⟨_, _, e⟩ := h d hd 0 0
    exact (e 0).1
  · intro m i
    obtain ⟨_, g, e⟩ := h d hd m i
    change B.Fair _ _ _ _ _ _ (unspool s b x d m i)
    rwa [funext fun X => (e X).2]

theorem from_send {f : Wick Empty b}
    (hf : ReadyToShip s f)
    (h : ∀ d ∈ range s k, ∀ m i, B.Fair t k 0 d m i (f d m i)) :
    (B.rel t k ha).r 0 (send s f) (send s f) := by
  refine from_view fun d hd m i => ⟨_, ?_, Dial.read B.stage (le_trans hd (min_le_right ..)) m i hf⟩
  rw [Nat.cast_zero, zero_mul]
  exact h d hd m i

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]
variable {u : Sheet (Wick Empty b)}

theorem Funded.freight (f : B.Funded k u) (h : t.Used s B.P.y) (hcost : s.bandN ≤ a) :
    Freight (B.rel t k ha) (rise basic (B.frame t)) (u.encode s) where
  trench := Circuit.trench _ _
  unimod := (B.ready.laws t).suited.rise
  good := f.stamp.good
  metric := f.metric
  di := from_send f.stamp.di (fun _ hd m i => (f.purchase hd m i).di _ h)
  base := from_send f.stamp.base (fun _ hd m i => (f.purchase hd m i).base _ h)
  lam := from_send f.stamp.lam (fun _ hd m i => (f.purchase hd m i).lam _ h)
  jet c := from_view fun _ hd m i =>
    ⟨_, ((f.purchase hd m i).jet _ h c).mono (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)),
     Dial.field B.stage (le_trans hd (min_le_right ..)) m i f.stamp.toMJEvery
       (B.ready.laws t).suited c⟩

variable {d : Deg} {m : Ink b.Wave} {S : Finset (Atom b)}

section
variable [EE.Theory]

def density (s : Stage) (u : Sheet (Wick Empty b))
    (d : Deg) (m : Ink b.Wave) (i : Beat) : MF :=
  fun X => Matrix.of fun j l => u.decodeDen s j l d m i X

theorem Funded.den (f : B.Funded k u) (hd : d ∈ range s k) (nd : d ≠ 0)
    (hS : B.Marks m S) (i) :
    B.P.Bill s (B.ticket d S) (d.size = k) (B.target d m S i) (density s u d m i) := by
  intro t h X hx j l
  have pay := (f.freight (ha := (Marking.n_pos s).le) h le_rfl).den j l
  have r := rel_rate pay hd m i
  have read Y (j l) : (view s b d m i).Shows Y ((u.encode s).density j l)
      (density s u d m i Y j l) :=
    ⟨f.stamp.den B.stage j l d (le_trans hd (min_le_right ..)), rfl⟩
  rw [funext (fun Y => ((view s b d m i).den (B.ready.laws t).suited
    (f' := density s u d m i Y) (read Y) j l).2), Nat.cast_ofNat] at r
  exact (fair_pos nd).mp r X hx S hS

end

variable {l : b.Wave → K}

abbrev torn (u : Sheet (Wick Empty b)) (l : b.Wave → K) :=
  u.toMJ.map (roll l)
abbrev turnWire (s : Stage) (u : Sheet (Wick Empty b)) (l : b.Wave → K) :=
  (torn u l).map (send s)

theorem Funded.spin (f : B.Funded k u) (h : t.Used s B.P.y)
    (hl : Rot s b l) (hv : (torn u l).Every (ReadyToShip s)) (c : Comp) :
    let x := c.val ((rise basic (B.frame t)).pull (turnWire s u l))
    (B.rel t k (fee_nonneg s)).r 2 x x := by
  apply from_view
  intro d hd m i
  refine ⟨_, ?_, Dial.spin B.stage (le_trans hd (min_le_right ..)) m i hv
    (B.ready.laws t).suited c⟩
  have a (w : Word b.Wave) : Price (-fee s) (w.dot l) := by
    induction w using byWord with
    | zero => rw [Word.zero_dot]; exact .zero
    | one i => rw [Word.one_dot]; exact (hl.price.apply i).mono (by eprice [s.weight_pos])
    | add _ _ g g' => rw [Word.add_dot]; exact g.add g'
    | neg _ g => rw [Word.neg_dot]; exact g.neg
  have p : Price (-fee s) (rollBy b l m) := by
    simpa only [zero_add, rollBy] using Price.I.mul (a m.word).ofK
  refine ((fair_const p).slow ((f.purchase hd m i).jet _ h c)).mono ?_
  cases c <;> simp only [EntryFee, Comp.order] <;> eprice [s.weight_pos]

variable [EE.Theory]

def current (s : Stage) (u : Sheet (Wick Empty b)) (l : b.Wave → K)
    (d : Deg) (m : Ink b.Wave) (i : Beat) : Place.Current :=
  fun X j => u.decodeTheta s (torn u l) j d m i X

theorem Funded.cur (f : B.Funded k u) (hl : Rot s b l)
    (hv : (torn u l).Every (ReadyToShip s))
    (hs : EE.IsSymmJet (turnWire s u l).g (turnWire s u l).dg (turnWire s u l).ddg)
    (hd : d ∈ range s k) (nd : d ≠ 0)
    (hS : B.Marks m S) (i) :
    Price (B.target d m S i - 14 * fee s) (current s u l d m i) := by
  rw [show _ - 14 * fee s = B.target d m S i - 12 * fee s - 2 * fee s by rarith]
  apply Place.price_cur (T := B.ticket d S) (pre := d.size = k) B.ready
  intro t h X hx j
  have pay := (f.freight (ha := fee_nonneg s) h (by eprice [s.weight_pos])).current hs
    (fun i j => f.spin h hl hv (.g i j)) (fun k i j => f.spin h hl hv (.d k i j)) j
  have r := rel_rate pay hd m i
  have read Y (j) : (view s b d m i).Shows Y
      ((u.encode s).current (turnWire s u l) j) (current s u l d m i Y j) :=
    ⟨f.stamp.theta B.stage hv j d (le_trans hd (min_le_right ..)), rfl⟩
  rw [funext (fun Y => ((view s b d m i).vec (B.ready.laws t).suited
    (read Y) j).2), Nat.cast_ofNat] at r
  exact (fair_pos nd).mp r X hx S hS

end Budget
end

/-!
# Spending packet wallets on a hard or soft solve

ADS jbelt. We apply the wavefront inverse results to a single cell
of the raw prescription with the long-word price rule. The fork:

* The charge and pitch make it possible to have a non-negligible
  packet frequency along the light axis, in our marked site frame.
  Then the full microlocal wallet rule is used.
* Otherwise extra credit is available on the input, all near-frame
  packets being "costly". Scalar prices then suffice. In particular
  we never need hard packet transfer for a pitch far from the marked
  site or for a much smaller charge, nor any analogue for a soft
  solve.

Also, we give the special packet argument for a hard solve at a
marked singleton with an amplitude strike.
-/

section

open ZoomCalc Pod WF
open scoped ZoomCalc.Tablet Matrix FastAdd

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}

open Place

/-! ## Toric momentum and the fork -/

section

variable [PacketTheory] [ElemTheory] {l : Label} {u : MF}

private theorem momentum (su : Seen s u) (flo : Flo l u) :
    Momentum s u l.b l.q := by
  -- toric derivative reads the residue momentum (as in WF.Reading)
  rintro X hx k p ⟨i, j, g⟩
  let f := fun X => u X i j
  have step (a : Four) (c : K)
      (e : ∀ x, Cal.D a f x = (KC.I * (c : KC)) • f x) :
      High 0 (k a - c / s.n) := by
    have pv : Price 0 (Pi.single a 1 : X4) := by
      intro j; by_cases h : j = a <;> simp [h, Price.one]
    have n : s.n = (mon s.bandN)⁻¹ := by
      rw [← mon_neg]
      exact congrArg mon (by eprice [s.weight_pos])
    rw [← mul_one (k a), ← dotProduct_single, n, div_inv_eq_mul, mul_comm]
    refine g.tangent (su X hx i j) pv (fun y _ => ?_)
    rw [Algebra.smul_def, ← mul_assoc, mul_comm _ KC.I]
    exact e y
  exact ⟨step _ _ (flo.entry i j).D_Y, step _ _ (flo.entry i j).D_U⟩

structure Loud (s : Stage) (y : K) (l : Label) : Prop where
  b : Price (-s.bandN) (s.retune y l).b
  q : ExactPrice (-s.bandN) l.q

variable {y : K}

omit [PacketTheory] [ElemTheory] in
theorem Loud.near (h : Loud s y l) : Price 0 (l.pitch - y) := by
  rw [← s.pitch_retune y h.q.ne_zero]
  simpa only [Label.pitch, sub_self] using! h.b.div h.q.low

variable {A : Type} {P : Place A}

/-- When the label isn't loud there is no loss in assuming all
packets on this label, at this site, have zero axial charge. -/
theorem quiet (su : Seen s u) (flo : Flo (s.retune P.y l) u) (h : ¬ Loud s P.y l) :
    P.Quiet s u := by
  intro X hx i j k p g
  obtain ⟨mb, mq⟩ := momentum su flo hx ⟨i, j, g⟩
  change High 0 (k 1 - l.q / s.n) at mq
  by_contra low
  have n := Marking.n_price s
  have price {i : Four} {z : K} (m : High 0 (k i - z / s.n)) : Price (-s.bandN) z := by
    have pk := g.freq (su _ hx _ _)
    simpa [n.ne_zero] using ((pk.apply i).sub m.price).mul n.price
  refine h ⟨price mb, price mq, fun hq => low ?_⟩
  have hi := hq.div n.low
  rw [sub_self] at hi
  simpa using mq.add hi

end

/-! ## Putting up the screen -/

namespace Budget

variable (B : Budget s b) {X : X4} {δ : K} {u : MF}

section
variable [PacketTheory] [BarkTheory]
  {m : Ink b.Wave} {i : Beat}

theorem screen (hb : b.Valid s) {f : X4 → KC} (cf : b.Cane s m (s.sound i) f)
    (live : f ≠ 0 → Live s b m i)
    (t : Seat) (hx : X ∈ center) :
    Screen s.bandN (f ∘ B.atSeat t) X := by
  cases t with
  | far Z => exact .const _ (f Z) _
  | near =>
    by_cases nz : f = 0
    · subst f; exact .const _ 0 _
    have A := hb.bark B.stage
    refine ⟨(A.centered_lifts cf _).mono (Set.subset_univ _),
      fun Y hy => A.centered cf ?_ (live nz).ink _ _
        (B.fit.y.mono ?_) (near_width hx hy)⟩
    · exact (B.stage.price_sound (live nz).tick.2).mono (by eprice [s.weight_pos])
    · eprice [s.weight_pos]

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]

theorem seen (hb : b.Valid s) (hu : Tine s b m i u) :
    Seen s (s.siteF B.P.y u) := by
  apply B.ready.seen
  intro X hx i j
  refine B.screen hb ((hb.bark B.stage).matrix.mp hu.toCane i j) (fun nz => ?_) .near hx
  exact hu.live (fun e => nz (by rw [e]; rfl))

end

theorem site_sticker (δ) (u) :
    s.siteF B.P.y (s.frame.modulate δ u) =
      fun X => sticker s δ (B.atSeat .near X) • s.siteF B.P.y u X := by
  funext X
  rw [Plane.siteF, Frame.modulate, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem seen_dress [PacketTheory] [ElemTheory] [PlaneTheory]
    (hu : Seen s (s.siteF B.P.y u)) (hd : Price 0 δ) :
    Seen s (s.siteF B.P.y (s.frame.modulate δ u)) := by
  rw [site_sticker]
  exact fun X hx i j =>
    (sticker_slow B.stage B.fit.y hd .near X).screen.mul (hu X hx i j)

end Budget

namespace Budget

variable (B : Budget s b)
  {a : ℝ} {l : Label} {t : Keyboard}
  {T : Ticket} {pre : Prop} {u f : MF}

include B in
theorem site [ProfileTheory] : SiteLaw s.toPlane :=
  (ProfileTheory.plane B.stage.frame.plane).2.1

variable [ProfileTheory]

theorem of_near (laws : LongLaws s t) (aud : s.Audible l)
    (q : ExactPrice (-s.bandN) l.q) (near : Price 0 (l.pitch - B.P.y))
    (hu : s.hard l u) (g : B.P.Expense s T pre a (s.siteF B.P.y u)) :
    B.P.Receipt s T pre a u := by
  refine ⟨g, fun Z hz p _ => ?_⟩
  have support := (laws.site aud q near hu).2.2.1
  have zero : s.siteF B.P.y u (s.site (-B.P.y) Z) = 0 :=
    of_not_not fun ne => hz (support _ ne)
  have e := B.site.add_siteF u B.P.y (-B.P.y)
  rw [add_neg_cancel, B.site.zero_siteF] at e
  rw [e, Plane.siteF, zero, mul_zero, zero_mul]
  exact .zero

variable [PacketTheory] [ElemTheory]

theorem transit (laws : LongLaws s t) (aud : s.Audible l)
    (loud : Loud s B.P.y l)
    (hu : s.hard l u) (hf : s.hard l f) (pay : B.P.Bill s T True a f)
    (tr : Transit s (s.siteF B.P.y u) (s.siteDen B.P.y f)) :
    B.P.Receipt s T False a u := by
  have su : Seen s (s.siteF B.P.y u) :=
    fun X _ => (laws.screen aud loud.q loud.near hu X).1
  have sf : Seen s (s.siteDen B.P.y f) :=
    fun X _ => (laws.screen aud loud.q loud.near hf X).2

  refine B.of_near laws aud loud.q loud.near hu <|
    Expense.transit B.fit loud.b loud.q (pay.near B.ready) su
      (momentum sf (B.site.flo_siteDen hf.flo _))
      (momentum su (B.site.flo_siteF hu.flo _)) ?_
  intro X hx k p g
  by_cases h : High 0 (char s.toPlane X k)
  · obtain ⟨Y, k', hy, hk, i, j, g'⟩ := tr.characteristic hx g h
    exact Or.inr ⟨h, Y, k', hy, hk, i, j, g'.mono (by eprice [s.weight_pos])⟩
  exact Or.inl (tr.elliptic hx g h)

/-- Leaf calibration requirements on a note attached to an eligible mark. -/
structure Bonus (t : Keyboard) (k : Atom b) : Prop where
  level : ExactPrice (-s.bandN) (B.note k).level
  r : Price B.gain (t.r₀ (t.reed (B.note k)))
  small : B.gain ≤ fee s / 2

theorem singleton {k} (laws : LongLaws s t) (hk : B.P.Eligible k)
    (tuned : s.Tuned (B.note k)) (play : Mode.Playing s t (B.note k))
    (bonus : B.Bonus t k) :
    B.P.Receipt s (B.award.ticket 1 {k}) False B.gain (t.X (B.note k)) := by
  have q := B.fit.q k hk
  have p := B.fit.pitch k hk
  have aud := tuned.audible
  have run := laws.running tuned q p
  have seen : Seen s (s.siteF B.P.y (t.X (B.note k))) :=
    fun X _ => (laws.screen aud q p run.wave.hard X).1
  refine B.of_near laws aud q p run.wave.hard <|
    Expense.singleton B.fit hk seen
      (momentum seen (B.site.flo_siteF run.wave.hard.flo _)) ?_ ?_
  · intro X hx
    exact (B.ready.to_site hx (play.X_price.apply _)).mono
      (by eprice [s.weight_pos, bonus.small])
  · intro X hx k' r g
    refine ⟨(run.wave.oval hx g).char, or_iff_not_imp_left.mpr (fun low => ?_)⟩
    apply le_of_not_ge
    intro le
    exact run.off_turn bonus.level hx g low (bonus.r.mono le)

end Budget

/-! ## Cast and binding

For the long word we are concerned only with the cold solve.
Denote its correction (cast then binding) by `correction`.
Some elementary rules for dressing and the cell space first.
-/

variable {π : Prism s b} {L : Lens} {e : ℤˣ}
  {m : Ink b.Wave} {i : Beat} {f u : MF} {z : KC}

def correction (π : Prism s b) (L : Lens) (e : ℤˣ) (m : Ink b.Wave) (i : Beat)
    (f : MF) (z : KC) :=
  π.bind L m i (π.cast L e m i f z).1

theorem loud_hard {y} (h : Loud s y (π.label L m i)) : ¬ SoftInk b m := by
  intro soft
  apply h.q.ne_zero
  simp [Prism.label, Label.q, Frame.lab, freq, show (b.charge m.word).2 = 0 from soft]

theorem flo_dress (h : Tine s b m i f) :
    Flo (π.label L m i) (π.dress L m i f) := by
  rw [Prism.label, Frame.lab_add, add_comm]
  exact h.flo.modulate _ _

section
variable (π L m i)

theorem dress_undress (f : MF) : π.dress L m i (π.undress L m i f) = f := by
  rw [Prism.dress, Prism.undress, Frame.modulate_modulate, add_neg_cancel, Frame.zero_modulate]

theorem undress_dress (f : MF) : π.undress L m i (π.dress L m i f) = f := by
  rw [Prism.dress, Prism.undress, Frame.modulate_modulate, neg_add_cancel, Frame.zero_modulate]

theorem dress_zero : π.dress L m i 0 = 0 := Frame.modulate_zero ..

theorem undress_zero : π.undress L m i 0 = 0 := Frame.modulate_zero ..

end

theorem bind_hard (hard : ¬ SoftInk b m) : π.bind L m i f = f :=
  ite_eq_right hard

theorem correction_hard (hard : ¬ SoftInk b m) :
    correction π L e m i f z = (π.cast L e m i f z).1 :=
  bind_hard hard

theorem glass_answer (hard : ¬ SoftInk b m) (h : ¬ (π.dress L m i f = 0 ∧ z = 0)) :
    let v := π.pen.answer (π.dress L m i (π.pin m i)) (π.dress L m i f) z
    π.cast L e m i f z = (π.undress L m i v.1, v.2) := by
  dsimp only
  rw [Prism.cast, ite_eq_right hard]
  simp only [Prism.glass, ite_eq_right h]

theorem zero_tine [BarkTheory] (hs : s.Valid) (hb : b.Valid s) (m) (i) :
    Tine s b m i 0 :=
  ⟨(hb.bark hs).matrix.mpr (fun _ _ => (hb.bark hs).zero ..), SymF.zero, UniformZ.const 0,
   fun n => (n rfl).elim⟩

theorem zero_entry [BarkTheory] (hs : s.Valid) (hb : b.Valid s)
    (h : z ≠ 0 → Live s b m i ∧ ¬ SoftInk b m ∧ slot s b m i ≠ none) :
    Entry s b L m i 0 z :=
  ⟨zero_tine hs hb m i, ⟨by simp, by simp⟩, h⟩

theorem no_goal (h : Entry s b L m i f z) : Entry s b L m i f 0 :=
  { h with goal := fun n => (n rfl).elim }

attribute [local irreducible] Prism.cast Prism.bind

section
variable [PrismTheory]

theorem cheap_damp (hv : π.Valid) (live : Live s b m i) (L) :
    Price 0 (π.damp L m i) :=
  (hv.laws.price_damp L live).mono (by eprice [s.weight_pos])

section
variable (hv : π.Valid) (hL : L.Valid s) (entry : Entry s b L m i f z) (e)
include hv hL entry

theorem tine_corr : Tine s b m i (correction π L e m i f z) :=
  (hv.laws.bound L ((hv.laws.casting hL).exit e entry).toTine).tine

theorem price_cast {p} (hf : Price p f) (hz : Price p z) :
    Price (p - fee s) (π.cast L e m i f z) :=
  (hv.laws.casting hL).price_cast e (.inl le_rfl) entry ⟨hf, hz⟩

theorem price_corr {p} (hf : Price p f) (hz : Price p z) :
    Price (p - 2 * fee s) (correction π L e m i f z) :=
  (hv.laws.price_bind L ((hv.laws.casting hL).exit e entry).toTine
    (price_cast e hv hL entry hf hz).1).mono (by eprice [s.weight_pos])

variable [BarkTheory]

theorem split_corr :
    correction π L e m i f z = correction π L e m i f 0 + correction π L e m i 0 z := by
  have a := no_goal entry
  have g := zero_entry (L := L) hv.stage hv.book entry.goal
  have c := hv.laws.casting hL
  have eq := c.cast_add e a g
  rw [add_zero, zero_add] at eq
  rw [correction, eq, Prod.fst_add]
  exact hv.laws.bind_add L (c.exit e a).toTine (c.exit e g).toTine

end

theorem zero_corr (hv : π.Valid) (hL : L.Valid s) :
    correction π L e m i 0 0 = 0 := by
  rw [correction, (hv.laws.casting hL).cast_zero]
  exact hv.laws.bind_zero ..

variable [LongTheory]

theorem transfer_pin {y} (hv : π.Valid) (live : Live s b m i)
    (loud : Loud s y (π.label L m i)) :
    Transfer s π.pen y (π.label L m i) (π.dress L m i (π.pin m i)) := by
  have band := hv.laws.hard_band L live (loud_hard loud)
  have long := LongTheory.actual hv.stage hv.pilot.timber
  cases hs : slot s b m i with
  | none =>
    have ep : π.pin m i = 0 := by rw [Prism.pin, hs]
    rw [ep, dress_zero]
    refine long.vacant loud.q loud.near band.audible ?_
    intro j hj hj'
    exact (band.gap hs j hj hj').mono (by eprice [s.weight_pos])
  | some p =>
    obtain ⟨v, eq, tuned, ep⟩ := band.tuned (a := p.1) (j := p.2) hs
    rw [ep]
    have g := long.pinned loud.q loud.near v (by rwa [eq])
    rwa [eq] at g

/-! ## Response to a paid source

From a source carrying the stricter (pre-inversion) price rule we
get a receipt for the correction, at the unadjusted target and
the basic price rule. Thus it can serve as input for forming a
source again.
-/

namespace Budget

variable [ProfileTheory] [PacketTheory] [ElemTheory] [PlaneTheory]
variable (B : Budget s b) {a : ℝ} {T : Ticket}

section
variable (e) (hv : π.Valid) (hL : L.Valid s) (entry : Entry s b L m i f 0)
include hv hL entry

omit [PlaneTheory] in
theorem loud_source (live : Live s b m i)
    (loud : Loud s B.P.y (π.label L m i))
    (pay : B.P.Bill s T True a (π.dress L m i f)) :
    B.P.Receipt s T False a (π.dress L m i (correction π L e m i f 0)) := by
  by_cases zero : π.dress L m i f = 0
  · rw [← undress_dress π L m i f, zero, undress_zero, zero_corr hv hL, dress_zero]
    exact .zero
  have band := hv.laws.hard_band L live (loud_hard loud)
  have hf := band.hard entry.toCane
  have g := tine_corr e hv hL entry
  refine B.transit (LongTheory.actual hv.stage hv.pilot.timber) band.audible
    loud (band.hard g.toCane) hf pay ?_
  rw [correction_hard (loud_hard loud), glass_answer (loud_hard loud) (fun h => zero h.1)]
  simp only [dress_undress]
  exact transfer_pin hv live loud hf (entry.sym.modulate _ _)

variable [BarkTheory] [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]

theorem source (bill : B.P.Bill s T True a f) :
    B.P.Receipt s T False a (correction π L e m i f 0) := by
  let u := correction π L e m i f 0
  have g : Tine s b m i u := tine_corr e hv hL entry
  change B.P.Receipt s T False a u
  by_cases nz : u = 0
  · rw [nz]; exact .zero
  have live := g.live nz
  have d := cheap_damp hv live L
  have pay : B.P.Bill s T True a (π.dress L m i f) := bill.modulate B.stage B.fit.y d

  suffices r : B.P.Receipt s T False a (π.dress L m i u) by
    rw [← undress_dress π L m i u]
    exact r.modulate B.stage B.fit.y d.neg

  by_cases loud : Loud s B.P.y (π.label L m i)
  · exact loud_source e B hv hL entry live loud pay

  have su := B.seen_dress (B.seen hv.book g) d
  refine Receipt.soft B.ready su
    (quiet su (B.site.flo_siteF (flo_dress g) _) loud) ?_

  have sf : Seen s (s.siteDen B.P.y (π.dress L m i f)) :=
    fun X hx i j => (pay.near B.ready X hx i j).screen
  have q := quiet sf (B.site.flo_siteDen (flo_dress entry.toTine) _) loud
  intro p hp
  refine Frame.price_modulate _ _ ?_
  rw [← add_sub_cancel_right p (2 * fee s)]
  refine price_corr e hv hL entry ?_ .zero
  rw [← undress_dress π L m i f]
  exact Frame.price_modulate _ _ (pay.soft B.ready q fun ht => by rarith [hp ht, fee_nonneg s])

end

end Budget

end

/-! ## Paying for a strike -/

theorem Place.Receipt.smul [PacketTheory] {A : Type} {P : Place A}
    {T : Ticket} {pre : Prop} {a p : ℝ}
    (r : P.Receipt s T pre a u) (hz : Price p z) :
    P.Receipt s T pre (p + a) (z • u) := by
  have eq : s.siteF P.y (z • u) = z • s.siteF P.y u := by
    funext X
    rw [Plane.siteF, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  refine ⟨eq.symm ▸ r.near.scale hz, fun Z hZ q h => ?_⟩
  rw [← add_sub_cancel p q, Pi.smul_apply]
  exact hz.smul (r.far Z hZ _ fun n => (h n).imp (fun g => by rarith [g])
    (And.imp_right fun g => by rarith [g]))

theorem cast_one (hard : ¬ SoftInk b m) {n : Note}
    (pin : π.dress L m i (π.pin m i) = (s.keys π.G).pin n) :
    π.cast L e m i 0 1 =
      (π.undress L m i ((s.keys π.G).X n), (π.pen.answer ((s.keys π.G).pin n) 0 1).2) := by
  rw [glass_answer hard (fun g => one_ne_zero g.2), pin, dress_zero]
  rfl

namespace Budget

variable (B : Budget s b) {a : ℝ} {T : Ticket}

/-- Hypothesis on a strike. On ordinary leaves there is
a large buffer covering the cost. On marked leaves there
must be a single mark and the pin must match its note. -/
def Strike (π : Prism s b) (L : Lens) (m : Ink b.Wave) (i : Beat)
    (T : Ticket) (a : ℝ) (z : KC) :=
  z ≠ 0 →
    ((¬ T.Pure) ∧ Price (a + 380 * fee s) z) ∨
    (∃ k, B.P.Eligible k ∧
      s.Tuned (B.note k) ∧ B.Bonus (s.keys π.G) k ∧
      π.dress L m i (π.pin m i) = (s.keys π.G).pin (B.note k) ∧
      T = B.award.ticket 1 {k} ∧ Price (a - B.gain) z)

variable {B}

theorem Strike.price (h : B.Strike π L m i T a z) : Price (a - 2 * fee s) z := by
  by_cases zero : z = 0
  · rw [zero]; exact .zero
  rcases h zero with ⟨-, hz⟩ | ⟨k, -, -, bonus, -, -, hz⟩
  · exact hz.mono (by rarith [fee_nonneg s])
  · exact hz.mono (by rarith [fee_nonneg s, bonus.small])

variable [PacketTheory] [PrismTheory]
variable (e) (hv : π.Valid) (hL : L.Valid s) (h : B.Strike π L m i T a z)
include hv hL h

theorem price_sec (entry : Entry s b L m i f z) (bill : B.P.Bill s T True a f) :
    Price (a - 3 * fee s) (π.cast L e m i f z).2 :=
  Price.mono (price_cast e hv hL entry (bill.coarse B.ready) h.price).2 (by rarith)

variable [LongTheory] [ProfileTheory] [ElemTheory] [PlaneTheory] [ModeTheory] [BarkTheory]
  [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]

theorem strike (entry : Entry s b L m i 0 z) :
    B.P.Receipt s T False a (correction π L e m i 0 z) := by
  by_cases zero : z = 0
  · rw [zero, zero_corr hv hL]
    exact .zero
  rcases h zero with ⟨n, hz⟩ | ⟨k, hk, tuned, bonus, pin, rfl, hz⟩
  · exact Receipt.easy B.ready (B.seen hv.book (tine_corr e hv hL entry)) n
      ((price_corr e hv hL entry .zero hz).mono (by rarith))
  have info := entry.goal zero
  have e₁ : Entry s b L m i 0 1 := { entry with goal := fun _ => info }
  have eq := (hv.laws.casting hL).cast_smul e z e₁
  rw [smul_zero, mul_one, cast_one info.2.1 pin] at eq

  have play := ((ModeTheory.ensemble B.stage).keys hv.pilot.timber).playing tuned
  have recpt := B.singleton (LongTheory.actual B.stage hv.pilot.timber) hk tuned play bonus
  have d := cheap_damp hv info.1 L
  rw [correction_hard info.2.1, eq, ← sub_add_cancel a B.gain]
  exact (recpt.modulate B.stage B.fit.y d.neg).smul hz

theorem receipt (entry : Entry s b L m i f z) (bill : B.P.Bill s T True a f) :
    B.P.Receipt s T False a (correction π L e m i f z) := by
  rw [split_corr e hv hL entry]
  exact (B.source e hv hL (no_goal entry) bill).add <|
    strike e hv hL h (zero_entry B.stage hv.book entry.goal)

end Budget

/-! ## Playing in the correct orientation

We attach a budget to a probe in the Book, at the sign we want to
mark. The center and eligibility rules come from the detector cast.
-/

namespace Marking

open Det

variable (hv : π.Valid)
include hv

theorem reed (k : Atom b) :
    b.sreed s k = s.frame.reed (π.played k) := by
  rcases k with ⟨u, i⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    simp [Book.sreed, Prism.played_pos, Prism.played_neg, Frame.reed_opp, hv.reed_note]

variable [BookTheory] [PlaneTheory] {y : K} {N : ℕ}

theorem played_macroscopic {σ : Cast b N} {w}
    (hw : Shadows ((σ.score s y).shape s) w) (j) :
    Macroscopic s y (π.played (σ j)) (w j) := by
  let n := π.played (σ j)
  let r := s.frame.reed n
  have tn := hv.tuned_played (σ j)
  have nq : n.q ≠ 0 := tn.audible.low.ne_zero
  have h : High 0 (n.pitch - r.B / n.q) :=
    (tn.pitch_reed hv.stage).high (by eprice [s.weight_pos])
  have a := hw.apply j
  change Shadows (asLeg s (((b.sreed s (σ j)).B - y * (b.sreed s (σ j)).q, _), _)) _ at a
  rw [reed hv] at a
  refine Macroscopic.of_score a rfl rfl ?_
  change High 0 (n.pitch - y - (r.B - y * n.q) / n.q)
  rwa [sub_div, mul_div_cancel_right₀ _ nq, sub_sub_sub_cancel_right]

theorem cast_fit (hint : b.TannerWF s) (p : b.Probe) (u : ℤˣ) :
    ∃ y ε N, ∃ σ : Cast b N, σ.ink = b.path p u ∧ ProbeFit s π.played y ε σ := by
  obtain ⟨y, N, σ, rep, ahead, w, arr, sh⟩ := hint p
  have mac := played_macroscopic hv sh
  have pitch (k) : Price (-s.pitchR) (π.played k).pitch :=
    (hv.tuned_played k).audible.pitch
  have pos (j) : 0 < (π.played (σ (.inr j))).q := by
    rw [← Prod.eta (σ (.inr j)), ahead, Prism.played_pos]
    exact hv.book.q_pos _
  rcases Int.units_eq_one_or u with rfl|rfl
  · exact ⟨y, 1, N, σ, by simpa only [Book.path, Units.val_one, one_smul] using! rep,
      fun _ => pitch _, Or.inl rfl, fun j => by simpa using pos j, w, arr, mac⟩
  · refine ⟨y, -1, N, b.twin ∘ σ, ?_, fun _ => pitch _, Or.inr rfl, ?_, w, arr, ?_⟩
    · rw [Book.path, Units.val_neg, Units.val_one, neg_one_smul, Word.ink_neg, ← rep,
        Ink.flip, Cast.ink, Cast.ink, Multiset.map_map]
      rfl
    · intro j
      rw [Function.comp_apply, Prism.played_twin, neg_one_mul]
      rw [show (π.played (σ (.inr j))).opp.q = - _ from rfl, neg_neg]
      exact pos j
    · intro j
      rw [Function.comp_apply, Prism.played_twin]
      exact (mac j).opp

end Marking
open Marking

/-- Data complementary to a budget, for the fixed cold drive and
an admissible input wage. -/
structure Fund (D : Drive s b) (w : ℝ) (B : Budget s b) : Prop where
  valid : D.Valid w
  pays : B.wage.Pays D.row
  sharp : Sharp s B.wage D.row
  scale : ExactPrice (-B.gain) s.scale
  note : B.note = D.played

section

variable [BookTheory] [PlaneTheory] [ProfileTheory] [Cal.City K] [Cal.Laws K K]
  {D : Drive s b} {w g : ℝ} {W : Wage b} {S : Finset (Atom b)}

theorem budget (hv : D.Valid w) (hint : b.TannerWF s)
    (hp : W.Pays D.row) (sharp : Sharp s W D.row) (scale : ExactPrice (-g) s.scale)
    (hS : Marked b m S) :
    ∃ B : Budget s b, Fund D w B ∧ B.wage = W ∧ B.gain = g ∧
      ∃ S', S.card ≤ S'.card + 5 ∧ S' ⊆ S ∧ B.Marks m S' := by
  obtain ⟨sub, p, u, h⟩ := hS
  obtain ⟨y, ε, N, σ, e, fit⟩ := cast_fit hv.toValid hint p u
  have f := fit.fit hv.stage
  rw [← e] at h
  exact ⟨⟨_, _, g, W, hv.stage, f, f.ready hv.stage⟩, ⟨hv, hp, sharp, scale, rfl⟩, rfl, rfl,
    marks _ _ _ σ _ sub h⟩

end

namespace Fund

variable {D : Drive s b} {w : ℝ} {B : Budget s b}
  (fund : Fund D w B)
include fund

theorem gain : B.gain ≤ s.fy 0.46 := by
  have := B.stage.scale_price
  by_contra! h
  exact fund.scale.low (this.high (by eprice [s.weight_pos, h]))

theorem small : B.gain ≤ fee s / 2 := by eprice [s.weight_pos, fund.gain]

private theorem amplitude {q : K} (hq : ExactPrice (-s.bandN) q) :
    Price B.gain (K.sqrt |2 * q * s.τ|)⁻¹ := by
  have h := fund.scale.pow 2
  rw [Stage.scale, K.sq_sqrt (a := s.n * s.τ)
    (mul_nonneg (mon_pos _).le B.stage.frame.drift.τ_pos.le), Nat.cast_ofNat] at h
  have ht := h.div (n_price s)
  rw [mul_div_cancel_left₀ _ (n_price s).ne_zero] at ht
  have a : ExactPrice (2 * -B.gain) |2 * q * s.τ| := by ezprice [hq, ht]
  exact ((a.sqrt (abs_nonneg _)).low.inv).mono (by rarith)

theorem bonus [ModeTheory] {k : Atom b} (hk : B.P.Eligible k)
    (tuned : s.Tuned (B.note k)) :
    B.Bonus (s.keys D.G) k := by
  refine ⟨B.fit.level k hk, ?_, fund.small⟩
  have board := (ModeTheory.ensemble B.stage).keys fund.valid.pilot.timber
  have factor := (board.calibration (board.playing tuned).reed).factor
  simpa only [sub_add_cancel] using (factor.mono fund.gain).add
    (fund.amplitude (q := ((s.keys D.G).reed (B.note k)).q) (B.fit.q k hk))

open Budget

theorem price_leaf (k : Atom b) (i : Beat) :
    Price (B.wage.strike k + beat s i) (D.row.strike k i) := by
  by_cases z : i = 0
  · rw [z, beat_zero]
    exact fund.pays.strike k 0
  · exact (fund.sharp k i z).mono (add_le_add le_rfl (beat_hi i))

end Fund

/-! ## The singleton pin -/

section
variable [BookTheory] {k : Atom b}

theorem leaf_slot (hv : π.Valid) (live : Live s b {k} i) (hi : i.1 = 0) :
    slot s b {k} i = some (k, i) := by
  have h := hv.book.laws hv.stage
  have small : s.shelves < s.storeCap := by eprice []
  have v : b.slot s (b.charge (Ink.word {k}) + (s.sound 0, 0)) = some (k, 0) := by
    rw [Book.charge_singleton, s.sound_zero]
    simpa only [show ((0, 0) : Freq) = 0 from rfl, add_zero] using h.slot_letter k
  rw [slot, freq, h.slot_slow (live.ink.trans_lt small) live.sector Stage.Allows.zero
    (live.tick.mono (by eprice [s.weight_pos])) hi.symm, v]
  simp

theorem played_pin [PrismTheory] (hv : π.Valid) (live : Live s b {k} i)
    (hi : i.1 = 0) (hard : ¬ SoftInk b {k}) (L) :
    π.dress L {k} i (π.pin {k} i) = (s.keys π.G).pin (π.played k) := by
  have eq : s.sound i + π.damp L {k} i = π.roll {k} := by
    have e : still i = 0 := Prod.ext hi rfl
    rw [Prism.damp, ite_eq_right hard, e, s.sound_zero, Prism.roll]
    abel
  have h := ((hv.laws.hard_band L live hard).tuned (leaf_slot hv live hi)).2.2.2
  rwa [eq] at h

end

namespace Budget

variable {B : Budget s b} {d : Deg} {S : Finset (Atom b)}

/-- Marking feasibility also used for token insertions. -/
theorem marks_zero (h : B.Marks 0 S) : S = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by simpa using h.mem k hk)

theorem mixed_empty (B : Budget s b) (hd : d ≠ 0) : ¬ (B.ticket d ∅).Pure := by
  simpa only [ticket, Award.ticket, Scheme.ticket, Finset.card_empty, ne_eq, eq_comm (a := 0),
    MI.size_eq_zero]

variable (B)

theorem target_eq (d m S i) :
    B.target d m S i = B.wage.sum s d m + S.card * B.gain -
      (d.size - (S.card : ℝ)) * (400 * fee s) + beat s i := rfl

theorem target_token (t) (i) :
    B.target (Degree.ofToken t) 0 ∅ i =
      B.wage.token s t - 400 * fee s + beat s i := by
  rw [target_eq, Wage.sum_token]
  simp

theorem target_leaf (k : Atom b) (i) :
    B.target (toll b k) {k} ∅ i =
      B.wage.strike k - 400 * fee s + beat s i := by
  rw [target_eq, Wage.sum_strike]
  simp [toll]

theorem target_mark (k : Atom b) (i) :
    B.target (toll b k) {k} {k} i =
      B.wage.strike k + B.gain + beat s i := by
  rw [target_eq, Wage.sum_strike]
  simp [toll]

end Budget

open Budget in
theorem Fund.goal [BookTheory] [PrismTheory] [ModeTheory]
    {D : Drive s b} {w} {B : Budget s b} (fund : Fund D w B)
    {d : Deg} {S} (marks : B.Marks m S)
    (entry : Entry s b L m i f (D.goal e d m i)) :
    B.Strike D.toPrism L m i (B.ticket d S) (B.target d m S i) (D.goal e d m i) := by
  intro nz
  rcases D.goal_cases e d m with zero|⟨k, rfl, rfl, -, eq⟩
  · exact (nz (by rw [zero]; rfl)).elim
  obtain ⟨live, hard, -⟩ := entry.goal nz
  rw [eq] at nz ⊢
  have hp := fund.price_leaf k i
  rcases marks.singleton_cases with rfl|⟨rfl, hk⟩
  · refine Or.inl ⟨B.mixed_empty (MI.basis_ne_zero _), hp.mono ?_⟩
    rw [target_leaf]
    rarith [fee_nonneg s]
  have hv := fund.valid.toValid
  have tn : s.Tuned (B.note k) := by rw [fund.note]; exact hv.tuned_played k
  refine Or.inr ⟨k, hk, tn, fund.bonus hk tn, ?_, ?_, hp.mono ?_⟩
  · rw [fund.note]; exact played_pin hv live (fund.valid.row.strike k i nz).2 hard L
  · simp [ticket, toll]
  · rw [target_mark]; rarith

end

/-!
# Long words in the junction construction

Delivery of packet credit through a complete raw junction solution
(ADS jbelt). We prove the `Long` estimate. Thus the roughly
inverse-square-root normalization factor per marked leaf is recovered
by the packet estimate, except on a bounded number of leaves.
-/

open ZoomCalc Pod WF
open scoped ZoomCalc.Tablet FastAdd Matrix

attribute [local irreducible] Prism.cast Prism.bind MJ.pull

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}
  {D : Drive s b} {w : ℝ} {e : ℤˣ} {d : Deg} {m : Ink b.Wave} {i : Beat}
  {S : Finset (Atom b)} {k : ℕ} {B : Budget s b}

/-! ## Some tools for the raw solver -/

theorem vault [ColdTheory] (h : D.Valid w) : D.kiln.Vault w s.shelves :=
  (h.toValid.sound h.row).toVault

theorem tick_of_width (hw : Width s w) (h : s.Allows w i) : Soft.Tick s i :=
  h.mono (by eprice [s.weight_pos, hw.2])

theorem live_of_canvas {A M : Type} [Zero A] [Arcs A] [Reps A M] [SMul KC A]
    {u : Ink b.Wave → Beat → X4 → A} (hw : Width s w) (hd : d.size ≤ s.shelves)
    (c : Canvas s D.row w e d u) (nz : u m i ≠ 0) :
    Live s b m i :=
  let h := c.stock m i nz
  ⟨h.count.card_le.trans hd, (c.cane m i).sector nz, tick_of_width hw h.allows⟩

theorem tine_of_plate {u : Ink b.Wave → Beat → MF}
    (h : Plate s D.row w e d u) (v : D.Valid w) (hd : d.size ≤ s.shelves)
    (m i) : Tine s b m i (u m i) :=
  ⟨h.cane m i, h.sym m i, h.uniform m i, live_of_canvas v.row.width hd h.toCanvas⟩

theorem lens_valid (s : Stage) (d : Deg) : (lens s d).Valid s := by
  have w : 0 < s.w := by eprice [s.weight_pos]
  have p (n : ℕ) : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have low := one_div_pos.mpr (p (d.size+1))
  have high : 1 / ((d.size : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (p _)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have step : (1 / (((d.size+1 : ℕ) : ℝ) + 1)) < 1 / ((d.size : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (p _) (by rw [Nat.cast_add, Nat.cast_one]; rarith)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [lens, radius, Degree.dry_empty, ite_true,
      mul_lt_mul_iff_of_pos_right w, mul_le_mul_iff_of_pos_right w] <;>
    eprice [low, high, step]

omit [Zoom] [Request] [Design] [Forecast] in
theorem every_val {A : Type} {P : A → Prop} {j : MJ A} (h : j.Every P) :
    ∀ c : Comp, P (c.val j)
  | .g a b => h.g a b
  | .d i a b => h.dg i a b
  | .dd i k a b => h.ddg i k a b

omit [Zoom] [Request] [Design] [Forecast] in
private theorem pull_if {R : Type} [CommRing R] {v v' : MJ R} (q : Prop) [Decidable q]
    (h : ∀ c : Comp, c.val v = if q then c.val v' else 0) (J : MJ R) (c : Comp) :
    c.val (J.pull v) = if q then c.val (J.pull v') else 0 := by
  let b : Bridge R R :=
    { frame := Eq
      r := fun _ x y => x = if q then y else 0
      zero := fun _ => by rw [ite_self]
      mono := fun g _ => g
      add := fun g g' => by rw [g,g']; split <;> simp
      mul := fun g g' => by rw [g,g']; split <;> simp }
  have a : Paired (b.r 0) v v' :=
    ⟨fun i j => h (.g i j), fun i j k => h (.d i j k), fun i j k l => h (.dd i j k l)⟩
  have e : Paired b.frame J J :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  exact (b.pull e a).val c

section

variable [RecipeTheory]
open Classical

theorem head_read {f : Wick Empty b} (hs : s.Valid) (hf : ReadyToShip s f)
    {u : X4 → KC} (hu : ∀ X α, send s f 0 α X = u X) (X) :
    f 0 m i X = if m = 0 ∧ i = 0 then u X else 0 := by
  rw [← hf.read hs (d := 0) (by simp), unspool,
    funext (fun α => funext (fun X => hu X α)), ← mul_one (fun _ => u), monitor_mul_left]
  rw [show monitor s b 1 = ground b 1 from monitor_static hs (.const 1)]
  by_cases h : m = 0
  · by_cases g : i = 0 <;> simp [h, g, dc]
  · simp [ground, h]

/-- At the resting grade, slate jets in literal cells. -/
theorem head_jet (hs : s.Valid) {g : Shelf Empty b MF} (hg : D.Manifest w e g)
    (m i X) (c : Comp) :
    c.val ((D.jet g).readJet 0 m i X) =
      if m = 0 ∧ i = 0 then c.val (actual D.pen.gc X) else 0 := by
  rw [MJ.readJet, Comp.map]
  refine head_read hs (every_val hg.toMJEvery c) (u := fun X => c.val (actual D.pen.gc X)) ?_ X
  intro Y α
  have h := congrArg (fun a => c.val a.toMJ) (hg.head Y α)
  change c.val (((D.jet g).map (send s)).map _) = _ at h
  rw [Comp.map, Comp.map] at h
  exact h

end

/-! ## Field receipts imply funding of the station

Here is where the differentiated metric inputs for the source
price rule are justified. In an actual field cell one has an
ordinary receipt. If it's a top cell in the funding range we require
even a pre-rate receipt (in practice this is just estimated for
the stub). To pass to the slate jet, one would like to differentiate
the (dressed) cell field; wavefront bounds apply to this. What about
the derivative insertions, which can alter that evaluation?

For any insertion, lower receipts (even crude prices) suffice to
pay for the ticket, including the higher pre rate. In fact the
ticket is automatically mixed if any such input is nonzero, since
the degree has increased without adding any marks. This lets us
use `Drive.Cargo.wears`.
-/

namespace Budget

open Place

/-- All required marked prices of a field cell. -/
def Salary (B : Budget s b) (pre : Prop) (d : Deg) (m : Ink b.Wave) (i : Beat) (f : MF) :=
  ∀ S, B.Marks m S → B.P.Receipt s (B.ticket d S) pre (B.target d m S i) f

variable [PacketTheory] {pre : Prop} {f u : MF}

theorem salary_zero : B.Salary pre d m i 0 :=
  fun _ _ => .zero

theorem Salary.add (h : B.Salary pre d m i f) (h' : B.Salary pre d m i u) :
    B.Salary pre d m i (f+u) :=
  fun _ hm => (h _ hm).add (h' _ hm)

/-- Field prices through size `k`, at pre-inversion rate at the top. -/
structure Payroll (B : Budget s b) (D : Drive s b) (w : ℝ) (e : ℤˣ) (k : ℕ)
    (g : Shelf Empty b MF) : Prop extends Fund D w B where
  plate (d : Deg) : Plate s D.row w e d (g d)
  base : g 0 = D.constant e (0 : Deg)
  salary {d : Deg} : d ∈ range s k → d ≠ 0 → ∀ m i, B.Salary (d.size = k) d m i (g d m i)

namespace Payroll

variable {g : Shelf Empty b MF} (pay : B.Payroll D w e k g)
include pay

variable [PrismTheory] [ArcTheory]

theorem coarse (hd : d ∈ range s k) (marks : B.Marks m S) (i) :
    Price (B.target d m S i - 2 * fee s) (g d m i) := by
  by_cases z : d = 0
  · subst d
    rw [pay.base, D.constant_def]
    split
    · rename_i h
      obtain ⟨-, rfl, rfl⟩ := h
      refine pay.valid.toValid.laws.gc.price.mono ?_
      rw [target_eq, Wage.sum_zero, marks_zero marks, beat_zero, MI.size_zero, Finset.card_empty]
      eprice [s.weight_pos]
    · exact .zero
  · exact (pay.salary hd z m i S marks).coarse B.ready

variable [CargoTheory]

theorem wears (hd : d ∈ range s k) (marks : B.Marks m S)
    {p} (hp : ¬ (B.ticket d S).Pure → p ≤ B.target d m S i + 373 * fee s) :
    D.Wears g d m i p := by
  apply pay.valid.cargo.wears pay.plate d m i p (le_trans hd (min_le_right ..)) pay.pays
  rintro d l rfl tick j
  by_cases z : g d m j = 0
  · rw [z]; exact .zero
  have pos : 1 ≤ l.size := by
    rcases tick with ⟨_, _, rfl|⟨_, _, rfl⟩⟩ <;> simp
  have lt : d.size < (d + l).size := by rw [MI.size_add]; omega
  specialize hp ((marks.card.trans ((pay.plate d).stock m j z).count.card_le).trans_lt lt).ne
  refine (pay.coarse (lt.le.trans hd) marks j).mono ?_
  have wage : B.wage.sum s (d + l) m = B.wage.sum s d m + B.wage.sum s l 0 := by
    rw [← Wage.sum_add, add_zero]
  have eq : B.target (d + l) m S i =
      B.target d m S j + B.wage.sum s l 0 - (l.size * (400 * fee s)) + beat s i - beat s j := by
    rw [target_eq, target_eq, wage, MI.size_add, Nat.cast_add]
    ring
  rw [eq] at hp
  have size := mul_le_mul_of_nonneg_right (Nat.one_le_cast (α := ℝ) |>.mpr pos)
    (show 0 ≤ 400 * fee s by eprice [s.weight_pos])
  eprice [s.weight_pos, size, hp, beat_hi (s := s) i, beat_lo (s := s) j]

theorem err (hd : d ∈ range s k) (marks : B.Marks m S)
    {p} (hp : ¬ (B.ticket d S).Pure → p ≤ B.target d m S i + 373 * fee s) (Z) :
    defect (sticker s (-D.damp (lens s d) m i) Z) p
      ((D.jet g).readJet d m i Z) (actual (D.dress (lens s d) m i (g d m i)) Z) := by
  have w := pay.wears hd marks hp
  refine ⟨fun j l => ?_, fun k j l => ((w.dg k).apply Z).entry j l,
    fun k r j l => ((w.ddg k r).apply Z).entry j l⟩
  change Price p (g d m i Z j l -
    D.undress (lens s d) m i (D.dress (lens s d) m i (g d m i)) Z j l)
  rw [undress_dress, sub_self]
  exact .zero

omit [PacketTheory] [PrismTheory] [ArcTheory] in
theorem manifest : D.Manifest w e g :=
  pay.valid.cargo.manifest pay.plate pay.base

omit [PacketTheory] [PrismTheory] [ArcTheory] in
theorem canvas (hd : d.size ≤ s.shelves) (c : Comp) :
    Canvas s D.row w e d (fun m i Y => c.val ((D.jet g).readJet d m i Y)) := by
  simp only [MJ.readJet, Comp.map]
  exact every_val pay.manifest.paint.toMJEvery c d hd

variable [BarkTheory] [ProfileTheory] [ElemTheory] [PlaneTheory]
  [TransferTheory] [FilterTheory] [Cal.City K] [Cal.Laws K K] [Cal.Laws K KC]

variable [RecipeTheory]

open Classical in
theorem jet (hd : d ∈ range s k) (m i) (t : Seat) (ht : t.Used s B.P.y) (c : Comp) :
    B.Fair t k (EntryFee (s := s) c) d m i
      (fun Y => c.val ((B.frame t Y).pull ((D.jet g).readJet d m i Y))) := by
  by_cases z : d = 0
  · subst d
    have eq Y := pull_if _ (head_jet B.stage pay.manifest m i Y) (B.frame t Y) c
    simp only [eq]
    by_cases h : m = 0 ∧ i = 0
    · simp only [ite_eq_left h]
      obtain ⟨rfl, rfl⟩ := h
      exact fair_rest.mpr fun _ hx =>
        slow_jet B.stage pay.valid.pilot.timber (B.ready.laws t) hx c
    simp only [ite_eq_right h]
    exact fair_zero

  have cap : d.size ≤ s.shelves := le_trans hd (min_le_right ..)
  by_cases live : Live s b m i
  · apply (fair_pos z).mpr
    intro X hx S marks
    have a := cheap_damp pay.valid.toValid live (lens s d)
    refine ((pay.salary hd z m i S marks).modulate B.stage B.fit.y a).with_error
      B.stage B.fit (dress_uniform B.stage a ((pay.plate d).uniform m i))
      (B.ready.laws t) ht hx (sticker_slow B.stage B.fit.y a.neg t X)
      ?_ (fun _ => pay.err hd marks) c
    exact fun c => B.screen pay.valid.book ((pay.canvas cap c).cane m i) (fun _ => live) t hx
  · have zero Y c := congrFun
      (of_not_not (mt (live_of_canvas pay.valid.row.width cap (pay.canvas cap c)) live)) Y
    have eq Y : c.val ((B.frame t Y).pull ((D.jet g).readJet d m i Y)) = 0 :=
      pull_if False (v' := (D.jet g).readJet d m i Y) (zero Y) _ c
    simp only [eq]
    exact fair_zero

theorem funded : B.Funded k (D.slate g) where
  stamp := pay.manifest.toStamped
  metric := pay.manifest.metric
  purchase {d} hd m i := by
    have unit_fair (t : Seat) (v : X4 → KC)
        (h : ∀ X ∈ center, (B.window X).Slow 0 (v ∘ B.atSeat t)) :
        B.Fair t k 0 d m i (Pod.unit b v d m i) := by
      unfold Pod.unit
      split
      · rename_i r
        obtain ⟨rfl, rfl, rfl⟩ := r
        rw [fair_rest, neg_zero]
        exact h
      · exact fair_zero

    have g := pay.valid.pilot.timber
    exact
      ⟨fun t _ => unit_fair t _ fun _ => slow_di B.stage g (B.ready.laws t),
       fun t _ => unit_fair t _ fun _ hx => slow_mu B.stage g B.fit hx t,
       fun t _ => unit_fair t _ fun _ _ => .const pay.valid.toValid.laws.lam.ofK,
       pay.jet hd m i⟩

end Payroll
end Budget

/-! ## Seed fields

Exterior inputs, active side reset, and script insertion do not
require the wavefront argument. They have no marks and initially
we have a large margin on their price.
-/

namespace Budget

/-- Sufficient price for a seed field. -/
def Seed (B : Budget s b) (d : Deg) (m : Ink b.Wave) (i : Beat) (f : MF) :=
  (m ≠ 0 → f = 0) ∧ Price (B.target d m ∅ i + 378 * fee s) f

variable {f g : MF}

theorem Seed.zero : B.Seed d m i 0 := ⟨fun _ => rfl, .zero⟩

theorem Seed.add (h : B.Seed d m i f) (k : B.Seed d m i g) :
    B.Seed d m i (f + g) :=
  ⟨fun m => by rw [h.1 m, k.1 m, zero_add], h.2.add k.2⟩

theorem seeded {t : Token} (h : Price (B.wage.token s t + 0 - fee s) f) :
    B.Seed (Degree.ofToken t) 0 i f := by
  refine ⟨fun n => (n rfl).elim, h.mono ?_⟩
  rw [target_token]
  eprice [s.weight_pos, beat_hi (s := s) i]

end Budget

open Budget

namespace Fund

variable (fund : Fund D w B)
include fund

theorem seed_exterior : B.Seed d m i (D.exterior e d m i) := by
  rw [Drive.exterior]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact seeded (((fund.pays.thru.apply e).apply i).mono (sub_le_self _ (fee_nonneg s)))
  · exact Seed.zero

theorem seed_through (hd : d ≠ 0) : B.Seed d m i (D.through e d m i) := by
  simp only [Drive.through, Pi.add_apply, Drive.constant_def, hd, false_and, ite_false, zero_add]
  refine Seed.add ?_ fund.seed_exterior
  rw [Drive.active_def]
  split
  · rename_i h
    obtain ⟨-, rfl, rfl, -⟩ := h
    exact seeded fun X => (fund.pays.reset X trivial).mono (sub_le_self _ (fee_nonneg s))
  · exact Seed.zero

theorem seed_stub (hd : d ≠ 0) : B.Seed d m i (D.stub e d m i) := by
  rw [Drive.stub, Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg]
  have ext : B.Seed d m i (D.exterior e d m i) := fund.seed_exterior
  refine (fund.seed_through hd).add ⟨fun ne => ?_, fun X => ?_⟩
  · funext X; rw [Pi.neg_apply, ext.1 ne]; simp
  · rw [Pi.neg_apply, ← zero_add (B.target d m ∅ i + 378 * fee s)]
    exact ((Price.smoothTransition _).smul (ext.2.apply X)).neg

variable [PacketTheory] [BarkTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [Cal.Laws K K] [Cal.Laws K KC] {pre : Prop}

theorem seed {f : MF} (t : Tine s b m i f) (h : B.Seed d m i f) (hd : d ≠ 0) :
    B.Salary pre d m i f := by
  by_cases z : m = 0
  · subst m
    intro S marks
    rw [marks_zero marks]
    exact .easy B.ready (B.seen fund.valid.book t) (B.mixed_empty hd) h.2
  rw [h.1 z]
  exact salary_zero

theorem through [CargoTheory] : B.Payroll D w e k (D.through e) where
  toFund := fund
  plate := fund.valid.through e
  base := D.through_zero _
  salary hd nz m i := fund.seed
    (tine_of_plate (fund.valid.through e _) fund.valid (le_trans hd (min_le_right ..)) m i)
    (fund.seed_through nz) nz

theorem stitch [PrismTheory] : B.Salary pre d m i (D.stitch e d m i) := by
  rw [Drive.stitch]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    have row := fund.valid.row
    have th : Prism.Thread s i (D.row.needle i) :=
      ⟨row.high i, fun nz => tick_of_width row.width (row.needle i nz)⟩
    have l := fund.valid.toValid.laws
    exact fund.seed ((l.stitch th).tine e)
      (seeded (l.price_needle e th (fund.pays.needle.apply i))) (MI.basis_ne_zero _)
  · exact salary_zero

end Fund

/-! ## Carrying the payroll through the cold recursion -/
section

variable [PacketTheory]

omit [Request] [Design] [Forecast] in
theorem Window.Wallet.sub {W : Window} {T : Ticket} {pre : Prop} {a : ℝ} {f g : X4 → KC}
    (h : W.Wallet T pre a f) (k : W.Wallet T pre a g) : W.Wallet T pre a (f - g) := by
  have one : W.Slow 0 (-1) := .const Price.one.neg
  rw [sub_eq_add_neg]
  exact h.add (by simpa using one.wallet k)

theorem Place.Bill.sub {A : Type} {P : Place A} {T : Ticket} {pre : Prop} {a : ℝ} {f g : MF}
    (h : P.Bill s T pre a f) (k : P.Bill s T pre a g) : P.Bill s T pre a (f - g) := by
  intro t ht
  have eq : P.seeDen s t (f - g) = P.seeDen s t f - P.seeDen s t g := by
    funext X
    rw [seeDen, Pi.sub_apply, mul_sub, sub_mul]
    rfl
  rw [eq]
  exact fun X hx i j => (h t ht X hx i j).sub (k t ht X hx i j)

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]
  [Cal.City K] [IntegrationTheory] [GenericTheory] [EE.Theory]
  [ProfileTheory] [ElemTheory] [PlaneTheory] [BarkTheory]
  [RecipeTheory] [PrismTheory] [CargoTheory]

theorem Budget.Payroll.den {g} (pay : B.Payroll D w e d.size g)
    (hd : d.size ≤ s.shelves) (nd : d ≠ 0) (marks : B.Marks m S) (i) :
    B.P.Bill s (B.ticket d S) True (B.target d m S i) (D.den g d m i) := by
  rw [← show (d.size = d.size) = True from eq_true rfl]
  exact pay.funded.den (le_min le_rfl hd) nd marks i

theorem Budget.Payroll.source (pay : B.Payroll D w e d.size (D.kiln.prior d e))
    (hd : d.size ≤ s.shelves) (nd : d ≠ 0) (marks : B.Marks m S) (i) :
    B.P.Bill s (B.ticket d S) True (B.target d m S i) (D.kiln.source e d m i) := by
  rw [Engine.source, Engine.defect, Pi.add_apply, Pi.add_apply]
  change B.P.Bill _ _ _ _ (_ + 0)
  rw [add_zero]
  exact (pay.den hd nd marks i).sub (pay.toFund.through.den hd nd marks i)

variable [BookTheory] [LongTheory] [ModeTheory] [ColdTheory]

theorem Budget.Payroll.fill (pay : B.Payroll D w e d.size (D.kiln.prior d e))
    (hd : d.size ≤ s.shelves) (nd : d ≠ 0) (m i) :
    B.Salary False d m i (D.kiln.fill (D.kiln.prior d) e d m i) := by
  have step := (vault pay.valid).barrel d hd
  rw [Engine.fill, step.dry e (Degree.dry_empty d)]
  apply Salary.add
  · intro S marks
    have r := pay.salary (le_min le_rfl hd) nd m i S marks
    rw [eq_self, Engine.prior_top] at r
    exact r.weaken B.stage B.fit
  refine Salary.add ?_ pay.toFund.stitch
  intro S marks
  have ent := step.entry e m i
  exact Budget.receipt e pay.valid.toValid (lens_valid s d)
    (pay.toFund.goal marks ent) ent (pay.source hd nd marks i)

namespace Fund

variable (fund : Fund D w B)
include fund

theorem payroll (k : ℕ) (hk : k ≤ s.shelves) (e) :
    B.Payroll D w e (k+1) (D.kiln.run k e) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have c := (vault fund.valid).cut k hk
    refine ⟨fund, c.fine e, c.base e, fun {d} hd nd m i => ?_⟩
    have cap : d.size ≤ s.shelves := le_trans hd (min_le_right ..)
    by_cases h : k < d.size
    · exact fund.seed (tine_of_plate (c.fine e d) fund.valid cap m i)
        (by rw [Engine.run_above _ _ h]; exact fund.seed_stub nd) nd
    have le : d.size ≤ k := le_of_not_gt h
    rw [eq_false (Nat.lt_succ_of_le le).ne, Engine.run_stable _ _ le,
      Engine.run_top _ _ nd]
    have ne : d.size ≠ 0 := by simpa
    have lt := (Nat.pred_lt ne).trans_le le
    have pay := ih (d.size - 1) lt (lt.le.trans hk)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ne)] at pay
    exact Budget.Payroll.fill pay cap nd m i

theorem prior (hd : d.size ≤ s.shelves) (nd : d ≠ 0) (e) :
    B.Payroll D w e d.size (D.kiln.prior d e) := by
  have ne : d.size ≠ 0 := by simpa
  have pay := fund.payroll (d.size - 1) ((Nat.sub_le _ _).trans hd) e
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ne)] at pay
  exact pay

theorem sec (hd : d.size ≤ s.shelves) (marks : B.Marks m S) (i) :
    Price (B.target d m S i - 3 * fee s) (D.kiln.wardSlot d m i) := by
  let e := reader s b m i
  have step := (vault fund.valid).barrel d hd
  by_cases z : d = 0
  · suffices h : (D.kiln.casted e d m i).2 = 0 by
      rw [Engine.wardSlot, h]; exact .zero
    by_contra nz
    have zero := (step.residual e m i nz).count.card_le
    have soft : SoftInk b m := by
      have : m = 0 := by simpa [z] using zero
      simp [SoftInk, this, b.charge_zero]
    exact ((step.exit e m i).sec nz).2.1 soft

  have ent := step.entry e m i
  exact Budget.price_sec e fund.valid.toValid (lens_valid s d)
    (fund.goal marks ent) ent ((fund.prior hd z e).source hd z marks i)

end Fund
end

/-! ## Terminal calculations -/

theorem wing_price {x : K} (h : wing s e x ≠ 0) : Price (-s.pitchR) x := by
  obtain ⟨lo, hi⟩ := Recovery.wing_bounds h
  have p : Price (-s.pitchR) (2 * mon (-s.pitchR)) := by ezprice []
  refine p.of_abs_le (le_trans ?_ (le_abs_self _))
  have g := (mon_pos _).trans lo
  have abs : |(e : ℤ) * x| = |x| := by
    rcases Int.units_eq_one_or e with rfl|rfl <;> simp
  rw [← abs, abs_of_pos g]; exact hi.le

/-- Final cost of taking the dt-current moment. -/
theorem price_moment [IntegrationTheory] [GenericTheory]
    {v : Place.Current} {p : ℝ} (hs : s.Valid) (hl : Lifts v) (hp : Price p v) :
    Price (p - fee s) (Drive.moment s i (fun X => wing s e (X 2) • v X)) := by
  have ct : Price (-fee s / 2) (s.α * s.ct) :=
    ((Seat.alpha_price s).price.mul hs.frame.drift.ct_price).mono (by eprice [s.weight_pos])
  have τ : Price (-fee s / 2) s.τ :=
    hs.frame.drift.τ_price.mono (by eprice [s.weight_pos])
  refine (price_pave (p := 0 + (-fee s / 2 + (0 + p))) (r := -s.pitchR) ?_ ?_ ?_).mono ?_
  · have t : Lifts s.frame.t := ((LiftsOn.const _).mul (LiftsOn.id.apply 0)).add
      ((LiftsOn.const _).mul (LiftsOn.id.apply 3))
    have u := (((LiftsOn.id.apply 2).post (Recovery.lifts_wing s e)).smul hl)
    exact ((LiftsOn.const _).mul t).phase.mul (((LiftsOn.const _).smul (u.apply 0)).add
      ((LiftsOn.const _).smul (u.apply 3)))
  · intro X
    have q := (Recovery.price_wing s e (X 2)).smul (hp.apply X)
    exact (Price.phase _).mul ((ct.smul (q.apply 0)).add (τ.smul (q.apply 3)))
  · intro X nz
    apply wing_price (e := e)
    intro z
    exact nz (by simp [z])
  · eprice [s.weight_pos]

/-- The turned jet is symmetric from the construction (through all
degrees). -/
theorem turn_symm {g : Shelf Empty b MF} (h : ∀ d : Deg, Plate s D.row w e d (g d))
    (l : b.Wave → K) :
    let v := turnWire s (D.slate g) l
    EE.IsSymmJet v.g v.dg v.ddg := by
  have eq i j : cord g j i = cord g i j := by
    funext d m k X
    exact ((h d).sym m k X).apply i j
  let f := send s ∘ (roll (σ := Empty) l)
  refine ⟨Matrix.ext fun i j => congrArg f (eq i j),
    fun k => Matrix.ext fun i j => congrArg (f ∘ D.D k) (eq i j),
    fun k r => Matrix.ext fun i j => congrArg (f ∘ D.DD k r) (eq i j),
    fun k r => Matrix.ext fun i j => ?_⟩
  change f (D.DD k r (cord g i j)) = f (D.DD r k (cord g i j))
  rw [Drive.DD, Drive.DD, add_comm]

namespace Budget

/-- Target forgetting the beat bonus. -/
abbrev aim (B : Budget s b) (d : Deg) (m : Ink b.Wave) (S) :=
  B.award.pot d.size S (B.salary d m)

/-- Final reading price, allowing a one-time general loss. -/
abbrev due (B : Budget s b) (d : Deg) (m : Ink b.Wave) (S) :=
  B.aim d m S - 100 * fee s

theorem aim_le : B.aim d m S ≤ B.target d m S i :=
  le_add_of_nonneg_right (beat_lo i)

theorem due_le : B.due d m S ≤ B.target d m S i - 100 * fee s :=
  sub_le_sub aim_le le_rfl

end Budget

theorem Fund.aim_leaf (fund : Fund D w B) {a : Atom b} (marks : B.Marks {a} S) (i) :
    Price (B.aim (toll b a) {a} S - fee s) (D.row.strike a i) := by
  refine (fund.price_leaf a i).mono ?_
  refine le_trans (sub_le_sub (aim_le (i := i)) le_rfl) ?_
  rcases marks.singleton_cases with rfl|⟨rfl, -⟩
  · rw [target_leaf]
    rarith [fee_nonneg s]
  · rw [target_mark]
    rarith [fee_nonneg s, fund.small]

theorem Budget.split (d) {a : Atom b} (marks : B.Marks (m + {a}) S) :
    ∃ S₁ S₂, B.Marks m S₁ ∧ B.Marks {a} S₂ ∧
      B.aim (d + toll b a) (m + {a}) S =
        B.aim d m S₁ + B.aim (toll b a) {a} S₂ := by
  classical
  obtain ⟨_, _, h, k, disj, rfl⟩ := marks.split
  refine ⟨_,_, h, k, ?_⟩
  unfold aim salary
  rw [MI.size_add, Wage.sum_add]
  exact Award.pot_merge _ disj

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]
  [Cal.City K] [IntegrationTheory] [GenericTheory] [EE.Theory] [PacketTheory]
  [ProfileTheory] [ElemTheory] [PlaneTheory] [BarkTheory]
  [RecipeTheory] [PrismTheory] [CargoTheory] [BookTheory]
  [LongTheory] [ModeTheory] [ColdTheory]

namespace Fund
variable (fund : Fund D w B) (hd : d.size ≤ s.shelves) (marks : B.Marks m S)
include fund hd marks

theorem pay (a : Atom b) :
    Price (B.due d m S) (D.pay D.kiln.wardSlot a d m i) := by
  by_cases z : D.pay D.kiln.wardSlot a d m i = 0
  · rw [z]; exact .zero
  obtain ⟨d, m, _, rfl, rfl, clear, tone, _⟩ := D.pay_level z
  obtain ⟨U, V, h, k, eq⟩ := Budget.split d marks
  have hd' : d.size ≤ s.shelves := (MI.size_mono le_self_add).trans hd
  rw [D.pay_add, ite_eq_left ⟨clear, tone⟩]
  refine (price_integralZ_finite (q := B.aim (d + toll b a) (m + {a}) S - 4 * fee s)
    s.price_beats_mass ?_ ?_).mono ?_
  · have sec := ((vault fund.valid).barrel d hd').lifts_sec
    exact (((LiftsOn.const a).pair LiftsOn.id).post fund.valid.row.lifts_strike).mul
      (((LiftsOn.const m).pair ((LiftsOn.const i).sub LiftsOn.id)).post sec)
  · intro j _
    refine ((fund.aim_leaf k j).mul (fund.sec hd' h (i - j))).mono ?_
    rw [eq]
    rarith [show B.aim d m U ≤ _ from aim_le (i := i-j)]
  · unfold due; eprice [s.weight_pos]

theorem jump (i) :
    Price (B.due d m S) (D.jump (D.kiln.run s.shelves) d m i) := by
  rw [Drive.jump]
  split
  · have p e := fund.payroll s.shelves le_rfl e
    have t e := tine_of_plate ((p e).plate d) fund.valid hd m i
    have h e := (p e).coarse (le_min (Nat.le_succ_of_le hd) hd) marks i
    refine (fund.valid.toValid.laws.price_mark
      ((t _).sub (fund.valid.book.bark fund.valid.stage) (t _))
      (fun X _ => ((h _).sub (h _)).apply X)).mono ?_
    exact (due_le (i := i)).trans (by eprice [s.weight_pos])
  · exact .zero

variable {l : b.Wave → K}

theorem theta (nd : d ≠ 0) (e i) (hl : Rot s b l) :
    Price (B.target d m S i - 14 * fee s)
      (D.kiln.current (D.kiln.run s.shelves) l e d m i) := by
  have p := fund.payroll s.shelves le_rfl e
  rw [Engine.current, Pi.add_apply, Pi.add_apply]
  change Price _ (_ + 0)
  rw [add_zero]
  exact p.funded.cur hl (fund.valid.turn p.manifest hl)
    (turn_symm p.plate l) (le_min (Nat.le_succ_of_le hd) hd) nd marks i

theorem ww (nd : d ≠ 0) (hl : Rot s b l) :
    Price (B.due d m S) (Drive.ww s (D.kiln.current (D.kiln.run s.shelves) l) d m i) := by
  rw [Drive.ww]
  split
  · apply Price.sum
    intro e _
    have hv := ((vault fund.valid).barrel d hd).theta l e hl
    refine (price_moment B.stage ?_ (fund.theta hd marks nd e i hl)).mono ?_
    · exact (hv.uniform m i).lifts
    · exact (due_le (i := i)).trans (by rarith [fee_nonneg s])
  · exact .zero

theorem read (nd : d ≠ 0) (i) {x : Pod.Path b} (hx : x.Allowed s) :
    Price (B.due d m S) ((D.brew D.row).read d m i x) := by
  cases x with
  | jump k => exact (fund.jump hd marks i).apply k
  | pay k => exact fund.pay hd marks k
  | ww l => exact fund.ww hd marks nd hx

end Fund

/-- The long-word estimate. -/
theorem long {π : Prism s b} {r : Pod.Row b} (hv : π.Valid) (hint : b.TannerWF s)
    (hr : r.Valid s w) : Long π r := by
  intro W pays sharp gain scale d m i x hd hx S hS
  by_cases z : (π.brew r).read d m i x = 0
  · rw [z]; exact .zero
  have fruit := ((hv.sound hr).harvest hd).support m i x hx z
  obtain ⟨B, fund, rfl, rfl, S', h, sub, marks⟩ :=
    budget (D := ⟨π, r⟩) ⟨hv, hr⟩ hint pays sharp scale hS
  refine (fund.read hd marks fruit.ne i hx).mono ?_
  have card : S.val ≤ m := Multiset.le_iff_subset S.nodup |>.mpr fun a => hS.1 a
  rw [mul_comm (overhead s)]
  exact Marking.cash B.P B.note d.size S S' _
    (fund.small.trans (by rarith [fee_nonneg s])) h sub
    ((Multiset.card_le_card card).trans fruit.count.card_le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim
