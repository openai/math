module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAveragePanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageRawProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.OAverageRotate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.Matches
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Calculus

/-!
# Further solver properties: evaluation and symmetry

Final proofs of `O.Average.Solver` and `O.Average.Sync`, and
of `Rotate.OpticsTheory`.

## Evaluation (series to passage)

* Compare actual fields to series (`Stamp`), based on
  `Series.Matches` with pointwise prices. Keep track of a small fee
  that adds under multiplication and increases with differentiation.
  This lets us thread the comparison through differential polynomials
  and means.
* The evaluated witness data for the passage is clipped in homotopy
  time. Its comparison to the series is unaffected thanks to tail
  vanishing.
* Hence the evaluated witness and evaluated turn satisfy all the raw
  estimates on a passage (`Claim`), as the identities being estimated
  are exact formally up through the degree in question.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

noncomputable section

section
namespace Avg.Proof
open scoped RealArith

open Set ZoomCalc
open Raw (PriceOn Above)

attribute [local irreducible] difZ

variable [Zoom] {σ : Type} [Finite σ]

structure Plan where
  m : ℕ
  w : ℝ
  r : ℝ
  c : ℝ
  pos : 0 ≤ w
  room : 100 * w ≤ r
  slope : 0 ≤ c

def Plan.reserve (P : Plan) : ℝ := P.r + 1000 * P.w
def Plan.prec (P : Plan) : ℝ := P.c * (P.m + 1)

omit [Zoom] in
theorem Plan.bulk (P : Plan) : 0 ≤ P.reserve := by
  unfold reserve
  rarith [P.pos, P.room]

def point {X : Type} (F : Series σ (X → KC)) (x : X) : Series σ KC :=
  F.map (· x)

/-- Comparing actual fields and formal series. `fee` is an allowed loss
on all prices in `Matches`. -/
structure Stamp {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
    (P : Plan) (S : Set X) (fee : ℝ) (F : Series σ (X → KC)) (f : X → KC) : Prop where
  series (n) : n.size ≤ P.m → Well P.w S (F n)
  actual : Well P.w S f
  matchesAt : ∀ x ∈ S, Series.Matches P.m P.c P.reserve fee (point F x) (f x)

variable {P : Plan} {p q : ℝ}

namespace Stamp

section

variable {X : Type} {F G : Series σ (X → KC)} {f g : X → KC}

theorem point_eval (x) (m) : (point F x).eval m = F.eval m x :=
  (Finset.sum_apply ..).symm

variable {R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R] {S : Set X}

theorem head (h : Stamp P S p F f) : PriceOn S (-p) (F 0) :=
  fun x hx => (h.matchesAt x hx).head

theorem tail (h : Stamp P S p F f) {n} (he : n ≠ 0) (hn : n.size ≤ P.m) :
    PriceOn S (P.c * n.size + P.reserve - p) (F n) :=
  fun x hx => (h.matchesAt x hx).tail he hn

theorem err (h : Stamp P S p F f) :
    PriceOn S (P.prec + P.reserve - p) (F.eval P.m - f) := by
  intro x hx
  rw [Pi.sub_apply, ← point_eval]
  exact (h.matchesAt x hx).err

theorem make (w : ∀ n, n.size ≤ P.m → Well P.w S (F n)) (a : Well P.w S f)
    (h : PriceOn S (-p) (F 0))
    (t : ∀ n, n ≠ 0 → n.size ≤ P.m → PriceOn S (P.c * n.size + P.reserve - p) (F n))
    (e : PriceOn S (P.prec + P.reserve - p) (F.eval P.m - f)) :
    Stamp P S p F f :=
  ⟨w, a, fun x hx =>
    ⟨h x hx, fun he hn => t _ he hn x hx, by rw [point_eval]; exact e x hx⟩⟩

theorem well_eval (h : Stamp P S p F f) : Well P.w S (F.eval P.m) :=
  Well.sum fun _ hn => h.series _ (MI.mem_cap.mp hn)

theorem mono (h : Stamp P S p F f) (l : p ≤ q) : Stamp P S q F f :=
  ⟨h.series, h.actual, fun x hx => (h.matchesAt x hx).mono l⟩

theorem congr (h : Stamp P S p F f) (hw : Wide P.w S)
    (e : ∀ n, n.size ≤ P.m → EqOn (F n) (G n) S) :
    Stamp P S p G f :=
  ⟨fun n hn => (h.series n hn).congr hw (e n hn), h.actual,
    fun x hx => (h.matchesAt x hx).congr fun _ hn => (e _ hn hx).symm⟩

theorem zero : Stamp (σ := σ) P S p 0 0 :=
  ⟨fun _ _ => .zero, .zero, fun _ _ => Series.Matches.zero⟩

theorem add (h : Stamp P S p F f) (k : Stamp P S p G g) : Stamp P S p (F + G) (f + g) :=
  ⟨fun n hn => (h.series n hn).add (k.series n hn), h.actual.add k.actual,
    fun x hx => (h.matchesAt x hx).add (k.matchesAt x hx)⟩

theorem sub (h : Stamp P S p F f) (k : Stamp P S p G g) : Stamp P S p (F - G) (f - g) :=
  ⟨fun n hn => (h.series n hn).sub (k.series n hn), h.actual.sub k.actual,
    fun x hx => (h.matchesAt x hx).sub (k.matchesAt x hx)⟩

theorem const (w : Well P.w S f) (h : PriceOn S (-p) f) :
    Stamp (σ := σ) P S p (Series.C f) f := by
  classical
  refine ⟨fun n _ => ?_, w, fun x hx => ?_⟩
  · rw [Series.C_apply]
    split
    · exact w
    · exact .zero
  · have e : point (Series.C f) x = (Series.C (f x) : Series σ KC) := by
      ext n : 1
      rw [point, Series.map_apply, Series.C_apply, Series.C_apply]
      split <;> rfl
    rw [e]
    exact .const (h x hx)

theorem one : Stamp (σ := σ) P S 0 1 1 := by
  rw [← map_one (Series.C (σ := σ))]
  exact .const .one (fun _ _ => by rw [neg_zero]; exact Price.one)

theorem mul (h : Stamp P S p F f) (k : Stamp P S q G g) :
    Stamp P S (p + q) (F * G) (f * g) where
  series n hn := by
    rw [Series.mul_apply]
    exact Well.sum fun _ he =>
      (h.series _ ((MI.size_mono (MI.fst_le he)).trans hn)).mul
        (k.series _ ((MI.size_mono (MI.snd_le he)).trans hn))
  actual := h.actual.mul k.actual
  matchesAt x hx := by
    have e : point (F * G) x = point F x * point G x := by
      ext n : 1
      rw [point, Series.map_apply, Series.mul_apply, Series.mul_apply, Finset.sum_apply]
      rfl
    rw [e]
    exact (h.matchesAt x hx).mul (k.matchesAt x hx) P.slope P.bulk

theorem smul (h : Stamp P S p F f) {c : KC} (hc : Price 0 c) :
    Stamp P S p (c • F) (c • f) := by
  have e : c • F = Series.C (fun _ => c) * F := by
    ext n : 1
    rw [Series.C_mul_apply, Series.smul_apply]
    rfl
  rw [e]
  exact ((const (p := 0) (.const c) (fun _ _ => by rw [neg_zero]; exact hc)).mul h).mono
    (zero_add p).le

theorem sum {ι : Type} {s : Finset ι} {F : ι → Series σ (X → KC)} {f : ι → X → KC}
    (h : ∀ j ∈ s, Stamp P S p (F j) (f j)) :
    Stamp P S p (∑ j ∈ s, F j) (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

section

variable {i : Type} {Ω : Port}

theorem inert {F : Series σ OH} {f} (h : Stamp P Ω p F f) :
    Stamp P (over Ω) p (F.map inert) (inert f : OP i) :=
  ⟨fun n hn => (h.series n hn).inert, h.actual.inert, fun x hx => h.matchesAt x.2 hx⟩

variable [IntegrationTheory] [GenericTheory] [Finite i]
variable {F : Series σ (OP i)} {f : OP i}

theorem mean (h : Stamp P (over Ω) p F f) (hw : Wide P.w Ω) :
    Stamp P Ω p (meanS F) (Clock.mean f) := by
  refine make (fun n hn => (h.series n hn).mean hw) (h.actual.mean hw)
    (pay_mean (h.series 0 (by simp)).lifts h.head)
    (fun n he hn => pay_mean (h.series n hn).lifts (h.tail he hn)) ?_
  have t := pay_mean (h.well_eval.sub h.actual).lifts h.err
  rw [Clock.mean_sub, Series.eval, Clock.mean_sum] at t
  exact t

theorem osc (h : Stamp P (over Ω) p F f) (hw : Wide P.w Ω) :
    Stamp P (over Ω) p (oscS F) (Clock.osc f) :=
  h.sub (h.mean hw).inert

end

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem dir {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup R] [Module ℝ R] [Reps X R] [RepsCart X R]
    {S : Set X} {F : Series σ (X → KC)} {f}
    (h : Stamp P S p F f) (hw : Wide P.w S) {v} (hv : Price 0 v) :
    Stamp P S (p + P.w) (F.map (dir v)) (dir v f) := by
  refine make (fun n hn => (h.series n hn).dir hw v) (h.actual.dir hw v)
    (((h.series 0 (by simp)).deep.price_dir hw h.head hv).mono (by rarith))
    (fun n he hn => ((h.series n hn).deep.price_dir hw (h.tail he hn) hv).mono (by rarith)) ?_
  refine (((h.well_eval.sub h.actual).deep.price_dir hw h.err hv).mono (by rarith)).congr ?_
  exact (h.well_eval.deep.dir_sub h.actual.deep v).trans
    (eq_sub (Deep.dir_sum (fun _ hn => (h.series _ (MI.mem_cap.mp hn)).deep) v)
      (fun _ _ => rfl))

variable {i : Type} [Finite i] {Ω : Port}

theorem trace {M} {F : Series σ OH} {f} (h : Stamp P Ω p F f)
    (hw : Wide P.w Ω)
    (k : ∀ j l, Stamp (σ := σ) P Ω P.w (Series.C (M j l)) (M j l)) :
    Stamp P Ω (p + 3 * P.w) (F.map (trace M)) (trace M f) := by
  rw [traceS_dir, trace_dir]
  refine (sum fun j _ => sum fun l _ => ?_).smul eighth
  exact ((k j l).mul ((h.dir hw (price_ep l)).dir hw (price_ep j))).mono (by rarith)

theorem br {F G : Series σ (OP i)} {f g}
    (h : Stamp P (over Ω) p F f) (k : Stamp P (over Ω) q G g) (hw : Wide P.w Ω) :
    Stamp P (over Ω) (p + q + 2 * P.w) (brS F G) (br f g) := by
  have x (j) : dx j = (Avg.dir (0, ex j) : OP i → OP i) := funext (dx_dir j)
  have m (j) : dp j = (Avg.dir (0, ep j) : OP i → OP i) := funext (dp_dir j)
  simp only [brS_eq_sum, br_dir, x, m]
  rw [show p + q + 2 * P.w = (p + P.w) + (q + P.w) by rarith]
  exact sum fun j _ => sub
    ((h.dir hw.over ⟨.zero, price_ep j⟩).mul (k.dir hw.over ⟨.zero, price_ex j⟩))
    ((h.dir hw.over ⟨.zero, price_ex j⟩).mul (k.dir hw.over ⟨.zero, price_ep j⟩))

end Stamp

/-! ## Clipping in time -/

section

variable {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]

/-- If the time degree is high, the corresponding coefficient at the
given small multi-degrees vanishes, but possibly only locally. In
the passage we actually zero it out. -/
structure Clipped (P : Plan) (S : Set X) (ℓ : ℕ) (F : Series σ (X → KC)) (f : X → KC) :
    Prop extends Stamp P S (10 * P.w) F f where
  price : PriceOn S ((ℓ + 1) * P.c + P.r) f

variable {S : Set X} {ℓ : ℕ} {F : Series σ (X → KC)}

theorem clip (w : ∀ n, n.size ≤ P.m → Well P.w S (F n))
    (t : ∀ n, n.size ≤ P.m → n.size ≤ ℓ → EqOn (F n) 0 S)
    (h : ∀ n, n ≠ 0 → n.size ≤ P.m →
      PriceOn S (P.c * n.size + P.reserve - 10 * P.w) (F n)) :
    Clipped P S ℓ F (if ℓ < P.m then F.eval P.m else 0) := by
  have h0 : PriceOn S (-(10 * P.w)) (F 0) :=
    .congr .zero (t 0 (by simp) (by simp)).symm
  split
  · refine ⟨Stamp.make w (Well.sum fun _ hn => w _ (MI.mem_cap.mp hn)) h0 h
      (by rw [sub_self]; exact .zero), ?_⟩
    refine pay_sum fun n hn => ?_
    have m := MI.mem_cap.mp hn
    rcases le_or_gt n.size ℓ with l|l
    · exact .congr .zero (t n m l).symm
    · refine (h n (MI.size_pos.mp (by omega)) m).mono ?_
      have b : (ℓ : ℝ) + 1 ≤ n.size := by exact_mod_cast l
      unfold Plan.reserve
      rarith [mul_le_mul_of_nonneg_right b P.slope, P.pos]
  · rename_i hl
    refine ⟨Stamp.make w .zero h0 h ?_, .zero⟩
    rw [sub_zero]
    refine pay_sum fun n hn => ?_
    have m := MI.mem_cap.mp hn
    exact .congr .zero (t n m (m.trans (not_lt.mp hl))).symm

variable {f : X → KC}

theorem Clipped.delay (a : Clipped P S ℓ F f) :
    PriceOn S ((ℓ + 1) * P.c) f :=
  a.price.mono (by rarith [P.pos, P.room])

theorem Clipped.small (a : Clipped P S ℓ F f) : PriceOn S P.r f :=
  a.price.mono (by rarith [P.slope, mul_nonneg (Nat.cast_nonneg ℓ) P.slope])

end

/-! ## Estimates for a session -/

variable {i : Type} [Finite i]

structure Setup (P : Plan) (d : Device i) (D : Set (MI σ)) (Ω : Port) (v ε : ℝ)
    (B : Guard i) (Q : OH) (H : Series σ (OP i)) : Prop where
  session : d.Session D Ω v ε B Q H
  full : ∀ n : MI σ, n.size ≤ P.m → n ∈ D
  width : v ≤ P.w
  pays : (PayScale.linear P.m P.w P.r P.c).Pays (over Ω) H
  paid : d.Paid Ω (PayScale.linear P.m P.w P.r P.c) ε H

namespace Setup

variable {d : Device i} {D : Set (MI σ)} {Ω : Port} {v ε : ℝ}
variable {B : Guard i} {Q : OH} {H : Series σ (OP i)}
variable (s : Setup P d D Ω v ε B Q H)
include s

theorem wide : Wide P.w Ω := s.session.wide.weaken s.width

theorem input : Stamp P (over Ω) P.w H (H.eval P.m) := by
  have w (n) (hn : n.size ≤ P.m) : Well P.w (over Ω) (H n) :=
    (s.session.well n (s.full n hn)).weaken s.width
  refine Stamp.make w (Well.sum fun _ hn => w _ (MI.mem_cap.mp hn))
    ((s.session.price.inert.congr s.session.lead.symm).mono (neg_le_neg s.width))
    (fun n he hn => (s.pays n hn he).mono ?_) ?_
  · dsimp [Plan.reserve, PayScale.linear]; rarith [P.pos]
  · rw [sub_self]; exact .zero

theorem gen (ℓ) :
    Clipped P (over Ω) ℓ (d.gen H ℓ) ((d.passage P.m H).G ℓ) :=
  clip (fun n hn => (s.session.gen.wellG ℓ n (s.full n hn)).weaken s.width)
    (fun n hn => s.session.gen.tailG ℓ n (s.full n hn))
    (fun n he hn => (s.paid.gen ℓ n hn he).mono
      (by dsimp [Plan.reserve, PayScale.linear]; rarith))

theorem fluxes (ℓ) :
    Clipped P Ω ℓ (flux H (d.gen H) ℓ) ((d.passage P.m H).V ℓ) :=
  clip (fun n hn => (s.session.gen.well_flux ℓ n (s.full n hn)).weaken s.width)
    (fun n hn => s.session.gen.tail_flux ℓ n (s.full n hn))
    (fun n he hn => (s.paid.flux ℓ n hn he).mono
      (by dsimp [Plan.reserve, PayScale.linear]; rarith [P.room, P.pos]))

theorem M_price (j k) : PriceOn Ω (-P.w) (d.M j k) :=
  (s.session.secure.m_price j k).mono (neg_le_neg s.width)

theorem admitted (ℓ) : B.Admit Ω ((d.passage P.m H).G ℓ) := by
  have a := s.session.secure
  have add {f g} (h : B.Admit Ω f) (k : B.Admit Ω g) : B.Admit Ω (f + g) := by
    simpa only [zero_sub, sub_neg_eq_add] using a.admit_sub h (a.admit_sub a.admit_zero k)
  simp only [Device.passage]
  split
  · exact Finset.sum_induction _ _ (fun _ _ => add) a.admit_zero
      fun n hn => s.session.gen.admitG ℓ n (s.full n (MI.mem_cap.mp hn))
  · exact a.admit_zero

theorem gains :
    Stamp P Ω (10 * P.w) (gain H (d.gen H)) ((d.passage P.m H).addend 1) := by
  have cap : (d.passage P.m H).cap = P.m := rfl
  simp only [Passage.addend, cap, one_pow, one_smul]
  refine (Stamp.sum fun j _ => (s.fluxes j).toStamp).congr s.wide ?_
  intro n hn x hx
  rw [gain_apply, Series.sum_apply, Finset.sum_apply, Finset.sum_apply]
  symm
  refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
  exact s.session.gen.tail_flux j n (s.full n hn)
    (le_of_not_gt fun t => hj (Finset.mem_range.mpr t)) hx

theorem fault_zero (ℓ) :
    EqOn ((d.fault H (d.gen H) ℓ).eval P.m) 0 (over Ω) := by
  intro x hx
  rw [Series.eval, Finset.sum_apply]
  exact Finset.sum_eq_zero fun n hn =>
    s.session.fault ℓ n (s.full n (MI.mem_cap.mp hn)) hx

variable [IntegrationTheory] [GenericTheory]

theorem small_osc : Above Ω P.r (Clock.osc (H.eval P.m)) := by
  intro x hx
  have h := ((s.input.osc s.wide).matchesAt x hx).delta P.slope
  have e : point (oscS H) x 0 = 0 := osc_lead s.session.lead hx
  rw [e, sub_zero] at h
  exact h.mono (by unfold Plan.reserve; rarith [P.slope, P.pos])

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem spins (ℓ) :
    Stamp P (over Ω) (13 * P.w) (spin H (d.gen H) ℓ)
      (br (Clock.osc (H.eval P.m)) (diff (d.passage P.m H).G ℓ)) := by
  have u : Stamp P (over Ω) (10 * P.w) (diff (d.gen H) ℓ) (diff (d.passage P.m H).G ℓ) := by
    cases ℓ with
    | zero => exact (s.gen _).toStamp
    | succ _ => exact (s.gen _).toStamp.sub (s.gen _).toStamp
  exact ((s.input.osc s.wide).br u s.wide).mono (by rarith)

theorem flux_rhs (ℓ) :
    Stamp P Ω (13 * P.w) (flux H (d.gen H) ℓ) ((d.passage P.m H).flux (H.eval P.m) ℓ) := by
  rw [flux_eq]
  exact ((s.spins ℓ).mean s.wide).smul (time_price _)

theorem faults (ℓ) :
    Stamp P (over Ω) (22 * P.w) (d.fault H (d.gen H) ℓ)
      ((d.passage P.m H).fault d (H.eval P.m) ℓ) := by
  rw [fault_eq, cross, Passage.fault]
  refine Stamp.add (Stamp.add ?_ (Stamp.sum fun j _ => ?_)) ?_
  · exact ((s.input.mean s.wide).inert.br (s.gen ℓ).toStamp s.wide).mono (by rarith [P.pos])
  · exact ((s.fluxes j).toStamp.inert.br (s.gen _).toStamp s.wide).mono (by rarith)
  · have a : Stamp (σ := σ) P (over Ω) P.w (Series.C (inert d.χ : OP i)) (inert d.χ) :=
      .const (s.session.well_χ.weaken s.width).inert
        (s.session.secure.χ_price.inert.mono (neg_le_neg s.width))
    have e (F : Series σ (OP i)) :
        F.map (fun f => inert d.χ * f) = Series.C (inert d.χ) * F := by
      ext : 1
      rw [Series.map_apply, Series.C_mul_apply]
    rw [e, kick]
    refine (a.mul (Stamp.add ?_ ((s.spins ℓ).osc s.wide))).mono (by rarith [P.pos])
    split
    · exact (s.input.osc s.wide).mono (by rarith [P.pos])
    · exact .zero

theorem final_stamp :
    Stamp P Ω (23 * P.w) (d.turn H)
      ((1 - (d.passage P.m H).tax d) *
        (Clock.mean (H.eval P.m) + (d.passage P.m H).addend 1)) := by
  have a := s.gains.trace s.wide
    (fun j k => .const ((s.session.well_M j k).weaken s.width) (s.M_price j k))
  rw [Device.turn_eq, Device.result]
  exact (((Stamp.one.mono (by rarith [P.pos])).sub a).mul
    (((s.input.mean s.wide).mono (by rarith [P.pos])).add s.gains)).mono (by rarith)

theorem claim :
    (d.passage P.m H).Claim Ω P.w P.r P.prec d B (H.eval P.m) ((d.turn H).eval P.m) where
  short _ h := ⟨ite_eq_right (not_lt.mpr h), ite_eq_right (not_lt.mpr h)⟩
  admitG := s.admitted
  well := s.input.actual
  wellG ℓ := (s.gen ℓ).actual
  wellV ℓ := (s.fluxes ℓ).actual
  price x hx := (s.input.matchesAt x hx).price P.slope P.bulk
  priceM := s.M_price
  osc := s.small_osc
  smallG ℓ := (s.gen ℓ).small
  smallV ℓ := (s.fluxes ℓ).small
  flux ℓ :=
    .sub_trans ((s.fluxes ℓ).toStamp.err.sub_symm.mono (by unfold Plan.reserve; rarith [P.pos]))
      ((s.flux_rhs ℓ).err.mono (by unfold Plan.reserve; rarith [P.pos]))
  fault ℓ := by
    intro x hx
    have h := (s.faults ℓ).err x hx
    rw [Pi.sub_apply, s.fault_zero ℓ hx, Pi.zero_apply, zero_sub, price_neg_iff] at h
    exact h.mono (by unfold Plan.reserve; rarith [P.pos, P.room])
  result := s.final_stamp.err.mono (by unfold Plan.reserve; rarith [P.pos, P.room])

end Setup

theorem eval [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
    {d : Device i} {D : Set (MI σ)} {Ω v ε B Q H} {m : ℕ} {w r c : ℝ}
    (s : d.Session D Ω v ε B Q H) (full : ∀ n : MI σ, n.size ≤ m → n ∈ D)
    (width : v ≤ w) (room : 100 * w ≤ r) (slope : 0 ≤ c)
    (pays : (PayScale.linear m w r c).Pays (over Ω) H) :
    d.Evaluates Ω B m w r c H := by
  have v0 : 0 < v := s.ε_pos.trans_le s.ε_le
  let P : Plan := ⟨m, w, r, c, v0.le.trans width, room, slope⟩
  have p : Setup P d D Ω v ε B Q H :=
    ⟨s, full, width, pays, pay s (PayScale.linear_fits full P.pos width room) pays⟩
  exact ⟨p.claim, fun ℓ => (p.gen ℓ).delay, fun ℓ => (p.fluxes ℓ).delay⟩

end Avg.Proof
end

section
namespace Avg

open ZoomCalc

public theorem provideSolver [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] :
    SolverTheory where
  solve := Proof.solve
  average := Proof.average
  average_at := Proof.average_at
  pay := Proof.pay
  lip := Proof.lip
  eval := Proof.eval
  unique := Proof.unique
  stabilityV := Proof.stabilityV

end Avg
end

/-! ## Rotations and other symmetries

For `PhaseTheory`: suppose the inputs match under the space-time /
momentum / clock transformations, and the devices match on suitable
operands. Then every Picard iterate matches. We use naturality of
the elementary optical operations including bracket and clock mean
(`B.Rotate.Calculus`). Pass to the limit, get matching generators,
fluxes, and final outputs (using naturality of trace).

These arguments only use the sessions of the two calls to the solver.
We actually use a general clock relation preserving means in the sense
of `LinkTheory`; then specialize to `PhaseTheory`, and apply this
along a stack.
-/

section
namespace Rotate.SyncProof

open Avg ZoomCalc

variable [Zoom] {σ i : Type}

section Single

structure Zone (σ i : Type) [Finite i] where
  φ : Map
  Y : Port
  c : K
  c0 : c ≠ 0
  near ⦃z⦄ : z ∈ Y → NearZ z Y
  R : Clock i → Clock i → Prop
  mean : PhaseMean R
  π : Equiv.Perm σ
  D : Set (MI σ)
  down : MI.Down D
  w : ℝ
  Ω : Port
  wide : Wide w Ω
  sub : Y ⊆ Ω

variable [Finite i]

structure Pure (Z : Zone σ i) (d : ℕ) (f f' : Series σ OH) : Prop where
  sync : InSync Z.π Z.D (PhaseMatch Z.φ Z.Y Z.c d) f f'
  well : ∀ n ∈ Z.D, Well Z.w Z.Ω (f n)

structure Song (Z : Zone σ i) (d : ℕ) (f f' : Series σ (OP i)) : Prop where
  sync : InSync Z.π Z.D (WaveMatch Z.φ Z.Y Z.c Z.R d) f f'
  well : ∀ n ∈ Z.D, Well Z.w (over Z.Ω) (f n)

variable {Z : Zone σ i} {d : ℕ}

theorem Pure.inert {f f'} (h : Pure Z d f f') :
    Song Z d (f.map inert : Series σ (OP i)) (f'.map inert) where
  sync _ hn := (h.sync hn).inert
  well _ hn := (h.well _ hn).inert

theorem Pure.time {f f'} (h : Pure Z d f f') (ℓ : ℕ) :
    Pure Z d (((ℓ : KC) + 1)⁻¹ • f) (((ℓ : KC) + 1)⁻¹ • f') where
  sync := by
    intro n hn y hy
    rw [Series.smul_apply, Series.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, h.sync hn hy, map_mul, map_inv₀, map_add, map_natCast, map_one,
      mul_smul_comm]
  well _ hn := (h.well _ hn).smul _

variable {f f' g g' : Series σ (OP i)}

theorem Song.sub (h : Song Z d f f') (k : Song Z d g g') :
    Song Z d (f - g) (f' - g') :=
  ⟨AdditiveMatch.sub h.sync k.sync, fun _ hn => (h.well _ hn).sub (k.well _ hn)⟩

section

variable [IntegrationTheory] [GenericTheory]

theorem Song.mean (h : Song Z d f f') : Pure Z d (meanS f) (meanS f') where
  sync _ hn z hz := Z.mean (Z.c ^ d • Z.φ.scalar.toLinearMap)
    ((h.well _ hn).lifts.comp (LiftsOn.id.pair (.const z)) (fun _ _ => Z.sub hz))
    (fun _ _ ht => h.sync hn ht hz)
  well _ hn := (h.well _ hn).mean Z.wide

theorem Song.osc (h : Song Z d f f') : Song Z d (oscS f) (oscS f') :=
  h.sub h.mean.inert

end

theorem Song.hol (h : Song Z d f f') {n} (hn : n ∈ Z.D) (θ) (z) (hz : z ∈ Z.Y) :
    HolAt (freeze (f n) θ) z :=
  ((h.well _ hn).freeze θ).deep.atZ (Z.sub hz)

variable [Finite σ] [ArcTheory] [TransferTheory] [FilterTheory]

theorem Song.br (h : Song Z d f f') (k : Song Z 1 g g') :
    Song Z d (brS f g) (brS f' g') where
  sync := by
    intro n hn
    rw [brS_apply, brS_apply, split_perm]
    refine AdditiveMatch.sum fun e he => ?_
    have a := Z.down.mem hn (MI.fst_le he)
    have b := Z.down.mem hn (MI.snd_le he)
    exact (h.sync a).br (k.sync b) Z.c0 Z.near (h.hol a) (k.hol b)
  well n hn := Well.sum fun e he =>
    (h.well _ (Z.down.mem hn (MI.fst_le he))).br (k.well _ (Z.down.mem hn (MI.snd_le he)))
      Z.wide

variable [IntegrationTheory] [GenericTheory]
variable {H H' : Series σ (OP i)} {G G' : ℕ → Series σ (OP i)}

section

variable (h : Song Z 2 H H') (k : ∀ ℓ, Song Z 1 (G ℓ) (G' ℓ))
include h k

theorem together (ℓ) : Song Z 2 (Proof.spin H G ℓ) (Proof.spin H' G' ℓ) := by
  refine h.osc.br ?_
  cases ℓ with
  | zero => exact k _
  | succ _ => exact (k _).sub (k _)

theorem fluxes (ℓ) : Pure Z 2 (flux H G ℓ) (flux H' G' ℓ) :=
  (together h k ℓ).mean.time ℓ

theorem gained : Pure Z 2 (gain H G) (gain H' G') where
  sync := by
    intro n hn
    simp only [gain, size_perm]
    exact AdditiveMatch.sum fun _ _ => (fluxes h k _).sync hn
  well n hn := by
    simp only [gain]
    exact Well.sum fun j _ => (fluxes h k j).well n hn

variable {Ω' B B' U U'}
  (m : DeviceLink (i := i) Z.φ Z.Y Z.c Z.R Z.Ω Ω' B B' U U')
include m

theorem faults (ℓ) :
    InSync Z.π Z.D (WaveMatch Z.φ Z.Y Z.c Z.R 2)
      (U.fault H G ℓ) (U'.fault H' G' ℓ) := by
  have a : InSync Z.π Z.D (WaveMatch Z.φ Z.Y Z.c Z.R 2)
      (Proof.kick H G ℓ) (Proof.kick H' G' ℓ) := by
    refine AdditiveMatch.add ?_ (together h k ℓ).osc.sync
    split
    · exact h.osc.sync
    · exact AdditiveMatch.zero
  rw [Proof.fault_eq, Proof.fault_eq]
  refine AdditiveMatch.add (AdditiveMatch.add (h.mean.inert.br (k ℓ)).sync
    (AdditiveMatch.sum fun j _ => ((fluxes h k j).inert.br (k _)).sync)) ?_
  intro n hn θ θ' ht z hz
  simp only [Series.map_apply, Pi.mul_apply, inert]
  rw [m.χ hz, a hn ht hz, map_mul, mul_smul_comm]

theorem results :
    InSync Z.π Z.D (PhaseMatch Z.φ Z.Y Z.c 2) (U.result H G) (U'.result H' G') := by
  classical
  have v := gained h k
  have b := AdditiveMatch.add h.mean.sync v.sync
  have a : InSync Z.π Z.D (PhaseMatch Z.φ Z.Y Z.c 0)
      (1 - (gain H G).map (trace U.M)) (1 - (gain H' G').map (trace U'.M)) := by
    refine AdditiveMatch.sub ?_ ?_
    · intro n hn
      simp only [Series.one_apply, perm_eq_zero]
      split
      · intro z hz
        rw [pow_zero, Pi.one_apply, Pi.one_apply, map_one, one_smul]
      · exact AdditiveMatch.zero
    · intro n hn
      exact (v.sync hn).trace_match Z.c0 Z.near
        (fun z hz => (v.well _ hn).deep.atZ (Z.sub hz)) m.M
  intro n hn
  rw [Device.result, Device.result, Series.mul_apply, Series.mul_apply, split_perm]
  refine AdditiveMatch.sum fun e he => ?_
  intro z hz
  rw [Pi.mul_apply, Pi.mul_apply, a (Z.down.mem hn (MI.fst_le he)) hz,
    b (Z.down.mem hn (MI.snd_le he)) hz, map_mul, pow_zero, one_smul, mul_smul_comm]

end

theorem aligned {S S' U U' B B' Q Q' Ω' w' ε ε'}
    (s : Device.Session U S Z.Ω Z.w ε B Q H)
    (s' : Device.Session U' S' Ω' w' ε' B' Q' H')
    (d : Coverage Z.π Z.D S S')
    (y : Set.MapsTo (Z.φ.lift Z.c) Z.Y Ω')
    (m : DeviceLink Z.φ Z.Y Z.c Z.R Z.Ω Ω' B B' U U')
    (a : InSync Z.π Z.D (WaveMatch Z.φ Z.Y Z.c Z.R 2) H H') :
    AxisLink Z.φ Z.Y Z.c Z.R Z.π Z.D U U' H H' ∧
      InSync Z.π Z.D (PhaseMatch Z.φ Z.Y Z.c 2) (U.turn H) (U'.turn H') := by
  have h : Song Z 2 H H' := ⟨a, fun _ hn => s.well _ (d.sub hn)⟩
  have trial (j ℓ) : InSync Z.π Z.D (WaveMatch Z.φ Z.Y Z.c Z.R 1)
      (U.trial H j ℓ) (U'.trial H' j ℓ) := by
    induction j generalizing ℓ with
    | zero => rw [Device.trial_zero, Device.trial_zero]; exact AdditiveMatch.zero
    | succ j ih =>
      have v := s.trial j
      have v' := s'.trial j
      have k ℓ : Song Z 1 (U.trial H j ℓ) (U'.trial H' j ℓ) :=
        ⟨ih ℓ, fun _ hn => v.wellG ℓ _ (d.sub hn)⟩
      rw [Device.trial_succ, Device.trial_succ]
      refine AdditiveMatch.sub (ih ℓ) ?_
      intro n hn
      refine m.J ?_ ?_ (faults h k m ℓ hn)
      · exact ⟨v.admit_fault _ _ (d.sub hn), _, v.well_fault _ _ (d.sub hn)⟩
      · exact ⟨v'.admit_fault _ _ (d.mapsTo hn), _, v'.well_fault _ _ (d.mapsTo hn)⟩
  have k ℓ : Song Z 1 (U.gen H ℓ) (U'.gen H' ℓ) := by
    refine ⟨?_, fun _ hn => s.gen.wellG _ _ (d.sub hn)⟩
    intro n hn θ θ' ht z hz
    exact Map.scalar_convs _ _ (s.limit ℓ _ (d.sub hn) _ (Z.sub hz))
      (s'.limit ℓ _ (d.mapsTo hn) _ (y hz)) (fun j => trial j ℓ hn ht hz)
  rw [Device.turn_eq, Device.turn_eq]
  exact ⟨⟨fun ℓ => (k ℓ).sync, fun ℓ => (fluxes h k ℓ).sync, (gained h k).sync⟩, results h k m⟩

end Single

end Rotate.SyncProof
end

public section

section
namespace Rotate

open Avg ZoomCalc Set

theorem provideLink [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] :
    LinkTheory where
  sync := fun p s s' d y m a =>
    SyncProof.aligned (Z := ⟨_, _, _, y.ne_zero, y.near, _, p, _, _, d.down, _, _, s.wide, y.sub⟩)
      s s' d y.mapsTo m a

theorem providePhase [IntegrationTheory] [LinkTheory] : PhaseTheory where
  sync := fun s s' d y m a => by
    obtain ⟨x, t⟩ := LinkTheory.sync (fun L _ _ => unitZ_match L) s s' d y ⟨m.χ, m.M, m.J⟩ a
    exact ⟨⟨x.gen, x.flux, x.gain⟩, t⟩

theorem provideOptics [SolverTheory] [PhaseTheory] : OpticsTheory where
  sync := by
    intro _ σ β β' α ι _ _ _ _
      A L B Q H ha hs b A' L' B' Q' H' ha' hs' b'
      φ Y c flip π D d y m a
    have v := SolverTheory.average ha hs
    have v' := SolverTheory.average ha' hs'
    let M (s : Set α) := InSync π D (WaveMatch φ Y c (Mirrors flip) 2)
      ((L b).cut (H b) s) ((L' b').cut (H' b') s)
    have step j (k : M (Iio j)) {θ θ'} (ht : Mirrors flip θ θ') :=
      PhaseTheory.sync (v.session b j θ) (v'.session b' j θ') d y (m j ht)
        (fun _ hn => (k hn).focus ht j)
    have cut {s} (l : IsLowerSet s) : M s := by
      induction s, l using Clocks.cutInduction with
      | empty => simpa only [M, Rig.cut_empty] using a
      | step j ih =>
        dsimp only [M]
        rw [Rig.cut_Iic, Rig.cut_Iic]
        intro n hn θ θ' ht z hz
        exact (step j ih ht).2 hn hz
    exact ⟨cut, fun j _ _ ht => (step j (cut (isLowerSet_Iio j)) ht).1⟩

end Rotate
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Avg.provideSolver
  SmoothBranching.ADS.Ext.Rotate.providePhase SmoothBranching.ADS.Ext.Rotate.provideOptics
  SmoothBranching.ADS.Ext.Rotate.provideLink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
