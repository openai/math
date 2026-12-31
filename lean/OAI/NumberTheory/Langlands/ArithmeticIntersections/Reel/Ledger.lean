module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.SoftTicket
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Tensor theorem by strict complementary masses

Conclusions in **total lengths**, including the dimension factors.
A `Ledger` is an arbitrary tensor product built from charged leaves.
Its bill has the constant coefficients already incorporated.
At each center, criterion `Costs` asks that each leaf's coefficient
cover the strict complementary mass there. Sufficient: `Product`,
individual tail estimates such that each coefficient covers
the product of the *other* estimates.

Also: pure estimator `Allowance`, composition by convolution.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands


section

open MeasureTheory Set Filter BLine

/-- Law with units factor d. Capped by h. Mass within *strict*
excess-width w from cap is at most r. -/
structure Allowance (w : ℝ) (μ : Measure ℝ) (d h r : ℝ) : Prop where
  nonneg : 0 ≤ d
  cap : ∀ᵐ t ∂μ, t ≤ h
  strict : d * μ.real (Ioi (h - w)) ≤ r

namespace Allowance

variable {w : ℝ} {μ ν : Measure ℝ} {d e h k r s : ℝ}

lemma rate_nonneg (a : Allowance w μ d h r) : 0 ≤ r :=
  (mul_nonneg a.nonneg measureReal_nonneg).trans a.strict

lemma dirac (w t : ℝ) : Allowance w (Measure.dirac t) 1 t 1 :=
  ⟨zero_le_one, by simp [ae_dirac_eq], (one_mul _).trans_le measureReal_le_one⟩

lemma conv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : Allowance w μ d h r) (b : Allowance w ν e k s) :
    Allowance w (μ.conv ν) (d * e) (h + k) (r * s) := by
  have both : ∀ᵐ x ∂μ.prod ν, x.1 ≤ h ∧ x.2 ≤ k :=
    (Measure.quasiMeasurePreserving_fst.ae a.cap).and
      (Measure.quasiMeasurePreserving_snd.ae b.cap)
  have nn := mul_nonneg a.nonneg b.nonneg
  refine ⟨nn, ?_, ?_⟩
  · unfold Measure.conv
    exact (ae_map_iff (by fun_prop) measurableSet_Iic).mpr
      (both.mono (fun _ p => add_le_add p.1 p.2))
  calc
    _ ≤ d * e * (μ.real (Ioi (h - w)) * ν.real (Ioi (k - w))) := by
      apply mul_le_mul_of_nonneg_left _ nn
      simp only [measureReal_def, ← ENNReal.toReal_mul, ← Measure.prod_prod]
      apply ENNReal.toReal_mono (by finiteness)
      rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi]
      refine measure_mono_ae (both.mono ?_)
      rintro ⟨x, y⟩ ⟨hx : x ≤ h, hy : y ≤ k⟩ (z : h + k - w < x + y)
      exact ⟨show h - w < x by linarith, show k - w < y by linarith⟩
    _ ≤ _ := by
      rw [mul_mul_mul_comm]
      exact mul_le_mul a.strict b.strict (mul_nonneg b.nonneg measureReal_nonneg) a.rate_nonneg

end Allowance

variable (K : Type) {C : Ac.{0}} [Tensor C] [Rows C] (S : LMS C)

/-- One factor. `price` before dimension; `coeff` in total units. -/
structure Leaf (A : Row C) where
  val : K → S A
  price : K → ℝ
  base : K → S A
  cap : K → ℝ
  coeff : ℝ

inductive Ledger : Row C → Type
  | leaf {A} (l : Leaf K S A) : Ledger A
  | tensor {A B} : Ledger A → Ledger B → Ledger (A * B)

variable {K S} {A : Row C}

namespace Ledger

open Geometry.Langlands

def val {A} : Ledger K S A → K → S A
  | .leaf l => l.val
  | .tensor t u => fun z => S.mul (t.val z) (u.val z)

def base {A} : Ledger K S A → K → S A
  | .leaf l => l.base
  | .tensor t u => fun z => S.mul (t.base z) (u.base z)

def cap {A} : Ledger K S A → K → ℝ
  | .leaf l => l.cap
  | .tensor t u => fun z => t.cap z + u.cap z

def bill {A} : Ledger K S A → K → ℝ
  | @leaf _ _ _ _ _ A l => fun z => l.coeff * (A.dim * l.price z)
  | .tensor t u => fun z => t.bill z + u.bill z

def law (t : Ledger K S A) (z : K) : Measure ℝ := displacement (t.base z) (t.val z)

instance (t : Ledger K S A) (z : K) : IsFiniteMeasure (t.law z) := by unfold law; infer_instance

lemma law_tensor (c : S.Convolution) {B} (t : Ledger K S A) (u : Ledger K S B) (z : K) :
    (t.tensor u).law z = (t.law z).conv (u.law z) := by
  rw [law, val, base, c]
  rfl

/-- Coefficient criterion in external context μ (mass in probability units),
units factor d. -/
def Costs (z : K) {A} : Ledger K S A → Measure ℝ → ℝ → Prop
  | .leaf l, μ, d => l.val z ≤ shift (l.base z) (l.cap z) ∧
      d * μ.real (Ioi (-l.cap z)) ≤ l.coeff
  | @tensor _ _ _ _ _ A B t u, μ, d =>
      Costs z t (μ.conv (u.law z)) (d * B.dim) ∧ Costs z u (μ.conv (t.law z)) (d * A.dim)

/-- Product criterion: rates outside and inside. -/
def Product (z : K) (w : ℝ) {A} : Ledger K S A → ℝ → ℝ → Prop
  | .leaf l, p, r => l.val z ≤ shift (l.base z) (l.cap z) ∧
      A.dim * (displacement (l.base z) (l.val z)).real (Ioi (l.cap z - w)) ≤ r ∧ p ≤ l.coeff
  | .tensor t u, p, r => ∃ a b, a * b = r ∧
      Product z w t (p * b) a ∧ Product z w u (p * a) b

variable {z : K} {w : ℝ} {t : Ledger K S A} {p r : ℝ}

lemma Product.allowance (c : S.Convolution) (h : t.Product z w p r) :
    Allowance w (t.law z) A.dim (t.cap z) r := by
  induction t generalizing p r with
  | @leaf A l =>
    rw [Product] at h
    rw [law, val, base, cap]
    exact ⟨A.dim_pos.le, (ae_displacement_le ..).mpr h.1, h.2.1⟩
  | tensor _ _ ih ik =>
    rw [Product] at h
    obtain ⟨_, _, rfl, ht, hu⟩ := h
    rw [law_tensor c, cap, Row.dim_mul]
    exact (ih ht).conv (ik hu)

lemma Product.costs (c : S.Convolution) (h : t.Product z w p r)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {d} (a : Allowance w μ d (w - t.cap z) p) :
    t.Costs z μ d := by
  induction t generalizing p r μ d with
  | leaf l =>
    rw [Product] at h
    rw [cap] at a
    rw [Costs, show -l.cap z = w - l.cap z - w by ring]
    exact ⟨h.1, a.strict.trans h.2.2⟩
  | tensor t u ih ik =>
    rw [Product] at h
    obtain ⟨_, _, _, ht, hu⟩ := h
    rw [cap] at a
    rw [Costs]
    constructor
    · apply ih ht
      rw [show w - t.cap z = w - (t.cap z + u.cap z) + u.cap z by ring]
      exact a.conv (hu.allowance c)
    · apply ik hu
      rw [show w - u.cap z = w - (t.cap z + u.cap z) + t.cap z by ring]
      exact a.conv (ht.allowance c)

abbrev Covers (t : Ledger K S A) (z : K) (g : ℝ) := t.Costs z (Measure.dirac (-g)) 1

theorem Product.covers (c : S.Convolution) {g} (h : t.Product z (t.cap z - g) 1 r) :
    t.Covers z g :=
  h.costs c (by rw [show t.cap z - g - t.cap z = -g by ring]; exact Allowance.dirac ..)

variable [NontriviallyNormedField K] [IsUltrametricDist K]

def Eligible (T : Theater K S) {A} : Ledger K S A → Prop
  | .leaf l => T.Take Set.univ l.val l.price
  | .tensor t u => Eligible T t ∧ Eligible T u

variable [IsAlgClosed K] {T : Theater K S}
  (pass : T.Pass) (film : T.Rich)
include pass film

lemma Eligible.soft (e : t.Eligible T) {μ d} (hz : pt z ∈ T.U)
    (hd : 0 < d) (h : t.Costs z μ d) :
    T.Soft z μ (t.base z) t.val (fun y => t.bill y / (d * A.dim)) := by
  induction t generalizing μ d with
  | @leaf A l =>
    rw [Eligible] at e
    rw [Costs] at h
    rw [base, val, bill]
    have ap := A.dim_pos
    have eq (y) : l.coeff * (A.dim * l.price y) / (d * A.dim) = l.coeff / d * l.price y := by
      field_simp
    rw [funext eq]
    exact e.soft film hz h.1 ((le_div_iff₀' hd).mpr h.2)
  | @tensor A B t u ih ik =>
    rw [Eligible] at e
    rw [Costs] at h
    rw [base, val, bill, Row.dim_mul]
    have eq (y) : (t.bill y + u.bill y) / (d * (A.dim * B.dim)) =
        t.bill y / (d * B.dim * A.dim) + u.bill y / (d * A.dim * B.dim) := by
      rw [add_div, mul_right_comm d B.dim, mul_assoc]
    rw [funext eq]
    exact Theater.Soft.tensor pass (ih e.1 (mul_pos hd B.dim_pos) h.1)
      (ik e.2 (mul_pos hd A.dim_pos) h.2)

end Ledger

variable [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K]
  {T : Theater K S} (tv : T.Valid) (pass : T.Pass) (film : T.Rich) {G : K → S A}
include tv pass

lemma Theater.soft_total_wpsh (p : T.Pos G) (hr : HarmOn T.U (fun z => rk (G z)))
    {u : K → S A} {bill : K → ℝ} (h : ∀ x, pt x ∈ T.U → ∃ (g : ℝ) (r : S A),
      shift r g ≤ G x ∧ T.Soft x (Measure.dirac (-g)) r u (fun z => bill z / A.dim)) :
    WPSHOn T.U (fun z => A.dim * gap (u z) (G z) + bill z) := by
  refine (((soft_wpsh tv pass p h).add hr.neg.wpshOn).const_mul A.dim_pos.le).congr ?_
  have pos := A.dim_pos
  exact fun _ _ => Eventually.of_forall (fun z => by simp only [gap_eq]; field_simp; ring)

include film in
theorem Ledger.wpsh {t : Ledger K S A} (e : t.Eligible T)
    (p : T.Pos G) (hr : HarmOn T.U (fun z => rk (G z)))
    (h : ∀ z, pt z ∈ T.U → ∃ g, shift (t.base z) g ≤ G z ∧ t.Covers z g) :
    WPSHOn T.U (fun z => A.dim * gap (t.val z) (G z) + t.bill z) := by
  refine Theater.soft_total_wpsh tv pass p hr (fun z hz => ?_)
  obtain ⟨g, i, k⟩ := h z hz
  exact ⟨g, _, i, by simpa only [one_mul] using e.soft pass film hz zero_lt_one k⟩


end

/-! ## Joint loss

Read the strike post-image: the arrow must send the root reference
shifted by g into G.
-/

open BF BLine

variable (K : Type) {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]

structure Cue (B : Row (FB C)) where
  source : Row (FB C)
  ledger : Ledger K (FB.system C) source
  arrow : K → Wire source B

variable {K} {B : Row (FB C)}

namespace Cue

def showOn (G : K → FB.system C B) : List (Cue K B) → K → FB.system C B
  | [] => G
  | c :: l => fun z => bring (c.arrow z) (c.ledger.val z) (showOn G l z)

def bills : List (Cue K B) → K → ℝ
  | [] => 0
  | c :: l => c.ledger.bill + bills l

variable [NontriviallyNormedField K] [IsUltrametricDist K]

structure Eligible (T : Theater K (FB.system C)) (G : K → FB.system C B)
    (c : Cue K B) : Prop where
  tree : c.ledger.Eligible T
  plays : T.Plays c.arrow
  strike (z) : pt z ∈ T.U → ∃ g,
    bring (c.arrow z) (shift (c.ledger.base z) g) (G z) = G z ∧ c.ledger.Covers z g

variable [IsAlgClosed K] [CompleteSpace K] {T : Theater K (FB.system C)}

theorem wpsh (tv : T.Valid) (pass : T.Pass) (rep : T.Repertoire) (film : T.Rich)
    {G : K → FB.system C B} (p : T.Pos G) (hr : HarmOn T.U (fun z => rk (G z))) (lit : T.Lit G)
    (l : List (Cue K B)) (h : ∀ c ∈ l, Eligible T G c) :
    WPSHOn T.U (fun z => B.dim * gap (showOn G l z) (G z) + bills l z) := by
  refine Theater.soft_total_wpsh tv pass p hr (fun z hz => ⟨0, G z, (shift_zero _).le, ?_⟩)
  induction l with
  | nil =>
    rw [showOn, bills, show (fun y : K => (0 : K → ℝ) y / B.dim) = 0 by ext; simp]
    apply Theater.Ticket.soft
    have e : (0 : K → ℝ) z = -gap (G z) (G z) := by simp
    rw [e]
    exact pass.pass lit p
  | cons c l ih =>
    have k := h c List.mem_cons_self
    obtain ⟨g, ok, b⟩ := k.strike z hz
    have eq (y) : (c.ledger.bill + bills l) y / B.dim =
        c.source.dim / B.dim * (c.ledger.bill y / (1 * c.source.dim)) + bills l y / B.dim := by
      have hp := c.source.dim_pos
      rw [Pi.add_apply, add_div]
      congr 1
      field_simp
    rw [showOn, bills, funext eq]
    exact Theater.Soft.image rep k.plays ok
      (k.tree.soft pass film hz zero_lt_one b).strike
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

end Cue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
