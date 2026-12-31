module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation

/-!
# Packet coefficient bounds

* `Cost`: a triple of bounds on the low, D, and K coefficients respectively.
  Multiplication tracks the sharp majorant for product packets, based just
  on this taxonomy.
* `Wt`: the startup weight at a point (Paper II, “Order of startup”).
  This is an extra factor on charged waves. Can be arbitrarily small
  and can even impose vanishing. Crucially, it behaves well under convolution.
* Four predicates: a budget holds at a point or over a region; with or without
  a weight. Dot-notation API; e.g. `.mul` multiplies budgets, `.add` takes the sup,
  `.mono` lets you increase a budget. For the full API use the weighted versions.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

/-- Bounds for low, D, K labels respectively; used with nonnegative components. -/
@[ext] structure Cost where
  lo : ℝ
  d : ℝ
  k : ℝ
  deriving Inhabited

namespace Cost

variable (A B : Cost)

@[reducible] def const (a : ℝ) : Cost := ⟨a, a, a⟩
@[reducible] def kr (k rest : ℝ) : Cost := ⟨rest, rest, k⟩
@[reducible] def onlyLow (a : ℝ) : Cost := ⟨a, 0, 0⟩
@[reducible] def onlyK (a : ℝ) : Cost := ⟨0, 0, a⟩
@[reducible] def top : ℝ := max (max A.lo A.d) A.k
/-- Componentwise product. -/
@[reducible] def had : Cost := ⟨A.lo * B.lo, A.d * B.d, A.k * B.k⟩

instance : Zero Cost := ⟨const 0⟩
instance : One Cost := ⟨onlyLow 1⟩
instance : SMul ℝ Cost := ⟨fun a => (const a).had⟩

instance : Lattice Cost where
  le A B := A.lo ≤ B.lo ∧ A.d ≤ B.d ∧ A.k ≤ B.k
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩
  le_antisymm _ _ h g := Cost.ext (h.1.antisymm g.1) (h.2.1.antisymm g.2.1) (h.2.2.antisymm g.2.2)
  sup A B := ⟨max A.lo B.lo, max A.d B.d, max A.k B.k⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right, le_sup_right⟩
  sup_le _ _ _ h g := ⟨max_le h.1 g.1, max_le h.2.1 g.2.1, max_le h.2.2 g.2.2⟩
  inf A B := ⟨min A.lo B.lo, min A.d B.d, min A.k B.k⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right, inf_le_right⟩
  le_inf _ _ _ h g := ⟨le_min h.1 g.1, le_min h.2.1 g.2.1, le_min h.2.2 g.2.2⟩

instance : Mul Cost where
  mul A B :=
    let kk := A.k * B.k
    let dde := max (A.d * B.d) kk
    ⟨max (A.lo * B.lo) dde,
      max (max (A.lo * B.d) (A.d * B.lo)) dde,
      max (A.k * B.top) (A.top * B.k)⟩

instance : Pow Cost ℕ := ⟨fun A n => Nat.rec 1 (fun _ p => p * A) n⟩

open Classical in
def eval (l : Label) : ℝ :=
  if (Label.tl l).1 = 0 then
    if (Label.tl l).2 = 0 then A.lo else A.d
  else A.k

theorem pow_zero : A ^ 0 = 1 := rfl
theorem pow_succ (n : ℕ) : A ^ (n + 1) = A ^ n * A := rfl

theorem lo_le_top : A.lo ≤ A.top := le_sup_of_le_left le_sup_left
theorem d_le_top : A.d ≤ A.top := le_sup_of_le_left le_sup_right
theorem k_le_top : A.k ≤ A.top := le_sup_right

section
variable (l : Label)
@[simp] theorem eval_const (a) : (const a).eval l = a := by simp [eval]
@[simp] theorem eval_zero : (0 : Cost).eval l = 0 := eval_const ..
@[simp] theorem eval_had : (A.had B).eval l = A.eval l * B.eval l := by
  unfold eval; split <;> first | rfl | split <;> rfl
@[simp] theorem eval_smul (a : ℝ) : (a • A).eval l = a * A.eval l := by
  rw [show a • A = (const a).had A from rfl, eval_had, eval_const]
@[simp] theorem eval_sup : (A ⊔ B).eval l = max (A.eval l) (B.eval l) := by
  unfold eval; split <;> first | rfl | split <;> rfl
@[simp] theorem eval_inf : (A ⊓ B).eval l = min (A.eval l) (B.eval l) := by
  unfold eval; split <;> first | rfl | split <;> rfl
@[simp] theorem eval_neg : A.eval (-l) = A.eval l := by simp [eval]
@[simp] theorem eval_zero_label : A.eval 0 = A.lo := by simp [eval]
end

theorem eval_low {l} (h : Label.tl l = 0) : A.eval l = A.lo := by simp [eval, h]
theorem eval_d {l} (h : (Label.tl l).isD) : A.eval l = A.d := by simp [eval, h.1, h.2]
theorem eval_k {l} (h : (Label.tl l).isK) : A.eval l = A.k := ite_eq_right h

variable {A B}
theorem monotone_eval (h : A ≤ B) (l) : A.eval l ≤ B.eval l := by
  unfold eval; split
  · split
    · exact h.1
    · exact h.2.1
  · exact h.2.2

private lemma neutral_d : ∃ l, (Label.tl l).isD ∧ Label.charge l = 0 := by
  refine ⟨Label.plate, ⟨rfl, one_ne_zero⟩, ?_⟩
  change Finsupp.liftAddHom (fun _ : ℕ => AddMonoidHom.id ℤ) 0 = 0
  rw [map_zero]

private lemma neutral_k : ∃ l, (Label.tl l).isK ∧ Label.charge l = 0 := by
  let f := (Finsupp.single 0 1 - Finsupp.single 1 1 : KLabel)
  refine ⟨(((f, 0), 0), 0), ?_, ?_⟩
  · change f ≠ 0
    intro h
    simpa [f] using congrArg (fun g : KLabel => g 0) h
  · change Finsupp.liftAddHom (fun _ : ℕ => AddMonoidHom.id ℤ) f = 0
    unfold f
    rw [map_sub]
    simp

/-- To check an inequality on costs it's enough to test neutral labels:
there's a representative of each type, even K (difference of two lines). -/
private theorem le_of_neutral (h : ∀ l, Label.charge l = 0 → A.eval l ≤ B.eval l) :
    A ≤ B := by
  obtain ⟨d, hd, hd'⟩ := neutral_d
  obtain ⟨k, hk, hk'⟩ := neutral_k
  refine ⟨by simpa using h 0 (map_zero _), ?_, ?_⟩
  · simpa only [eval_d _ hd] using h d hd'
  · simpa only [eval_k _ hk] using h k hk'

theorem le_of_eval_le (h : ∀ l, A.eval l ≤ B.eval l) : A ≤ B :=
  le_of_neutral fun l _ => h l

theorem eval_nonneg (h : 0 ≤ A) (l) : 0 ≤ A.eval l := by simpa using monotone_eval h l
theorem eval_le_top (A : Cost) (l) : A.eval l ≤ A.top := by
  unfold eval; split
  · split
    · exact lo_le_top _
    · exact d_le_top _
  · exact k_le_top _

theorem mul_eval_le (ha : 0 ≤ A) (hb : 0 ≤ B) (l j : Label) :
    A.eval l * B.eval j ≤ (A * B).eval (l + j) := by
  conv_rhs => unfold eval
  simp only [map_add, Prod.fst_add, Prod.snd_add]
  split
  case isFalse h =>
    by_cases hl : (Label.tl l).1 = 0
    · rw [hl, zero_add] at h
      rw [eval_k _ h]
      exact le_sup_of_le_right (mul_le_mul_of_nonneg_right (A.eval_le_top l) hb.2.2)
    rw [eval_k _ hl]
    exact le_sup_of_le_left (mul_le_mul_of_nonneg_left (B.eval_le_top j) ha.2.2)
  case isTrue h =>
    by_cases hl : (Label.tl l).1 = 0
    case neg =>
      have hj : (Label.tl j).1 ≠ 0 := by intro he; rw [he, add_zero] at h; exact hl h
      rw [eval_k _ hl, eval_k _ hj]
      split
      · exact le_sup_of_le_right le_sup_right
      · exact le_sup_of_le_right le_sup_right
    rw [hl, zero_add] at h
    simp only [eval, ite_eq_left hl, ite_eq_left h]
    split
    case isTrue hl2 =>
      rw [hl2, zero_add]
      split
      · exact le_sup_left
      · exact le_sup_of_le_left le_sup_left
    case isFalse hl2 =>
      split
      case isTrue hj2 =>
        rw [hj2, add_zero, ite_eq_right hl2]
        exact le_sup_of_le_left le_sup_right
      split
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right le_sup_left

theorem const_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ const a := ⟨h, h, h⟩

theorem onlyLow_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ onlyLow a := ⟨h, le_rfl, le_rfl⟩
theorem one_nonneg : 0 ≤ (1 : Cost) := onlyLow_nonneg zero_le_one

theorem had_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ A.had B :=
  ⟨mul_nonneg ha.1 hb.1, mul_nonneg ha.2.1 hb.2.1, mul_nonneg ha.2.2 hb.2.2⟩

theorem smul_nonneg {a : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ B) : 0 ≤ a • B :=
  had_nonneg (const_nonneg ha) hb

lemma const_le_const {k l} (h : k ≤ l) : const k ≤ const l := ⟨h, h, h⟩

lemma const_product (k l : ℝ) : const k * const l = .const (k * l) := by
  let p := k * l
  change Cost.mk (max p (max p p)) (max (max p p) (max p p))
    (max (k * max (max l l) l) (max (max k k) k * l)) = _
  simp only [max_self]
  rfl

end Cost

open Analysis.AsymptoticField Set Filter Topology

/-- Imperfect ramp (in valuation) at a point. -/
abbrev Wt := ↥unitInterval

namespace Wt

def eval (w : Wt) (l : Label) : ℝ :=
  if Label.charge l = 0 then 1 else w

variable (w : Wt)

lemma neutral {l} (h : Label.charge l = 0) : w.eval l = 1 := ite_eq_left h
lemma charged {l} (h : Label.charge l ≠ 0) : w.eval l = w := ite_eq_right h

lemma nonneg_eval (l) : 0 ≤ w.eval l := by
  unfold eval; split; exact zero_le_one; exact w.2.1

lemma eval_le (l) : w.eval l ≤ 1 := by
  unfold eval; split; exact le_rfl; exact w.2.2

lemma le_eval (l) : (w : ℝ) ≤ w.eval l := by
  unfold eval; split; exact w.2.2; exact le_rfl

@[simp] lemma zero_label : w.eval 0 = 1 := w.neutral (map_zero Label.charge)
@[simp] lemma neg_label (l) : w.eval (-l) = w.eval l := by simp [eval]
@[simp] lemma one_eval (l) : (1 : Wt).eval l = 1 := by simp [eval]

lemma eval_mono (l) : Monotone (fun v : Wt => v.eval l) :=
  fun a b h => by
    change a.eval l ≤ b.eval l
    unfold eval
    split; exact le_rfl; exact h

lemma mul_le_add (i j) : w.eval i * w.eval j ≤ w.eval (i + j) := by
  by_cases hi : Label.charge i = 0
  · simp [eval, hi]
  rw [w.charged hi]
  exact (mul_le_of_le_one_right w.2.1 (w.eval_le j)).trans (w.le_eval _)

end Wt

namespace Packet

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

/-- Budget `A` holds at `x`, with weight `w`. -/
def WAt (f : Packet b) (w : Wt) (x : X) (A : Cost) : Prop :=
  ∀ l, ‖f l x‖ ≤ w.eval l * A.eval l

/-- Budget `A` holds throughout `R` (restricted to tile domain), with weight `w`. -/
def WOver (f : Packet b) (w : X → Wt) (R : Set X) (A : Cost) : Prop :=
  ∀ x ∈ b.dom, x ∈ R → WAt f (w x) x A

/-- Budget `A` holds at `x`. -/
def At (f : Packet b) (x : X) (A : Cost) : Prop :=
  ∀ l, ‖f l x‖ ≤ A.eval l

/-- Budget `A` holds throughout `R` (restricted to tile domain). -/
def Over (f : Packet b) (R : Set X) (A : Cost) : Prop :=
  ∀ x ∈ b.dom, x ∈ R → At f x A

variable {f g : Packet b} {x : X} {A B : Cost} {R S : Set X} {a : ℝ}
  {K : Type} [NormedField K] [NormedAlgebra K 𝓒]

lemma At.norm_ev (hf : At f x A) : ‖ev x f‖ ≤ A.top :=
  Pack.norm_le fun l => (hf l).trans (A.eval_le_top l)

namespace WAt

variable {w v : Wt}

lemma one_iff : WAt f 1 x A ↔ At f x A := by simp [WAt, At]

lemma mono (hf : WAt f w x A) (h : A ≤ B) : WAt f w x B :=
  fun l => (hf l).trans (mul_le_mul_of_nonneg_left (Cost.monotone_eval h l) (w.nonneg_eval l))

/-- An estimate at a point implies nonnegativity, even if the weight vanishes,
by testing neutral labels. -/
lemma nonneg (hf : WAt f w x A) : 0 ≤ A :=
  Cost.le_of_neutral fun l h => by
    rw [Cost.eval_zero]
    exact (norm_nonneg (f l x)).trans (by simpa [w.neutral h] using hf l)

lemma mono_weight (hf : WAt f w x A) (h : w ≤ v) : WAt f v x A :=
  fun l => (hf l).trans (mul_le_mul_of_nonneg_right (Wt.eval_mono l h)
    (Cost.eval_nonneg hf.nonneg l))

lemma plain (hf : WAt f w x A) : At f x A :=
  one_iff.mp (hf.mono_weight w.2.2)

lemma norm_ev (hf : WAt f w x A) : ‖ev x f‖ ≤ A.top := hf.plain.norm_ev

lemma inf (h : WAt f w x A) (h' : WAt f w x B) : WAt f w x (A ⊓ B) :=
  fun l => by
    rw [Cost.eval_inf, mul_min_of_nonneg _ _ (w.nonneg_eval l)]
    exact le_min (h l) (h' l)

lemma zero : WAt (b := b) 0 w x 0 := fun l => by simp

lemma single {i} {u : TrigonometricField b} (h : ‖u x‖ ≤ w.eval i * A.eval i) (ha : 0 ≤ A) :
    WAt (Pack.single i u) w x A := by
  intro l
  obtain rfl | hne := eq_or_ne l i
  · rw [Pack.single_self]; exact h
  · simpa [hne] using mul_nonneg (w.nonneg_eval l) (Cost.eval_nonneg ha l)

lemma embed {u : TrigonometricField b} (h : ‖u x‖ ≤ a) :
    WAt (Pack.embed u) w x (.onlyLow a) :=
  single (by rw [Wt.zero_label, Cost.eval_zero_label, one_mul]; exact h)
    (Cost.onlyLow_nonneg ((norm_nonneg _).trans h))

lemma one : WAt (b := b) 1 w x 1 := embed (norm_one (α := 𝓒)).le

lemma neg (hf : WAt f w x A) : WAt (-f) w x A :=
  fun l => by simpa using hf l

lemma algebraMap_bound {z : K} (h : ‖z‖ ≤ a) :
    WAt (algebraMap K (Packet b) z) w x (.onlyLow a) := by
  rw [Pack.algebraMap_eq]
  apply embed (u := algebraMap K (TrigonometricField b) z)
  simpa using h

lemma star (hf : WAt f w x A) : WAt (star f) w x A :=
  fun l => by simpa using hf (-l)

lemma add (hf : WAt f w x A) (hg : WAt g w x B) : WAt (f + g) w x (A ⊔ B) :=
  fun l => um_add (hf.mono le_sup_left l) (hg.mono le_sup_right l)

lemma sub (hf : WAt f w x A) (hg : WAt g w x B) : WAt (f - g) w x (A ⊔ B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : WAt f w x A) (hg : WAt g w x B) : WAt (f * g) w x (A * B) := by
  intro l
  apply norm_mul_at_le
  rintro i j rfl
  apply (norm_mul_le_of_le (hf i) (hg j)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul (w.mul_le_add i j) (Cost.mul_eval_le hf.nonneg hg.nonneg i j)
    (mul_nonneg (Cost.eval_nonneg hf.nonneg i) (Cost.eval_nonneg hg.nonneg j))
    (w.nonneg_eval _)

lemma pow (hf : WAt f w x A) (n : ℕ) : WAt (f ^ n) w x (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma smul_bound (hf : WAt f w x A) {z : K} (h : ‖z‖ ≤ a) : WAt (z • f) w x (a • A) := by
  intro l
  rw [Cost.eval_smul, mul_left_comm]
  exact norm_smul_le_of_le h (hf l)

lemma part (hf : WAt f w x A) (p : Label → Prop) : WAt (f.part p) w x A := by
  intro l
  by_cases h : p l
  · simpa [h] using hf l
  · simpa [h] using (norm_nonneg _).trans (hf l)

lemma da (hf : WAt f w x A) : WAt (da f) w x A :=
  fun l => (Label.norm_im_smul_le l (f l x)).trans (hf l)

/-- To upgrade a plain estimate to a weighted one,
only check K labels (all others are uncharged). -/
lemma of_K (h : At f x A)
    (k : ∀ i, Label.isK i → f i x ≠ 0 → ‖f i x‖ ≤ w.eval i * A.eval i) :
    WAt f w x A := by
  intro i
  by_cases hz : f i x = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (Wt.nonneg_eval ..) ((norm_nonneg _).trans (h i))
  by_cases hi : Label.isK i
  · exact k i hi hz
  · rw [Wt.neutral _ (Label.charge_eq_zero hi), one_mul]
    exact h i

lemma const_of_K (h : ∀ i, ‖f i x‖ ≤ a)
    (k : ∀ i, Label.isK i → f i x ≠ 0 → ‖f i x‖ ≤ w.eval i * a) :
    WAt f w x (.const a) := by
  refine of_K (fun i => ?_) (fun i hi he => ?_)
  · rw [Cost.eval_const]
    exact h i
  · rw [Cost.eval_const]
    exact k i hi he

lemma of_no_K (h : ‖f‖ ≤ a) (k : ∀ i, Label.isK i → f i x = 0) :
    WAt f w x (.const a) :=
  .const_of_K (fun _ => (norm_at_le ..).trans h) fun i hi ne => (ne (k i hi)).elim

end WAt

lemma isClosed_wAt (w) (x : X) (A) : IsClosed {f : Packet b | WAt f w x A} := by
  simp only [WAt, ofPred_forall]
  exact isClosed_iInter fun l =>
    isClosed_le ((TrigonometricField.continuous_apply x).comp
      (Pack.continuous_apply l)).norm continuous_const

variable {w v : X → Wt}

namespace WOver

lemma one_iff : WOver f 1 R A ↔ Over f R A := by simp [WOver, Over, WAt.one_iff]

lemma mono_weight (hf : WOver f w R A) (h : ∀ x ∈ b.dom, x ∈ R → w x ≤ v x) :
    WOver f v R A :=
  fun x hx hr => (hf x hx hr).mono_weight (h x hx hr)

lemma plain (hf : WOver f w R A) : Over f R A :=
  fun x hx hr => (hf x hx hr).plain

lemma mono (hf : WOver f w R A) (h : A ≤ B) : WOver f w R B :=
  fun x hx hr => (hf x hx hr).mono h

lemma restrict (hf : WOver f w R A) (h : S ⊆ R) : WOver f w S A :=
  fun x hx hr => hf x hx (h hr)

lemma inf (h : WOver f w R A) (h' : WOver f w R B) : WOver f w R (A ⊓ B) :=
  fun x hx hr => (h x hx hr).inf (h' x hx hr)

lemma norm (hf : WOver f w univ A) : ‖f‖ ≤ A.top :=
  norm_le_ev fun x hx => (hf x hx trivial).norm_ev

lemma norm_const (hf : WOver f w univ (.const a)) : ‖f‖ ≤ a := by
  simpa only [Cost.top, max_self] using hf.norm

lemma zero : WOver (b := b) 0 w R 0 := fun _ _ _ => .zero

lemma single {i} {u : TrigonometricField b}
    (h : ∀ x ∈ b.dom, x ∈ R → ‖u x‖ ≤ (w x).eval i * A.eval i) (ha : 0 ≤ A) :
    WOver (Pack.single i u) w R A := fun x hx hr => .single (h x hx hr) ha

lemma embed {u : TrigonometricField b} (h : ∀ x ∈ b.dom, x ∈ R → ‖u x‖ ≤ a) :
    WOver (Pack.embed u) w R (.onlyLow a) :=
  fun x hx hr => .embed (h x hx hr)

lemma one : WOver (b := b) 1 w R 1 := fun _ _ _ => .one

lemma neg (hf : WOver f w R A) : WOver (-f) w R A :=
  fun x hx hr => (hf x hx hr).neg

lemma add (hf : WOver f w R A) (hg : WOver g w R B) : WOver (f + g) w R (A ⊔ B) :=
  fun x hx hr => (hf x hx hr).add (hg x hx hr)

lemma sub (hf : WOver f w R A) (hg : WOver g w R B) : WOver (f - g) w R (A ⊔ B) :=
  fun x hx hr => (hf x hx hr).sub (hg x hx hr)

lemma add_same (hf : WOver f w R A) (hg : WOver g w R A) : WOver (f + g) w R A :=
  (hf.add hg).mono (sup_le le_rfl le_rfl)

lemma sub_same (hf : WOver f w R A) (hg : WOver g w R A) : WOver (f - g) w R A :=
  (hf.sub hg).mono (sup_le le_rfl le_rfl)

lemma mul (hf : WOver f w R A) (hg : WOver g w R B) : WOver (f * g) w R (A * B) :=
  fun x hx hr => (hf x hx hr).mul (hg x hx hr)

lemma pow (hf : WOver f w R A) (n : ℕ) : WOver (f ^ n) w R (A ^ n) :=
  fun x hx hr => (hf x hx hr).pow n

lemma smul_bound (hf : WOver f w R A) {z : K} (h : ‖z‖ ≤ a) : WOver (z • f) w R (a • A) :=
  fun x hx hr => (hf x hx hr).smul_bound h

lemma smul (hf : WOver f w R A) (z : K) : WOver (z • f) w R (‖z‖ • A) :=
  hf.smul_bound le_rfl

lemma part (hf : WOver f w R A) (p : Label → Prop) : WOver (f.part p) w R A :=
  fun x hx hr => (hf x hx hr).part p

lemma da (hf : WOver f w R A) : WOver (da f) w R A :=
  fun x hx hr => (hf x hx hr).da

lemma sum {ι : Type*} {s : Finset ι} {u : ι → Packet b} (ha : 0 ≤ A)
    (h : ∀ i ∈ s, WOver (u i) w R A) : WOver (∑ i ∈ s, u i) w R A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero.mono ha
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add_same (ih h.2)

end WOver

lemma isClosed_wOver (w) (R) (A) : IsClosed {f : Packet b | WOver f w R A} := by
  simp only [WOver, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_wAt _ x A

lemma WOver.limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Packet b}
    (h : Tendsto u l (𝓝 f)) (hu : ∀ᶠ i in l, WOver (u i) w R A) : WOver f w R A :=
  (isClosed_wOver w R A).mem_of_tendsto h hu

/-! ## Unweighted API -/

namespace At

lemma mono (hf : At f x A) (h : A ≤ B) : At f x B :=
  fun l => (hf l).trans (Cost.monotone_eval h l)

lemma of_norm (hf : ‖f‖ ≤ a) : At f x (.const a) :=
  fun l => by rw [Cost.eval_const]; exact (norm_at_le f l x).trans hf

lemma low (hf : At f x A) {l} (hl : Label.tl l = 0) : ‖f l x‖ ≤ A.lo :=
  (hf l).trans_eq (A.eval_low hl)

lemma k (hf : At f x A) {l} (hl : (Label.tl l).isK) : ‖f l x‖ ≤ A.k :=
  (hf l).trans_eq (A.eval_k hl)

private lemma asOne (hf : At f x A) : WAt f 1 x A := WAt.one_iff.mpr hf

lemma nonneg (hf : At f x A) : 0 ≤ A := hf.asOne.nonneg

lemma zero : At (b := b) 0 x 0 := fun l => by simp

lemma neg (hf : At f x A) : At (-f) x A :=
  hf.asOne.neg.plain

lemma add (hf : At f x A) (hg : At g x B) : At (f + g) x (A ⊔ B) :=
  (hf.asOne.add hg.asOne).plain

lemma sub (hf : At f x A) (hg : At g x B) : At (f - g) x (A ⊔ B) :=
  (hf.asOne.sub hg.asOne).plain

lemma mul (hf : At f x A) (hg : At g x B) : At (f * g) x (A * B) :=
  (hf.asOne.mul hg.asOne).plain

lemma smul_bound (hf : At f x A) {z : K} (h : ‖z‖ ≤ a) : At (z • f) x (a • A) :=
  (hf.asOne.smul_bound h).plain

end At

namespace Over

lemma at_mem (hf : Over f R A) (hx : x ∈ b.dom) (hr : x ∈ R) : At f x A := hf x hx hr

lemma mono (hf : Over f R A) (h : A ≤ B) : Over f R B :=
  fun x hx hr => (hf x hx hr).mono h

lemma restrict (hf : Over f R A) (h : S ⊆ R) : Over f S A :=
  fun x hx hr => hf x hx (h hr)

lemma of_norm (hf : ‖f‖ ≤ a) : Over f R (.const a) :=
  fun _ _ _ => .of_norm hf

lemma norm (hf : Over f univ A) : ‖f‖ ≤ A.top :=
  (WOver.one_iff.mpr hf).norm

lemma norm_const (hf : Over f univ (.const a)) : ‖f‖ ≤ a :=
  (WOver.one_iff.mpr hf).norm_const

lemma zero : Over (b := b) 0 R 0 := fun _ _ _ => .zero

lemma neg (hf : Over f R A) : Over (-f) R A :=
  fun x hx hr => (hf x hx hr).neg

lemma add (hf : Over f R A) (hg : Over g R B) : Over (f + g) R (A ⊔ B) :=
  fun x hx hr => (hf x hx hr).add (hg x hx hr)

lemma add_same (hf : Over f R A) (hg : Over g R A) : Over (f + g) R A :=
  (hf.add hg).mono (sup_le le_rfl le_rfl)

lemma mul (hf : Over f R A) (hg : Over g R B) : Over (f * g) R (A * B) :=
  fun x hx hr => (hf x hx hr).mul (hg x hx hr)

lemma smul_bound (hf : Over f R A) {z : K} (h : ‖z‖ ≤ a) : Over (z • f) R (a • A) :=
  fun x hx hr => (hf x hx hr).smul_bound h

lemma smul (hf : Over f R A) (z : K) : Over (z • f) R (‖z‖ • A) :=
  hf.smul_bound le_rfl

end Over

lemma isClosed_over (R) (A) : IsClosed {f : Packet b | Over f R A} := by
  simpa only [WOver.one_iff] using isClosed_wOver (b := b) 1 R A

end Packet

/-! ## Shorthand for uniform component costs -/

open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a : Tile X} {f g : Packet a} {u : X → Wt} {R : Set X} {k l : ℝ}

namespace Packet.WOver

lemma le (hf : WOver f u R (.const k)) (h : k ≤ l) : WOver f u R (.const l) :=
  hf.mono (Cost.const_le_const h)

lemma cadd (hf : WOver f u R (.const k)) (hg : WOver g u R (.const l)) :
    WOver (f + g) u R (.const (max k l)) := hf.add hg

lemma csub (hf : WOver f u R (.const k)) (hg : WOver g u R (.const l)) :
    WOver (f - g) u R (.const (max k l)) := hf.sub hg

lemma cmul (hf : WOver f u R (.const k)) (hg : WOver g u R (.const l)) :
    WOver (f * g) u R (.const (k * l)) :=
  (hf.mul hg).mono (Cost.const_product _ _).le

lemma cone : WOver (1 : Packet a) u R (.const 1) :=
  one.mono ⟨le_rfl, zero_le_one, zero_le_one⟩

lemma cpow (hf : WOver f u R (.const k)) (n : ℕ) :
    WOver (f ^ n) u R (.const (k ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact cone
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.cmul hf

end HarmonicTransfer.Packet.WOver

end

end OAI.MathematicalPhysics.NavierStokes
