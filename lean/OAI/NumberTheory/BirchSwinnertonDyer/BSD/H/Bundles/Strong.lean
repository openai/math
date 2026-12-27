module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Frame
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calls


@[expose] public noncomputable section

/-!
## Tilting frames
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

namespace Degree

/-- Grade of a cut in an interval. -/
def piece (a b : X) [Fact (a ≤ b)] (x : X) : Icc a b :=
  ⟨a ⊔ b ⊓ x, le_sup_left, sup_le Fact.out inf_le_left⟩

variable (a b : X) [Fact (a ≤ b)]

omit [BoundedOrder X] [MetricSpace X] [LengthLattice X] in
@[simp] theorem piece_coe (x : Icc a b) : piece a b x = x := by
  ext
  change a ⊔ b ⊓ x.val = x.val
  rw [inf_eq_right.mpr x.property.2, sup_eq_right.mpr x.property.1]

theorem size_inf_piece (x : Icc a b) (y : X) :
    size (x ⊓ piece a b y) = size (x.val ⊓ y) - size (a ⊓ y) := by
  change size (x.val ⊓ (a ⊔ b ⊓ y)) - size a = _
  rw [sup_comm, ← inf_sup_assoc_of_le _ x.property.1, ← inf_assoc, inf_eq_left.mpr x.property.2]
  have h := size_inf_add_size_sup (x.val ⊓ y) a
  rw [inf_comm _ a, ← inf_assoc, inf_eq_left.mpr x.property.1] at h
  linarith only [h]

theorem score_piece (x : Icc a b) (p : Tilt X) :
    (p.via (piece a b)).score x = p.score x.val - p.score a := by
  induction p with
  | nil => simp
  | cons i p ih => rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,Tilt.score_cons,
      ih,size_inf_piece]; ring

variable {a b}
theorem tilt_interval (D : Degree X) (p : Tilt X) (ha : D.Rat a) (hb : D.Rat b) :
    (D.tilt p).interval (ha.tilt p) (hb.tilt p) = (D.interval ha hb).tilt (p.via (piece a b)) := by
  ext x
  rw [interval_apply, tilt_apply, tilt_apply, interval_apply, score_piece,
    tilt_val D p ha, add_assoc, add_assoc, ← WithBot.coe_add, ← WithBot.coe_add]
  congr 2
  ring

theorem tilt_interval' (D : Degree X) (p : Tilt (Icc a b)) (ha : D.Rat a) (hb : D.Rat b) :
    (D.tilt (p.via Subtype.val)).interval (ha.tilt _) (hb.tilt _) = (D.interval ha hb).tilt p := by
  rw [tilt_interval,Tilt.via_via,show piece a b ∘ Subtype.val = id from funext (piece_coe a b),Tilt.via_id]

end Degree

variable {l : X → Z} {r : Y → Z}

namespace FrameOps

variable (F : FrameOps l r)
include F

theorem score_left (p : Tilt X) (x : X) (y : Y) :
    (p.via l).score (l x ⊓ r y) = p.score x * size y := by
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [Tilt.via_cons, Tilt.score_cons,Tilt.score_cons,ih,
      inf_right_comm, ← F.l_inf,F.rect]; ring

theorem score (p : Tilt X) (q : Tilt Y) (x : X) (y : Y) :
    Tilt.score (p.via l ++ q.via r) (l x ⊓ r y) = p.score x * size y + size x * q.score y := by
  rw [Tilt.score_append,F.score_left, inf_comm, F.swap.score_left,mul_comm (q.score y)]

end FrameOps

private theorem tilt_splice (P : Degree Z) (a b c d : Tilt Z) :
    (P.tilt (a++b)).tilt (c++d) = P.tilt ((a++c)++(b++d)) := by
  ext
  simp only [Degree.tilt_apply,Tilt.score_append,add_assoc, ← WithBot.coe_add]
  rw [add_left_comm (b.score _)]

namespace Frame
variable {D : Degree X} {E : Degree Y} {P : Degree Z} (F : Frame D E P l r)
include F

theorem tilt (p : Tilt X) (q : Tilt Y) :
    Frame (D.tilt p) (E.tilt q) (P.tilt (p.via l ++ q.via r)) l r where
  toFrameOps := F.toFrameOps
  lower_l x hx := by
    replace hx := (D.tilt_rat p x).mp hx
    have s := F.toFrameOps.score p q x ⊤
    rw [F.r_top,inf_top_eq] at s
    rw [((F.l_rat hx).tilt _).le_iff,
      D.tilt_val p hx, E.tilt_val q E.rat_top, P.tilt_val _ (F.l_rat hx),s]
    linarith only [(F.l_rat hx).le_iff.mp (F.lower_l x hx)]
  lower_r y hy := by
    replace hy := (E.tilt_rat q y).mp hy
    have s := F.toFrameOps.score p q ⊤ y
    rw [F.l_top,top_inf_eq] at s
    rw [((F.r_rat hy).tilt _).le_iff,
      D.tilt_val p D.rat_top, E.tilt_val q hy, P.tilt_val _ (F.r_rat hy),s]
    linarith only [(F.r_rat hy).le_iff.mp (F.lower_r y hy)]
  upper p' q' s := by
    rw [tilt_splice, ← Tilt.via_append, ← Tilt.via_append, D.tilt_tilt, E.tilt_tilt]
    exact F.upper _ _ s

end Frame
end BSD.H.Bundles

/-!
## Isolating a rational interval by a large tilt

Add two intersection scores (at endpoints), subtract price. As the
weight grows, the maximum approaches the constrained maximum. The proof
by subdivision applies also inside an integral against another slope law.
-/

namespace BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

namespace Degree

variable {D : Degree X} {a b : X} [Fact (a ≤ b)] (ha : D.Rat a) (hb : D.Rat b)

theorem le_interval_call {x : X} (h : a ≤ x) (k : x ≤ b) (hx : D.Rat x) (s : ℝ) :
    (D.val x - D.val a) - s * (size x - size a) ≤ (D.interval ha hb).call s := by
  let x' : Icc a b := ⟨x,h,k⟩
  have w := Degree.le_call ((D.interval_rat ha hb x').mpr hx) s
  rw [interval_val _ _ _ hx] at w
  exact w

theorem interval_call_le {s v : ℝ}
    (h : ∀ x, a ≤ x → x ≤ b → D.Rat x →
      (D.val x - D.val a) - s * (size x - size a) ≤ v) :
    (D.interval ha hb).call s ≤ v := by
  apply call_le
  intro x hx
  replace hx := (D.interval_rat ..).mp hx
  rw [interval_val _ _ _ hx]
  exact h x x.property.1 x.property.2 hx

theorem charge {z : X} (hz : D.Rat z) (h : z ≤ b) (s : ℝ) :
    (D.val z - D.val (z ⊓ a)) - s * (size z - size (z ⊓ a)) ≤ (D.interval ha hb).call s := by
  have w := le_interval_call ha hb le_sup_right
    (sup_le h Fact.out) (hz.sup ha) s
  linarith only [w, val_super hz ha, congrArg (s * ·) (size_inf_add_size_sup z a)]


def gate {α : Type*} (a b : α) (n : ℝ≥0) : Tilt α := [(a,n),(b,n)]

omit [Fact (a ≤ b)] in
theorem gate_score (n : ℝ≥0) (x : X) :
    (gate a b n).score x = n * size (x ⊓ a) + n * size (x ⊓ b) := by
  simp [gate]

variable [Fact (⊥ ≤ a)] [Fact (b ≤ ⊤)] in
private theorem gate_upper (n : ℝ≥0) (s : ℝ) :
    (D.tilt (gate a b n)).call (s+n) ≤
    (D.interval ha hb).call s + (D.val a - s * size a) + n * size a +
    ((D.interval D.rat_bot ha).put (s-n) + (D.interval hb D.rat_top).call (s+n)) := by
  apply call_le
  intro x hx
  replace hx := (D.tilt_rat ..).mp hx
  have u := charge hb D.rat_top hx le_top (s+n)
  have m := charge ha hb (hx.inf hb) inf_le_right s
  have d := le_interval_call D.rat_bot ha bot_le inf_le_right (hx.inf ha) (s-n)
  rw [inf_assoc,inf_eq_right.mpr (Fact.out : a ≤ b)] at m
  rw [val_bot,size_bot] at d
  rw [tilt_val _ _ hx,gate_score,put,interval_top,val_bot,size_Icc,size_bot]
  change _ ≤ _ + (( _ - (_ - (s-n) * (size a - 0))) + _)
  linarith only [u,m,d]

theorem gate_lower (n : ℝ≥0) (s : ℝ) :
    (D.interval ha hb).call s + (D.val a - s * size a) + n * size a ≤
    (D.tilt (gate a b n)).call (s+n) := by
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le]
  apply interval_call_le
  intro x h k hx
  have w := le_call (hx.tilt (gate a b n)) (s+n)
  rw [tilt_val _ _ hx, gate_score, inf_eq_right.mpr h, inf_eq_left.mpr k] at w
  linarith only [w]

omit [Fact (a ≤ b)] in
private theorem gate_le (n : ℝ≥0) (s : ℝ) :
    (D.tilt (gate a b n)).call (s+n) - n*size a ≤ D.call s := by
  rw [sub_le_iff_le_add]
  apply call_le
  intro x hx
  replace hx := (D.tilt_rat ..).mp hx
  rw [tilt_val _ _ hx,gate_score]
  linarith only [le_call hx s,
    mul_le_mul_of_nonneg_left (size_mono (inf_le_right : x ⊓ a ≤ a)) n.coe_nonneg,
    mul_le_mul_of_nonneg_left (size_mono (inf_le_left : x ⊓ b ≤ x)) n.coe_nonneg]


variable [CompleteSpace X]

theorem gate_limit (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (D.tilt (gate a b n)).call (s+n) - n*size a) atTop
      (𝓝 ((D.interval ha hb).call s + (D.val a - s*size a))) := by
  have : Fact (⊥ ≤ a) := ⟨bot_le⟩
  have : Fact (b ≤ ⊤) := ⟨le_top⟩
  let A := D.interval D.rat_bot ha
  let B := D.interval hb D.rat_top
  let v := (D.interval ha hb).call s + (D.val a - s*size a)
  have p : Tendsto (fun n : ℕ ↦ s - n) atTop atBot :=
    tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have q : Tendsto (fun n : ℕ ↦ s+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have u : Tendsto (fun n : ℕ ↦ v + (A.put (s-n) + B.call (s+n))) atTop (𝓝 v) := by
    simpa using! ((A.lim_put.comp p).add (B.lim_call.comp q)).const_add v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u ?_ ?_
  · intro n
    simpa using le_sub_iff_add_le.mpr (gate_lower ha hb n s)
  · intro n
    have h := gate_upper ha hb n s
    rw [NNReal.coe_natCast] at h
    unfold A B v
    linarith only [h]

open MeasureTheory

variable [CompleteSpace Y]

theorem gate_conv_limit (E : Degree Y) (s : ℝ) :
    Tendsto (fun n : ℕ ↦
      (D.tilt (gate a b n)).conv E (s+n) - n * size a * size (⊤ : Y)) atTop
      (𝓝 ((D.interval ha hb).conv E s +
        ((D.val a - s * size a) * size (⊤ : Y) + size a * E.val ⊤))) := by
  let k (t : ℝ) := D.val a - s * size a + size a * t
  let F (n : ℕ) (t : ℝ) := (D.tilt (gate a b n)).call (s+n-t) - n * size a
  let f (t : ℝ) := (D.interval ha hb).call (s-t) + k t
  have ki : Integrable k E.law := (integrable_const _).add (E.integrable.const_mul _)
  have eq (t : ℝ) : k t = D.val a - (s-t)*size a := by unfold k; ring
  have h : Tendsto (fun n ↦ ∫ t, F n t ∂E.law) atTop (𝓝 (∫ t, f t ∂E.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ D.call (s-t) + |k t|)
      (fun n ↦ (((D.tilt _).conv_integrable E _).sub (integrable_const _)).aestronglyMeasurable)
      ((D.conv_integrable E s).add ki.abs)
      (fun n ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ ?_)
    · have hu := gate_le (D := D) (a := a) (b := b) n (s-t)
      have hl := gate_lower ha hb n (s-t)
      rw [NNReal.coe_natCast, show s-t + n = s+n-t from by ring] at hu hl
      unfold F
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith only [hl, eq t, neg_abs_le (k t), D.call_nonneg (s-t),
          (D.interval ha hb).call_nonneg (s-t)]
      · exact hu.trans (le_add_of_nonneg_right (abs_nonneg _))
    · unfold F f
      rw [eq]
      refine (gate_limit ha hb (s-t)).congr fun n ↦ ?_
      rw [show s-t + n = s+n-t from by ring]
  unfold f at h
  rw [integral_add ((D.interval ha hb).conv_integrable E _) ki] at h
  unfold k at h
  rw [integral_add (integrable_const _) (E.integrable.const_mul _), integral_const_mul,
    Degree.integral, integral_const, E.law_univ, smul_eq_mul, mul_comm (size (⊤ : Y))] at h
  unfold F at h
  refine h.congr fun n ↦ ?_
  rw [integral_sub ((D.tilt _).conv_integrable E _) (integrable_const _),
    integral_const, E.law_univ, smul_eq_mul, mul_comm (size (⊤ : Y))]
  rfl

end Degree

open Degree

namespace Separation

variable [CompleteSpace X] [CompleteSpace Y]
  {D : Degree X} {E : Degree Y} {P : Degree Z} {l : X → Z}
  (size_l : ∀ x, size (l x) = size x * size (⊤ : Y))
  (upper : ∀ (p : Tilt X) s, (P.tilt (p.via l)).call s ≤ (D.tilt p).conv E s)

include size_l upper

theorem isolate {a b : X} [Fact (a ≤ b)] (ha : D.Rat a) (hb : D.Rat b)
    {z : Z} (hz : P.Rat z) (al : l a ≤ z) (bl : z ≤ l b) (s : ℝ) :
    P.val z - s*size z ≤ (D.interval ha hb).conv E s +
      ((D.val a - s * size a) * size (⊤ : Y) + size a * E.val ⊤) := by
  refine ge_of_tendsto' (gate_conv_limit ha hb E s) fun n ↦ ?_
  have h := (le_call (hz.tilt ((gate a b n).via l)) (s+n)).trans (upper _ _)
  have g : (gate a b n).via l = gate (l a) (l b) n := rfl
  rw [tilt_val _ _ hz, g, gate_score, inf_eq_right.mpr al, inf_eq_left.mpr bl,
    size_l, NNReal.coe_natCast] at h
  linarith only [h]

theorem cylinder {x : X} (hx : D.Rat x) (hl : P.Rat (l x)) :
    P.val (l x) ≤ D.val x * size (⊤ : Y) + size x * E.val ⊤ := by
  have : Fact (x ≤ x) := ⟨le_rfl⟩
  have h := isolate size_l upper hx hx hl le_rfl le_rfl 0
  have e s : (D.interval hx hx).call s = 0 := by
    refine le_antisymm (interval_call_le hx hx ?_) ((D.interval hx hx).call_nonneg _)
    rintro y h k hy
    simp [k.antisymm h]
  simpa [conv,e] using h

end Separation

namespace Frame

variable [CompleteSpace X] [CompleteSpace Y]
  {D : Degree X} {E : Degree Y} {P : Degree Z}
  {l : X → Z} {r : Y → Z}
  (F : Frame D E P l r)

include F

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem upper_l (p : Tilt X) (s : ℝ) :
    (P.tilt (p.via l)).call s ≤ (D.tilt p).conv E s := by
  simpa using F.upper p [] s

theorem val_l {x : X} (hx : D.Rat x) :
    P.val (l x) = D.val x * size (⊤ : Y) + size x * E.val ⊤ :=
  (Separation.cylinder F.toFrameOps.size_l F.upper_l hx (F.l_rat hx)).antisymm
    ((F.l_rat hx).le_iff.mp (F.lower_l x hx))

theorem val_r {y : Y} (hy : E.Rat y) :
    P.val (r y) = D.val ⊤ * size y + size (⊤ : X) * E.val y := by
  rw [F.swap.val_l hy]
  ring

theorem left_call {a b : X} [Fact (a ≤ b)] [Fact (l a ≤ l b)]
    (ha : D.Rat a) (hb : D.Rat b) (s : ℝ) :
    (P.interval (F.l_rat ha) (F.l_rat hb)).call s ≤ (D.interval ha hb).conv E s := by
  refine interval_call_le _ _ fun z al bl hz ↦ ?_
  rw [F.val_l ha, F.toFrameOps.size_l]
  linarith only [Separation.isolate F.toFrameOps.size_l F.upper_l ha hb hz al bl s]

end Frame
end BSD.H.Bundles

/-!
## Frame on a left interval

Cylinder degrees follow on the left by restriction. On the right, the
upper bounds follow from the restricted call inequality via another
large tilt; for prefix and suffix, the lower bounds then follow from
supermodularity. In particular rectangle degrees in the original frame
are exact.
-/

namespace BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

open Degree

variable {D : Degree X} {E : Degree Y} {P : Degree Z}
  {l : X → Z} {r : Y → Z}

namespace FrameOps

variable (F : FrameOps l r) {a b : X} [Fact (a ≤ b)] [Fact (l a ≤ l b)]

/-- Left cylinder on a left interval. -/
def left (x : Icc a b) : Icc (l a) (l b) :=
  ⟨l x, F.l_mono x.property.1, F.l_mono x.property.2⟩

/-- Right cylinder on a left interval. -/
def right (_F : FrameOps l r) (a b : X) [Fact (l a ≤ l b)] (y : Y) : Icc (l a) (l b) :=
  piece (l a) (l b) (r y)

private theorem left_rect (x : Icc a b) (y : Y) :
    size (F.left x ⊓ F.right a b y) = size x * size y := by
  rw [right,size_inf_piece]
  change size (l x ⊓ r y) - _ = _
  rw [F.rect,F.rect,size_Icc]
  ring

private theorem left_top :
    F.left (⊤ : Icc a b) = ⊤ := rfl

private theorem right_size (y : Y) :
    size (F.right a b y) = size (⊤ : Icc a b) * size y := by
  rw [← F.left_rect,F.left_top,top_inf_eq]

omit [Fact (a ≤ b)] in
private theorem right_sup (y y' : Y) :
    F.right a b (y ⊔ y') = F.right a b y ⊔ F.right a b y' := by
  have e : (l b ⊓ r y) ⊔ (l b ⊓ r y') = l b ⊓ r (y ⊔ y') := by
    apply eq_of_le_of_size_eq <| sup_le (inf_le_inf le_rfl (F.r_mono le_sup_left))
      (inf_le_inf le_rfl (F.r_mono le_sup_right))
    have s := size_inf_add_size_sup (l b ⊓ r y) (l b ⊓ r y')
    rw [inf_inf_inf_comm, inf_idem, ← F.r_inf, F.rect,F.rect,F.rect] at s
    rw [F.rect]
    linarith only [s, congrArg (size b * ·) (size_inf_add_size_sup y y')]
  ext
  change l a ⊔ l b ⊓ r (y ⊔ y') = (l a ⊔ l b ⊓ r y) ⊔ (l a ⊔ l b ⊓ r y')
  rw [sup_sup_sup_comm, sup_idem,e]

theorem restrict : FrameOps (F.left (a := a) (b := b)) (F.right a b) where
  l_inf x x' := Subtype.ext (F.l_inf _ _)
  l_sup x x' := Subtype.ext (F.l_sup _ _)
  l_top := F.left_top
  r_inf y y' := by
    have mono : Monotone (F.right a b) := by
      intro y y' h
      rw [← sup_eq_right, ← F.right_sup, sup_eq_right.mpr h]
    apply eq_of_le_of_size_eq (le_inf (mono inf_le_left) (mono inf_le_right))
    have h := size_inf_add_size_sup (F.right a b y) (F.right a b y')
    rw [← F.right_sup,F.right_size,F.right_size,F.right_size] at h
    rw [F.right_size]
    linarith only [h, congrArg (size (⊤ : Icc a b) * ·) (size_inf_add_size_sup y y')]
  r_sup := F.right_sup
  r_top := by
    ext
    change l a ⊔ l b ⊓ r ⊤ = l b
    rw [F.r_top,inf_top_eq,sup_eq_right.mpr Fact.out]
  rect := F.left_rect

omit [Fact (a ≤ b)] in
theorem via_piece (p : Tilt (Icc a b)) (q : Tilt Y) :
    Tilt.via ((p.via Subtype.val).via l ++ q.via r) (piece (l a) (l b))
      = p.via F.left ++ q.via (F.right a b) := by
  rw [Tilt.via_append,Tilt.via_via,Tilt.via_via,Tilt.via_via]
  have : (piece (l a) (l b) ∘ l) ∘ Subtype.val = F.left := by
    funext x; exact piece_coe _ _ (F.left x)
  rw [this]; rfl

end FrameOps

namespace Frame

variable [CompleteSpace X] [CompleteSpace Y]
  (F : Frame D E P l r)
  {a b : X} [Fact (a ≤ b)] [Fact (l a ≤ l b)] (ha : D.Rat a) (hb : D.Rat b)

omit [CompleteSpace X] [CompleteSpace Y] [Fact (a ≤ b)] in
private theorem right_rat {y : Y} (hy : E.Rat y) :
    (P.interval (F.l_rat ha) (F.l_rat hb)).Rat (F.right a b y) :=
  (P.interval_rat ..).mpr <| (F.l_rat ha).sup ((F.l_rat hb).inf (F.r_rat hy))

private theorem restrict_upper (p : Tilt (Icc a b)) (q : Tilt Y) (s : ℝ) :
    ((P.interval (F.l_rat ha) (F.l_rat hb)).tilt
      (p.via F.left ++ q.via (F.right a b))).call s ≤
      ((D.interval ha hb).tilt p).conv (E.tilt q) s := by
  rw [← F.via_piece, ← P.tilt_interval, ← D.tilt_interval']
  exact (F.tilt (p.via Subtype.val) q).left_call _ _ _

include F ha hb
omit [Fact (l a ≤ l b)] in
private theorem right_upper {y : Y} (hy : E.Rat y) :
    P.val (l a ⊔ (l b ⊓ r y)) - P.val (l a) ≤
    (D.val b - D.val a) * size y + (size b - size a) * E.val y := by
  have : Fact (l a ≤ l b) := ⟨F.l_mono Fact.out⟩
  have h :
      (P.interval (F.l_rat ha) (F.l_rat hb)).val (F.right a b y) ≤
      E.val y * size (⊤ : Icc a b) + size y * (D.interval ha hb).val ⊤ := by
    refine Separation.cylinder F.toFrameOps.restrict.swap.size_l ?_ hy (F.right_rat ha hb hy)
    intro q s
    rw [Degree.conv_comm]
    simpa using F.restrict_upper ha hb [] q s
  rw [interval_top,interval_val _ _ _ ((P.interval_rat ..).mp (F.right_rat ha hb hy))] at h
  rw [add_comm,mul_comm _ (E.val y),mul_comm _ (size y)]
  exact h

omit ha hb

theorem val_rect {x : X} {y : Y} (hx : D.Rat x) (hy : E.Rat y) :
    P.val (l x ⊓ r y) = D.val x * size y + size x * E.val y := by
  have : Fact (⊥ ≤ x) := ⟨bot_le⟩
  have : Fact (x ≤ ⊤) := ⟨le_top⟩
  have h := F.right_upper D.rat_bot hx hy
  have k := F.right_upper hx D.rat_top hy
  rw [F.l_bot,bot_sup_eq,val_bot,val_bot,size_bot] at h
  rw [F.l_top,top_inf_eq] at k
  linarith only [h,k,val_super (F.l_rat hx) (F.r_rat hy), F.val_r hy]

include ha hb
omit [Fact (l a ≤ l b)] in
theorem right_eq {y : Y} (hy : E.Rat y) :
    P.val (l a ⊔ (l b ⊓ r y)) - P.val (l a) =
    (D.val b - D.val a) * size y + (size b - size a) * E.val y := by
  refine le_antisymm (F.right_upper ha hb hy) ?_
  have h := val_super (F.l_rat ha) ((F.l_rat hb).inf (F.r_rat hy))
  rw [← inf_assoc, inf_eq_left.mpr (F.l_mono (Fact.out : a ≤ b)),
    F.val_rect ha hy, F.val_rect hb hy] at h
  linarith only [h]

theorem restrict :
    Frame (D.interval ha hb) E (P.interval (F.l_rat ha) (F.l_rat hb))
      F.left (F.right a b) where
  toFrameOps := F.toFrameOps.restrict
  lower_l x hx := by
    replace hx := (D.interval_rat ..).mp hx
    rw [interval_val _ _ _ hx,interval_apply,size_Icc]
    change _ ≤ P (l x) + ↑(-P.val (l a))
    rw [← (F.l_rat hx).coe, ← WithBot.coe_add, WithBot.coe_le_coe,
      F.val_l hx,F.val_l ha]
    exact le_of_eq (by ring)
  lower_r y hy := by
    rw [(F.right_rat ha hb hy).le_iff,
      interval_val _ _ _ ((P.interval_rat ..).mp (F.right_rat ha hb hy)),interval_top]
    exact (F.right_eq ha hb hy).ge
  upper := F.restrict_upper ha hb

end Frame
end BSD.H.Bundles

/-!
## Equality to convolution

Fill in product rectangles of opposing slope thresholds; the increments
bound the integral of section calls from below. To avoid choosing a
partition, we phrase it as a two-point increment inequality.
-/

namespace BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

open Degree MeasureTheory

namespace Frame

variable [CompleteSpace X] [CompleteSpace Y]
  {D : Degree X} {E : Degree Y} {P : Degree Z}
  {l : X → Z} {r : Y → Z} (F : Frame D E P l r)

private def window (_F : Frame D E P l r) (s t : ℝ) :=
  {z | P.Rat z ∧ l (D.level t) ⊓ r (E.level (s-t)) ≤ z ∧ z ≤ l (D.level t)}

private def budget (s t : ℝ) :=
  sSup ((fun z ↦ P.val z - s*size z) '' F.window s t)

private theorem rect_mem (s t : ℝ) :
    l (D.level t) ⊓ r (E.level (s-t)) ∈ F.window s t :=
  ⟨(F.l_rat (D.rat_level _)).inf (F.r_rat (E.rat_level _)),le_rfl,inf_le_left⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem budget_ge {s t : ℝ} {z : Z} (hz : z ∈ F.window s t) :
    P.val z - s*size z ≤ F.budget s t :=
  le_csSup ⟨P.call s, by rintro _ ⟨z',h,rfl⟩; exact le_call h.1 s⟩ ⟨z,hz,rfl⟩

private theorem budget_le {s t u : ℝ}
    (h : ∀ z ∈ F.window s t, P.val z - s*size z ≤ u) :
    F.budget s t ≤ u :=
  csSup_le ⟨_,_,F.rect_mem s t,rfl⟩ (by rintro _ ⟨z,hz,rfl⟩; exact h z hz)

private theorem budget_nonneg (s t : ℝ) : 0 ≤ F.budget s t := by
  apply le_trans _ (F.budget_ge (F.rect_mem s t))
  rw [F.val_rect (D.rat_level _) (E.rat_level _),F.rect]
  have a := ((D.call_nonneg t).trans_eq (D.wins_level t).2.symm)
  have b := ((E.call_nonneg (s-t)).trans_eq (E.wins_level (s-t)).2.symm)
  linarith only [mul_nonneg a (size_nonneg (E.level (s-t))),
    mul_nonneg (size_nonneg (D.level t)) b]

private theorem budget_diff (s : ℝ) {x y : ℝ} (h : x ≤ y) :
    F.budget s y + (size (D.level x) - size (D.level y)) * E.call (s-x) ≤ F.budget s x := by
  rw [← le_sub_iff_add_le]
  refine F.budget_le fun z hz ↦ ?_
  let W := l (D.level x) ⊓ r (E.level (s-x))
  have hw : W ∈ F.window s x := F.rect_mem s x
  have k := F.l_mono (D.level_anti h)
  have k' := F.r_mono (E.level_anti (sub_le_sub_left h s))
  have m : z ⊔ W ∈ F.window s x :=
    ⟨hz.1.sup hw.1, le_sup_right, sup_le (hz.2.2.trans k) hw.2.2⟩
  have e : z ⊓ W = l (D.level y) ⊓ r (E.level (s-x)) :=
    le_antisymm (inf_le_inf hz.2.2 inf_le_right)
      (le_inf ((inf_le_inf le_rfl k').trans hz.2.1) (inf_le_inf k le_rfl))
  have d := val_super hz.1 hw.1
  rw [e,F.val_rect (D.rat_level _) (E.rat_level _)] at d
  unfold W at d
  rw [F.val_rect (D.rat_level _) (E.rat_level _)] at d
  have t := size_inf_add_size_sup z W
  rw [e,F.rect] at t
  unfold W at t; rw [F.rect] at t
  have g := (le_call (D.rat_level y) x).trans_eq (D.wins_level x).2.symm
  rw [← (E.wins_level (s-x)).2]
  unfold W at m
  linarith only [F.budget_ge m,d,congrArg (s * ·) t,
    mul_le_mul_of_nonneg_right g (size_nonneg (E.level (s-x)))]

include F

private theorem compact (s : ℝ) {a b : ℝ} (h : a ≤ b) :
    ∫ t in Ici a \ Ici b, E.call (s-t) ∂D.law ≤ P.call s := by
  let f := F.budget s
  let g (t : ℝ) := ∫ z in Ici t, E.call (s-z) ∂D.law
  let d (t : ℝ) := -(size (D.level t) * size (⊤ : Y))
  have u := E.conv_integrable D s
  have e {x y : ℝ} (k : x ≤ y) :
      (∫ t in Ici x \ Ici y, E.call (s-t) ∂D.law) = g x - g y :=
    setIntegral_sdiff measurableSet_Ici u.integrableOn (Ici_subset_Ici.mpr k)
  rw [e h]
  suffices f b - f a ≤ g b - g a by
    have l : f a ≤ P.call s := F.budget_le fun _ hz ↦ le_call hz.1 s
    have m : 0 ≤ f b := F.budget_nonneg s b
    linarith only [l,m,this]
  apply P2.incr_le_incr f g d h
  intro x y _ k _
  have i : g x - g y ≤ (size (D.level x) - size (D.level y)) * E.call (s-y) := by
    rw [← e k.le, ← law_Ici, ← law_Ici,
      ← measureReal_sdiff (Ici_subset_Ici.mpr k.le) measurableSet_Ici,
      ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on u.integrableOn (integrable_const _).integrableOn
      (measurableSet_Ici.diff measurableSet_Ici) fun t ht ↦
      E.call_anti (sub_le_sub_left (not_le.mp ht.2).le s)
  have j := mul_le_mul_of_nonneg_left (E.call_sub_le (sub_le_sub_left k.le s))
    (sub_nonneg.mpr (size_mono (D.level_anti k.le)))
  unfold f d
  linarith only [i,j,F.budget_diff s k.le]

theorem call_eq (s : ℝ) : P.call s = D.conv E s := by
  refine le_antisymm (F.call_le s) ?_
  rw [conv_comm]
  let B (t : ℝ) := Ici (-t) \ Ici t
  have h : ⋃ t, B t = univ := by
    ext x; rw [mem_iUnion, iff_true_intro (mem_univ x), iff_true]
    use |x| + 1
    constructor
    · change -(|x|+1) ≤ x; linarith [neg_abs_le x]
    · change ¬ |x| + 1 ≤ x; linarith [le_abs_self x]
  have m : Monotone B := fun _ _ k ↦
    sdiff_subset_sdiff (Ici_subset_Ici.mpr (neg_le_neg k)) (Ici_subset_Ici.mpr k)
  have t := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ici.diff measurableSet_Ici)
    m (E.conv_integrable D s).integrableOn
  rw [h,setIntegral_univ] at t
  apply le_of_tendsto t
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact F.compact s ((neg_nonpos.mpr ht).trans ht)

theorem law_eq [CompleteSpace Z] : P.law = D.law ∗ E.law :=
  P.law_eq (D.law_conv_integrable E) fun _ ↦ by rw [F.call_eq,law_conv]

end Frame
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
