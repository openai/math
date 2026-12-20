module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Tint

/-!
# The conditioning lens: changing the auxiliary shape

Within a trial, pick an interval in an auxiliary symbol H, with
endpoints whose degrees cylinderize exactly. Tilt on H. We build
new cut lattices over the same wiring: on symbol A take the
cylinderized interval on H*A. Degrees are tilted by the
cylinderized tilt, then recentered (to ensure top-degree
consistency); lengths and degrees both renormalized by interval
width.

This file handles single-symbol structure. The action, trial laws
and scoring come separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P}
variable {H A B C : S.Obj}

/-- Cut with exact cylinder degree. -/
structure SharpCut (Q : Carpet S) (x : Q.Cut H) : Prop where
  reg : Q.Reg x
  right (A : S.Obj) : Q.deg (Q.right x A) = Q.deg x * Q.rk A + len x * Q.total A

lemma Trial.sharp_bot (T : Trial σ) (H) : T.Q.SharpCut (⊥ : T.Q.Cut H) :=
  ⟨T.Q.reg_bot _, fun A => by simp [len_bot_eq]⟩

lemma Trial.sharp_top (T : Trial σ) (H) : T.Q.SharpCut (⊤ : T.Q.Cut H) :=
  ⟨T.Q.reg_top _, fun A => by rw [T.Q.right_top]; exact T.total_mul H A⟩

lemma Cylinders.sharp {Q : Carpet S} (h : Q.Cylinders) {x : Q.Cut H} (hx : Q.Reg x) :
    Q.SharpCut x := ⟨hx, h.right hx⟩

structure Lens (T : Trial σ) (H : S.Obj) where
  s : Tint (T.Q.Cut H)
  a : T.Q.Cut H
  b : T.Q.Cut H
  sha : T.Q.SharpCut a
  shb : T.Q.SharpCut b
  le : a ≤ b
  lt : len a < len b

namespace Lens

variable {T : Trial σ} (L : Lens T H)

def width := len L.b - len L.a

lemma pos : 0 < L.width := sub_pos.mpr L.lt

def price := ((T.Q.dyed L.s).deg L.b - (T.Q.dyed L.s).deg L.a) / L.width

lemma price_mul :
    L.price * L.width = (T.Q.dyed L.s).deg L.b - (T.Q.dyed L.s).deg L.a :=
  div_mul_cancel₀ _ L.pos.ne'

lemma bounds (A) : T.Q.right L.a A ≤ T.Q.right L.b A :=
  T.Q.monotone_right _ _ L.le

structure Cut (A : S.Obj) where
  val : T.Q.Cut (H*A)
  lower : T.Q.right L.a A ≤ val
  upper : val ≤ T.Q.right L.b A

namespace Cut

variable {L}

lemma inj : Function.Injective (val : L.Cut A → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ e
  cases e
  rfl

instance : LE (L.Cut A) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (L.Cut A) := ⟨fun x y => x.val < y.val⟩
instance : Max (L.Cut A) :=
  ⟨fun x y => ⟨x.val ⊔ y.val, x.lower.trans le_sup_left, sup_le x.upper y.upper⟩⟩
instance : Min (L.Cut A) :=
  ⟨fun x y => ⟨x.val ⊓ y.val, le_inf x.lower y.lower, inf_le_left.trans x.upper⟩⟩

instance : Lattice (L.Cut A) :=
  Function.Injective.lattice val inj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder (L.Cut A) where
  top := ⟨_, L.bounds A, le_rfl⟩
  bot := ⟨_, le_rfl, L.bounds A⟩
  le_top := upper
  bot_le := lower

@[simp] lemma val_sup (x y : L.Cut A) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf (x y : L.Cut A) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_top : (⊤ : L.Cut A).val = T.Q.right L.b A := rfl
@[simp] lemma val_bot : (⊥ : L.Cut A).val = T.Q.right L.a A := rfl
@[simp] lemma val_le {x y : L.Cut A} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

instance : ValLat (L.Cut A) where
  len x := (len x.val - len (T.Q.right L.a A)) / L.width
  len_mono _ _ h := div_le_div_of_nonneg_right
    (sub_le_sub (len_mono (val_le.mpr h)) le_rfl) L.pos.le
  len_val x y := by
    rw [← add_div, ← add_div, val_inf, val_sup, OAI.NumberTheory.ShaFiniteness.interval_len_val]

lemma length (x : L.Cut A) :
    len x = (len x.val - len (T.Q.right L.a A)) / L.width := rfl

lemma length_mul (x : L.Cut A) :
    len x * L.width = len x.val - len (T.Q.right L.a A) :=
  div_mul_cancel₀ _ L.pos.ne'

instance : Strict (L.Cut A) where
  strictMono_len := fun x y h => (div_lt_div_iff_of_pos_right L.pos).mpr
    (sub_lt_sub_right (strictMono_len (show x.val < y.val from h)) _)

instance : MetricSpace (L.Cut A) := rankMetric _

lemma gap_val (x y : L.Cut A) :
    gap x y = gap x.val y.val / L.width := by
  rw [gap, length, length, ← sub_div, sub_sub_sub_cancel_right, val_inf, gap]

lemma distance (x y : L.Cut A) : dist x y = dist x.val y.val / L.width := by
  change d1 x y = _
  rw [dist_eq_d1, d1, gap_val, gap_val, ← add_div, d1]

lemma val_inducing : IsUniformInducing (val : L.Cut A → _) := by
  have lp : LipschitzWith (NNReal.mk L.width L.pos.le) (val : L.Cut A → _) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [distance, NNReal.coe_mk, mul_div_cancel₀ _ L.pos.ne']
  have anti : AntilipschitzWith (NNReal.mk L.width⁻¹ (inv_nonneg.mpr L.pos.le)) (val : L.Cut A → _) :=
    AntilipschitzWith.of_le_mul_dist fun x y => by rw [distance, div_eq_inv_mul]; exact le_rfl
  exact anti.isUniformInducing lp.uniformContinuous

lemma range_val : Set.range (val : L.Cut A → _) =
    Set.Icc (T.Q.right L.a A) (T.Q.right L.b A) := by
  ext x
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.lower, x.upper⟩
  · intro h; exact ⟨⟨x, h.1, h.2⟩, rfl⟩

instance : RankLat (L.Cut A) :=
  have : CompleteSpace (L.Cut A) := by
    rw [completeSpace_iff_isComplete_range val_inducing, range_val]
    exact isClosed_Icc.isComplete
  RankLat.of _ (by rw [length, val_bot, sub_self, zero_div]) (fun _ _ => rfl)

end Cut

lemma len_top (A) : len (⊤ : L.Cut A) = T.Q.rk A := by
  rw [Cut.length, Cut.val_top, T.Q.len_right, T.Q.len_right, ← sub_mul]
  exact mul_div_cancel_left₀ _ L.pos.ne'

/-- Raw tilted-and-centered degree, before interval normalization. -/
def raw (A) := (T.Q.dyed (T.Q.row L.s A)).shift (-L.price)

lemma full_raw (A) : (L.raw A).Full :=
  (T.Q.full_dyed _).shift _

@[simp] lemma reg_raw (x : T.Q.Cut (H*A)) :
    (L.raw A).Reg x ↔ T.Q.Reg x := Iff.rfl

lemma raw_deg (x : T.Q.Cut (H*A)) :
    (L.raw A).deg x = T.Q.deg x + (T.Q.row L.s A).val x - L.price * len x := by
  rw [sub_eq_add_neg, ← neg_mul]
  rfl

lemma raw_right {x} (hx : T.Q.SharpCut (H := H) x) (A) :
    (L.raw A).deg (T.Q.right x A) =
      ((T.Q.dyed L.s).deg x - L.price * len x) * T.Q.rk A + len x * T.Q.total A := by
  rw [L.raw_deg, hx.right, T.Q.row_right, T.Q.len_right, T.Q.dyed_deg]
  ring

def D (A) : Deg (L.Cut A) ℝ where
  Reg x := T.Q.Reg x.val
  deg x := L.width⁻¹ * ((L.raw A).deg x.val - (L.raw A).deg (T.Q.right L.a A))

@[simp] lemma reg (x : L.Cut A) : (L.D A).Reg x ↔ T.Q.Reg x.val := Iff.rfl

lemma deg (x : L.Cut A) :
    (L.D A).deg x =
      ((L.raw A).deg x.val - (L.raw A).deg (T.Q.right L.a A)) / L.width := by
  rw [div_eq_inv_mul]
  rfl

lemma deg_mul (x : L.Cut A) :
    (L.D A).deg x * L.width = (L.raw A).deg x.val - (L.raw A).deg (T.Q.right L.a A) := by
  rw [L.deg, div_mul_cancel₀ _ L.pos.ne']

lemma full (A) : (L.D A).Full := by
  have : Fact _ := ⟨L.bounds A⟩
  let f : L.Cut A → Set.Icc (T.Q.right L.a A) (T.Q.right L.b A) :=
    fun x => ⟨x.val, x.lower, x.upper⟩
  have hf : Continuous f :=
    Cut.val_inducing.uniformContinuous.continuous.subtype_mk _
  have h : ((L.raw A).interval (T.Q.right L.a A) (T.Q.right L.b A)).Good :=
    (L.full_raw A).toGood.interval (T.reg_right L.sha.reg A)
  have hi := h.comap f rfl (fun _ _ => rfl) (fun _ _ => rfl) hf
  exact (hi.smul (inv_pos.mpr L.pos)).full (T.reg_right L.shb.reg A)

lemma total (A) : (L.D A).deg ⊤ = T.Q.total A := by
  have pe : (T.Q.dyed L.s).deg L.b - L.price * len L.b =
      (T.Q.dyed L.s).deg L.a - L.price * len L.a := by
    have h := L.price_mul
    rw [width] at h
    linarith only [h]
  rw [L.deg, Cut.val_top, div_eq_iff L.pos.ne', L.raw_right L.shb, L.raw_right L.sha, pe, width]
  ring

/-! ## Local grading -/

def grade (z : T.Q.Cut (H*A)) : L.Cut A :=
  ⟨T.Q.right L.a A ⊔ T.Q.right L.b A ⊓ z, le_sup_left,
    sup_le (L.bounds A) inf_le_left⟩

def dot (x : T.Q.Cut A) := L.grade (T.Q.left H x)

lemma val_grade (z : T.Q.Cut (H*A)) :
    (L.grade z).val = T.Q.right L.a A ⊔ T.Q.right L.b A ⊓ z := rfl

lemma val_dot (x : T.Q.Cut A) : (L.dot x).val = T.Q.strip L.a L.b x := rfl

lemma reg_grade {z : T.Q.Cut (H*A)} (hz : T.Q.Reg z) :
    (L.D A).Reg (L.grade z) :=
  T.Q.reg_sup (T.reg_right L.sha.reg A) (T.Q.reg_inf (T.reg_right L.shb.reg A) hz)

lemma reg_dot {x : T.Q.Cut A} (hx : T.Q.Reg x) :
    (L.D A).Reg (L.dot x) :=
  L.reg_grade (T.reg_left hx H)

lemma dot_top (A) : L.dot (⊤ : T.Q.Cut A) = ⊤ :=
  Cut.inj (T.Q.strip_top L.le A)

lemma grade_monotone (A) : Monotone (L.grade (A := A)) :=
  fun _ _ h => Cut.val_le.mp (sup_le_sup le_rfl (inf_le_inf le_rfl h))

lemma dot_monotone (A) : Monotone (L.dot (A := A)) :=
  (L.grade_monotone A).comp (T.Q.monotone_left H A)

lemma len_grade (z : T.Q.Cut (H*A)) :
    len (L.grade z) * L.width = len (T.Q.right L.b A ⊓ z) - len (T.Q.right L.a A ⊓ z) := by
  have h := len_val (T.Q.right L.a A) (T.Q.right L.b A ⊓ z)
  rw [← inf_assoc, inf_of_le_left (L.bounds A)] at h
  rw [Cut.length_mul, L.val_grade]
  linarith only [h]

lemma len_dot (x : T.Q.Cut A) :
    len (L.dot x) * L.width = len (T.Q.box L.b x) - len (T.Q.box L.a x) :=
  L.len_grade _

lemma len_dot_of_orth {x : T.Q.Cut A} (ha : T.Q.Orth L.a x) (hb : T.Q.Orth L.b x) :
    len (L.dot x) = len x := by
  apply mul_right_cancel₀ L.pos.ne'
  rw [L.len_dot, ha, hb, ← sub_mul, mul_comm]
  rfl

lemma scales_dot_comp {X : Type*} [RankLat X] (f : X → T.Q.Cut A)
    (len_f : ∀ x, len (f x) = len x) (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (ha : ∀ x, T.Q.Orth L.a (f x)) (hb : ∀ x, T.Q.Orth L.b (f x)) :
    Scales (fun x => L.dot (f x)) 1 := by
  have h : Scales (fun x => T.Q.box L.b (f x)) (len L.b) :=
    .of_inf (fun x => by rw [hb x, len_f, mul_comm])
      (fun x y => by rw [inf, T.Q.box_inf])
  refine .of_sup (fun x => by rw [L.len_dot_of_orth (ha x) (hb x), len_f, mul_one]) ?_
  intro x y
  apply Cut.inj
  rw [Cut.val_sup, L.val_dot, L.val_dot, L.val_dot, strip, strip, strip, h.sup x y,
    sup_sup_sup_comm (T.Q.right L.a A) _ (T.Q.right L.a A), sup_idem]

lemma scales_dot (ha : ∀ x : T.Q.Cut A, T.Q.Orth L.a x)
    (hb : ∀ x : T.Q.Cut A, T.Q.Orth L.b x) :
    Scales (L.dot (A := A)) 1 :=
  L.scales_dot_comp id (fun _ => rfl) (fun _ _ => rfl) ha hb

lemma raw_grade {z : T.Q.Cut (H*A)} (hz : T.Q.Reg z) :
    (L.raw A).deg (T.Q.right L.b A ⊓ z) - (L.raw A).deg (T.Q.right L.a A ⊓ z) ≤
      (L.D A).deg (L.grade z) * L.width := by
  have ha : (L.raw A).Reg (T.Q.right L.a A) := T.reg_right L.sha.reg A
  have hb : (L.raw A).Reg (T.Q.right L.b A ⊓ z) :=
    T.Q.reg_inf (T.reg_right L.shb.reg A) hz
  have h := (L.full_raw A).supermod ha hb
  rw [← inf_assoc, inf_of_le_left (L.bounds A)] at h
  rw [L.deg_mul, L.val_grade]
  linarith only [h]

lemma grade_hit (z : T.Q.Cut (H*A)) {x : T.Q.Cut A} {x'} (hx : L.dot x ≤ x') :
    len (T.Q.right L.b A ⊓ z ⊓ T.Q.left H x) -
        len (T.Q.right L.a A ⊓ z ⊓ T.Q.left H x) ≤
      len (L.grade z ⊓ x') * L.width := by
  rw [inf_assoc, inf_assoc (T.Q.right L.a A), ← L.len_grade]
  refine mul_le_mul_of_nonneg_right (len_mono ?_) L.pos.le
  exact le_inf (L.grade_monotone A inf_le_left)
    ((L.grade_monotone A inf_le_right).trans hx)

lemma grade_col (z : T.Q.Cut (H*A)) {t : Tint (T.Q.Cut A)} {t' : Tint (L.Cut A)}
    (hw : t.w = t'.w) (hu : L.dot t.u ≤ t'.u) (hv : L.dot t.v ≤ t'.v) :
    (T.Q.col H t).val (T.Q.right L.b A ⊓ z) - (T.Q.col H t).val (T.Q.right L.a A ⊓ z) ≤
      t'.val (L.grade z) * L.width := by
  simp only [col, Tint.val, Tint.map_w, Tint.map_u, Tint.map_v]
  rw [hw, ← mul_sub, mul_assoc, add_mul, add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add (L.grade_hit z hu) (L.grade_hit z hv)) t'.nonneg

lemma grade_ineq {z : T.Q.Cut (H*A)} (hz : T.Q.Reg z)
    {t : Tint (T.Q.Cut A)} {t' : Tint (L.Cut A)}
    (hw : t.w = t'.w) (hu : L.dot t.u ≤ t'.u) (hv : L.dot t.v ≤ t'.v) :
    (T.Q.joint L.s t).deg (T.Q.right L.b A ⊓ z) -
        (T.Q.joint L.s t).deg (T.Q.right L.a A ⊓ z) ≤
      ((t'.add (L.D A)).deg (L.grade z) + L.price * len (L.grade z)) * L.width := by
  have h := L.raw_grade hz
  rw [L.raw_deg, L.raw_deg] at h
  rw [T.Q.joint_deg, T.Q.joint_deg, Tint.add_deg, add_mul, mul_assoc, L.len_grade]
  linarith only [h, L.grade_col z hw hu hv]

end Lens

end OAI.NumberTheory.BSD.RADCOM.Carpet
