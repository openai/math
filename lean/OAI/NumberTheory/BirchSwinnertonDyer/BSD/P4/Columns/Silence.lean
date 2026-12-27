module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.TransportMask

/-!
# Slot collisions as silence

A local field is a motion per sector (locally constant). If supported
throughout some price, we can ask if it is **silent** up to duration d:
zero in every action on slots up to d. This is an ideal property, paying
the sum of prices when multiplying.

Also in this file: slot translation, actions by local integer fields on
a slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory TopologicalSpace

namespace BSD.P4.Columns

open P2 P3 SharedCat

variable {v : Place ℚ} {S T : Pane v}

/-- Translate a slot by a pole increment. -/
def translate (S : Pane v) (k : Pole) : Pane v where
  lo := S.lo + k * Pole.atBase v
  hi := S.hi + k * Pole.atBase v
  le := by gcongr; exact S.le
  lo_off _ h := by simp [S.lo_off h, Pole.atBase_apply, h]
  hi_off _ h := by simp [S.hi_off h, Pole.atBase_apply, h]
  region := S.region
  mem_region x h := S.mem_region x (by simpa using h)
  closed := S.closed

@[simp] lemma translate_depth (S : Pane v) (k : Pole) :
    (translate S k).depth = S.depth := add_sub_add_right_eq_sub _ _ _

@[simp] lemma translate_hi (S : Pane v) (k : Pole) (x : PlaceOver v) :
    (translate S k).hi x.lab = S.hi x.lab + k x.lab := by simp [translate]

@[simp] lemma translate_lo (S : Pane v) (k : Pole) (x : PlaceOver v) :
    (translate S k).lo x.lab = S.lo x.lab + k x.lab := by simp [translate]


lemma canMove_translate (S : Pane v) (k : Pole) : S.CanMove k (translate S k) :=
  ⟨fun _ h => h, by simp, by simp⟩

variable {k l : Pole}

lemma canMove_after (h : S.CanMove (l+k) T) : (translate S k).CanMove l T where
  sub := h.sub
  hi x hx := by
    rw [translate_hi, add_assoc, add_comm (k _)]
    exact h.hi x hx
  lo x hx := by
    rw [translate_lo, add_assoc, add_comm (k _)]
    exact h.lo x hx

lemma canMove_local (h : S.CanMove l T)
    (hk : ∀ x : PlaceOver v, k x.lab ≤ l x.lab) : S.CanMove k T :=
  Pane.canMove_iff.mpr ⟨h.sub, fun x hx => (hk x).trans (h.le_room x hx)⟩

abbrev Local (v : Place ℚ) (X : Type*) := LocallyConstant (PlaceOver v) X
abbrev Zone (v : Place ℚ) := Clopens (PlaceOver v)

variable {C : Type*} [Category* C] {W : Pole ⥤ C}

abbrev Op (W : Pole ⥤ C) := Motion W W
abbrev Tone (W : Pole ⥤ C) (v : Place ℚ) := Local v (Op W)

/-- Paid locally (sufficient for action). -/
def Paid (k : Pole) (a : Tone W v) : Prop :=
  ∀ x : PlaceOver v, (a x).AtFee x.lab (k x.lab)

variable [Preadditive C]

abbrev fixed (v : Place ℚ) : Op W →+* Tone W v :=
  LocallyConstant.constRingHom

abbrev scalar (W : Pole ⥤ C) : Local v ℤ →+* Tone W v :=
  LocallyConstant.mapRingHom (Int.castRingHom _)


lemma scalar_apply (f : Local v ℤ) (x) : scalar W f x = f x := rfl

lemma scalar_mul (f : Local v ℤ) (a : Tone W v) (x) :
    (scalar W f * a) x = f x • a x :=
  (zsmul_eq_mul _ _).symm

lemma scalar_central (f : Local v ℤ) (a : Tone W v) :
    scalar W f * a = a * scalar W f :=
  LocallyConstant.ext fun x => (Int.cast_commute (f x) (a x)).eq

/-- Characteristic function. -/
def flag (U : Zone v) : Local v ℤ := LocallyConstant.charFn ℤ U.isClopen

lemma flag_in {U : Zone v} {x} (h : x ∈ U) : flag U x = 1 :=
  (LocallyConstant.charFn_eq_one ..).mpr h

lemma flag_out {U : Zone v} {x} (h : x ∉ U) : flag U x = 0 :=
  (LocallyConstant.charFn_eq_zero ..).mpr h

lemma flag_sq (U : Zone v) : flag U * flag U = flag U := by
  ext x
  by_cases h : x ∈ U
  · simp [flag_in h]
  · simp [flag_out h]

lemma scalar_flag (U : Zone v) :
    scalar W (flag U) = LocallyConstant.indicator 1 U.isClopen := by
  refine LocallyConstant.ext fun x => ?_
  by_cases h : x ∈ U
  · rw [scalar_apply, flag_in h, Int.cast_one, LocallyConstant.indicator_of_mem _ _ h]; rfl
  · rw [scalar_apply, flag_out h, Int.cast_zero, LocallyConstant.indicator_of_notMem _ _ h]

variable {a b : Tone W v}

namespace Paid

omit [Preadditive C] in
lemma allows (h : Paid k a) (hm : S.CanMove k T) : S.Allows T a :=
  ⟨hm.sub, fun x hx => (h x).mono (hm.le_room x hx)⟩


omit [Preadditive C] in
lemma mono (h : Paid k a) (hl : k ≤ l) : Paid l a :=
  fun x => (h x).mono (hl _)

lemma fixed (v : Place ℚ) {a : Op W} (ha : a.Admits k) : Paid k (fixed v a) :=
  fun x => ha.atFee x.lab

lemma zero : Paid k (0 : Tone W v) := fun _ => .zero

lemma one : Paid 0 (1 : Tone W v) := fun _ => .one

lemma add (ha : Paid k a) (hb : Paid k b) : Paid k (a+b) :=
  fun x => (ha x).add (hb x)

lemma sub (ha : Paid k a) (hb : Paid k b) : Paid k (a-b) :=
  fun x => (ha x).sub (hb x)

lemma zsmul (ha : Paid k a) (z : ℤ) : Paid k (z • a) :=
  fun x => (ha x).zsmul z

lemma nsmul (ha : Paid k a) (n : ℕ) : Paid k (n • a) :=
  fun x => (ha x).nsmul n

lemma mul (ha : Paid k a) (hb : Paid l b) : Paid (k+l) (a*b) :=
  fun x => (ha x).mul (hb x)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Tone W v}
    (h : ∀ i ∈ s, Paid k (f i)) : Paid k (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

lemma weight (ha : Paid k a) (f : Local v ℤ) : Paid k (scalar W f * a) :=
  fun x => by rw [scalar_mul]; exact (ha x).zsmul _

lemma scalar (f : Local v ℤ) : Paid 0 (scalar W f) := by
  rw [← mul_one (Columns.scalar W f)]
  exact one.weight f

end Paid

variable {d : ℝ}

/-- Zero on every slot up to duration d, if the target affords k. -/
structure Silent (d : ℝ) (k : Pole) (a : Tone W v) : Prop where
  paid : Paid k a
  eq_zero (hW : Rect.Binary 0 W) {S T : Pane v} (hm : S.CanMove k T)
    (hd : ∀ x : PlaceOver v, S.depth x.lab ≤ d) : S.transport T a = 0

namespace Silent

lemma mono (h : Silent d k a) (hl : k ≤ l) : Silent d l a where
  paid := h.paid.mono hl
  eq_zero hW _ _ hm := h.eq_zero hW (hm.mono hl)

lemma zero : Silent d k (0 : Tone W v) where
  paid := .zero
  eq_zero hW _ _ hm _ := Pane.transport_zero hW hm.sub

lemma add (ha : Silent d k a) (hb : Silent d k b) : Silent d k (a+b) where
  paid := ha.paid.add hb.paid
  eq_zero hW _ _ hm hd := by
    rw [Pane.transport_add hW (ha.paid.allows hm) (hb.paid.allows hm),
      ha.eq_zero hW hm hd, hb.eq_zero hW hm hd, add_zero]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Tone W v}
    (h : ∀ i ∈ s, Silent d k (f i)) : Silent d k (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h


lemma mul (ha : Silent d k a) (hb : Paid l b) : Silent d (k+l) (a*b) where
  paid := ha.paid.mul hb
  eq_zero hW S _ hm hd := by
    rw [Pane.transport_mul hW (ha.paid.allows (canMove_after hm))
      (hb.allows (canMove_translate _ _)),
      ha.eq_zero hW (canMove_after hm) (by rwa [translate_depth]), Limits.comp_zero]

lemma mul_left (ha : Paid k a) (hb : Silent d l b) : Silent d (k+l) (a*b) where
  paid := ha.mul hb.paid
  eq_zero hW _ _ hm hd := by
    rw [Pane.transport_mul hW (ha.allows (canMove_after hm))
      (hb.paid.allows (canMove_translate _ _)),
      hb.eq_zero hW (canMove_translate _ _) hd, Limits.zero_comp]

lemma weight (ha : Silent d k a) (f : Local v ℤ) : Silent d k (scalar W f * a) := by
  simpa only [zero_add] using mul_left (Paid.scalar f) ha

lemma on_flag {U : Zone v} (h : Silent d k (scalar W (flag U) * a))
    (f : Local v ℤ) (hf : ∀ x ∉ U, f x = 0) : Silent d k (scalar W f * a) := by
  have e : f * flag U = f := by
    ext x
    by_cases hx : x ∈ U
    · simp [flag_in hx]
    · simp [hf x hx]
  rw [← e, map_mul, mul_assoc]
  exact h.weight f


lemma flag_le {V U : Zone v} (h : Silent d k (scalar W (flag U) * a))
    (hV : V ≤ U) : Silent d k (scalar W (flag V) * a) :=
  h.on_flag _ (fun _ hx => flag_out fun hy => hx (hV hy))

lemma flag_sup {U V : Zone v} (h : Silent d k (scalar W (flag U) * a))
    (h' : Silent d k (scalar W (flag V) * a)) :
    Silent d k (scalar W (flag (U ⊔ V)) * a) := by
  have e : flag (U ⊔ V) = flag U + (flag (U ⊔ V) - flag U) := by abel
  rw [e]
  rw [map_add, add_mul]
  refine h.add (h'.on_flag _ fun x hx => ?_)
  rw [LocallyConstant.sub_apply]
  by_cases hy : x ∈ U
  · rw [flag_in hy, flag_in (show x ∈ U ⊔ V from Or.inl hy), sub_self]
  rw [flag_out hy, flag_out (show x ∉ U ⊔ V from fun h => h.elim hy hx), sub_self]

lemma flag_finsup {ι : Type*} {s : Finset ι} {f : ι → Zone v}
    (h : ∀ i ∈ s, Silent d k (scalar W (flag (f i)) * a)) :
    Silent d k (scalar W (flag (s.sup f)) * a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have : flag (⊥ : Zone v) = 0 := LocallyConstant.ext fun _ => flag_out id
    rw [Finset.sup_empty, this, map_zero, zero_mul]
    exact .zero
  | insert _ _ _ ih =>
    rw [Finset.sup_insert]
    rw [Finset.forall_mem_insert] at h
    exact h.1.flag_sup (ih h.2)

end Silent


variable (hW : Rect.Binary 0 W)


/-- Integer sector actions on a slot. -/
def emit (hW : Rect.Binary 0 W) (S : Pane v) :
    Local v ℤ →+ (S.obj W ⟶ S.obj W) where
  toFun f := S.transport S (scalar W f)
  map_zero' := by rw [map_zero, Pane.transport_zero hW (.rfl)]
  map_add' f g := by
    rw [map_add, Pane.transport_add hW ((Paid.scalar f).allows (.refl S))
      ((Paid.scalar g).allows (.refl S))]

lemma emit_def (S : Pane v) (f) :
    emit hW S f = S.transport S (scalar W f) := rfl

lemma emit_one (S : Pane v) : emit hW S 1 = 𝟙 _ := by
  rw [emit_def, map_one, Pane.transport_one_self hW]

@[reassoc]
lemma emit_emit (S : Pane v) (f g) :
    emit hW S f ≫ emit hW S g = emit hW S (g*f) := by
  rw [emit_def, emit_def, emit_def, map_mul,
    Pane.transport_mul hW ((Paid.scalar g).allows (.refl S))
      ((Paid.scalar f).allows (.refl S))]

lemma emit_flag (S : Pane v) (U : Zone v) :
    emit hW S (flag U) = S.mask W U := by
  rw [emit_def, scalar_flag, Pane.transport_indicator_one hW]

@[reassoc]
lemma emit_move (h : S.CanMove 0 T) (f) :
    emit hW S f ≫ S.move T W = S.transport T (scalar W f) :=
  Pane.transport_move hW ((Paid.scalar f).allows (.refl S)) h


@[reassoc]
lemma move_emit (h : S.CanMove 0 T) (f) :
    S.move T W ≫ emit hW T f = S.transport T (scalar W f) :=
  Pane.move_transport hW h ((Paid.scalar f).allows (.refl T))

@[reassoc]
lemma emit_move_naturality (h : S.CanMove 0 T) (f) :
    emit hW S f ≫ S.move T W = S.move T W ≫ emit hW T f := by
  rw [emit_move hW h, move_emit hW h]

@[reassoc]
lemma emit_transport (ha : S.Allows T a) (f) :
    emit hW S f ≫ S.transport T a = S.transport T (scalar W f * a) := by
  rw [scalar_central]
  exact Pane.transport_transport hW ((Paid.scalar f).allows (.refl S)) ha

@[reassoc]
lemma transport_emit (ha : S.Allows T a) (f) :
    S.transport T a ≫ emit hW T f = S.transport T (scalar W f * a) :=
  Pane.transport_transport hW ha ((Paid.scalar f).allows (.refl T))

@[reassoc]
lemma emit_mask (S : Pane v) (f) (U : Zone v) :
    emit hW S f ≫ S.mask W U = emit hW S (flag U * f) := by
  rw [← emit_flag hW, emit_emit]

end BSD.P4.Columns

end OAI.NumberTheory.BirchSwinnertonDyer
