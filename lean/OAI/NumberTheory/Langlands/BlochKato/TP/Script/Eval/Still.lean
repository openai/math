module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Sea
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Pairs
import OAI.NumberTheory.Langlands.ED.Pivot
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Paired

/-!
# Framed evaluation as Script readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable [Division] {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C]
variable {d e : Type} [Fintype d] [Fintype e] {D E : C}

/-- A framed read on a block. -/
structure Still (d : Type) [Fintype d] (D : C) extends Tide D where
  point : Framed (k C) d R

namespace Still

variable [TorsionData] [TorsionLaws] (x : Still d D)

def val (U V : Width d) : Fun d →ₗ[K0] x.R where
  toFun f := x.point.eval (emit U V f)
  map_add' f g := by rw [map_add, x.point.eval_add]
  map_smul' c f := by
    rw [map_smul, x.point.eval_smul, algebraMap_smul]
    rfl

lemma one (U) : x.val U U 1 = 1 :=
  show x.point.eval _ = _ by rw [emit_one, x.point.eval_id]

lemma mul {U V W f g} (hf : f ∈ gamma (V-U)) (hg : g ∈ gamma (W-V)) :
    x.val U W (f*g) = x.val U V f * x.val V W g := by
  change x.point.eval _ = _
  rw [emit_mul hf hg, x.point.eval_comp]
  rfl

lemma pair (v : Vect d) {U V} (h : V = U + twice v) :
    IsCoprime (x.val U V (rowPair v false)) (x.val U V (rowPair v true)) := by
  subst V
  change IsCoprime (x.point.eval _) (x.point.eval _)
  rw [emit_rowPair_false, emit_rowPair_true]
  exact x.point.coprime ..

variable [OpenSea C]

/-- Arrow readings of sections transform up to unit if we change source width.
For a single square step use a common invertible pivot. -/
lemma shift_aux (W) :
    ∀ U V, ∃ u : x.Rˣ, ∀ f ∈ gamma (V-U), x.val (U+W) (V+W) f = ↑u * x.val U V f := by
  induction W using twice_induction with
  | add A B h k =>
    intro U V
    obtain ⟨r, hr⟩ := h U V
    obtain ⟨s, hs⟩ := k (U+A) (V+A)
    rw [add_sub_add_right_eq_sub] at hs
    exact ⟨s*r, fun f hf => by rw [← add_assoc, ← add_assoc, hs f hf, hr f hf,
      Units.val_mul, mul_assoc]⟩
  | neg A h =>
    intro U V
    obtain ⟨r, hr⟩ := h (U+-A) (V+-A)
    rw [add_sub_add_right_eq_sub, neg_add_cancel_right, neg_add_cancel_right] at hr
    exact ⟨r⁻¹, fun f hf => by rw [hr f hf, Units.inv_mul_cancel_left]⟩
  | base v =>
    intro U V
    let s A i := x.val A (A+twice v) (rowPair v i)
    let p A (c : k C) := s A false + c • s A true
    have h A : {c | ¬IsUnit (p A c)}.Countable :=
      OpenSea.pivot _ (x.pair v rfl)
    have miss {S : Set (k C)} (h : S.Countable) : Sᶜ.Nonempty :=
      Set.nonempty_compl.mpr (by rintro rfl; exact Set.not_countable_univ h)
    obtain ⟨c, hc⟩ := miss ((h U).union (h V))
    simp at hc
    obtain ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ := hc
    refine ⟨r⁻¹*t, ?_⟩
    intro f hf
    apply r.isUnit.mul_right_inj.mp
    rw [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, hr, ht]
    have sq (i) :
        s U i * x.val (U+twice v) (V+twice v) f = s V i * x.val U V f := by
      dsimp [s]
      rw [mul_comm _ (x.val U V f), ← x.mul hf, ← x.mul, mul_comm f]
      · simpa using rowPair_mem v i
      · simpa
      · simpa using rowPair_mem v i
    simp [p, add_mul, sq]

def seat : Seat d x.R where
  read W := x.val 0 W
  one := x.one 0
  mul W U _ _ := by
    obtain ⟨r, hr⟩ := x.shift_aux W 0 U
    rw [zero_add, sub_zero, add_comm U] at hr
    exact ⟨r, fun f hf g hg => by
      rw [x.mul (V := W), hr g hg, mul_left_comm]
      · simpa
      · simpa⟩
  coprime v := by
    exact x.pair v (by rw [zero_add, twice, two_smul, two_smul])

def read : Read d D := ⟨x.R, x.seat, x.op.restrictScalars K0⟩

variable (y : Still e E) [Framed.FlatProductLaw]

def duo : Still (d ⊕ e) (D ⊗ₒ E) :=
  ⟨x.toTide.pair y.toTide,
   (Framed.FlatProductLaw.exists_splits (OpenSea.many _)
     (x.point.map (x.inl y.toTide)) (y.point.map (x.inr y.toTide))).choose⟩

lemma duo_val {W U} {f g} (hf : f ∈ gamma W) (hg : g ∈ gamma U) :
    (x.duo y).val 0 (W.sum U) (crossFn f g) =
      x.inl y.toTide (x.val 0 W f) * x.inr y.toTide (y.val 0 U g) := by
  have z : Width.sum (0 : Width d) (0 : Width e) = 0 := by
    apply Subtype.ext
    ext (_|_) (_|_) : 1 <;> simp
  rw [← z]
  change (x.duo y).point.eval _ = _
  rw [emit_cross (by simpa) (by simpa)]
  exact (Framed.FlatProductLaw.exists_splits (OpenSea.many _)
    (x.point.map (x.inl y.toTide)) (y.point.map (x.inr y.toTide))).choose_spec _ _

lemma duo_left {W f} (hf : f ∈ gamma W) :
    (x.duo y).val 0 (W.sum 0) (fun t => f (t ∘ Sum.inl)) =
      x.inl y.toTide (x.val 0 W f) := by
  have h := x.duo_val y hf gamma_one
  rw [y.one, map_one, mul_one] at h
  unfold crossFn at h
  simpa using h

lemma duo_right {U g} (hg : g ∈ gamma U) :
    (x.duo y).val 0 (Width.sum 0 U) (fun t => g (t ∘ Sum.inr)) =
      x.inr y.toTide (y.val 0 U g) := by
  have h := x.duo_val y gamma_one hg
  rw [x.one, map_one, one_mul] at h
  unfold crossFn at h
  simpa using h

def reads (y : Still d E) : Reads d D E where
  x := x.read
  y := y.read
  z := (x.duo y).read
  left := (x.inl y.toTide).restrictScalars K0
  right := (x.inr y.toTide).restrictScalars K0
  op_left _ := rfl
  op_right _ := rfl
  agree_left _ _ := ⟨1, fun _ hf => by rw [Units.val_one, one_mul]; exact x.duo_left y hf⟩
  agree_right _ _ := ⟨1, fun _ hg => by rw [Units.val_one, one_mul]; exact x.duo_right y hg⟩
  commutation M h r := x.under y.toTide M h r

/-- Operator reading. -/
def look (W : Width d) : Fun d →ₗ[K0] Mor D D :=
  (x.op.restrictScalars K0).toLinearMap.comp (x.val 0 W)

omit [OpenSea C] [Framed.FlatProductLaw] in
lemma look_one : x.look 0 1 = 1 :=
  show x.op (x.val 0 0 1) = _ by rw [x.one, map_one]

lemma duo_look {W U} {f g} (hf : f ∈ gamma W) (hg : g ∈ gamma U) :
    (x.duo y).look (W.sum U) (crossFn f g) = x.look W f ⊗ₐ y.look U g := by
  change (x.duo y).op ((x.duo y).val _ _ _) = _
  rw [duo_val _ _ hf hg]
  change (x.toTide.pair y.toTide).op (_ * _) = _
  rw [map_mul]
  change D ◁ₐ y.look U g ≫ₐ x.look W f ▷ₐ E = _
  simp [tMap_seq_tMap]

lemma look_left {W f} (hf : f ∈ gamma W) :
    (x.duo y).look (W.sum 0) (fun t => f (t ∘ Sum.inl)) = x.look W f ▷ₐ E :=
  congrArg (x.duo y).op (x.duo_left y hf)

lemma look_right {W f} (hf : f ∈ gamma W) :
    (x.duo y).look (Width.sum 0 W) (fun t => f (t ∘ Sum.inr)) = D ◁ₐ y.look W f :=
  congrArg (x.duo y).op (x.duo_right y hf)

end Still

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
