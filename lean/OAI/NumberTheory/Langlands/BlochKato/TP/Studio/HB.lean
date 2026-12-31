module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowQP

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type}

/-- Passage to a germ respects addition and multiplication. -/
def filmRing (I) : RowSeq I ℝ →+* Rows I ℝ where
  toFun := uf.cls
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Width scalars: QP array modulo eventual equality. -/
def HB (I) := ↥((Aqp I).map (filmRing I))
  deriving CommRing

instance : Reel (HB I) I ℝ where
  rows x := x.1
  rows_injective := Subtype.val_injective

instance : Lattice (HB I) :=
  Subtype.lattice
    (by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
        exact ⟨_, rowQP_iff.mp ((rowQP_iff.mpr hf).max (rowQP_iff.mpr hg)), rfl⟩)
    (by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
        exact ⟨_, rowQP_iff.mp ((rowQP_iff.mpr hf).min (rowQP_iff.mpr hg)), rfl⟩)

instance : ReelOrd (HB I) I ℝ := ⟨Iff.rfl⟩
instance : ReelAdd (HB I) I ℝ := ⟨fun _ _ => rfl⟩

namespace HB

def mk (f : RowSeq I ℝ) (h : RowQP f) : HB I :=
  ⟨uf.cls f,f,rowQP_iff.mp h,rfl⟩

lemma draw_mk (f : RowSeq I ℝ) (h : RowQP f) : Draw (mk f h) f := rfl

lemma qp (x : HB I) : RowQP (reps x) := by
  obtain ⟨f,hf,e⟩ := x.2
  have h : Draw x f := e.symm
  exact (rowQP_iff.mpr hf).congr (h.eventually.mono fun n hn i => (hn i).symm)

/-- Quotient map from raw scalar arrays. -/
def ofAqp (I) : Aqp I →+* HB I where
  toFun x := mk x (rowQP_iff.mpr x.2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma draw_ofAqp (x : Aqp I) : Draw (ofAqp I x) x := rfl

/-- Constant arrays. -/
def const (I) : ℝ →+* HB I := (ofAqp I).comp (Aqp.const I)

lemma draw_const (r : ℝ) : Draw (const I r) (fun _ _ => r) := rfl

lemma draw_one : Draw (1 : HB I) (fun _ _ => 1) := rfl

def rowsRing : HB I →+* Rows I ℝ :=
  ((Aqp I).map (filmRing I)).subtype

@[simp] lemma rowsRing_apply (x : HB I) : rowsRing x = rows x := rfl

lemma draw_natCast (n : ℕ) : Draw (n : HB I) (fun _ _ => (n : ℝ)) := by
  simpa only [map_natCast] using draw_const (I := I) n

end HB

section
variable {x y : HB I} {f g : RowSeq I ℝ}

lemma Draw.qp (h : Draw x f) : RowQP f :=
  (HB.qp x).congr h.eventually

lemma Draw.mul (h : Draw x f) (k : Draw y g) :
    Draw (x*y) (fun n i => f n i * g n i) := by
  change rows x * rows y = _
  rw [h.rows_eq, k.rows_eq]
  rfl

lemma Draw.pow (h : Draw x f) (r : ℕ) :
    Draw (x^r) (fun n i => f n i ^ r) := by
  induction r with
  | zero => simp only [pow_zero]; exact HB.draw_one
  | succ _ ih => simp only [pow_succ]; exact ih.mul h

namespace Slices

@[scoped ultra_rule] lemma reel_b (h : RowQP f) :
    HB.mk f h = reel (HB.draw_mk f h) := rfl

@[scoped ultra_rule] lemma reel_aqp (a : Aqp I) :
    HB.ofAqp I a = reel (HB.draw_ofAqp a) := rfl

@[scoped ultra_rule] lemma reel_bconst (r : ℝ) :
    HB.const I r = reel (HB.draw_const r) := rfl

@[scoped ultra_rule] lemma reel_one : (1 : HB I) = reel HB.draw_one := rfl

@[scoped ultra_rule] lemma reel_mul (h : Draw x f) (k : Draw y g) :
    reel h * reel k = reel (h.mul k) := rfl

@[scoped ultra_rule] lemma reel_pow (h : Draw x f) (r : ℕ) :
    reel h ^ r = reel (h.pow r) := rfl

@[scoped ultra_rule] lemma reel_natCast (n : ℕ) :
    (n : HB I) = reel (HB.draw_natCast n) := rfl

@[scoped ultra_rule] lemma reel_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : HB I) = reel (show Draw (OfNat.ofNat n : HB I)
      (fun _ _ => OfNat.ofNat n) from HB.draw_natCast n) := rfl

end Slices

open scoped Slices

instance : IsOrderedRing (HB I) where
  add_le_add_left _ _ h _ := by
    ultra [h] with n h i; exact add_le_add_left (h i) _
  zero_le_one := by ultra with n i; exact zero_le_one
  mul_le_mul_of_nonneg_left _ h _ _ g := by
    ultra [h,g] with n h g i
    exact mul_le_mul_of_nonneg_left (g i) (h i)
  mul_le_mul_of_nonneg_right _ h _ _ g := by
    ultra [h,g] with n h g i
    exact mul_le_mul_of_nonneg_right (g i) (h i)

end

class ReelLat (X : Type) (I : ℕ → Type) (A : Type) [Reel X I A]
    [Lattice X] [Lattice A] : Prop where
  rows_sup (x y : X) : rows (x ⊔ y) = rows x ⊔ rows y
  rows_inf (x y : X) : rows (x ⊓ y) = rows x ⊓ rows y

instance : ReelLat (HB I) I ℝ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

section
variable {X A : Type} [Reel X I A] [Lattice X] [Lattice A] [ReelLat X I A]
  {x y : X} {f g : RowSeq I A}

lemma Draw.sup (hx : Draw x f) (hy : Draw y g) :
    Draw (x ⊔ y) (fun n i => f n i ⊔ g n i) := by
  rw [Draw, ReelLat.rows_sup, hx.rows_eq, hy.rows_eq]; rfl

lemma Draw.inf (hx : Draw x f) (hy : Draw y g) :
    Draw (x ⊓ y) (fun n i => f n i ⊓ g n i) := by
  rw [Draw, ReelLat.rows_inf, hx.rows_eq, hy.rows_eq]; rfl

lemma Draw.abs [AddCommGroup X] [AddCommGroup A] [ReelAdd X I A]
    (hx : Draw x f) : Draw |x| (fun n i => |f n i|) :=
  hx.sup hx.neg

namespace Slices
@[scoped ultra_rule] lemma reel_sup (hx : Draw x f) (hy : Draw y g) :
    reel hx ⊔ reel hy = reel (hx.sup hy) := rfl

@[scoped ultra_rule] lemma reel_inf (hx : Draw x f) (hy : Draw y g) :
    reel hx ⊓ reel hy = reel (hx.inf hy) := rfl

@[scoped ultra_rule] lemma reel_abs [AddCommGroup X] [AddCommGroup A] [ReelAdd X I A]
    (hx : Draw x f) : |reel hx| = reel hx.abs := rfl

end Slices
end

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
