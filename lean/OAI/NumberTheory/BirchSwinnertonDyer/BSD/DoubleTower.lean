module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen

/-!
# The doubled interpolation table

Bridge from `Site` data and a `DoubleTower` to a `Tower` and `DivTable`.
The indices are explicitly pairs consisting of a downstairs index and a choice
of square root in the line fiber. Coordinates relative to the section R.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.LineMod.Root

variable {K : Type} [Field K] {M : LineMod K} {v : M * M}

theorem val_eq_zero (r : M.Root v) : r.val = 0 ↔ v = 0 :=
  calc
    _ ↔ tmul r.val r.val = 0 := by rw [tmul_eq_zero, or_self]
    _ ↔ _ := by rw [r.sq]

theorem eq_or_eq_neg (r s : M.Root v) : r = s ∨ r = -s := by
  let e : M.Frame := Classical.ofNonempty
  have h := congrArg (e.mul e).coord (r.sq.trans s.sq.symm)
  rw [Frame.coord_mul, Frame.coord_mul, ← pow_two, ← pow_two] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact .inl (Root.ext (e.coord.injective h))
  · rw [← map_neg] at h
    exact .inr (Root.ext (e.coord.injective h))

instance [IsAlgClosed K] : Nonempty (M.Root v) := by
  let e : M.Frame := Classical.ofNonempty
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((e.mul e).coord v) (n := 2) (by decide)
  exact ⟨(coord e).symm ⟨a,ha⟩⟩

def signs (r : M.Root v) : Bool → M.Root v
  | false => r
  | true => -r

theorem signs_surjective (r : M.Root v) : Function.Surjective r.signs := by
  intro s
  rcases s.eq_or_eq_neg r with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

instance : Finite (M.Root v) := by
  rcases isEmpty_or_nonempty (M.Root v) with h|⟨⟨r⟩⟩
  · infer_instance
  · exact Finite.of_surjective _ r.signs_surjective

variable [CharZero K]

theorem ne_neg (r : M.Root v) (hv : v ≠ 0) : r ≠ -r := by
  intro h
  apply hv
  rw [← r.val_eq_zero]
  let e : M.Frame := Classical.ofNonempty
  have hh : -(e.coord r.val) = e.coord r.val :=
    (map_neg _ _).symm.trans (congrArg (fun z => e.coord z.val) h.symm)
  exact e.coord.injective (by rw [map_zero]; exact neg_eq_self.mp hh)

variable [IsAlgClosed K]

theorem card_of_ne (hv : v ≠ 0) : Nat.card (M.Root v) = 2 := by
  let r : M.Root v := Classical.ofNonempty
  have hin : Function.Injective r.signs := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (r.ne_neg hv h).elim
    · exact (r.ne_neg hv h.symm).elim
    · rfl
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hin,r.signs_surjective⟩)]
  simp

omit [CharZero K] in
theorem card_of_zero (hv : v = 0) : Nat.card (M.Root v) = 1 := by
  let : Unique (M.Root v) := {
    default := Classical.ofNonempty
    uniq r := Root.ext ((r.val_eq_zero.mpr hv).trans ((val_eq_zero _).mpr hv).symm)
  }
  exact Nat.card_unique

end BSD.Common.LineMod.Root

namespace BSD.P4.Interp
open Common

variable {W : Site}

namespace Pen
variable (P : Pen W)

theorem index_pos (c : P.C.pts DoubledBase) : 0 < P.index c := by
  unfold index
  split <;> decide

variable {A B : Type} [CommRing A] [CommRing B]
  {f : DoubledBase →+* A} {g : DoubledBase →+* B}

abbrev Regular (x : W.U.pt f) : Prop := P.R.SpansAt (W.j.app f x)

/-- The function S/R. -/
def ratio (x : W.U.pt f) (h : P.Regular x) : A := h.total.coord P.S

variable {x : W.U.pt f} {y : W.U.pt g}

theorem regular_map (h : P.Regular x)
    (k : A →+* B) (hk : k.comp f = g) (e : W.U.map k hk x = y) :
    P.Regular y :=
  h.map k hk (point_naturality W.j e)

theorem ratio_map (h : P.Regular x) (h' : P.Regular y)
    (k : A →+* B) (hk : k.comp f = g) (e : W.U.map k hk x = y) :
    k (P.ratio x h) = P.ratio y h' := by
  unfold ratio
  rw [← LineBundle.mapTotal_coord _ k hk,
    h.total_map h' k hk (point_naturality W.j e)]

/-- Root coordinate in the frame R. -/
def coord (x : W.U.pt f) (h : P.Regular x) :
    P.Root x ≃ {z : A // z^2 = P.ratio x h} :=
  (LineMod.Root.coord h.frame).trans (Equiv.subtypeEquivRight (fun z => by
    change (_ = (h.frame.mul h.frame).coord (LineMod.tmul _ _)) ↔ _
    have hR : h.frame.coord (P.R.app (W.j.app f x)) = 1 := h.coord
    rw [LineMod.Frame.coord_mul, hR, one_mul]
    rfl))

@[simp] theorem val_coord (h : P.Regular x) (r : P.Root x) :
    (P.coord x h r).val = h.frame.coord r.val := rfl

@[simp] theorem val_symm_coord (h : P.Regular x) (z : {z : A // z^2 = P.ratio x h}) :
    ((P.coord x h).symm z).val = z.val • P.R.app (W.j.app f x) := rfl

/-- A point upstairs with given coordinate. -/
abbrev atCoord (x : W.U.pt f) (h : P.Regular x) (z : A) (hz : z^2 = P.ratio x h) :
    P.O.pt f :=
  P.mkO x ((P.coord x h).symm ⟨z,hz⟩)

@[simp] theorem map_atCoord (h : P.Regular x) (z : A) (hz : z^2 = P.ratio x h)
    (k : A →+* B) (hk : k.comp f = g) :
    P.O.map k hk (P.atCoord x h z hz) =
      P.atCoord _ (P.regular_map h k hk rfl) (k z)
        (by rw [← map_pow, hz]; exact P.ratio_map _ _ k hk rfl) := by
  refine congrArg (LineMod.Double.mk _) (LineMod.Root.ext ?_)
  change P.L.map k hk (point_naturality W.j (rfl : W.U.map k hk x = _))
    (z • P.R.app _) = k z • P.R.app _
  simp

theorem atCoord_coord (h : P.Regular x) (r : P.Root x) :
    P.atCoord x h (P.coord x h r).val (P.coord x h r).property = P.mkO x r :=
  congrArg (P.mkO x) ((P.coord x h).symm_apply_apply r)

end Pen

variable {P : Pen W} {D : System W}

@[instance_reducible]
def DoubleTower.tower (T : DoubleTower P D) : Tower where
  B := W.B
  L := P.L
  R := P.R
  C := ⟨P.C,T.curve⟩
  q := P.q
  positive := T.positive
  O := P.O
  j := P.j
  j_open := T.j_open
  X := T.X
  p := T.p
  pdeg := T.pdeg
  pfinite := T.pfinite
  pram := T.pram
  i := T.i
  i_sq := T.i_sq
  i_over := T.i_over
  down := T.down
  down_p := T.down_p

namespace Divisor
variable {ι : Type} (d : Divisor P ι)

def bothEquiv : d.Both ≃ Σ i, P.Root (d.pt i) where
  toFun u := ⟨u.base,u.root⟩
  invFun v := ⟨v.1,v.2⟩

instance [Finite ι] : Finite d.Both :=
  Finite.of_equiv _ d.bothEquiv.symm

theorem regular (i : ι) : P.Regular (d.pt i) :=
  (LineBundle.Section.spansAt_field ..).mpr (d.nonzero i)

theorem root_val_eq_zero (u : d.Both) :
    (d.image u).root.val = 0 ↔ P.S.app (d.center u.base) = 0 := by
  rw [LineMod.Root.val_eq_zero]
  change LineMod.tmul (P.R.app _) (P.S.app _) = 0 ↔ _
  rw [LineMod.tmul_eq_zero]
  exact or_iff_right (d.nonzero _)

theorem image_injective : Function.Injective d.image := by
  rintro ⟨a,r⟩ ⟨b,s⟩ h
  have : a = b := d.inj (LineMod.Double.mk.inj h).1
  subst b
  have : r = s := eq_of_heq (LineMod.Double.mk.inj h).2
  rw [this]

variable [Finite ι] (T : DoubleTower P D)

/-- Double a table. -/
@[instance_reducible]
def table : DivTable T.tower where
  U := d.U
  I := d.Both
  pt := d.point
  inj := d.image_injective
  mult u := d.mult u.base * P.index (d.image u)
  pos _ := Nat.mul_pos (d.pos _) (P.index_pos _)
  order u := by
    rw [Nat.cast_mul]
    change (d.U.pull P.q).order (d.image u) = _
    rw [T.order_pull, ← d.order]
    rfl
  all := by
    rintro ⟨x,r⟩ h
    obtain ⟨i,rfl⟩ := d.all x h
    exact ⟨⟨i,r⟩,rfl⟩
  nonzero _ := d.nonzero _

theorem mult_eq (h : ∀ i, P.S.app (d.center i) ≠ 0) (u : d.Both) :
    (d.table T).mult u = d.mult u.base := by
  change _ * P.index _ = _
  rw [Pen.index, _root_.ite_eq_right ((d.root_val_eq_zero u).not.mpr (h _)), mul_one]

theorem mult_branch (h : ∀ i, P.S.app (d.center i) = 0) (u : d.Both) :
    (d.table T).mult u = d.mult u.base * 2 := by
  change _ * P.index _ = _
  rw [Pen.index, _root_.ite_eq_left ((d.root_val_eq_zero u).mpr (h _))]

theorem fixed_table {n : ℕ+} (a : (d.table T).Index n) :
    (T.i n).onPts _ a.pt = a.pt ↔
      P.S.app (d.center (show d.Both from a.base).base) = 0 := by
  have ha : (T.p n).onPts _ a.pt = d.image a.base := a.over
  rw [T.fixed_iff, ha, d.root_val_eq_zero]

theorem paired (h : ∀ i, P.S.app (d.center i) ≠ 0) : (d.table T).Paired :=
  fun _ a => (d.fixed_table T a).not.mpr (h _)

theorem branch (h : ∀ i, P.S.app (d.center i) = 0) : (d.table T).Branch :=
  fun _ a => (d.fixed_table T a).mpr (h _)

end Divisor

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
