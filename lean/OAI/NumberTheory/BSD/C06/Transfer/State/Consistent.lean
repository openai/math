module

public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Window

/-!
# Consistent ranks and conditioning

Consistent = appending any object scales all ranks by the prescribed
dimension. Preserved by conditioning, via the window rank formula.

This formula also gives preservation of short exact sequences, and
the weighted average inequality for ranks: on conditioning along a
filtration, ranks can only go down on average.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD.Transfer OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

variable {C : Stage} [C.Strict] {X Y Z : C.Obj}

theorem short_iff_ranks (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) :
    f.Short g ↔
      f.rk = X.vol ∧ g.rk = Z.vol ∧ (g ∘ₒ f).rk = 0 ∧ Y.vol = X.vol + Z.vol := by
  refine ⟨fun h => ⟨rk_of_injective h.injective, rk_of_surjective h.surjective,
    rk_eq_zero.mpr h.exact.comp_zero, h.vol⟩, ?_⟩
  rintro ⟨hf,hg,h,hv⟩
  refine ⟨rk_eq_src.mp hf, eq_of_len_eq (range_le_ker.mpr (rk_eq_zero.mp h)) ?_,
    rk_eq_tgt.mp hg⟩
  rw [len_ker_eq_sub, ← rk_eq, hf, hg, hv, add_sub_cancel_right]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

open Stage.Obj

variable {S : AddSeed} {x y z : S.Obj} {C : Stage} {M L : S.Model C} {c : ℝ}

theorem ScaleTo.injective [C.Strict] (h : M.ScaleTo L c)
    {f : x ⟶ₚ y} (hf : Function.Injective (M.map f)) :
    Function.Injective (L.map f) := by
  rw [← Hom.rk_eq_src, h.rk, h.vol, Hom.rk_eq_src.mpr hf]

theorem ScaleTo.short [C.Strict] (h : M.ScaleTo L c)
    {f : x ⟶ₚ y} {g : y ⟶ₚ z} (hx : (M.map f).Short (M.map g)) :
    (L.map f).Short (L.map g) := by
  rw [Hom.short_iff_ranks, ← map_comp] at hx ⊢
  rcases hx with ⟨hf,hg,hfg,hv⟩
  simp only [h.rk, h.vol, hf, hg, hfg, hv, add_mul, zero_mul, and_self]

variable [S.Tensor]

def mass (M : S.Model C) : ℝ := (M.obj S.unit).vol

theorem mass_nonneg (M : S.Model C) : 0 ≤ M.mass := vol_nonneg _

/-- Ranks scale by the given dimension on appending a generator. -/
structure Consistent (M : S.Model C) (δ : S.Obj → ℝ) : Prop where
  right (x : S.Obj) : M.ScaleTo (rear M x) (δ x)


theorem mass_window [S.Sized] {A : Cell x} (w : A.Window M L) :
    L.mass = A.mass M := w.vol_unit

@[simp]
theorem mass_grade [S.Sized] (A : Cell x) (M : S.Model C) :
    (A.grade M).mass = A.mass M := mass_window (A.window M)


namespace Consistent

variable {δ : S.Obj → ℝ} (h : M.Consistent δ)
include h

theorem left (x : S.Obj) : M.ScaleTo (front M x) (δ x) :=
  (h.right x).iso (rearBraid M x)

theorem vol (x : S.Obj) : (M.obj x).vol = M.mass * δ x :=
  (M.mapIso (S.unitLeft x)).vol_eq.symm.trans ((h.right x).vol S.unit)

theorem rk_le (f : x ⟶ₚ y) : (M.map f).rk ≤ M.mass * δ x :=
  (M.map f).rk_le_src.trans_eq (h.vol x)

theorem rk_zero (hz : M.mass = 0) (f : x ⟶ₚ y) : (M.map f).rk = 0 :=
  ((h.rk_le f).trans_eq (by rw [hz, zero_mul])).antisymm (Hom.rk_nonneg _)

theorem window [S.Sized] {A : Cell x} (w : A.Window M L) :
    L.Consistent δ where
  right y := w.scaleTo (w.shift y) (h.right y)

theorem grade [S.Sized] (A : Cell x) :
    (A.grade M).Consistent δ := h.window (A.window M)

theorem dim_add (hp : 0 < M.mass) {f : x ⟶ₚ y} {g : y ⟶ₚ z} (hx : (M.map f).Short (M.map g)) :
    δ y = δ x + δ z :=
  mul_left_cancel₀ hp.ne' (by simpa only [h.vol, mul_add] using hx.vol)

theorem pureShort [C.Strict] (hp : 0 < M.mass) {f : x ⟶ₚ y} {g : y ⟶ₚ z}
    (hx : (M.map f).Short (M.map g)) :
    PureShort (rearMap M f) (rearMap M g) where
  short d := (h.left d).short hx
  rk p := by rw [(h.right y).rk, (h.right x).rk, (h.right z).rk, h.dim_add hp hx, mul_add]


theorem short [C.Strict] [S.Sized] (hp : 0 < M.mass)
    {d : S.Obj} {A : Cell d} (w : A.Window M L)
    {f : x ⟶ₚ y} {g : y ⟶ₚ z} (hx : (M.map f).Short (M.map g)) :
    (L.map f).Short (L.map g) := by
  have ps := h.pureShort hp hx
  have hm (e : S.Obj) :
      gap (A.hi.eval (rear M e)) (A.lo.eval (rear M e)) = (L.obj e).vol := by
    rw [w.vol, gap, inf_eq_right.mpr (A.le _)]
    rfl
  rw [Hom.short_iff_ranks]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w.rk, Syn.eval_map, Hom.gap_map]
    exact (congrArg (gap _) (ps.comap A.lo)).trans (hm x)
  · rw [w.rk, Syn.eval_map]
    exact (congrArg (gap · _) (ps.map A.hi)).trans (hm z)
  · have hz := ((h.left d).short hx).exact.comp_zero
    rw [← map_comp, front_map] at hz
    rw [← map_comp, w.rk, Syn.eval_map, hz, Hom.zero_map]
    exact gap_eq_zero.mpr bot_le
  · simp only [(h.window w).vol, h.dim_add hp hx, mul_add]

end Consistent

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model

/-! ## Averaging ranks -/

namespace OAI.NumberTheory.BSD.Transfer.Cell
open AddSeed Stage.Obj

variable {S : AddSeed} {d x y : S.Obj}


def trans (A B : Cell d) (h : A.hi = B.lo) : Cell d := ⟨A.lo, B.hi, A.le.trans (h.le.trans B.le)⟩

@[simp] theorem lo_trans (A B : Cell d) (h : A.hi = B.lo) : (A.trans B h).lo = A.lo := rfl
@[simp] theorem hi_trans (A B : Cell d) (h : A.hi = B.lo) : (A.trans B h).hi = B.hi := rfl

def lower (U : Syn d) : Cell d := ⟨⊥, U, bot_le⟩
def upper (U : Syn d) : Cell d := ⟨U, ⊤, le_top⟩

@[simp] theorem lo_lower (U : Syn d) : (lower U).lo = ⊥ := rfl
@[simp] theorem hi_lower (U : Syn d) : (lower U).hi = U := rfl
@[simp] theorem lo_upper (U : Syn d) : (upper U).lo = U := rfl
@[simp] theorem hi_upper (U : Syn d) : (upper U).hi = ⊤ := rfl

/-- Equality of total values in an additive inequality forces equality
on every interval. -/
theorem sandwich (r s : Cell d → ℝ)
    (hr : ∀ A B h, r (A.trans B h) ≤ r A + r B)
    (hs : ∀ A B h, s A + s B ≤ s (A.trans B h))
    (h : ∀ A, r A ≤ s A)
    (ht : s (whole d) ≤ r (whole d))
    (A : Cell d) : r A = s A := by
  let L := lower A.lo
  let R := upper A.hi
  by_contra ne
  have : r (whole d) < s (whole d) :=
    calc
      _ ≤ r L + r (A.trans R rfl) := hr _ _ rfl

      _ ≤ r L + (r A + r R) := add_le_add le_rfl (hr A R rfl)
      _ < s L + (s A + s R) := add_lt_add_of_le_of_lt (h L)
        (add_lt_add_of_lt_of_le ((h A).lt_of_ne ne) (h R))
      _ ≤ s L + s (A.trans R rfl) := add_le_add le_rfl (hs A R rfl)
      _ ≤ _ := hs _ _ rfl
  exact this.not_ge ht

variable {C : Stage} (M : S.Model C) (A : Cell d)

theorem mass_le : A.mass M ≤ (M.obj d).vol :=
  sub_le_self _ (Cut.len_nonneg _) |>.trans (Cut.len_le_vol _)

@[simp] theorem mass_lower (U : Syn d) : (lower U).mass M = len (U.eval M) := by simp [mass]

@[simp] theorem mass_upper (U : Syn d) : (upper U).mass M = (M.obj d).vol - len (U.eval M) := by
  simp [mass]

@[simp] theorem mass_trans (B : Cell d) (h : A.hi = B.lo) :
    (A.trans B h).mass M = A.mass M + B.mass M := by
  simp only [mass, hi_trans, lo_trans, h]
  rw [add_comm, sub_add_sub_cancel]

private theorem gap_ineq {L : Type*} [ValLat L] {X Y B D : L} (xy : X ≤ Y)
    (bd : B ≤ D) (xd : X ≤ D) :
    gap X B + gap Y D ≤ gap Y B := by
  refine (add_le_add (gap_mono_left (le_inf xy xd) B) le_rfl).trans ?_
  unfold gap
  rw [inf_assoc, inf_eq_right.mpr bd, add_comm, sub_add_sub_cancel]

variable [S.Tensor] [S.Sized]

def grank (f : x ⟶ₚ y) : ℝ := ((A.grade M).map f).rk

theorem Window.grank {A : Cell d} {M L : S.Model C} (w : A.Window M L) (f : x ⟶ₚ y) :
    grank M A f = (L.map f).rk := by
  rw [Cell.grank, (A.window M).rk, w.rk]

theorem grank_trans (B : Cell d) (h : A.hi = B.lo) (f : x ⟶ₚ y) :
    A.grank M f + B.grank M f ≤ (A.trans B h).grank M f := by
  unfold grank
  rw [(A.window M).rk, (B.window M).rk, ((A.trans B h).window M).rk, lo_trans, hi_trans]
  exact gap_ineq
    (Syn.map_mono _ (Syn.cyl_mono (h.le.trans B.le) x) M)
    (Syn.cyl_mono (A.le.trans h.le) y M)
    (by rw [h]; exact B.lo.cyl_respects f M)


end OAI.NumberTheory.BSD.Transfer.Cell

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Consistent

open Cell

variable {S : AddSeed} [S.Tensor] [S.Sized] {d x y : S.Obj} {C : Stage}
  {M : S.Model C} {δ : S.Obj → ℝ}

/-- If there is a lower bound on rank on all cells and a matching
upper bound globally, there is equality on all cells. -/
theorem sandwich_rk (h : M.Consistent δ) (hd : 0 ≤ δ d) (f : x ⟶ₚ y) (r : ℝ)
    (hfull : (M.map f).rk ≤ M.mass * r)
    (hlower : ∀ A : Cell d, A.mass M * r ≤ A.grank M f)
    (A : Cell d) : A.grank M f = A.mass M * r := by
  symm
  refine sandwich (fun B => B.mass M * r) (fun B => B.grank M f)
    (fun _ _ _ => by rw [mass_trans, add_mul]) (fun B C h' => grank_trans M B C h' f) hlower ?_ A
  rw [(wholeWindow M d).grank, (h.left d).rk, mass_whole, h.vol, mul_right_comm M.mass]
  exact mul_le_mul_of_nonneg_right hfull hd

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Consistent
