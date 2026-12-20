module
public import OAI.NumberTheory.BSD.C03.Core
public import OAI.NumberTheory.BSD.Cat.Slice
import OAI.NumberTheory.BSD.C03.Degree

/-!
# The torsion category, with degree as length

`A.torSlice` is the slice, `A.T` its stage. See `OAI.NumberTheory.BSD.Cat.Slice` for
the API: `A.torSlice.wrap X hx`, `wrapCut`, `wrapHom`, `forget`, etc.
All the elements remain literally the same.

Strictness is automatic. Under `A.TorsionComplete` this is a full stage.
We also record the same for slices of torsion objects with weight a fixed
positive multiple of the degree (for later use on local stages).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC

open ShaFiniteness Stage Obj Function

variable (A : AC) {X : A.C.Obj}

@[implicit_reducible] def torSlice : Slice A.C where
  ok X := X.vol = 0
  wt := A.degree

theorem torSlice_ok : A.torSlice.ok X ↔ X.vol = 0 := Iff.rfl

theorem torSlice_wt (X : A.C.Obj) : A.torSlice.wt X = A.degree X := rfl

theorem torSlice_len (U : X.Cut) : A.torSlice.len U = A.dlen U := rfl

instance : A.torSlice.Law where
  ok_zero {X} h := by
    have e : (⊤ : X.Cut) = ⊥ := bot_unique fun x _ => Cut.mem_bot.mpr (h.elim x _)
    exact (congrArg HeckeWeil.AR.len e).trans Cut.len_bot
  ok_inj hy f hf :=
    le_antisymm
      ((Hom.len_map_of_injective hf ⊤).symm.trans_le ((Cut.len_le_vol _).trans_eq hy))
      (Obj.vol_nonneg _)
  ok_surj hx f hf := by
    have h := f.rank ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr hf] at h
    exact le_antisymm
      ((le_add_of_nonneg_right (Cut.len_nonneg _)).trans_eq (h.trans hx))
      (Obj.vol_nonneg _)
  ok_prod hx hy :=
    (Obj.vol_prod ..).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  wt_nonneg := A.degree_nonneg
  wt_short _ := A.degree_short

theorem torSlice_d1 (U V : X.Cut) : A.torSlice.d1 U V = A.ddist U V := by
  change A.dlen U - A.dlen (U ⊓ V) + (A.dlen V - A.dlen (V ⊓ U)) = _
  rw [inf_comm V, ddist]
  linarith only [A.dlen_mod U V]

/-- Stage of torsion objects. -/
abbrev T := A.torSlice.stage

instance : A.T.Strict := A.torSlice.strict_of_pos A.degree_pos

theorem torsionComplete_iff : A.TorsionComplete ↔ A.T.Full := by
  rw [A.torSlice.full_iff]
  simp only [torSlice_ok, torSlice_d1]
  exact ⟨fun h => @h.complete, fun h => ⟨@h⟩⟩

instance [A.TorsionComplete] : A.T.Full := A.torsionComplete_iff.mp ‹_›

/-- Conversions under wrapping with the core degree notation. -/
theorem wrap_vol (hx : X.vol = 0) : (A.torSlice.wrap X hx).vol = A.degree X :=
  A.torSlice.vol_wrap _ _

theorem wrap_len (hx : X.vol = 0) (U : X.Cut) :
    HeckeWeil.AR.len (A.torSlice.wrapCut hx U) = A.dlen U :=
  A.torSlice.len_wrapCut _ _

theorem wrap_dist (hx : X.vol = 0) (U V : X.Cut) :
    dist (A.torSlice.wrapCut hx U) (A.torSlice.wrapCut hx V) = A.ddist U V :=
  (A.torSlice.dist_wrapCut ..).trans (A.torSlice_d1 ..)

/-! ## Other torsion slices -/

structure TorScale (s : Slice A.C) (c : ℝ) : Prop where
  pos : 0 < c
  vol_zero {X : A.C.Obj} (h : s.ok X) : X.vol = 0
  wt {X : A.C.Obj} (h : s.ok X) : s.wt X = A.degree X / c

namespace TorScale

variable {A} {s : Slice A.C} [s.Law] {c : ℝ} (h : A.TorScale s c)
include h

theorem len (hx : s.ok X) (U : X.Cut) : s.len U = A.dlen U / c :=
  h.wt (s.ok_sub hx U)

theorem d1 (hx : s.ok X) (U V : X.Cut) : s.d1 U V = A.ddist U V / c := by
  rw [s.d1_eq_sub hx, h.len hx, h.len hx, ← sub_div]
  rfl

theorem strict : s.stage.Strict := by
  apply s.strict_of_pos
  intro X hx hX
  rw [h.wt hx]
  exact div_pos (A.degree_pos (h.vol_zero hx) hX) h.pos

theorem full [A.TorsionComplete] : s.stage.Full := by
  let := h.strict
  apply s.full_iff.mpr
  intro X hx U hc
  simp only [h.d1 hx] at hc ⊢
  have hU (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ n ≥ N, A.ddist (U m) (U n) < ε := by
    simpa only [div_lt_div_iff_of_pos_right h.pos] using hc (ε / c) (div_pos hε h.pos)
  obtain ⟨V, hv⟩ := TorsionComplete.complete (h.vol_zero hx) U hU
  exact ⟨V, fun ε hε => by
    simpa only [div_lt_iff₀ h.pos] using hv (ε * c) (mul_pos hε h.pos)⟩

end TorScale
end OAI.NumberTheory.BSD.AC
