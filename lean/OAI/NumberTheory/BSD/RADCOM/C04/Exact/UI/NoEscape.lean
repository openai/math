module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Late
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Escape
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Interval
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.KD
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Plus
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank

/-!
# Rigidity forces both-sided UI
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

open OAI.NumberTheory.HeckeWeil.AR

section
variable {W : Coh} [W.Here] {P : GoodSet} [W.KD P] {F R : W.C.RF} {c : ℝ}

theorem scale_ker (f : F.WeakRF P) (r : R.WeakRF P) (e : F.ρ = c * R.ρ) (B : Box) (w : ℝ) :
    W.deg (F.T w) (F.evalKer B w) = c * W.deg (R.T w) (R.evalKer B w) := by
  by_cases z : R.ρ = 0
  · have k := Table.defect_zero (W := W) B w
    rw [Table.defect, show W.d ((0 : W.C.RF).S B w) = 0 from W.d_zero,zero_add] at k
    rw [z,mul_zero] at e
    rw [r.ρ_eq_zero_iff.mp z,f.ρ_eq_zero_iff.mp e,k,mul_zero]
  apply mul_right_cancel₀ z
  rw [deg_evalKer_prop f r,e]
  ring

end

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

variable (h : TestRF U P X R c)

variable {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)
variable (lines : ∀ p : Nat.Primes, L.Lines (fun i => (W i).place p) (V.place p))

variable [V.KD P] [SlotCompletion]
include h a lines

theorem no_escape (B : Box) (w : ℝ) (Y : ∀ i, (W i).G.Cut)
    (hy : ∀ᶠ i in U, (W i).Reg ((X i).S B w) (Y i))
    (small : Tendsto (fun i => len (Y i)) U (𝓝 0))
    (δ : ℝ) (large : ∀ᶠ i in U, δ ≤ (W i).deg ((X i).S B w) (Y i)) :
    δ ≤ 0 := by
  have := L.formComplete
  have := L.torComplete
  obtain ⟨b,hb⟩ := h.refRF.bound
  obtain ⟨F,f,e,_,ker⟩ := SlotCompletion.exists_rf (h.late a lines hb)
  subst T
  obtain ⟨p,hp⟩ := P.exists_mem
  have t := (h.refRF.full B).const_mul c
  rw [mul_zero] at t
  apply ge_of_tendsto t
  filter_upwards [ker B, eventually_ge_atTop w, eventually_ge_atTop (B.h * logPrime p)]
    with u k wu hu
  let Z i := ((W i).η.arr (((X i).slot B).rad p w u)).map (Y i)
  have s := h.sharp B hp wu
  have l := (h.bound'_K a hp hu (Y := Z)
    ((s.and hy).mono fun _ g => g.1.reg_map g.2)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun _ => Cut.len_nonneg _) (fun _ => Arr.len_map_le ..))
    (((s.and hy).and large).mono fun _ g => g.2.trans (g.1.1.le_deg_map g.1.2))).2
  change V.qdeg (F.T u) _ ≤ _ at l
  have d : V.d (F.T u) = 0 := (f.tape.neutral u).eq
  rw [← k, qdeg, d, scale_ker f.toWeakRF h.refRF.toWeakRF (h.tape_mult a)] at l
  change δ ≤ c * R.defect B u
  rw [Table.defect, mul_add]
  linarith

omit a in
theorem adm [FreeUl U] (j : SlotV) : Adm U W (fun i => (X i).obj j) := by
  obtain ⟨T,⟨a⟩⟩ := h.exists_tape L
  cases j with
  | tape w => exact h.adm_T w
  | slot B w =>
    exact .of_no_escape (h.bundle_S B w) (h.rank_S B w) (h.degree B w) (h.ui B w)
      (h.no_escape a lines B w)

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
