module

public import OAI.NumberTheory.Langlands.Jensen.CellMarks
public import OAI.NumberTheory.Langlands.MarkInterp
import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Geodesic inputs and uniform limits for positive and negative families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands Langlands

open scoped Langlands.Ac NNReal
open Langlands.LForm

universe u v
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

open Langlands.Rack

variable [FBComplement C] [LMS.CompletionTheory.{u}]
  [NatTransferWorks.{u,v}] [TransferAPI.{u,v}]

section Rack

variable {Ω : Type v} {J : JensenTest Ω} {g : Gens (FB.system C) Ω} {x y : Ω → Cell L}

private lemma interp_direct (a : L.Coord A) (hx : CellMark J g x) (hy : CellMark J g y)
    {t} (ht : t ∈ J.h) (ht01 : ∀ s, t s ∈ Set.Icc 0 1)
    (hd : J.source (fun s => dist (x s) (y s) ^ 2) =
      dist (x J.center) (y J.center) ^ 2) :
    CellMark J g (fun s => interp (x s) (y s) (t s)) := by
  apply (cellMark_coord a).mpr
  have eqn s :
      a.place.symm (interp (x s) (y s) (t s)) =
        interp (a.place.symm (x s)) (a.place.symm (y s)) (t s) :=
    a.place.injective (by simp [a.place_interp])
  rw [funext eqn]
  apply (hx.coord a).interp (hy.coord a) ht ht01
  have sc (x y : Cell L) :
      A.dim * dist (a.place.symm x) (a.place.symm y) ^ 2 = dist x y ^ 2 := by
    have h := a.dist_place (a.place.symm x) (a.place.symm y)
    simp only [OrderIso.apply_symm_apply] at h
    rw [h, mul_pow, Real.sq_sqrt A.dim_pos.le]
  rw [← mul_right_inj' A.dim_ne_zero, ← Mean.const_mul]
  simpa only [sc] using hd

lemma Rack.CellMark.interp (hx : CellMark J g x) (hy : CellMark J g y)
    {t} (ht : t ∈ J.h) (ht01 : ∀ s, t s ∈ Set.Icc 0 1)
    (hd : J.source (fun s => dist (x s) (y s) ^ 2) =
      dist (x J.center) (y J.center) ^ 2) :
    CellMark J g (fun s => interp (x s) (y s) (t s)) := by
  obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
  have l := Cell.iso_slot (M := L) (0 : Cell M)
  suffices h : CellMark J g (fun s => Cell.sum (0 : Cell M) (Langlands.interp (x s) (y s) (t s))) from
    fun i => (h i).snd
  have := a.cat
  have := slotCAT (L := L)
  simp only [l.interp]
  exact interp_direct a (fun i => (hx i).slot M) (fun i => (hy i).slot M)
    ht ht01 (by simpa only [l.dist_eq] using hd)

end Rack

namespace Jensen
open Langlands.BLine

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  {U : Set (BLine K)} {g : Gens (FB.system C) K}
  {x y : K → Cell L}

lemma CellMarkOn.interp (hx : CellMarkOn U g x) (hy : CellMarkOn U g y)
    {t} (ht : HarmOn U t) (ht01 : ∀ z, pt z ∈ U → t z ∈ Set.Icc 0 1)
    (hd : HarmOn U (fun z => dist (x z) (y z) ^ 2)) :
    CellMarkOn U g (fun z => interp (x z) (y z) (t z)) := by
  refine ⟨?_, fun hb T => (hx.mark hb T).interp (hy.mark hb T) (T.mem_of_harm ht hb)
    (fun z => ht01 z (hb z.2)) (T.harmonic (T.mem_of_harm hd hb))⟩
  have := slotCAT (L := L)
  exact hx.reg.interp hy.reg ht.regOn

omit [NatTransferWorks.{u,v}] [TransferAPI.{u,v}]

variable {i : Side}

omit [IsAlgClosed K] in
lemma CellSignedOn.of_approx_rdist (hx : RegOn U x)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ y, CellSignedOn b.set g i y ∧
      ∀ z, pt z ∈ b.set → rdist (x z) (y z) ≤ ε) :
    CellSignedOn U g i x := by
  obtain ⟨_, M, A, ⟨a⟩⟩ := L.slot
  apply snd (x := fun _ => (0 : Cell M))
  apply (cellSignedOn_coord a).mpr
  apply SignedOn.of_approx_rdist ((hx.map (Cell.iso_slot _).lipschitzWith).map a.lip_symm_place)
  intro b hb ε he
  obtain ⟨y, hy, k⟩ := h b hb _ (mul_pos A.dim_pos he)
  refine ⟨_, (hy.slot M).coord a, fun z hz => ?_⟩
  rw [← mul_le_mul_iff_right₀ A.dim_pos, rdist, mul_add, ← a.gap_place, ← a.gap_place]
  simpa [rdist, Cell.gap_sum] using k z hz

omit [IsAlgClosed K] in
lemma CellMarkOn.of_approx_rdist (hx : RegOn U x)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ y, CellMarkOn b.set g y ∧
      ∀ z, pt z ∈ b.set → rdist (x z) (y z) ≤ ε) :
    CellMarkOn U g x :=
  cellMarkOn_of_signed fun i => .of_approx_rdist hx fun b hb ε he =>
    let ⟨_,hy,k⟩ := h b hb ε he
    ⟨_, hy.signed i, k⟩

lemma CellSignedOn.of_approx (hU : IsOpen U)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ y, CellSignedOn b.set g i y ∧
      ∀ z, pt z ∈ b.set → dist (x z) (y z) ≤ ε) :
    CellSignedOn U g i x := by
  obtain ⟨_, M, A, ⟨a⟩⟩ := L.slot
  apply snd (x := fun _ => (0 : Cell M))
  apply (cellSignedOn_coord a).mpr
  apply SignedOn.of_approx hU
  intro b hb ε he
  obtain ⟨y, hy, k⟩ := h b hb _ (mul_pos (Real.sqrt_pos.mpr A.dim_pos) he)
  refine ⟨_, (hy.slot M).coord a, fun z hz => ?_⟩
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr A.dim_pos), ← a.dist_place]
  simpa [(Cell.iso_slot _).dist_eq] using k z hz

lemma CellMarkOn.of_approx (hU : IsOpen U)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ y, CellMarkOn b.set g y ∧
      ∀ z, pt z ∈ b.set → dist (x z) (y z) ≤ ε) :
    CellMarkOn U g x :=
  cellMarkOn_of_signed fun i => .of_approx hU fun b hb ε he =>
    let ⟨_,hy,k⟩ := h b hb ε he
    ⟨_, hy.signed i, k⟩

end Jensen
end OAI.NumberTheory.Langlands
