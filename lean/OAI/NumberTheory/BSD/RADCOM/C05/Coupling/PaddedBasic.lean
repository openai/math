module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic

/-!
# Basic lemmas about tensor walls and padded systems

Includes triangle on pairs, restriction of coherence, and the standard
wall systems given by `IsExtension` or `IsTwo`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

namespace TensorWalls

variable {C : Sheet} {Y W : TensorWalls C} {pool pool' : Set ℕ}

theorem Triangle.mono (h : Y.Triangle pool) (hsub : pool' ⊆ pool) :
    Y.Triangle pool' :=
  fun _ _ hi hj => h (hsub hi) (hsub hj)

theorem Triangle.triangle (h : Y.Triangle pool) {s : Finset ℕ}
    (hs : ↑s ⊆ pool) (hcard : s.card ≤ 2) : (Y.wall s).Triangle s := by
  intro i j hi hj hij
  have e : ({i,j} : Finset ℕ) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption
    · simpa [hij]
  rw [← e]
  exact h (hs hi) (hs hj) hij

theorem Triangle.pair (h : Y.Triangle pool) {i j} (hi : i ∈ pool) (hj : j ∈ pool) :
    (Y.wall {i,j}).Triangle {i,j} := by
  apply h.triangle
  · simpa using Set.pair_subset_iff.mpr ⟨hi, hj⟩
  · exact Finset.card_le_two

variable [C.Tensor] {D D' E E' : Finset ℕ → WallDom}

private theorem step_mono {d e : WallDom} (h : d ≤ e) {p : Wall ℤ}
    (hp : d.Step p) : e.Step p :=
  ⟨h.ray hp.ray, h.scalar hp.scalar, hp.nonneg⟩

theorem RightAction.restrict (h : W.RightAction pool D E Y) (hsub : pool' ⊆ pool)
    (hd : ∀ ⦃s : Finset ℕ⦄, ↑s ⊆ pool' → D' s ≤ D s)
    (he : ∀ ⦃s : Finset ℕ⦄, ↑s ⊆ pool' → E' s ≤ E s) :
    W.RightAction pool' D' E' Y where
  on hs ht st ha hb := h.on (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb)
  iso hs ht st ha hb := h.iso (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb)
  mul_unit hs ha := h.mul_unit (hs.trans hsub) ((hd hs).valid ha)
  assoc hs ht hu st su tu ha hb hg :=
    h.assoc (hs.trans hsub) (ht.trans hsub) (hu.trans hsub) st su tu
      ((hd hs).valid ha) ((he ht).valid hb) ((he hu).valid hg)
  d_left hs ht st ha hb hp := h.d_left (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb) (step_mono (hd hs) hp)
  d_right hs ht st ha hb hp := h.d_right (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((he ht).valid hb) (step_mono (he ht) hp)

theorem Coherent.restrict (h : Y.Coherent pool D) (hsub : pool' ⊆ pool)
    (hd : ∀ ⦃s : Finset ℕ⦄, ↑s ⊆ pool' → D' s ≤ D s) :
    Y.Coherent pool' D' where
  toRightAction := h.toRightAction.restrict hsub hd hd
  unit := h.unit

  comm hs ht st ha hb := h.comm (hs.trans hsub) (ht.trans hsub) st
    ((hd hs).valid ha) ((hd ht).valid hb)

private theorem dom_refl (d : WallDom) : d ≤ d :=
  ⟨fun h => h, fun h => h, fun h => h⟩

theorem RightAction.mono (h : W.RightAction pool D E Y) (hsub : pool' ⊆ pool) :
    W.RightAction pool' D E Y :=
  h.restrict hsub (fun _ _ => dom_refl _) (fun _ _ => dom_refl _)

theorem Coherent.mono (h : Y.Coherent pool D) (hsub : pool' ⊆ pool) :
    Y.Coherent pool' D :=
  h.restrict hsub (fun _ _ => dom_refl _)

theorem IsStd.mono [C.Length] {rw} (h : Y.IsStd pool rw) (hsub : pool' ⊆ pool) :
    Y.IsStd pool' rw where
  coherent := h.coherent.mono hsub
  std hs := h.std (hs.trans hsub)

end TensorWalls

namespace C05

namespace Padded

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length]
variable {W : Padded T C} {Y : TensorWalls C}

theorem IsExtension.isRat {z p s} (h : W.IsExtension z p Y) (hs : s ⊆ p) :
    (W.wall s).IsRat (z ∪ s) 1 where
  laws := h.laws hs
  cover := h.cover hs
  rk ha := (h.rk hs ha).trans (one_mul _).symm

variable {k : Kinds} {pool : Set ℕ} {rw : Bool}

theorem IsTwo.std (h : W.IsTwo k pool rw) {s : Finset ℕ} {c}
    (hs : ↑s ⊆ pool) (hm : k.Mono c s) :
    (W.wall s).IsStd s rw 1 where
  laws := by rw [← hm.dom_eq]; exact h.laws hs
  cover := by rw [← hm.dom_eq]; exact h.cover hs
  rk ha := (h.rk hs (hm.valid ha)).trans (one_mul _).symm

theorem IsTwo.isStd (h : W.IsTwo k pool rw) (c : Bool) :
    W.toTensorWalls.IsStd {i ∈ pool | k i = c} rw := by
  have sub : {i ∈ pool | k i = c} ⊆ pool := fun _ hi => hi.1
  have hm {s : Finset ℕ} (hs : ↑s ⊆ {i ∈ pool | k i = c}) : k.Mono c s :=
    fun _ hi => (hs hi).2
  constructor
  · refine h.coherent.restrict sub ?_
    intro s hs
    rw [(hm hs).dom_eq]
    exact TensorWalls.dom_refl _
  · exact fun hs => h.std (hs.trans sub) (hm hs)

end Padded

theorem Kinds.markClosed (k : Kinds) (s : Finset ℕ) (rw : Bool) :
    (k.dom s rw).MarkClosed (k.Allows s) where
  zero := .zero
  add := Kinds.Allows.add
  valid := Kinds.Valid.add_mark

end C05
end OAI.NumberTheory.BSD.RADCOM
