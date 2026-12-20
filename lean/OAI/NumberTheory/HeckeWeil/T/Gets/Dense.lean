module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Atom

/-!
# Factorization of a dense local operation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K R X Y : Type} [Field K] [Finite R] [Finite X] [Finite Y]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {c : ℝ}
variable {u : X → ℝ}

namespace Ctx

/-- Dense generator. -/
def kit (L : Layout Plane X) (u : X → ℝ) (hu : L.view.Score u) (T : Matrix R X K) :
    Gen K R where
  X := X
  view := L.view
  sep := fun _ _ h => L.separate h
  s := u
  hs := hu
  T := T

/-- Layout confined to specified temperatures. -/
def inside (L : Layout Plane X) (s : Finset Plane) : Prop :=
  L.supp ⊆ ((insert 0 s : Finset Plane) : Set Plane)

/-- Temperatures in scope. -/
abbrev Scope (s : Finset Plane) := ↥(insert 0 s)

variable {L : Layout Plane X} {M : Layout Plane Y}

/-- Decompose a dense layout. -/
def coords [Nonempty X] (hL : inside L s) : X ≃ ∀ a : Scope s, L.Leg a :=
  L.legEquivOn _ hL

omit [Finite X] in
lemma coords_rel [Nonempty X] (hL : inside L s) (a : Plane) (x y : X) :
    L.rel a x y ↔ ∀ b : Scope s, a = b → coords hL x b = coords hL y b := by
  refine ⟨?_, fun h => ?_⟩
  · rintro k b rfl; exact (L.coord_eq_iff ..).mpr k
  · by_contra n
    exact n ((L.coord_eq_iff ..).mp (h ⟨a, hL ⟨_, _, n⟩⟩ rfl))

lemma partialScore [Nonempty X] (hL : inside L s) (hu : L.view.Score u) :
    ∃ p : ∀ a : Scope s, L.Leg a → ℝ, ∀ x, u x = ∑ a, p a (coords hL x a) := by
  obtain ⟨f, hf, eqw⟩ := hu.split (Finset.insert_nonempty ..) hL
  have hf' (a) : L.At a (f a) := hf a
  refine ⟨fun a => (hf' a).lift, fun x => ?_⟩
  rw [← eqw, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun a _ => ((hf' a).lift_coord x).symm

omit [Finite X] [Finite Y] in
lemma partialMatrix [Nonempty X] [Nonempty Y] (hL : inside L s) (hM : inside M s)
    {A : Matrix Y X K} (h : IsLocal L M A) :
    ∃ B : ∀ a : Scope s, Matrix (M.Leg a) (L.Leg a) K, ∀ y x,
      A y x = ∏ a, B a (coords hM y a) (coords hL x a) := by
  obtain ⟨f, hf, get⟩ := h.raw.factor_nonempty _ (Finset.insert_nonempty ..)
    ((M.supp_prod L).trans (Set.union_subset hM hL))
  refine ⟨fun a => Matrix.of fun y x => f a (y.out, x.out), fun y x => ?_⟩
  refine (get (y, x)).trans ?_
  rw [← Finset.prod_attach]
  exact Finset.prod_congr rfl fun a _ => hf a _ _
    ⟨(M.coord_eq_iff ..).mp (M.coord_out ..).symm,
      (L.coord_eq_iff ..).mp (L.coord_out ..).symm⟩

omit [Field K] [Finite R] in
lemma kitIn (hL : inside L s) (hu : L.view.Score u) (T : Matrix R X K) :
    (kit L u hu T).In s := fun _ h => Finset.mem_insert.mp (hL h)

lemma realShares {I : Type} [Fintype I] {f : I → WithBot ℝ}
    (h : ∑ i, f i ≤ ↑c) (ne : ∑ i, f i ≠ ⊥) :
    ∃ w : I → ℝ, (∀ i, f i ≤ ↑(w i)) ∧ ∑ i, w i ≤ c := by
  have g (i) : ∃ x : ℝ, f i = ↑x := by
    cases e : f i with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [Fintype.sum_eq_add_sum_subtype_ne f i, e, WithBot.bot_add] at ne; contradiction
  choose w eq using g
  refine ⟨w, fun i => (eq i).le, ?_⟩
  simp only [eq, ← WithBot.coe_sum, WithBot.coe_le_coe] at h; exact h

end Ctx

open Ctx

namespace Gets

variable {L : Layout Plane X} {M : Layout Plane Y}
variable {v : Y → ℝ} {A : Matrix Y X K}

lemma k_leaf [DecidableEq X] {a} (ha : a ∈ live s)
    (hc : C.toll u v A ≤ ↑c) :
    Gets C r s c (atom a v A.transpose) (atom a u (1 : Matrix X X K)) := by
  let := Fintype.ofFinite X
  exact k_atom ha hc (by simp [mv_apply, Matrix.one_apply])

lemma k_port [DecidableEq X]
    (hL : inside L s) (hM : inside M s) (hu : L.view.Score u) (hv : M.view.Score v)
    (h : IsLocal L M A) (hc : C.toll u v A ≤ ↑c) :
    Gets C r s c (kit M v hv A.transpose) (kit L u hu (1 : Matrix X X K)) := by
  by_cases hz : A = 0
  · subst A
    exact k_zero (kitIn hM ..) (kitIn hL ..) rfl c
  have : Nonempty X := by by_contra! hz'; exact hz (by ext _ x; exact isEmptyElim x)
  have : Nonempty Y := by by_contra! hz'; exact hz (by ext y; exact isEmptyElim y)
  obtain ⟨p, hp⟩ := partialScore hL hu
  obtain ⟨q, hq⟩ := partialScore hM hv
  obtain ⟨B, eq⟩ := partialMatrix hL hM h
  have toll : ∑ a, C.toll (p a) (q a) (B a) = C.toll u v A := by
    rw [← C.toll_pi, ← C.toll_reindex (coords hL) (coords hM)]
    congr 1
    · ext; exact (hp _).symm
    · ext; exact (hq _).symm
    · ext; exact (eq ..).symm
  obtain ⟨w, hw, le⟩ := realShares (toll.trans_le hc)
    (toll.trans_ne (mt (C.toll_eq_bot).mp hz))
  refine (((k_pi (fun a : Scope s =>
    k_leaf (C := C) (s := s) (r := r) (a := a) (Finset.mem_insert.mp a.prop) (hw a))).k_rows
      (coords hL)).k_mono le).k_recog (coords (X := Y) hM) (coords (X := X) hL) ?_ ?_
  · exact ⟨coords_rel hM, hq, fun x y => eq y x⟩
  · refine ⟨coords_rel hL, hp, fun x y => ?_⟩
    change (1 : Matrix X X K) x y =
      ∏ a, (1 : Matrix _ _ K) (coords hL x a) (coords hL y a)
    change X at y
    simp only [Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
    simp [← funext_iff]

lemma k_dense (hL : inside L s) (hM : inside M s)
    (hu : L.view.Score u) (hv : M.view.Score v)
    (h : IsLocal L M A) (hc : C.toll u v A ≤ ↑c)
    {T : Matrix R X K} {U : Matrix R Y K}
    (get : ∀ i, U i = mv A (T i)) :
    Gets C r s c (kit M v hv U) (kit L u hu T) := by
  let := Fintype.ofFinite X
  have eq : U = T * A.transpose := by
    ext
    rw [get, mv_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [eq]
  nth_rw 2 [← Matrix.mul_one T]
  exact (k_port hL hM hu hv h hc).k_left T

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
