module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Perfect
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrSecBasic

/-!
# Tuple model for curve tests

Primitive paths. Sharp detection on a label gives (by total
length) perfect interpolation on all such sites.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG
open scoped Classical

structure Positive {Λ : Type} (T : Λ → BMat) (w : BVec) (d : ℤ) : Prop where
  pos : 0 < d
  pos_add (t : Λ) : 0 < d + qval (T t) w

section
open Filter
variable {Λ : Type} {T : Λ → BMat} {w : BVec} {d : ℤ}

lemma positive_of_large {S} (h : Large T w d S) : Positive T w d :=
  ⟨h.pos,h.pos_add⟩

lemma enough_sites {d : ℤ} (hd : 0 ≤ d) : ∃ R : Finset Γ, R.card = d := by
  obtain ⟨R,h⟩ := Infinite.exists_subset_card_eq Γ d.toNat
  exact ⟨R,by rw [h, Int.toNat_of_nonneg hd]⟩

lemma Positive.eventually [Finite Λ] (h : Positive T w d) :
    ∀ᶠ S in atTop, Large T w d S := by
  have e (i : ℤ) : ∀ᶠ S : Finset Γ in atTop, i < S.card := by
    obtain ⟨U,hU⟩ := enough_sites (le_max_left 0 (i + 1))
    filter_upwards [eventually_ge_atTop U] with S hS
    have := Finset.card_le_card hS
    omega
  have e' : ∀ᶠ S : Finset Γ in atTop, ∀ t, d + qval (T t) w < S.card :=
    eventually_all.2 fun _ => e _
  filter_upwards [e d, e'] with S h₁ h₂
  exact ⟨h.pos,h₁,h.pos_add,h₂⟩

lemma Positive.cofinal [Finite Λ] (h : Positive T w d) (S : Finset Γ) :
    ∃ U, S ⊆ U ∧ Large T w d U :=
  ((eventually_ge_atTop S).and h.eventually).exists

lemma positive_eventually [Finite Λ] (T : Λ → BMat) (w) (q : ℤ) :
    ∀ᶠ n in atTop, Positive T w (n - q) := by
  have e : ∀ᶠ n in atTop, ∀ t, q - qval (T t) w < n :=
    eventually_all.2 fun _ => eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop q, e] with n h₁ h₂
  exact ⟨sub_pos.mpr h₁, fun t => by have := h₂ t; omega⟩

end

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable {gr : GrAssign X W}
variable [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → BMat}
variable {ops : (ω : Ω) → GaugeOp (X ω) (Fin 2)}

structure Test (gr : GrAssign X W) (ops : (ω : Ω) → GaugeOp (X ω) (Fin 2))
    (sel : Selector W.End Λ) (T : Λ → BMat) : Prop extends gr.Setup sel T where
  detect : gr.Detect ops sel T

namespace Test
variable (h : Test gr ops sel T)
variable {L : Line M} {d : ℤ} {w : BVec}
include h

lemma curve_finSep (a) (hw : IsCoprime (w 0) (w 1)) (hL : IsTwist L d) (t)
    {S R} (hS : Large T w d S) (i : R ⊆ S) (hc : d + qval (T t) w ≤ R.card) :
    FinSep sel (gr.grSec ops a w L d) t R S := by
  have hd := hS.pos_add t
  obtain ⟨U,j,e⟩ := Finset.exists_subset_card_eq
    (show (d + qval (T t) w).toNat ≤ R.card by omega)
  have sep := h.detect a w hw hL hS t U (j.trans i) (by omega)
  intro f hf hz
  refine pack_ext_zero hf.full (S := S) ?_
  change pack W S f ∈ (⊥ : D.Cut)
  rw [← sep]
  constructor
  · rw [map_piece sel (gr.grSec ops a w L d) t S (h.stable_grSec ops ..)]
    exact hf.piece_mem
  · refine Arr.mem_ker.mpr ⟨pack_mem .., ?_⟩
    rw [res_pack, pack_congr (g := 0) (fun k hk => hz k (j hk)), pack_zero]

lemma curve_sep (a) (hw : IsCoprime (w 0) (w 1)) (hL : IsTwist L d)
    (hp : Positive T w d) (t) {R : Finset Γ} (hc : d + qval (T t) w ≤ R.card) :
    Separates sel (gr.grSec ops a w L d) t R := by
  intro f hf hz x
  obtain ⟨S,i,hS⟩ := hp.cofinal (insert x R)
  exact h.curve_finSep a hw hL t hS ((Finset.subset_insert ..).trans i) hc
    (hf S) hz x (i (Finset.mem_insert_self ..))

lemma curve_perfect [GaugeOp.SecService] (a) (hw : IsCoprime (w 0) (w 1))
    (hL : IsTwist L d) (hp : Positive T w d) :
    Perfect sel (gr.grSec ops a w L d) (Large T w d)
      (fun t => d + qval (T t) w) where
  cofinal := hp.cofinal
  stable := h.stable_grSec ops a w L d
  res := h.valid.res_grSec ops a w L d
  detect t _ _ hR hS i := h.curve_finSep a hw hL t hS i (hR.lt_add t).le
  total hS := (h.valid.len_grSec ops hL hp.pos a w hS.lt).trans (h.sum_cost w d).symm
  bound t := by
    obtain ⟨S,e⟩ := enough_sites (hp.pos_add t).le
    exact ⟨S,h.curve_sep a hw hL hp t e.ge, e⟩

end Test
end OAI.NumberTheory.BSD.RADCOM.C11.XY
