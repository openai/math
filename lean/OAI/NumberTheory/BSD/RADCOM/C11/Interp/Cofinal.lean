module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Match
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrSecBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mtrx
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-!
# Cofinal bootstrap

Given matches at arbitrarily high degrees for each label separately,
descend to any degree using multiplication by a scalar codeword with
distinct torsion zeros.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GrAssign

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG
open scoped Classical

variable {I : Type} [Fintype I]
variable {S R : Finset Γ} {u : Γ → KB}
variable {D : Sheet} [D.Linear KB] (W : D.Ob)

namespace Append

/-- Multiply by codeword `u`, extending by zero to R. -/
def matrix (u : Γ → KB) (S R : Finset Γ) : Matrix (↥(S ∪ R : Finset Γ)) S KB :=
  Matrix.of fun x y => if x.val = y.val then u x else 0


variable (hz : ∀ x, u x = 0 ↔ x ∈ R)
include hz

theorem mono (hd : Disjoint S R) : (W.mtrx (matrix u S R)).Mono := by
  apply Arr.Mono.of_comp (g := W.colsRes (show S ⊆ S ∪ R from Finset.subset_union_left))
  rw [Ob.colsRes, W.sel_mtrx]
  have e : ∀ h : (↑S : Set Γ) ⊆ ↑(S ∪ R : Finset Γ),
      (matrix u S R).submatrix (Set.inclusion h) id = Matrix.diagonal (fun x : S => u x) := by
    intro h
    ext x y
    simp [matrix, Matrix.diagonal_apply]
  rw [e]
  apply (W.iso_mtrx _).mono
  rw [Matrix.isUnit_diagonal, isUnit_iff_exists_inv]
  refine ⟨fun x => (u x.val)⁻¹, ?_⟩
  funext x
  change u x * (u x)⁻¹ = 1
  exact mul_inv_cancel₀ (fun z =>
    Finset.disjoint_left.mp hd x.property ((hz _).mp z))

theorem restrict_zero (U : D.Cut) :
    (W.mtrx (matrix u S R)).map U ≤
      (W.colsRes (Finset.subset_union_right (s₁ := S) (s₂ := R))).ker := by
  rw [← Arr.map_eq_bot_iff, ← Arr.map_comp, Ob.colsRes, W.sel_mtrx]
  · have e : ∀ h : (↑R : Set Γ) ⊆ ↑(S ∪ R : Finset Γ),
        (matrix u S R).submatrix (Set.inclusion h) id = 0 := by
      intro h
      ext x y
      simp [matrix, (hz x).mpr x.property]
    rw [e, W.mtrx_zero]
    simp
  · exact Arr.map_le_full ..

theorem comp_restrict :
    W.mtrx (matrix u S R) ⊚ W.colsRes (show S ⊆ S ∪ R from Finset.subset_union_left) =
      W.mtrx (Matrix.diagonal (fun x : ↥(S ∪ R : Finset Γ) => u x)) := by
  rw [Ob.colsRes, W.sel_eq_mtrx KB, ← W.mtrx_mul]
  apply congrArg W.mtrx
  ext x y
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : x.val ∈ S
  · let z : S := ⟨_,h⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp only [matrix, Matrix.of_apply, show z.val = x.val from rfl, ↓reduceIte,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      change u x * (if x = y then 1 else 0) = _
      split <;> simp
    · intro i _ hi
      have ne : x.val ≠ i.val := fun he => hi (Subtype.ext he.symm)
      simp [matrix, ne]
  · have v := (hz _).mpr ((Finset.mem_union.mp x.property).resolve_left h)
    simp [matrix, v]

variable {W} [GaugeOp.SecService] {L L' : Line M} {d d' : ℤ}

theorem map_sec (h : IsTwist L d) (hd : 0 < d)
    (h' : IsTwist L' d') (hd' : 0 < d') (hu : u ∈ code (L'-L))
    (P : GaugeOp W I) (a w) :
    (W.mtrx (matrix u S R)).map (P.sec a w L d S) ≤ P.sec a w L' d' (S ∪ R) := by
  have i : S ⊆ S ∪ R := Finset.subset_union_left
  rw [← P.res_sec a w L d i, ← Arr.map_comp, comp_restrict W hz]
  exact (GaugeOp.SecService.sec P).mul_sec h hd h' hd' hu ..

theorem shorten [D.Length] [D.Ranked] (dis : Disjoint S R)
    (h : IsTwist L d) (hd : 0 < d) (h' : IsTwist L' d') (hu : u ∈ code (L'-L))
    (hS : d < S.card) (hR : d' = d + R.card)
    (P : GaugeOp W I) (a w) :
    (W.mtrx (matrix u S R)).map (P.sec a w L d S) = P.sec a w L' d' (S ∪ R) ⊓
      (W.colsRes (show R ⊆ S ∪ R from Finset.subset_union_right)).ker := by
  subst d'
  have hd' : 0 < d + R.card := by omega
  have hs' : d + (R.card : ℤ) < (S ∪ R).card := by
    rw [Finset.card_union_of_disjoint dis]
    omega
  apply eq_of_len_eq (le_inf (map_sec hz h hd h' hd' hu P a w) (restrict_zero W hz _))
  rw [(mono W hz dis).len_map (P.sec_le_full ..), P.len_sec h hd a w hS]
  have i : R ⊆ S ∪ R := Finset.subset_union_right
  have eq := Arr.len_map (f := W.colsRes i)
    (P.sec_le_full a w L' (d + R.card) (S ∪ R))
  rw [P.res_sec, (GaugeOp.SecService.sec P).sec_full h' hd' a w (by omega),
    gap, P.len_sec h' hd' a w hs'] at eq
  change (W.cols R).rk = _ at eq
  rw [W.rk_cols, Nat.card_eq_fintype_card, Fintype.card_coe,
    Int.cast_add, Int.cast_natCast, add_mul] at eq
  exact (add_right_cancel ((sub_eq_iff_eq_add.mp eq.symm).trans (add_comm _ _)))

end Append

variable {W} {Ω : Type} {C : Ω → Sheet}
variable [∀ ω, (C ω).Linear KB] [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {X : (ω : Ω) → (C ω).Ob}
variable {gr : GrAssign X W} {ops : (ω : Ω) → GaugeOp (X ω) I}
variable {sel : Selector W.End Λ} {T : Λ → Matrix I I ℤ}
variable {P : GaugeOp W I}
variable [GaugeOp.SecService]

theorem aggregate {a w} {L : Line M} {d}
    (h : gr.Setup sel T) (comm : ∀ s, P.Comm (sel s))
    (hL : IsTwist L d) (hs : Large T w d S) :
    ∑ t, len (((sel {t}).cols S).arr.map (gr.grSec ops a w L d S)) =
    ∑ t, len (((sel {t}).cols S).arr.map (P.sec a w (L + adj a w (T t)) (d + qval (T t) w) S)) := by
  trans (d : ℝ) * W.rk
  · rw [← h.valid.len_grSec ops hL hs.pos a w hs.lt,
      ← (h.stable_grSec ops ..).sum_len_inf]
    exact Finset.sum_congr rfl fun t _ => congrArg len ((h.stable_grSec ops ..).map_eq {t})
  · rw [← h.sum_cost w]
    exact Finset.sum_congr rfl fun t _ => ((comm {t}).len_map_sec
      (hL.add (isTwist_adj (h.symm t) a w)) (hs.pos_add t) a w (hs.lt_add t)).symm

variable [D.Ranked]

omit [GaugeOp.SecService] [D.Linear KB] in
theorem eq_of_sum {f g : Λ → D.Cut} (eq : ∑ t, len (f t) = ∑ t, len (g t))
    (h : ∀ t, f t ≤ g t) (t) : f t = g t :=
  eq_of_len_eq (h t)
    ((Finset.sum_eq_sum_iff_of_le fun t _ => len_mono (h t)).mp eq t (Finset.mem_univ t))

public theorem match_of_ge {a w} {L : Line M} {d}
    (h : gr.Setup sel T) (comm : ∀ s, P.Comm (sel s))
    (hL : IsTwist L d) (hs : Large T w d S)
    (ge : ∀ t,
      ((sel {t}).cols S).arr.map (P.sec a w (L + adj a w (T t)) (d + qval (T t) w) S) ≤
        ((sel {t}).cols S).arr.map (gr.grSec ops a w L d S)) (t) :
    ((sel {t}).cols S).arr.map (gr.grSec ops a w L d S) =
      ((sel {t}).cols S).arr.map (P.sec a w (L + adj a w (T t)) (d + qval (T t) w) S) :=
  (eq_of_sum (aggregate h comm hL hs).symm ge t).symm

omit [GaugeOp.SecService] [D.Ranked] [D.Length] in
theorem natural {ι κ : Type} [Finite ι] [Finite κ] (A : Matrix κ ι KB) (p : W.End) :
    W.mtrx A ⊚ (p.cols ι).arr = (p.cols κ).arr ⊚ W.mtrx A := by
  rw [Ob.Hom.arr_cols, Ob.Hom.arr_cols,
    Ob.colsMap_eq _ p.on, Ob.colsMap_eq _ p.on, W.mtrx_natural W _ p.on]

public theorem cofinal_match [CodeFacts]
    (h : gr.Setup sel T) (comm : ∀ s, P.Comm (sel s)) {w : I → ℤ}
    (match_high : ∀ a t (b : ℤ), ∃ L d, b ≤ d ∧ IsTwist L d ∧ ∀ S,
      Large T w d S →
        ((sel {t}).cols S).arr.map (gr.grSec ops a w L d S) =
          ((sel {t}).cols S).arr.map (P.sec a w (L + adj a w (T t)) (d + qval (T t) w) S)) :
    gr.MatchAt ops sel T P w := by
  intro a L d S hL hs
  refine eq_of_sum (aggregate h comm hL hs) fun t => ?_
  have adjL := isTwist_adj (h.symm t) a w
  obtain ⟨L',d',bd,hL',high⟩ := match_high a t (d + 2)
  obtain ⟨R,hR,dis,u,hu,hz⟩ := CodeFacts.code_boost (hL'.sub hL) (by omega) S
  have hs' : Large T w d' (S ∪ R) := by
    have card := Finset.card_union_of_disjoint dis.symm
    constructor
    · have := hs.pos; omega
    · have := hs.lt; omega
    · intro t; have := hs.pos_add t; omega
    · intro t; have := hs.lt_add t; omega
  apply le_trans _ ((GaugeOp.stable_sec comm a w (L + adj a w (T t))
    (d + qval (T t) w) S).map_eq {t}).ge
  refine le_inf ?_ ((sel.cols S).event_map_le {t} _)
  apply ((Append.mono W hz dis.symm).map_le_map_iff (Arr.map_le_full ..)).mp
  rw [Append.shorten hz dis.symm (hL.add adjL) (hs.pos_add t) (hL'.add adjL)
    (by simpa using hu) (hs.lt_add t) (by omega)]
  refine le_inf ?_ (Append.restrict_zero W hz _)
  rw [← Arr.map_comp, natural, Arr.map_comp]
  apply le_trans _ ((high _ hs').le.trans ((comm {t}).map_sec ..))
  refine Arr.map_mono _ (h.valid.incl (fun i => (ops i).sec_le_full ..)
    (fun i => (ops i).sec_le_full ..) (Append.matrix u S R) ?_)
  exact fun i => Append.map_sec hz hL hs.pos hL' hs'.pos hu (ops i) a w

/-! Zero direction: section tests are scalar codes tensored with the carrier. -/

variable {L : Line M} {d : ℤ}

omit [GaugeOp.SecService] in
theorem exists_eval_matrix [CodeFacts] (h : IsTwist L d) (hd : 0 < d) (hs : d < S.card) :
    ∃ (m : Matrix S (Fin d.toNat) KB) (n : Matrix (Fin d.toNat) S KB),
      n * m = 1 ∧ ∀ j, ∃ u ∈ code L, (fun x => m x j) = fun x : S => u x := by
  have := CodeFacts.code_finite h
  let e := (Module.finBasisOfFinrankEq KB (code L) (CodeFacts.code_finrank h hd)).equivFun.symm
  let m : (Fin d.toNat → KB) →ₗ[KB] (S → KB) := {
    toFun v x := (e v).val x
    map_add' _ _ := by rw [map_add]; rfl
    map_smul' _ _ := by rw [map_smul]; rfl
  }
  have inj : Function.Injective m := fun v w he =>
    e.injective (Subtype.ext (CodeFacts.code_ext h (e v).property (e w).property hs
      (fun x hx => congrFun he ⟨x,hx⟩)))
  obtain ⟨n,hn⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨LinearMap.toMatrix' m, LinearMap.toMatrix' n, ?_, fun j =>
    ⟨_, (e (Pi.single j 1)).property, funext (fun x => LinearMap.toMatrix'_apply m x j)⟩⟩
  rw [← LinearMap.toMatrix'_comp, hn, LinearMap.toMatrix'_id]

omit [D.Length] [D.Ranked] in
theorem eval_le (h : IsTwist L d) (hd : 0 < d)
    (m : Matrix S (Fin d.toNat) KB)
    (hc : ∀ j, ∃ u ∈ code L, (fun x => m x j) = fun x : S => u x)
    (P : GaugeOp W I) (a) :
    (W.mtrx m).im ≤ P.sec a 0 L d S := by
  rw [← (W.colsStack (Fin d.toNat)).desc_comp_inc (W.mtrx_on m)]
  simp only [W.mtrx_inc]
  rw [Stack.im_desc (hf := fun j => W.col_on _)]
  refine Finset.sup_le fun j _ => ?_
  obtain ⟨u,hu,e⟩ := hc j
  rw [e]
  exact (GaugeOp.SecService.sec P).col_sec h hd hu ..

omit [GaugeOp.SecService] in
theorem cut_full (h : gr.Valid KB) (ι : Type) [Finite ι] :
    gr.cut ι (fun ω => ((X ω).cols ι).full) = (W.cols ι).full :=
  eq_of_len_eq (h.ok (fun _ => le_rfl))
    ((h.rank (fun _ => le_rfl) _ (fun ω => (X ω).rk_cols ι)).trans (W.rk_cols ι).symm)

public theorem zero_match [CodeFacts] (h : gr.Setup sel T) :
    gr.MatchAt ops sel T P 0 := by
  intro a L d S hL hs t
  rw [adj_path_zero (h.symm t), add_zero, qval_zero, add_zero]
  apply congrArg
  obtain ⟨m,n,e,hc⟩ := exists_eval_matrix hL hs.pos hs.lt
  have ig : (W.mtrx m).im ≤ gr.grSec ops a 0 L d S := by
    rw [← Arr.map_full (W.mtrx_on m).src, ← cut_full h.valid]
    refine h.valid.incl (fun _ => le_rfl) (fun ω => (ops ω).sec_le_full ..) m (fun ω => ?_)
    rw [Arr.map_full ((X ω).mtrx_on m).src]
    exact eval_le hL hs.pos m hc (ops ω) a
  have r : len (W.mtrx m).im = d * W.rk := by
    change len (W.mtrx m) = _
    rw [(W.mono_mtrx m n e).len_eq, Ob.src_mtrx, Ob.rk_cols, Nat.card_fin,
      ← Int.cast_natCast, Int.toNat_of_nonneg hs.pos.le]
  exact (eq_of_len_eq ig (r.trans (h.valid.len_grSec ops hL hs.pos a 0 hs.lt).symm)).symm.trans
    (eq_of_len_eq (eval_le hL hs.pos m hc P a) (r.trans (P.len_sec hL hs.pos a 0 hs.lt).symm))

end OAI.NumberTheory.BSD.RADCOM.C11.GrAssign
