module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.LocalRing.Module

/-! # Split sequences of matrices -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p q : Type}

namespace Mat

open scoped Matrix

section
variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S]

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {f : Matrix n m R} {g : Matrix p n R}

def SplitMono (f : Matrix n m R) := ∃ r : Matrix m n R, r * f = 1

def SplitEpi (f : Matrix n m R) := ∃ s : Matrix m n R, f * s = 1

def Split (f : Matrix n m R) (g : Matrix p n R) :=
  g * f = 0 ∧ ∃ (r : Matrix m n R) (s : Matrix n p R), r*f=1 ∧ g*s=1 ∧ f*r+s*g=1

set_option linter.unusedSectionVars false

lemma Split.zero (h : Split f g) : g * f = 0 := h.1
lemma Split.mono (h : Split f g) : SplitMono f := let ⟨_,_,e,_⟩ := h.2; ⟨_,e⟩

lemma Split.epi (h : Split f g) : SplitEpi g := let ⟨_,_,_,e,_⟩ := h.2; ⟨_,e⟩

lemma SplitMono.map (h : SplitMono f) (φ : F) : SplitMono (f.map φ) :=
  let ⟨r,e⟩ := h
  ⟨r.map φ, by rw [← Matrix.map_mul, e, map_one]⟩

lemma SplitEpi.map (h : SplitEpi f) (φ : F) : SplitEpi (f.map φ) :=
  let ⟨s,e⟩ := h
  ⟨s.map φ, by rw [← Matrix.map_mul, e, map_one]⟩

lemma Split.map (h : Split f g) (φ : F) : Split (f.map φ) (g.map φ) := by
  obtain ⟨h,r,s,u,v,w⟩ := h
  refine ⟨?_,r.map φ,s.map φ,?_,?_,?_⟩ <;>
    simp only [← Matrix.map_mul, ← map_add, h, u, v, w, map_zero, map_one]

lemma SplitMono.cancel (h : SplitMono f) {a b : Matrix m p R} (e : f*a=f*b) : a=b :=
  let ⟨r,s⟩ := h
  by simpa only [← Matrix.mul_assoc, s, Matrix.one_mul] using congrArg (r * ·) e

lemma SplitEpi.cancel (h : SplitEpi f) {a b : Matrix p n R} (e : a*f=b*f) : a=b :=
  let ⟨r,s⟩ := h
  by simpa only [Matrix.mul_assoc, s, Matrix.mul_one] using congrArg (· * r) e

lemma SplitMono.transpose (h : SplitMono f) : SplitEpi fᵀ :=
  let ⟨r,s⟩ := h
  ⟨rᵀ, by rw [← Matrix.transpose_mul, s, Matrix.transpose_one]⟩

lemma SplitEpi.transpose (h : SplitEpi f) : SplitMono fᵀ :=
  let ⟨r,s⟩ := h
  ⟨rᵀ, by rw [← Matrix.transpose_mul, s, Matrix.transpose_one]⟩

lemma Split.transpose (h : Split f g) : Split gᵀ fᵀ := by
  obtain ⟨h,r,s,u,v,w⟩ := h
  rw [add_comm] at w
  refine ⟨?_,sᵀ,rᵀ,?_,?_,?_⟩ <;>
    simp only [← Matrix.transpose_mul, ← Matrix.transpose_add, h, u, v, w,
      Matrix.transpose_zero, Matrix.transpose_one]

lemma SplitMono.mul (h : SplitMono g) (k : SplitMono f) : SplitMono (g*f) := by
  obtain ⟨r,e⟩ := h
  obtain ⟨s,d⟩ := k
  exact ⟨s*r, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc r, e, Matrix.one_mul, d]⟩

lemma SplitEpi.mul (h : SplitEpi g) (k : SplitEpi f) : SplitEpi (g*f) := by
  obtain ⟨r,e⟩ := h
  obtain ⟨s,d⟩ := k
  exact ⟨s*r, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc f, d, Matrix.one_mul, e]⟩

lemma SplitMono.of_mul (h : SplitMono (g*f)) : SplitMono f :=
  let ⟨r,e⟩ := h; ⟨r*g, by rw [Matrix.mul_assoc, e]⟩

lemma SplitEpi.of_mul (h : SplitEpi (g*f)) : SplitEpi g :=
  let ⟨s,e⟩ := h; ⟨f*s, by rw [← Matrix.mul_assoc, e]⟩

lemma SplitMono.of_unit {a : Matrix m m R} (h : IsUnit a) : SplitMono a := ⟨_,inv_mul h⟩
lemma SplitEpi.of_unit {a : Matrix m m R} (h : IsUnit a) : SplitEpi a := ⟨_,mul_inv h⟩

lemma SplitMono.unit {a : Matrix m m R} (h : SplitMono a) : IsUnit a :=
  let ⟨_,e⟩ := h; ⟨⟨_,_,mul_eq_one_comm.mp e,e⟩,rfl⟩

lemma SplitEpi.unit {a : Matrix m m R} (h : SplitEpi a) : IsUnit a :=
  let ⟨_,e⟩ := h; ⟨⟨_,_,e,mul_eq_one_comm.mp e⟩,rfl⟩

lemma Split.lift (h : Split f g) {a : Matrix n q R} (ha : g*a=0) :
    ∃ b : Matrix m q R, f*b=a := by
  obtain ⟨_,r,s,_,_,e⟩ := h
  refine ⟨r*a, ?_⟩
  simpa only [Matrix.add_mul, Matrix.mul_assoc, ha, Matrix.mul_zero, add_zero, Matrix.one_mul]
    using congrArg (· * a) e

lemma Split.desc (h : Split f g) {a : Matrix q n R} (ha : a*f=0) :
    ∃ b : Matrix q p R, b*g=a := by
  obtain ⟨_,r,s,_,_,e⟩ := h
  refine ⟨a*s, ?_⟩
  simpa only [Matrix.mul_add, ← Matrix.mul_assoc, ha, Matrix.zero_mul, zero_add, Matrix.mul_one]
    using congrArg (a * ·) e

lemma Split.of_diag (h : g*f=0) (mo : SplitMono f) (e : SplitEpi g)
    {r : Matrix m n R} {s : Matrix n p R} (k : f*r+s*g=1) : Split f g := by
  refine ⟨h,r,s,mo.cancel ?_,e.cancel ?_,k⟩
  · simpa only [Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero, add_zero,
      Matrix.one_mul, Matrix.mul_one] using congrArg (· * f) k
  · simpa only [Matrix.mul_add, ← Matrix.mul_assoc, h, Matrix.zero_mul, zero_add,
      Matrix.one_mul, Matrix.mul_one] using congrArg (g * ·) k

lemma SplitMono.card [Nontrivial R] (h : SplitMono f) :
    Fintype.card m ≤ Fintype.card n := by
  obtain ⟨r,e⟩ := h
  apply card_le_of_injective R (Matrix.toLin' f)
  apply Function.LeftInverse.injective (g := Matrix.toLin' r)
  intro x
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e, Matrix.toLin'_one, LinearMap.id_apply]

lemma SplitEpi.card [Nontrivial R] (h : SplitEpi f) :
    Fintype.card n ≤ Fintype.card m := h.transpose.card

lemma Split.diag_zero {r : Matrix m n R} {s : Matrix n p R} (e : r*f=1) (d : g*s=1)
    (k : f*r+s*g=1) : r*s=0 := by
  apply SplitMono.cancel (show SplitMono f from ⟨_,e⟩)
  simpa only [Matrix.add_mul, Matrix.mul_assoc, d, Matrix.mul_one, Matrix.one_mul,
    add_eq_right, Matrix.mul_zero] using congrArg (· * s) k

lemma Split.card [Nontrivial R] (h : Split f g) :
    Fintype.card n = Fintype.card m + Fintype.card p := by
  obtain ⟨h,r,s,e,d,k⟩ := h
  rw [← Fintype.card_sum]
  apply le_antisymm
  · exact SplitEpi.card (f := f.fromCols s) ⟨r.fromRows g,
      (Matrix.fromCols_mul_fromRows ..).trans k⟩
  · apply SplitMono.card (f := f.fromCols s)
    exact ⟨r.fromRows g, by rw [Matrix.fromRows_mul_fromCols, h, e, d, diag_zero e d k,
      Matrix.fromBlocks_one]⟩

lemma Split.of_card (h : g*f=0) (m' : SplitMono f) (p' : SplitEpi g)
    (c : Fintype.card n = Fintype.card m + Fintype.card p) : Split f g := by
  rw [← Fintype.card_sum] at c
  obtain ⟨r,e⟩ := m'
  obtain ⟨s,d⟩ := p'
  let r' := r - (r*s)*g
  have e' : r'*f=1 := by rw [Matrix.sub_mul, e, Matrix.mul_assoc _ g, h, Matrix.mul_zero, sub_zero]
  have z : r'*s=0 := by rw [Matrix.sub_mul, Matrix.mul_assoc _ g, d, Matrix.mul_one, sub_self]
  refine ⟨h,r',s,e',d,?_⟩
  rw [← Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows_eq_one_comm (Fintype.equivOfCardEq c),
    Matrix.fromRows_mul_fromCols, e', z, h, d, Matrix.fromBlocks_one]

lemma split_iff : Split f g ↔ g*f=0 ∧ SplitMono f ∧ SplitEpi g ∧
    (Nontrivial R → Fintype.card n = Fintype.card m + Fintype.card p) := by
  constructor
  · exact fun h => ⟨h.zero,h.mono,h.epi,fun _ => h.card⟩
  · rintro ⟨h,m',e,c⟩
    cases subsingleton_or_nontrivial R
    · exact ⟨h,0,0,Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩
    exact Split.of_card h m' e (c ‹_›)

/-- A split-surjective matrix over a local ring admits a kernel of
predictable constant rank. -/
lemma SplitEpi.ker_local [IsLocalRing R] (h : SplitEpi g) :
    ∃ i : Matrix n (Fin (Fintype.card n - Fintype.card p)) R, Split i g := by
  suffices ∃ k, ∃ i : Matrix n (Fin k) R, Split i g by
    obtain ⟨k,i,hi⟩ := this
    rw [hi.card, Fintype.card_fin, Nat.add_sub_cancel]
    exact ⟨_,hi⟩
  obtain ⟨s,e⟩ := h
  let G := Matrix.toLin' g
  let D := Matrix.toLin' s
  have ed (x) : G (D x) = x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e, Matrix.toLin'_one, LinearMap.id_apply]
  let K := LinearMap.ker G
  let r := LinearMap.codRestrict K (LinearMap.id - D ∘ₗ G) (fun x => by
    change G (x - D (G x)) = 0; rw [map_sub, ed, sub_self])
  have er (x : K) : r x = x := by
    apply Subtype.ext
    change x.val - D (G x) = _
    rw [show G x = 0 from x.property, _root_.map_zero, sub_zero]
  have := Module.Projective.of_split K.subtype r (LinearMap.ext er)
  have := Module.Finite.of_surjective r (fun x => ⟨_,er x⟩)
  have : Module.Free R K := Module.free_of_flat_of_isLocalRing
  let b := (Module.finBasis R K).equivFun
  obtain ⟨i,ei⟩ := Matrix.toLin'.surjective (K.subtype ∘ₗ b.symm.toLinearMap)
  obtain ⟨j,ej⟩ := Matrix.toLin'.surjective (b.toLinearMap ∘ₗ r)
  refine ⟨_,i,?_,j,s,?_,e,?_⟩ <;>
    apply Matrix.toLin'.injective <;>
    simp only [_root_.map_zero, _root_.map_add, Matrix.toLin'_one, Matrix.toLin'_mul, ei, ej] <;>
    refine LinearMap.ext fun x => ?_
  · exact (b.symm x).property
  · change b (r (b.symm x)) = x
    rw [er, LinearEquiv.apply_symm_apply]
  · change (b.symm (b (r x))).val + D (G x) = x
    rw [LinearEquiv.symm_apply_apply]
    exact sub_add_cancel ..

lemma SplitEpi.of_local_map (φ : F) [IsLocalHom φ] (surj : Function.Surjective φ)
    (h : SplitEpi (f.map φ)) : SplitEpi f := by
  obtain ⟨s,e⟩ := h
  choose t ht using fun i j => surj (s i j)
  suffices IsUnit (f * Matrix.of t) from (SplitEpi.of_unit this).of_mul
  rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff φ]
  have e' : (f * Matrix.of t).map φ = 1 := by
    rw [Matrix.map_mul, show (Matrix.of t).map φ = _ from Matrix.ext ht, e]
  convert isUnit_one (M := S)
  exact ((φ : R →+* S).map_det _).trans ((congrArg Matrix.det e').trans Matrix.det_one)

lemma SplitMono.of_local_map (φ : F) [IsLocalHom φ] (surj : Function.Surjective φ)
    (h : SplitMono (f.map φ)) : SplitMono f :=
  (SplitEpi.of_local_map (f := fᵀ) φ surj h.transpose).transpose

lemma splitEpi_iff_surjective : SplitEpi f ↔ Function.Surjective (Matrix.toLin' f) := by
  constructor
  · rintro ⟨s,e⟩ x
    exact ⟨Matrix.toLin' s x, by rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e,
      Matrix.toLin'_one, LinearMap.id_apply]⟩
  · intro h
    obtain ⟨s,e⟩ := Module.projective_lifting_property (Matrix.toLin' f) LinearMap.id h
    obtain ⟨s,rfl⟩ := Matrix.toLin'.surjective s
    exact ⟨s, Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_one, e])⟩

end

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

lemma splitMono_iff_injective {K : Type*} [Field K] {f : Matrix n m K} :
    SplitMono f ↔ Function.Injective (Matrix.toLin' f) := by
  constructor
  · rintro ⟨r,e⟩
    apply Function.LeftInverse.injective (g := Matrix.toLin' r)
    intro x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e, Matrix.toLin'_one, LinearMap.id_apply]
  · intro h
    obtain ⟨r,e⟩ := (Matrix.toLin' f).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr h)
    obtain ⟨r,rfl⟩ := Matrix.toLin'.surjective r
    exact ⟨r, Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_one, e])⟩

variable {f : Matrix n m X.Fn} {g : Matrix p n X.Fn}

lemma splitMono_fn : SplitMono f ↔ ∀ ⦃R⦄ (x : X R), SplitMono (f.map (Fn.eval x)) := by
  refine ⟨fun h _ _ => h.map _, fun h => ?_⟩
  choose r e using h
  exact ⟨fn @r, fn_ext fun x => by rw [Matrix.map_mul, fn_eval, e, map_one]⟩

lemma splitEpi_fn : SplitEpi f ↔ ∀ ⦃R⦄ (x : X R), SplitEpi (f.map (Fn.eval x)) := by
  refine ⟨fun h _ _ => h.map _, fun h => ?_⟩
  choose s e using h
  exact ⟨fn @s, fn_ext fun x => by rw [Matrix.map_mul, fn_eval, e, map_one]⟩

lemma split_fn : Split f g ↔
    ∀ ⦃R⦄ (x : X R), Split (f.map (Fn.eval x)) (g.map (Fn.eval x)) := by
  refine ⟨fun h _ _ => h.map _, fun h => ?_⟩
  choose r s er es e using fun {R} (x : X R) => (h x).2
  refine ⟨fn_ext fun x => by rw [Matrix.map_mul, (h x).zero, map_zero],
    fn r, fn s, ?_, ?_, ?_⟩ <;>
    apply fn_ext <;> intro R x <;>
    simp only [Matrix.map_mul, fn_eval, map_add, map_one, er, es, e]

lemma SplitEpi.ker_fn (h : SplitEpi g) :
    ∃ i : Matrix n (Fin (Fintype.card n - Fintype.card p)) X.Fn, Split i g := by
  choose i e using fun {R} (x : X R) => (h.map (Fn.eval x)).ker_local
  exact ⟨fn i, split_fn.mpr (fun _ x => e x)⟩

end Mat

end OAI.NumberTheory.BSD.RADCOM.AG
