module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Voice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoQuotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

/-!
# The quotient singled out by a differential

Universal descent, and the field of scalars detected in the endomorphism algebra.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct

variable {A B : AV ℚ}

def Wide (q : A.Hom B) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L], Function.Surjective (q.app (via L))

private lemma wide (q : A.Hom B) (h : AlgebraicGeometry.Surjective q.scheme.left) :
    Wide q := by
  intro L _ _ _
  have := q.lft
  exact Sch.surjective_app_ac q.space _

lemma Wide.bright {R : Type} [CommRing R] [Algebra ℂ R] {q : A.Hom B}
    (h : Wide q) {x : A.pt (via R)} (hx : Bright x) :
    Bright (q.app _ x) := by
  intro L _ _ _ y
  obtain ⟨z,rfl⟩ := h L y
  obtain ⟨n,i,b,hb⟩ := hx L z
  refine ⟨n,i,q.app _ b,?_⟩
  rw [hb,map_add,map_sum]
  simp only [konst, remap, q.naturality]

lemma Wide.zero {q : A.Hom B} (h : Wide q)
    {w : Forms B} (h0 : w.comp q.lie = 0) : w = 0 := by
  apply voice_detect_ac
  intro L _ _ _ y d
  obtain ⟨z,rfl⟩ := h L y
  rw [voice_app,h0,map_zero]

/-- A differential which doesn't annihilate any nonzero map. -/
def Sharp (w : Forms A) : Prop :=
  ∀ (B : AV ℚ) (t : B.Hom A), w.comp t.lie = 0 → t = 0

structure Cut (q : A.Hom B) (w : Forms A) (s : Forms B) : Prop where
  wide : Wide q
  pulls : s.comp q.lie = w
  through {C : AV ℚ} {t : Forms C} (ht : Sharp t)
      (f : A.Hom C) (c : ℂ) (hf : t.comp f.lie = c • w) :
    ∃ g : B.Hom C, q ≫ g = f ∧ t.comp g.lie = c • s

private lemma Cut.id (w : Forms A) : Cut (𝟙 _) w w where
  wide _ _ _ _ := Function.surjective_id
  pulls := rfl
  through _ f _ hf := ⟨f,rfl,hf⟩

private lemma Cut.then_cut {q : A.Hom B} {w : Forms A} {s : Forms B}
    (h : Cut q w s) {C : AV ℚ} {t : Forms C} {p : B.Hom C}
    (k : Cut p s t) :
    Cut (q ≫ p) w t where
  wide L _ _ _ := (k.wide L).comp (h.wide L)
  pulls := show (t.comp p.lie).comp q.lie = _ from by rw [k.pulls,h.pulls]
  through hu f c hf := by
    obtain ⟨g,rfl,hg⟩ := h.through hu f c hf
    obtain ⟨u,rfl,e⟩ := k.through hu g c hg
    exact ⟨u,rfl,e⟩

private lemma cut_of_exact {I : AV ℚ} {i : I.Hom A} {q : A.Hom B}
    {w : Forms A} (hw : w.comp i.lie = 0) (ex : GS.FpqcExact i q) :
    ∃ t : Forms B, Cut q w t := by
  have h := ex.smooth
  obtain ⟨l,hl⟩ := q.lie.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.surjective_lie)
  let t := w.comp l
  have ht : t.comp q.lie = w := by
    ext x
    have eq : q.lie (l (q.lie x) - x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hl _
    obtain ⟨y, hy⟩ := (h.exact_lie _).mp eq
    change w (l _) = _
    rw [←sub_eq_zero, ←map_sub, ←hy]
    exact LinearMap.congr_fun hw y
  refine ⟨t, wide q ex.surjective, ht, ?_⟩
  intro C s hs f c hf
  have hi := hs I (i ≫ f) (show (s.comp f.lie).comp i.lie = _ from by
    rw [hf, LinearMap.smul_comp, hw, smul_zero])
  obtain ⟨g,rfl⟩ := ex.desc f hi
  refine ⟨g,rfl,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := h.surjective_lie y
  rw [←ht] at hf
  exact LinearMap.congr_fun hf x

/-- The quotient singled out by a differential. -/
lemma exists_sharp (w : Forms A) :
    ∃ (B : AV ℚ) (q : A.Hom B) (t : Forms B),
      Sharp t ∧ Cut q w t := by
  induction n : A.dim using Nat.strong_induction_on generalizing A with
  | h _ ih =>
    by_cases h : Sharp w
    · exact ⟨A, _, _, h, Cut.id w⟩
    unfold Sharp at h
    push Not at h
    obtain ⟨C, f, he, hn⟩ := h
    obtain ⟨I,p,i,fac⟩ := GS.exists_image f
    have := fac.isAV
    have := fac.closed
    let I' : AV ℚ := ⟨I,inferInstance⟩
    have hw : w.comp i.lie = (0 : Forms I') := by
      apply (wide (show C.Hom I' from p) fac.surjective).zero
      change w.comp (p ≫ i).lie = _
      rw [fac.fac, he]
    obtain ⟨Q,q,hav,ex⟩ := GS.exists_quotient_av i
    let Q' : AV ℚ := ⟨Q,hav⟩
    obtain ⟨u,hu⟩ := cut_of_exact (I := I') (B := Q') hw ex
    have hlt : Q.dim < A.dim := by
      rw [ex.dim]
      refine Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero fun hz => ?_)
      have hz' := GS.finiteFree_iff_isZero.mp (I.dim_zero_iff.mp hz)
      apply hn
      rw [←fac.fac, hz'.eq_of_src i 0, Limits.comp_zero]
    rw [n] at hlt
    obtain ⟨B,r,t,ht,hr⟩ := ih _ hlt u rfl
    exact ⟨B, _, _, ht, hu.then_cut hr⟩

abbrev RatEnd (A : AV ℚ) := ℚ ⊗[ℤ] End A.toGS

private def finger (A : AV ℚ) : End A.toGS →ₐ[ℤ] Module.End ℚ A.Lie :=
  let f : End A.toGS →+* Module.End ℚ A.Lie :=
    { A.lieAddHom _ with map_one' := rfl, map_mul' := fun _ _ => rfl }
  { f with
    commutes' := fun _ => show f _ = _ from by
      rw [algebraMap_int_eq, algebraMap_int_eq]
      exact map_intCast f _ }

@[no_expose] def keyLie (A : AV ℚ) : RatEnd A →ₐ[ℚ] Module.End ℚ A.Lie :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (finger A)
    (fun _ _ => Algebra.commutes _ _)

lemma keyLie_end (f : End A.toGS) :
    keyLie A (1 ⊗ₜ[ℤ] f) = (f : A.Hom A).lie := by
  unfold keyLie
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

open scoped nonZeroDivisors

lemma Sharp.rat_zero {w : Forms A} (hw : Sharp w)
    {x : RatEnd A} (hx : w.comp (keyLie A x) = 0) : x = 0 := by
  obtain ⟨⟨f,d⟩,e⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ _ 1) x
  change (d:ℤ) • x = 1 ⊗ₜ[ℤ] f at e

  have hf : f = 0 := by
    apply hw A
    rw [← keyLie_end f, ←e, map_zsmul, LinearMap.comp_smul, hx, smul_zero]
  rw [hf, TensorProduct.tmul_zero, ← algebraMap_smul ℚ] at e
  refine (smul_eq_zero.mp e).resolve_left ?_
  rw [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_eq_zero]
  exact nonZeroDivisors.ne_zero d.2

def Plays (w : Forms A) (x : RatEnd A) (c : ℂ) : Prop :=
  w.comp (keyLie A x) = c • w

variable {w : Forms A} {x y : RatEnd A} {a b : ℂ}

lemma Plays.unique (hx : Plays w x a) (hy : Plays w y a) (hw : Sharp w) : x = y := by
  rw [← sub_eq_zero]
  apply hw.rat_zero
  rw [map_sub, LinearMap.comp_sub, hx, hy, sub_self]

lemma Plays.add (hx : Plays w x a) (hy : Plays w y b) :
    Plays w (x+y) (a+b) := by
  rw [Plays,map_add, LinearMap.comp_add, hx, hy, add_smul]

lemma Plays.mul (hx : Plays w x a) (hy : Plays w y b) :
    Plays w (x*y) (a*b) := by
  rw [Plays,map_mul, Module.End.mul_eq_comp, ←LinearMap.comp_assoc, hx, LinearMap.smul_comp,
    hy, mul_smul]

lemma plays_rat (w : Forms A) (c : ℚ) :
    Plays w (algebraMap ℚ _ c) (algebraMap ℚ _ c) := by
  rw [Plays, AlgHom.commutes, algebraMap_smul]
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul]
  rfl

lemma plays_end (w : Forms A) (f : End A.toGS) (c : ℂ)
    (h : w.comp (f : A.Hom A).lie = c • w) :
    Plays w (1 ⊗ₜ[ℤ] f) c := by rw [Plays, keyLie_end, h]

private def gamut (w : Forms A) : Subalgebra ℚ ℂ where
  carrier := {c | ∃ x, Plays w x c}
  algebraMap_mem' c := ⟨_,plays_rat w c⟩
  add_mem' := by rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩; exact ⟨_,hx.add hy⟩
  mul_mem' := by rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩; exact ⟨_,hx.mul hy⟩

private lemma gamut_action (hw : Sharp w) (hw0 : w ≠ 0)
    (S : Subalgebra ℚ ℂ) (h : S ≤ gamut w) :
    FiniteDimensional ℚ S ∧ finrank ℚ S ≤ A.dim ∧
      ∃ ρ : S →ₐ[ℚ] RatEnd A, ∀ c, Plays w (ρ c) c := by
  choose f hf using (show ∀ c : S, ∃ x, Plays w x c from fun c => h c.2)
  let ρ : S →ₐ[ℚ] RatEnd A := {
    toFun := f
    map_zero' := (hf _).unique (by simpa using plays_rat w 0) hw
    map_one' := (hf _).unique (by
      have := plays_rat w 1
      rw [map_one,map_one] at this
      exact this) hw
    map_add' x y := (hf _).unique ((hf x).add (hf y)) hw
    map_mul' x y := (hf _).unique ((hf x).mul (hf y)) hw
    commutes' x := (hf _).unique (plays_rat w x) hw }

  obtain ⟨v,hv⟩ : ∃ v, w v ≠ 0 := by
    by_contra! e
    exact hw0 (LinearMap.ext e)
  let g := ((keyLie A).comp ρ).toLinearMap.flip v
  have hi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have e := LinearMap.congr_fun (hf c) v
    change w (g c) = c.val * w v at e
    rw [hc,map_zero] at e
    exact Subtype.ext ((mul_eq_zero.mp e.symm).resolve_right hv)
  have := FiniteDimensional.of_injective g hi
  exact ⟨this,(LinearMap.finrank_le_finrank_of_injective hi).trans_eq A.finrank_lie,ρ,hf⟩

/-- Field of eigenvalues acts, and lower bound on dimension. -/
lemma scale (hw : Sharp w) (hw0 : w ≠ 0) (F : IntermediateField ℚ ℂ)
    (h : ∀ K : IntermediateField ℚ ℂ, (∀ c x, Plays w x c → c ∈ K) → F ≤ K) :
    FiniteDimensional ℚ F ∧ finrank ℚ F ≤ A.dim ∧
      ∃ ρ : F →ₐ[ℚ] RatEnd A, ∀ c, Plays w (ρ c) c := by
  have := (gamut_action hw hw0 _ le_rfl).1
  let K := Algebra.IsAlgebraic.toIntermediateField (gamut w)
  have hk := h K (fun c x h => ⟨x,h⟩)
  exact gamut_action hw hw0 F.toSubalgebra hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
