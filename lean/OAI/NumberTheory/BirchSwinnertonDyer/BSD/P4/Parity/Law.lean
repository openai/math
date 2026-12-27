module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Based
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Parity classes: transformation laws
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
open _root_.CategoryTheory CategoryTheory Limits SharedCat Probe P3.Vol

variable {P : Probe} {p : ℕ} {W : P.RAb} {X Y Z : ℤ → P.RAb}

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {b : Frac.obj (some p) W ⟶ Frac.obj (some p) (X 1)}
    {c : Frac.obj (some p) W ⟶ Frac.obj (some p) (Y 1)}

lemma odd_map (f : ∀ n, X n ⟶ Y n) (e : b ≫ (F p).map (f 1) = c) :
    odd X b ≫ (F p).map (tot.map f 1) = odd Y c := by
  simp [odd, ← e, ← Functor.map_comp]

lemma Rational.of_iso (hX : Rational X b)
    (f : ∀ n, X n ≅ Y n) (e : b ≫ (F p).map (f 1).hom = c) :
    Rational Y c := by
  let g := fun n => (f n).hom
  have : ∀ i, IsIso (tot.map g i) := fun _ => tot.isIso_map _ _ fun _ => inferInstance
  constructor
  · exact hX.even.of_iso ((F p).mapIso (asIso (tot.map g 0))).symm
  · rw [← odd_map g e]
    have := hX.iso
    infer_instance

lemma Based.even_compare (hX : Based X b) (hY : Based Y c)
    (f : Q p (tot X 0) ⟶ Q p (tot Y 0)) :
    Comparable f :=
  ⟨hX.sums _, hY.sums _, hX.even.isIso hY.even f⟩

lemma Based.odd_compare (hX : Based X b) (hY : Based Y c)
    {g : Q p (tot X 1) ⟶ Q p (tot Y 1)} (e : odd X b ≫ g = odd Y c) :
    Comparable g := by
  have := hX.iso
  have : IsIso (odd X b ≫ g) := e.symm ▸ hY.iso
  exact ⟨hX.sums _, hY.sums _, IsIso.of_isIso_comp_left (odd X b) g⟩

variable [P.Saturated]

lemma Based.of_iso (hX : Based X b)
    (f : ∀ n, X n ≅ Y n) (e : b ≫ (F p).map (f 1).hom = c) :
    Based Y c := by
  refine ⟨hX.toRational.of_iso f e, fun i => ?_⟩
  have := tot.isIso_map (fun n => (f n).hom) i fun _ => inferInstance
  exact (hX.sums i).iso (asIso (tot.map (fun n => (f n).hom) i))

lemma nu_sub (hW : Adm p W) (hX : Based X b) (hY : Based Y c)
    (f : Q p (tot X 0) ⟶ Q p (tot Y 0))
    {g : Q p (tot X 1) ⟶ Q p (tot Y 1)} (e : odd X b ≫ g = odd Y c) :
    nu X b - nu Y c = index f - index g := by
  rw [nu, nu, ← e, index_comp (hX.comparable hW) (hX.odd_compare hY e),
    index_zero (hX.sums _) (hY.sums _) hX.even hY.even f]
  abel

lemma nu_iso (hW : Adm p W) (hX : Based X b)
    (f : ∀ n, X n ≅ Y n) (e : b ≫ (F p).map (f 1).hom = c) :
    nu X b = nu Y c := by
  let g := fun n => (f n).hom
  have : ∀ i, IsIso (tot.map g i) := fun _ => tot.isIso_map _ _ fun _ => inferInstance
  rw [← sub_eq_zero, nu_sub hW hX (hX.of_iso f e) ((F p).map (tot.map g 0)) (odd_map g e),
    (hX.sums _).index_iso, (hX.sums _).index_iso, sub_self]

lemma one_step
    {A B C D E : P.RAb}
    {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {i : D ⟶ E}
    (ef : ExactPair f g) (eg : ExactPair g h) (eh : ExactPair h i)
    (cf : Comparable ((F p).map f)) (ci : Comparable ((F p).map i)) :
    LCFinite C ∧ IsZero (Q p C) ∧
      C.entropy.toReal = (cokernel f).entropy.toReal + (kernel i).entropy.toReal := by
  have ses : IsSES (cokernel.desc f g ef.zero) (kernel.lift i h eh.zero) := by
    refine ⟨?_, (ShortComplex.exact_iff_mono_cokernel_desc _).mp ef.exact,
      (ShortComplex.exact_iff_epi_kernel_lift _).mp eh.exact⟩
    rw [← exactPair_epi_comp_iff (cokernel.π f), cokernel.π_desc,
      ← exactPair_comp_mono_iff (kernel.ι i), kernel.lift_ι]
    exact eg
  have ent : C.entropy = _ := RAb.entropy_exact ses.shortExact
  have z : IsZero (Q p C) := by
    have := cf.isIso
    have := ci.isIso
    exact (eg.map (F p)).isZero_iff.mpr
      ⟨(ef.map (F p)).epi_iff.mp inferInstance, (eh.map (F p)).mono_iff.mp inferInstance⟩
  rw [LCFinite, ent]
  exact ⟨ENNReal.add_ne_top.mpr ⟨cf.lengths.2.1, ci.lengths.1⟩,
    z, ENNReal.toReal_add cf.lengths.2.1 ci.lengths.1⟩

variable {f : ∀ n, X n ⟶ Y n} {g : ∀ n, Y n ⟶ Z n}
  {d : ∀ n m : ℤ, n+1=m → (Z n ⟶ X m)}
  (e₁ : ∀ n, ExactPair (f n) (g n))
  (e₂ : ∀ n, ExactPair (g n) (d n _ rfl))
  (e₃ : ∀ n, ExactPair (d n _ rfl) (f _))
  (hW : Adm p W)
  (hX : Based X b) (hY : Based Y c)
  (he : b ≫ (Frac.functor (some p)).map (f 1) = c)
include hX hY he

omit [P.Saturated] in
private lemma base_comp (i : ZMod 2) : Comparable ((F p).map (tot.map f i)) := by
  rcases (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · exact hX.even_compare hY _
  · exact hX.odd_compare hY (odd_map f he)

include e₁ e₂ e₃

private lemma one_step' (i j : ZMod 2) (eq : i+1=j) :
    LCFinite (tot Z i) ∧ IsZero (Q p (tot Z i)) ∧
      (tot Z i).entropy.toReal = (cokernel (tot.map f i)).entropy.toReal +
        (kernel (tot.map f j)).entropy.toReal :=
  one_step (tot.exact_map e₁) (tot.exact_shift_right (h := eq) e₂) (tot.exact_shift_left e₃)
    (base_comp hX hY he i) (base_comp hX hY he j)

/-- In a triangle whose first two vertices are compatibly based, the
cone has finite cohomology. No finiteness or acyclicity required of
the third vertex. -/
lemma cone_exact (i : ZMod 2) : LCFinite (tot Z i) ∧ IsZero (Q p (tot Z i)) := by
  obtain ⟨z, e, -⟩ := one_step' e₁ e₂ e₃ hX hY he i _ rfl
  exact ⟨z, e⟩

include hW

/-- The change is given by the Euler length of the cone. -/
lemma nu_exact :
    nu X b - nu Y c = (tot Z 0).entropy.toReal - (tot Z 1).entropy.toReal := by
  rw [nu_sub hW hX hY ((F p).map (tot.map f 0)) (odd_map f he),
    index_map (base_comp hX hY he 0), index_map (base_comp hX hY he 1),
    (one_step' e₁ e₂ e₃ hX hY he 0 1 rfl).2.2, (one_step' e₁ e₂ e₃ hX hY he 1 0 rfl).2.2]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
