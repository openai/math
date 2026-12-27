module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Clay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
import OAI.NumberTheory.BirchSwinnertonDyer.Sandwich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.NoEscape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Law
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties


@[expose] public section
noncomputable section

/-!
## Transfer across a clay cone
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

local notation:max "Q" => Frac.obj (some p)
local notation:max "F" => Frac.functor (some p)
local notation:max "η" => Frac.ι (some p)
local notation:max "♭" => CategoryTheory.Functor.map F
variable {A B C : ℤ → P.RAb} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i}

open Adic Preadditive
section
variable {X Y Z : P.RAb}

private lemma pow_iso (p : ℕ) (X : P.RAb) (n : ℕ) :
    IsIso (p^n • 𝟙 (Frac.obj (some p) X)) := by
  simpa using (Frac.isLocal_obj (some p) X).isIso_block 0 n

lemma invert {a : X ⟶ Y} (w : PowerIso p a) : IsIso (♭ a) := by
  obtain ⟨n,b,x,y⟩ := w.map F
  have := pow_iso p X n
  have := pow_iso p Y n
  have := mono_of_mono_fac x
  have := epi_of_epi_fac y
  exact isIso_of_mono_of_epi _

private lemma inject (h : Moored p X) (a : X ⟶ Y) [Mono (♭ a)] :
    ∃ n : ℕ, Mono (biprod.lift a (mk (p^n) X)) := by
  obtain ⟨n,t⟩ := h.bound
  refine ⟨n, mono_of_cancel_zero _ (fun z e => ?_)⟩
  have u : z ≫ η X = 0 := by
    rw [← cancel_mono (♭ a), assoc, Frac.ι_map, ← assoc, zero_comp]
    simpa using congrArg (· ≫ biprod.fst ≫ η Y) e
  have v : z ≫ mk (p^n) X = 0 := by simpa using congrArg (· ≫ biprod.snd) e
  obtain ⟨_,q,_,y,r⟩ := (ExactPair.cokernel _).exact.exact_up_to_refinements z v
  change q ≫ z = y ≫ (p^n • 𝟙 X) at r
  have := pow_iso p X n
  rw [← cancel_epi q, r, comp_nsmul, comp_id, comp_zero]
  apply t
  rw [← cancel_mono (p^n • 𝟙 (Q X)), assoc]
  simpa using ((reassoc_of% r.symm) (η X)).trans (by rw [u, comp_zero])

variable [P.Saturated]

private lemma stable {a : X ⟶ Y} (h : Moored p X) (c : Complete p X)
    (w : PowerIso p a) : Moored p Y ∧ Complete p Y := by
  obtain ⟨m,b,x,y⟩ := w
  have t := h.retract b a y
  have : IsIso (♭ b) := invert ⟨m,a,y,x⟩
  obtain ⟨n,z⟩ := inject t b
  have r := Red.nsmul_id (p^n) Y
  have d : Complete p (X ⊞ Red (p^n) Y) := Complete.of_isLimit
    (BinaryBiproduct.isBilimit ..).isLimit (by
      rintro ⟨_|_⟩
      · exact c
      · exact complete_of_killed n r)
  refine ⟨t, d.of_sandwich_map (biprod.lift b (mk (p^n) Y)) (p^n • (biprod.fst ≫ a)) (n+m) ?_⟩
  rw [pow_add]
  apply biprod.hom_ext
  · simp [x,mul_smul]
  · have z : p^n • (biprod.snd : X ⊞ _ ⟶ Red (p^n) Y) = 0 := by
      simpa using congrArg (biprod.snd ≫ ·) r
    rw [mul_comm]
    simp [mul_smul,z]
    rw [← comp_nsmul,← comp_nsmul]; simp

private lemma braced {a : X ⟶ Y} {b : Y ⟶ Z} (e : ExactPair a b)
    (h : Braced p X) (w : PowerIso p a) (k : LCFinite Z) : Braced p Y := by
  obtain ⟨t,c⟩ := stable h.moored h.pc.complete w
  refine ⟨⟨c,fun i => ?_⟩,t⟩
  let m := Red.map (p^i) a
  let u := mk (p^i) Y ≫ cokernel.π m
  have z : a ≫ u = 0 := by rw [← assoc,← Red.mk_map, assoc, cokernel.condition, comp_zero]
  have := epi_of_epi_fac (cokernel.π_desc _ _ z)
  have := (ShortComplex.exact_iff_mono_cokernel_desc _).mp e.exact
  have l : elen (cokernel m) ≠ ⊤ := ne_top_of_le_ne_top k
    ((elen_le_of_epi (cokernel.desc _ _ z)).trans
      (elen_le_of_mono (cokernel.desc _ _ e.zero)))
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h.pc.reductions i,l⟩)
    (elen_le_of_exact (ExactPair.cokernel m).exact)

omit [P.Saturated] in
private lemma torsion {a : X ⟶ Y} {b : Y ⟶ Z} (e : ExactPair a b) [Mono (♭ a)] :
    (kernel (η Y)).entropy ≤ (kernel (η X)).entropy + Z.entropy := by
  let u := kernel.map _ _ a (♭ a) (Frac.ι_map ..)
  have s : u ≫ kernel.ι (η Y) = kernel.ι (η X) ≫ a := by simp [u]
  suffices ExactPair u (kernel.ι (η Y) ≫ b) from elen_le_of_exact this.exact
  refine ⟨by rw [← assoc,s,assoc,e.zero,comp_zero],?_⟩
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro W x z
  obtain ⟨_,q,_,y,h⟩ := e.exact.exact_up_to_refinements (x ≫ kernel.ι (η Y)) (by rw [assoc]; exact z)
  change q ≫ _ = y ≫ a at h
  have k : y ≫ η X = 0 := by
    rw [← cancel_mono (♭ a), assoc, Frac.ι_map, ← assoc, ← h]
    simp
  refine ⟨_,q,inferInstance,kernel.lift _ _ k, ?_⟩
  change q ≫ x = _ ≫ u
  rw [← cancel_mono (kernel.ι (η Y)), assoc,h,assoc,s,kernel.lift_ι_assoc]

end

variable [P.Saturated]

/-- Transfer bracing and summability. -/
lemma Clay.transfer (h : Clay p C x) (e : LES f g) (a : Grade p A) : Grade p B where
  braced n := braced (e.exact₂ n) (a.braced n) (h.power e n) (h.fin n)
  tail := a.tail.mono fun n z =>
    have := invert (h.power e n)
    z.of_iso (asIso (♭ (f n))).symm
  summable := by
    have b n := have := invert (h.power e n); torsion (p := p) (e.exact₂ n)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum b)
    rw [ENNReal.tsum_add]
    refine ENNReal.add_ne_top.mpr ⟨a.summable, ?_⟩
    rw [← ENNReal.tsum_fiberwise _ (fun n : ℤ => (n : ZMod 2)), tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun i _ => entropy_tot C i ▸ h.finite_tot i)

end BSD.P4.Renewal

/-!
## Prices in a rational basis
-/

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

variable {W : P.RAb}

/-- Family based in degree one with its Euler price. -/
structure Worth (p : ℕ) (A : ℤ → P.RAb)
    (b : Frac.obj (some p) W ⟶ Frac.obj (some p) (A 1)) (x : ℝ) : Prop where
  adm : Adm p W
  grade : Grade p A
  base : IsIso b
  single : ∀ n ≠ 1, IsZero (Frac.obj (some p) (A n))
  price : nu A b = x

local notation:max "F" => Frac.functor (some p) (C := P.RAb)
local notation:max "♭" => CategoryTheory.Functor.map F
variable {A B C : ℤ → P.RAb} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i}

variable [P.Saturated] {b : Frac.obj (some p) W ⟶ Frac.obj (some p) (A 1)}
  {c : Frac.obj (some p) W ⟶ Frac.obj (some p) (B 1)}

namespace Worth

lemma based (a : Worth p A b x) : Based A b :=
  a.grade.sums.based a.base a.single

/-- Change by a clay cone. -/
lemma viaLES (a : Worth p A b x) (h : Clay p C y) (e : LES f g) :
    Worth p B (b ≫ ♭ (f 1)) (x+y) := by
  have i := fun n => invert (h.power e n)
  have := a.base
  have j := (h.transfer e a.grade)
  have z := fun n hn => (a.single n hn).of_iso (asIso (♭ (f n))).symm
  refine ⟨a.adm, j, inferInstance, z, ?_⟩
  have t : Based B (b ≫ ♭ (f 1)) := j.sums.based inferInstance z
  have w := nu_exact (d := e.δ') e.exact₂ e.exact₃ e.exact₁ a.adm a.based t rfl
  rw [← a.price, ← h.price, ← neg_sub, ← w]
  abel

/-- Conversely compatible prices give clay on a quenched cone. -/
lemma reverse (a : Worth p A b x) (t : Worth p B c y) (e : LES f g)
    (eq : b ≫ ♭ (f 1) = c) (kill : ∀ n, Quenched p (C n)) :
    Clay p C (y-x) := by
  rw [← a.price, ← t.price, ← neg_sub,
    nu_exact (d := e.δ') e.exact₂ e.exact₃ e.exact₁ a.adm a.based t.based eq, neg_sub]
  exact .of_tot kill fun i =>
    (cone_exact (d := e.δ') e.exact₂ e.exact₃ e.exact₁ a.based t.based eq i).1

private lemma assemble (w : Adm p W) (j : ∀ n, Braced p (A n)) (t : Based A b)
    (price : nu A b = x) :
    Worth p A b x :=
  ⟨w, ⟨j, (Filter.eventually_cofinite_ne 1).mono (fun n => t.toRational.zero n),
    t.sums.budget.ne⟩, t.toRational.isIso, t.toRational.zero, price⟩

lemma iso (a : Worth p A b x) (e : ∀ n, A n ≅ B n) (h : b ≫ ♭ (e 1).hom = c) :
    Worth p B c x :=
  assemble a.adm (fun n => (a.grade.braced n).iso (e n)) (a.based.of_iso e h)
    ((nu_iso a.adm a.based e h).symm.trans a.price)

open Adic

private lemma braced_zero {X : P.RAb} (z : IsZero X) : Braced p X := by
  have k : p^0 • 𝟙 X = 0 := z.eq_of_src ..
  exact ⟨⟨complete_of_killed _ k, fun n => by
    rw [LCFinite, RAb.entropy_eq_zero.mpr (z.of_epi (Adic.mk _ X))]; simp⟩,
    Moored.of_killed k⟩

/-- Integrally concentrated in degree one. -/
lemma origin (w : Braced p W) (u : W ⟶ A 1) [IsIso u] (z : ∀ n ≠ 1, IsZero (A n)) :
    Worth p A (♭ u) 0 := by
  have odd := tot.isIso_ι (i := 1) 1 (by simp) (fun n _ => z n)
  have ev := tot.isZero 0 (fun n e => z n (by rintro rfl; simp at e))
  let f := u ≫ tot.ι A (i := 1) 1 (by simp)
  have eq : Parity.odd A (♭ u) = ♭ f := (Functor.map_comp ..).symm
  refine assemble w.adm (fun n => ?_) ⟨⟨(F).map_isZero ev, ?_⟩, ?_⟩ ?_
  · obtain rfl|h := eq_or_ne n 1
    · exact w.iso (asIso u)
    · exact braced_zero (z n h)
  · rw [eq]; infer_instance
  · intro i
    rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
    · exact Adm.of_isZero ev
    · exact w.adm.iso (asIso f)
  · rw [nu,eq,w.adm.index_iso,RAb.entropy_eq_zero.mpr ev, ENNReal.toReal_zero, sub_self]

end Worth
end BSD.P4.Renewal

end OAI.NumberTheory.BirchSwinnertonDyer
