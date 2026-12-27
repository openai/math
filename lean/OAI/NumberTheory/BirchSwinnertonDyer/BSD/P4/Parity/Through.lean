module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Quote
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Fubini
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Value under restriction and quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol
open scoped ENNReal

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {P : Probe.{0}} {p : ℕ}
variable {X Y : P.RAb}

structure Level (p : ℕ) (U : Subobject X) : Prop where
  rational : Frac.IsLocal (some p) X
  adm : Adm p (U:P.RAb)
  span : IsIso ((F p).map U.arrow)

lemma Rapid.level [P.Saturated] {R : ℤ → P.RAb} {U : ∀ n, Subobject (R n)}
    (h : Rapid p U) (n) : Level p (U n) :=
  ⟨h.rational n, h.adm n, h.span n⟩

variable {Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}

open Subobject

private lemma exact_iff : ExactPair f g ↔ imageSubobject f = kernelSubobject g :=
  ⟨fun e => (e.sc.exact_iff_image_eq_kernel).mp e.exact,
   fun h => ⟨image_le_kernel_iff.mp h.le,
    (ShortComplex.exact_iff_image_eq_kernel _).mpr h⟩⟩

private lemma ses_sub (e : ExactPair f g) [Mono f]
    {U : Subobject X} {V : Subobject Y} {W : Subobject Z}
    (h : U=V.pull f) (k : V.push g=W)
    (a : MapsTo f U V) (b : MapsTo g V W) :
    IsSES a.restrict b.restrict := by
  refine ⟨?_, inferInstance, b.epi_restrict_iff.mpr k⟩
  rw [← exactPair_comp_mono_iff W.arrow, b.restrict_arrow, exact_iff]
  apply push_injective V.arrow
  rw [← image_comp, a.restrict_arrow, kernel_comp, push_pull]
  change U.push f = _
  rw [h, push_pull, exact_iff.mp e]
  simp [imageSubobject_mono, inf_comm]

private lemma local_cokernel (x : Frac.IsLocal (some p) X) (y : Frac.IsLocal (some p) Y)
    (f : X ⟶ Y) : Frac.IsLocal (some p) (cokernel f) := by
  intro n
  have := x n
  have := y n
  let t := Frac.mult (some p) n
  let e := cokernel.mapIso f f (asIso (t • 𝟙 X)) (asIso (t • 𝟙 Y)) (by simp)
  rw [show t • 𝟙 (cokernel f) = e.hom by rw [← cancel_epi (cokernel.π f)]; simp [e]]
  infer_instance

variable [P.Saturated]

lemma Level.change {U V : Subobject X} (a : Level p U) (b : Level p V) :
    ∃ e, e ≫ (F p).map V.arrow = (F p).map U.arrow ∧ Comparable e ∧
     value p U - value p V = index e := by
  have := a.span
  have := b.span
  let e := (F p).map U.arrow ≫ inv ((F p).map V.arrow)
  have w : e ≫ (F p).map V.arrow = (F p).map U.arrow := by simp [e]
  refine ⟨_, w, ⟨a.adm, b.adm, inferInstance⟩, ?_⟩
  rw [value, value, ← w, a.adm.rational.logDet_comp, index]
  abel

theorem value_through (f : X ⟶ Y) [Mono f]
    {U U' : Subobject X} {V V' : Subobject Y}
    (ux : Level p U) (vx : Level p V) (uy : Level p U') (vy : Level p V')
    (a : U=V.pull f) (a' : U'=V'.pull f)
    (h : imageSubobject f ⊔ V=imageSubobject f ⊔ V') :
    value p V - value p V' = value p U - value p U' := by
  let g := cokernel.π f
  let W := V.push g
  have e := ExactPair.cokernel f
  have w : V'.push g = W := (pull_injective g) (by rw [pull_push, pull_push, ← exact_iff.mp e, h])
  have l : MapsTo f U V := push_le_iff_le_pull.mpr a.le
  have l' : MapsTo f U' V' := push_le_iff_le_pull.mpr a'.le
  have r : MapsTo g V W := le_rfl
  have r' : MapsTo g V' W := w.le
  have x := ses_sub e a rfl l r
  have y := ses_sub e a' w l' r'
  have wt := ux.adm.toTiny.right vx.adm.toTiny x
  have wa := tf_adm (tf_sub (local_cokernel ux.rational vx.rational f) W) wt.compact
    wt.finite_cokernel
  obtain ⟨i, si, ci, vi⟩ := ux.change uy
  obtain ⟨j, sj, cj, vj⟩ := vx.change vy
  have ck : Comparable ((F p).map (𝟙 (W:P.RAb))) := ⟨wa, wa, inferInstance⟩
  rw [vj, vi, index_exact x y ci cj ck ?_ ?_, wa.index_iso, add_zero]
  · rw [← cancel_mono ((F p).map V'.arrow), assoc, assoc, sj, ← Functor.map_comp,
      ← Functor.map_comp, MapsTo.restrict_arrow, MapsTo.restrict_arrow, Functor.map_comp,
      ← assoc, si, Functor.map_comp]
  · rw [(F p).map_id, comp_id, ← cancel_mono ((F p).map W.arrow), assoc,
      ← Functor.map_comp, ← Functor.map_comp, MapsTo.restrict_arrow, MapsTo.restrict_arrow,
      Functor.map_comp, ← assoc, sj, Functor.map_comp]

section
omit [P.Saturated]

/-- High reference and actual lattices receive the low ones by the
same map; their images in the quotient agree. -/
structure Through (f : X ⟶ Y) (A U : Subobject X) (B V : Subobject Y) : Prop where
  mono : Mono f
  standard : A = B.pull f
  actual : U = V.pull f
  shadow : imageSubobject f ⊔ B = imageSubobject f ⊔ V

variable {A U : Subobject X} {B V : Subobject Y}

lemma Through.of_joint (f : X ⟶ Y) (mono : Mono f) (standard : A = B.pull f)
    (actual : U = V.pull f) (joint : ∃ Z, B = A.push f ⊔ Z ∧ V = U.push f ⊔ Z) :
    Through f A U B V := by
  refine ⟨mono, standard, actual, ?_⟩
  obtain ⟨Z, h, k⟩ := joint
  rw [h, k, ← sup_assoc, ← sup_assoc, sup_eq_left.mpr (push_le_image f A),
      sup_eq_left.mpr (push_le_image f U)]

lemma Through.rewire (h : Through f A U B V) [IsIso f]
    {W : P.RAb} {a : W ⟶ X} {b : W ⟶ Y} (e : a ≫ f = b) :
    Through f A (imageSubobject a) B (imageSubobject b) := by
  refine ⟨h.mono, h.standard, ?_, ?_⟩
  · rw [← e, image_comp, pull_push_of_mono]
  · rw [image_eq_top_iff.mpr (by infer_instance), top_sup_eq, top_sup_eq]

end

theorem padded_through {R S : ℤ → P.RAb} {s : Paired.Sums R} {t : Paired.Sums S}
    {A U : Jars s} {B V : Jars t}
    {W : P.RAb} {u : W ⟶ (s 0).pt} {v : W ⟶ (t 0).pt}
    {f : ∀ n, (s n).pt ⟶ (t n).pt}
    (low : Neighbors p (pad s U u) A) (high : Neighbors p (pad t V v) B)
    (h : ∀ n, Through (f n) (A n) (U n) (B n) (V n))
    (z : IsIso (f 0)) (e : u ≫ f 0 = v) :
    altSum p (pad t V v) B = altSum p (pad s U u) A := by
  suffices ∀ n, value p (pad t V v n) - value p (B n) =
      value p (pad s U u n) - value p (A n) by simp_rw [altSum, this]
  intro n
  have := (h n).mono
  have a : Through (f n) (A n) (pad s U u n) (B n) (pad t V v n) := by
    by_cases hn : n=0
    · subst n
      simpa [pad] using (h 0).rewire e
    · simpa [pad, hn] using h n
  exact value_through _ (low.left.level n) (high.left.level n)
    (low.right.level n) (high.right.level n) a.actual a.standard a.shadow.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
