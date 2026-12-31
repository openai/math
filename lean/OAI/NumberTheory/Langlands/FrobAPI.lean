module

public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
public import OAI.NumberTheory.Langlands.Extensions.Multiset.ExpandDefs

import OAI.NumberTheory.Langlands.FRep.Expansion

/-!
# Unramified Frobenius for induced representations — interface

`IndFrobAPI` is the proposition bundling these properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

class IndFrobAPI : Prop where
  unramifiedAt_galInd_iff {k : Type} [Field k]
      {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
      (X : FRep k (AbsGal L)) (f : ClosureHom F L) (v : FinPlace F) :
      (X.galInd f).UnramifiedAt v ↔
      ((X.dim = 0 ∨ v.UnramOf f.base) ∧
        ∀ w : FinPlace L, w.restrict f.base = v → X.UnramifiedAt w)
  finitelyRamified_galInd_iff {k : Type} [Field k]
      {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
      (X : FRep k (AbsGal L)) (f : ClosureHom F L) :
      (X.galInd f).FinitelyRamified ↔ X.FinitelyRamified
  char_galInd_aFrob_pow {k : Type} [Field k]
      {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
      (X : FRep k (AbsGal L)) {f : ClosureHom F L} {v : FinPlace F}
      (h : (X.galInd f).UnramifiedAt v) (n : ℕ) :
      (X.galInd f).char (v.aFrob ^ n) = ∑ w ∈ v.over f.base,
        if w.inertiaDegOf f.base ∣ n then
          w.inertiaDegOf f.base * X.char (w.aFrob ^ (n / w.inertiaDegOf f.base))
        else 0
  char_galInd_gFrob_pow {k : Type} [Field k]
      {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
      (X : FRep k (AbsGal L)) {f : ClosureHom F L} {v : FinPlace F}
      (h : (X.galInd f).UnramifiedAt v) (n : ℕ) :
      (X.galInd f).char (v.gFrob ^ n) = ∑ w ∈ v.over f.base,
        if w.inertiaDegOf f.base ∣ n then
          w.inertiaDegOf f.base * X.char (w.gFrob ^ (n / w.inertiaDegOf f.base))
        else 0

namespace FRep

open Extensions

export IndFrobAPI (unramifiedAt_galInd_iff finitelyRamified_galInd_iff
  char_galInd_aFrob_pow char_galInd_gFrob_pow)

variable [IndFrobAPI] {k : Type} [Field k]
  {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  (X : FRep k (AbsGal L)) {f : ClosureHom F L} {v : FinPlace F}

theorem unramifiedAt_galInd (hv : v.UnramOf f.base)
    (hX : ∀ w : FinPlace L, w.restrict f.base = v → X.UnramifiedAt w) :
    (X.galInd f).UnramifiedAt v :=
  (X.unramifiedAt_galInd_iff ..).mpr ⟨.inr hv, hX⟩

theorem UnramifiedAt.of_galInd {X : FRep k (AbsGal L)}
    (h : (X.galInd f).UnramifiedAt v) {w : FinPlace L}
    (hw : w.restrict f.base = v) : X.UnramifiedAt w :=
  ((X.unramifiedAt_galInd_iff ..).mp h).2 w hw

theorem FinitelyRamified.galInd {X : FRep k (AbsGal L)}
    (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).FinitelyRamified :=
  (X.finitelyRamified_galInd_iff f).mpr hX

section
variable (h : (X.galInd f).UnramifiedAt v)
include h

theorem aFrobTrace_galInd :
    (X.galInd f).aFrobTrace v =
      ∑ w ∈ v.over f.base with w.inertiaDegOf f.base = 1, X.aFrobTrace w := by
  rw [Finset.sum_filter]
  simpa +contextual [aFrobTrace] using X.char_galInd_aFrob_pow h 1

theorem gFrobTrace_galInd :
    (X.galInd f).gFrobTrace v =
      ∑ w ∈ v.over f.base with w.inertiaDegOf f.base = 1, X.gFrobTrace w := by
  rw [Finset.sum_filter]
  simpa +contextual [gFrobTrace] using X.char_galInd_gFrob_pow h 1

variable [CharZero k]

theorem aFrobRoots_galInd [IsAlgClosed k] :
    (X.galInd f).aFrobRoots v =
      ∑ w ∈ v.over f.base, (X.aFrobRoots w).expandRoots (w.inertiaDegOf f.base) := by
  rw [← Finset.sum_attach]
  refine roots_eq_sum_expand_of_trace _ _
    (fun w : v.over f.base => w.1.inertiaDegOf_pos f.base) (fun _ => X) (fun w => w.1.aFrob) ?_
  intro n
  rw [X.char_galInd_aFrob_pow h, ← Finset.sum_attach]
  rfl

theorem charpoly_galInd_aFrob :
    (X.galInd f).charpoly v.aFrob =
      ∏ w ∈ v.over f.base, Polynomial.expand k (w.inertiaDegOf f.base) (X.charpoly w.aFrob) := by
  rw [← Finset.prod_attach]
  refine charpoly_eq_prod_expand_of_trace _ _
    (fun w : v.over f.base => w.1.inertiaDegOf_pos f.base) (fun _ => X) (fun w => w.1.aFrob) ?_
  intro n
  rw [X.char_galInd_aFrob_pow h, ← Finset.sum_attach]
  rfl

theorem euler_galInd_aFrob :
    (X.galInd f).euler v.aFrob =
      ∏ w ∈ v.over f.base, Polynomial.expand k (w.inertiaDegOf f.base) (X.euler w.aFrob) := by
  rw [← Finset.prod_attach]
  refine euler_eq_prod_expand_of_trace _ _
    (fun w : v.over f.base => w.1.inertiaDegOf_pos f.base) (fun _ => X) (fun w => w.1.aFrob) ?_
  intro n
  rw [X.char_galInd_aFrob_pow h, ← Finset.sum_attach]
  rfl

theorem gFrobRoots_galInd [IsAlgClosed k] :
    (X.galInd f).gFrobRoots v =
      ∑ w ∈ v.over f.base, (X.gFrobRoots w).expandRoots (w.inertiaDegOf f.base) := by
  rw [← Finset.sum_attach]
  refine roots_eq_sum_expand_of_trace _ _
    (fun w : v.over f.base => w.1.inertiaDegOf_pos f.base) (fun _ => X) (fun w => w.1.gFrob) ?_
  intro n
  rw [X.char_galInd_gFrob_pow h, ← Finset.sum_attach]
  rfl

theorem charpoly_galInd_gFrob :
    (X.galInd f).charpoly v.gFrob =
      ∏ w ∈ v.over f.base, Polynomial.expand k (w.inertiaDegOf f.base) (X.charpoly w.gFrob) := by
  rw [← Finset.prod_attach]
  refine charpoly_eq_prod_expand_of_trace _ _
    (fun w : v.over f.base => w.1.inertiaDegOf_pos f.base) (fun _ => X) (fun w => w.1.gFrob) ?_
  intro n
  rw [X.char_galInd_gFrob_pow h, ← Finset.sum_attach]
  rfl

theorem euler_galInd_gFrob :
    (X.galInd f).euler v.gFrob =
      ∏ w ∈ v.over f.base, Polynomial.expand k (w.inertiaDegOf f.base) (X.euler w.gFrob) := by
  rw [← Finset.prod_attach]
  refine euler_eq_prod_expand_of_trace _ _
    (fun w : v.over f.base => w.1.inertiaDegOf_pos f.base) (fun _ => X) (fun w => w.1.gFrob) ?_
  intro n
  rw [X.char_galInd_gFrob_pow h, ← Finset.sum_attach]
  rfl

end

variable {p : ℕ} [Fact p.Prime]

theorem good_galInd (X : FRep (QpBar p) (AbsGal L)) (hv : v.UnramOf f.base)
    (hX : ∀ w : FinPlace L, w.restrict f.base = v → X.Good w) :
    (X.galInd f).Good v := by
  refine ⟨?_, X.unramifiedAt_galInd hv fun w hw => (hX w hw).2⟩
  obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective f.base v
  rw [FinPlace.p_restrict]
  exact (hX w rfl).1

theorem Good.of_galInd {X : FRep (QpBar p) (AbsGal L)}
    (h : (X.galInd f).Good v) {w : FinPlace L}
    (hw : w.restrict f.base = v) : X.Good w := by
  refine ⟨?_, h.2.of_galInd hw⟩
  rw [← w.p_restrict f.base, hw]
  exact h.1

end FRep

end OAI.NumberTheory.Langlands
