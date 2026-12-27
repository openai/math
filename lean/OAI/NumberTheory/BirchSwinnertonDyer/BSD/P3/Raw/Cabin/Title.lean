module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Extend

/-!
# Matching folios with cell addresses

When a scalar-address dress matches a studio slot, the actual slot
sections identify with arithmetic evaluation of the dressed
projective. This is natural for elementary refinements and coefficient
changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory
open SharedCat P2 P4

variable {C : Context} (b : Cabin C)

/-- Convert studio twist to wide twist by treating as leg-free
and inflating to all axes. -/
def engrave : TMap b.T (TT ℝ) :=
  (TMap.ofHom LegTwist.plain).trans (LegTwist.inflateTMap C.R.ref b.k)

lemma engrave_apply (d) :
    b.engrave d = (LegTwist.plain d).inflate C.R.ref b.k := rfl

lemma engrave_lin (d) :
    b.engrave.lin d = (LegTwist.plain d).extend b.k := rfl

@[instance_reducible] def title (x : Folio b.T) : TCell :=
  ⟨1, x.ps.map b.engrave.cut, b.engrave x.d⟩

structure Caption (x : Folio b.T) (D : Dress C) : Prop where
  valid : D.Valid
  support : D.support ⊆ b.range
  title : b.title x = D.cell

abbrev studio (M : ModuleCat.{0} ℤ) :=
  C.R.studio M b.phys

/-- Comparing readings of a cell. -/
structure Inscriber where
  iso {x D} (c : b.Caption x D) (M : ModuleCat.{0} ℤ) :
    x.val (b.studio M) ≅ (C.R.eval.obj M).obj D.raw
  res {x y D E} (c : b.Caption x D) (e : b.Caption y E) (h : x ≤ y) (M) :
    Folio.restrict (b.studio M) h ≫ (iso e M).hom =
      (iso c M).hom ≫ (C.R.eval.obj M).map (D.res E)
  coeff {x D} (c : b.Caption x D) {M N} (f : M ⟶ N) :
    x.map (C.R.studioMap b.phys f) ≫ (iso c N).hom =
      (iso c M).hom ≫ (C.R.eval.map f).app D.raw

attribute [reassoc] Inscriber.res Inscriber.coeff

lemma mem_title (x : Folio b.T) (p) :
    p ∈ (b.title x).ps ↔ ∃ q ∈ x.ps, b.engrave.cut q = p := List.mem_map

lemma title_sub (x : Folio b.T) (p : Cut b.T) :
    (b.title x).d - b.engrave.cut p = b.engrave (x.d - p) :=
  (b.engrave.sub _ _).symm

lemma engrave_le (d e) : b.engrave d ≤ b.engrave e ↔ d ≤ e := by
  rw [engrave_apply,engrave_apply, LegTwist.inflate_le_inflate_iff]
  exact ⟨fun h => h.1, fun h => ⟨h,le_refl _⟩⟩

lemma title_refines {x y} :
    (b.title x).Refines (b.title y) ↔ x ≤ y := by
  constructor
  · intro h
    refine ⟨(b.engrave_le ..).mp h.d,fun p hp => ?_⟩
    obtain ⟨q,hq,e⟩ := h.ps _ ((b.mem_title ..).mpr ⟨_,hp,rfl⟩)
    obtain ⟨q,hq',rfl⟩ := (b.mem_title ..).mp hq
    rw [title_sub,title_sub, engrave_le] at e
    exact ⟨_,hq',e⟩
  · intro h
    refine ⟨rfl,b.engrave.monotone h.1,fun p hp => ?_⟩
    obtain ⟨p,hp',rfl⟩ := (b.mem_title ..).mp hp
    obtain ⟨q,hq,e⟩ := h.2 _ hp'
    exact ⟨_,(b.mem_title ..).mpr ⟨_,hq,rfl⟩,by rw [title_sub,title_sub,engrave_le]; exact e⟩

lemma Caption.refines_iff {b : Cabin C} {x y D E}
    (c : b.Caption x D) (e : b.Caption y E) :
    D.cell.Refines E.cell ↔ x ≤ y := by
  rw [← c.title,← e.title,title_refines]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
