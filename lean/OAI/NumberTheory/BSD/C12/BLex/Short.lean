module

public import OAI.NumberTheory.BSD.C12.BLex.Push
public import OAI.NumberTheory.BSD.C06.LexCut.ShortHom
public import OAI.NumberTheory.BSD.C06.Lex.Sec
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C06.LexCut.Detect
import OAI.NumberTheory.BSD.C12.BLex.StrictCogen

/-!
# Bundle short exact sequences

`BLex.Short` is by definition a short exact sequence in the sense of
`LexMod.Short`, on the over components.
It descends to gen, with cokernel universal property on both sides.

* `Short.app`: pointwise exactness at an object acyclic for the first term;
  `Short.desc`: descend through the cokernel; etc.
* `Hom.exists_short_of_over`: if the map is pointwise strict, and we have
  a short exact sequence over, then also a BLex one.
* `Hom.strictMono_of_cogen`: pointwise strict monicity can be detected on a
  cogenerating family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage AG Function

variable {S : LexChart} {I : Type*} {B : I → S.Obj}

namespace LexMod
variable {C D : Stage} {F G H K : LexMod S C} {p : F.Hom G} {q : G.Hom H}

/-- TF cokernel upon pointwise TF quotient. -/
theorem Short.free (h : Short p q)
    (hp : ∀ V, TF (p.app V).range.quot) (U : S.Obj) : TF (H.obj U) := by
  obtain ⟨V,W,f,g,s,lift⟩ := h.local_surj U
  have hv : TF (q.app V).range.sub :=
    (hp V).iso ((q.app V).toRange.quotIso (q.app V).toRange_surjective
      ((q.app V).ker_toRange.trans (h.lex V).exact.range.symm))
  refine hv.of_injective ((H.map U V f).restrict _ lift) (fun _ _ e => ?_)
  exact (H.map_ses U V W s).injective (congrArg (q.app V).range.incl e)

/-- Compatibility of descended maps. -/
theorem Short.rel_desc (h : Short p q)
    {P : AddFun C D} [P.LExact]
    {F' G' H' K' : LexMod S D}
    {m : Link P G G'} {n : Link P H H'} {l : Link P K K'}
    {p' : F'.Hom G'} {q' : G'.Hom H'} (h' : Short p' q')
    (hq : m.relHom n q q')
    {r : G.Hom K} {r' : G'.Hom K'} (hr : m.relHom l r r')
    (hz : r.comp p = 0) (hz' : r'.comp p' = 0) :
    n.relHom l (h.desc r hz) (h'.desc r' hz') := by
  rw [Link.relHom_iff]
  apply h'.cancel
  rw [h'.desc_comp]
  exact ((n.rel_map l _).comp hq).congr_eq hr (h.desc_comp _ _)

end LexMod

namespace BLex
variable {A : AC} {F G H K : BLex S A} {p : F.Hom G} {q : G.Hom H}

theorem Hom.relHom (p : F.Hom G) : F.link.relHom G.link p.over p.gen := p.comm
theorem Iso.relIso (p : F.Iso G) : F.link.relIso G.link p.over p.gen := p.comm

abbrev Short (p : F.Hom G) (q : G.Hom H) : Prop := LexMod.Short p.over q.over

namespace Short

theorem of_pointwise (h : ∀ U, (p.app U).obj.Short (q.app U).obj) : Short p q :=
  LexMod.Short.of_pointwise h

theorem of_cogen (hb : LexMod.Cogen B)
    (h : ∀ i, (p.app (B i)).obj.Short (q.app (B i)).obj) :
    Short p q :=
  LexMod.Short.of_cogen hb h

variable (h : Short p q)
include h

theorem over : LexMod.Short p.over q.over := h
theorem gen : LexMod.Short p.gen q.gen := h.over.transfer p.relHom q.relHom

theorem comp_zero : q.comp p = 0 := Hom.ext h.over.comp_zero

theorem lex (U : S.Obj) : (p.app U).obj.LExact (q.app U).obj := h.over.lex U
theorem injective (U : S.Obj) : Injective (p.app U).obj := h.over.injective U
theorem isStrict (U : S.Obj) : (p.app U).IsStrict :=
  (p.app U).isStrict_of_exact (h.lex U).exact

theorem app (U : S.Obj) (ha : F.Acyclic U.vb) :
    (p.app U).obj.Short (q.app U).obj :=
  h.over.app U ha

theorem acyclic_iff (U : S.Obj) (ha : G.Acyclic U.vb) :
    F.Acyclic U.vb ↔ Surjective (q.app U).obj :=
  h.over.acyclic_iff U ha

theorem acyclic_of_exact (hF : F.Exact) {U : VB S.X} (hG : G.Acyclic U) :
    H.Acyclic U :=
  h.over.acyclic_of_exact hF hG

theorem exact_of_exact (hF : F.Exact) (hG : G.Exact) : H.Exact := h.over.exact_of_exact hF hG

theorem isLinear [A.Tensor] {k : Type} [CommRing k] [Over k S.X] {s : A.KLin k}
    (hl : G.IsLinear s) : H.IsLinear s :=
  h.over.isLinear hl

theorem cancel {r s : H.Hom K} (e : r.comp q = s.comp q) : r = s :=
  Hom.ext (h.over.cancel (congrArg Hom.over e))

def desc (r : G.Hom K) (hz : r.comp p = 0) : H.Hom K where
  over := h.over.desc r.over (congrArg Hom.over hz)
  gen := h.gen.desc r.gen (congrArg Hom.gen hz)
  comm := h.over.rel_desc h.gen q.relHom r.relHom _ _

@[simp] theorem desc_over (r : G.Hom K) (hz : r.comp p = 0) :
    (h.desc r hz).over = h.over.desc r.over (congrArg Hom.over hz) := rfl
@[simp] theorem desc_gen (r : G.Hom K) (hz : r.comp p = 0) :
    (h.desc r hz).gen = h.gen.desc r.gen (congrArg Hom.gen hz) := rfl

@[simp] theorem desc_comp (r : G.Hom K) (hz) : (h.desc r hz).comp q = r :=
  Hom.ext (h.over.desc_comp _ (congrArg Hom.over hz))

section
variable {q' : G.Hom K}

def iso (h' : Short p q') : H.Iso K where
  over := h.over.iso h'.over
  gen := h.gen.iso h'.gen
  comm := (h.desc q' h'.comp_zero).comm

@[simp] theorem iso_over (h' : Short p q') : (h.iso h').over = h.over.iso h'.over := rfl
@[simp] theorem iso_gen (h' : Short p q') : (h.iso h').gen = h.gen.iso h'.gen := rfl

@[simp] theorem iso_comp (h' : Short p q') : (h.iso h').hom.comp q = q' :=
  Hom.ext (h.over.iso_comp h'.over)

theorem iso_hom (h' : Short p q') : (h.iso h').hom = h.desc q' h'.comp_zero := rfl
end

theorem transfer {D : AC} {P : AC.Map A D}
    {F' G' H' : BLex S D}
    {l : Link P F F'} {m : Link P G G'} {n : Link P H H'}
    {p' : F'.Hom G'} {q' : G'.Hom H'}
    (hp : l.relHom m p p') (hq : m.relHom n q q') : Short p' q' :=
  h.over.transfer hp.over hq.over

theorem push {D : AC} (P : AC.Map A D) :
    Short (p.push P) (q.push P) :=
  h.over.push P.C

theorem transport {F' G' H' : BLex S A}
    (e : F.Iso F') (f : G.Iso G') (g : H.Iso H')
    {p' : F'.Hom G'} {q' : G'.Hom H'}
    (hp : f.hom.comp p = p'.comp e.hom)
    (hq : g.hom.comp q = q'.comp f.hom) : Short p' q' :=
  h.over.transport e.over f.over g.over (congrArg Hom.over hp) (congrArg Hom.over hq)

end Short

namespace Hom
variable (p)

theorem strictMono_of_cogen (hb : LexMod.Cogen B)
    (hp : ∀ i, Injective (p.app (B i)).obj ∧ (p.app (B i)).IsStrict) (U : S.Obj) :
    Injective (p.app U).obj ∧ (p.app U).IsStrict :=
  p.over.strict_mono_of_cogen hb hp U

theorem exists_short_of_over (hp : ∀ U, (p.app U).IsStrict)
    {M : LexMod S A.C} {q : G.over.Hom M} (h : LexMod.Short p.over q) :
    ∃ (H : BLex S A) (q : G.Hom H), Short p q :=
  ⟨ofOver A M (h.free hp), G.ofHom _ q, h⟩

theorem exists_short_of_exact (hF : F.Exact)
    (hp : ∀ U, Injective (p.app U).obj ∧ (p.app U).IsStrict) :
    ∃ (H : BLex S A) (q : G.Hom H), Short p q := by
  have hi : ∀ V, Injective (p.over.app V) := fun V => (hp V).1
  have he : (p.over.range hi).Exact := (p.over.subIso hi rfl).exact_iff.mp hF
  exact p.exists_short_of_over (fun U => (hp U).2)
    (p.over.short_range hi (LexMod.Cut.hasQuot_of_exact _ he))

end Hom
end BLex
end OAI.NumberTheory.BSD
