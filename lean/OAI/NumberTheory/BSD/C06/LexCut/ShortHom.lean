module
public import OAI.NumberTheory.BSD.C06.LexCut.QuotStrict
public import OAI.NumberTheory.BSD.C06.Lex.Push
public import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C06.LexCut.Closure
import OAI.NumberTheory.BSD.Cat.ExactCriteria
import OAI.NumberTheory.BSD.AG.VB.Subquot

/-!
# Functoriality and descent for short sequences

In particular the quotient has its expected UP, using the single
local-surjectivity witness at each object to construct the descended
map. This does not require acyclicity or completeness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open AG

variable {S : LexChart} {C D : Stage} {F G H K : LexMod S C}

namespace Short

variable {p : F.Hom G} {q : G.Hom H}
variable (h : Short p q)
include h

section

variable (r : G.Hom K) (hz : r.comp p = 0)
include hz

private theorem desc_eq_of_eq (U : S.Obj) {x y : G.obj U}
    (hxy : q.app U x = q.app U y) :
    r.app U x = r.app U y := by
  obtain ⟨z, hz'⟩ := (h.lex U).exact.exists_eq (y := x - y)
    (by rw [_root_.map_sub, hxy, sub_self])
  rw [← sub_eq_zero, ← _root_.map_sub, ← hz']
  exact congrArg (fun s : F.Hom K => s.app U z) hz

private theorem desc_along (U V W : S.Obj)
    {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (e : VB.SES f g)
    (hs : (H.map U V f).range ≤ (q.app V).range) :
    ∃ d : H.obj U ⟶ₒ K.obj U,
      ∀ x y, H.map U V f x = q.app V y → K.map U V f (d x) = r.app V y := by
  have ex : (p.app V).RExact (q.app V).toRange :=
    ⟨(h.lex V).exact.range.trans (q.app V).ker_toRange.symm, (q.app V).toRange_surjective⟩
  have hzV : r.app V ∘ₒ p.app V = 0 := congrArg (fun s : F.Hom K => s.app V) hz
  let v := (H.map U V f).restrict _ hs
  let t := ex.desc (r.app V) hzV ∘ₒ v
  have ht (x y) (hxy : H.map U V f x = q.app V y) : t x = r.app V y := by
    have hv : v x = (q.app V).toRange y := Obj.Cut.incl_injective _ hxy
    rw [Obj.Hom.comp_apply, hv, ← Obj.Hom.comp_apply, ex.desc_comp]
  have ht' : K.map V W g ∘ₒ t = 0 := by
    refine Obj.Hom.ext fun x => ?_
    obtain ⟨y, hy⟩ := Obj.Hom.mem_range.mp (hs ((H.map U V f).range_mem x))
    rw [Obj.Hom.comp_apply, ht x y hy.symm, ← r.naturality_apply]
    have z : q.app W (G.map V W g y) = q.app W 0 := by
      rw [q.naturality_apply, hy, (H.map_ses U V W e).exact.apply_eq_zero, _root_.map_zero]
    rw [h.desc_eq_of_eq r hz W z, _root_.map_zero, Obj.Hom.zero_apply]
  have eK := K.map_ses U V W e
  refine ⟨eK.lift t ht', fun x y hxy => ?_⟩
  rw [← Obj.Hom.comp_apply, eK.comp_lift, ht x y hxy]

private theorem desc_at (U : S.Obj) :
    ∃ d : H.obj U ⟶ₒ K.obj U,
      ∀ (T : S.Obj) (a : U.vb ⟶ᵥ T.vb) x y,
        H.map U T a x = q.app T y → K.map U T a (d x) = r.app T y := by
  obtain ⟨V, W, f, g, e, hs⟩ := h.local_surj U
  obtain ⟨d, hd⟩ := h.desc_along r hz U V W e hs
  refine ⟨d, fun T a x y hxy => ?_⟩
  obtain ⟨R, b, c, hc, he⟩ := weakPushout U V T e.inj a
  obtain ⟨_, _, ec⟩ := hc.coker
  obtain ⟨z, hz'⟩ := Obj.Hom.mem_range.mp (hs ((H.map U V f).range_mem x))
  apply (K.map_ses T R (.ofVB _) ec).injective
  rw [← map_comp_apply, ← he, K.map_comp_apply U V R, hd x z hz'.symm,
    ← r.naturality_apply, ← r.naturality_apply]
  apply h.desc_eq_of_eq r hz
  rw [q.naturality_apply, q.naturality_apply, hz', ← hxy,
    ← map_comp_apply, ← map_comp_apply, he]

theorem exists_desc : ∃ d : H.Hom K, d.comp q = r := by
  choose d hd using h.desc_at r hz
  have nat (U V : S.Obj) (a : U.vb ⟶ᵥ V.vb) :
      d V ∘ₒ H.map U V a = K.map U V a ∘ₒ d U := by
    refine Obj.Hom.ext fun x => ?_
    obtain ⟨W, R, f, g, e, hs⟩ := h.local_surj V
    obtain ⟨y,hy⟩ := Obj.Hom.mem_range.mp (hs ((H.map V W f).range_mem (H.map U V a x)))
    apply (K.map_ses V W R e).injective
    rw [Obj.Hom.comp_apply, hd _ _ _ _ _ hy.symm, Obj.Hom.comp_apply, ← map_comp_apply]
    rw [← map_comp_apply] at hy
    exact (hd _ _ _ _ _ hy.symm).symm
  refine ⟨⟨d,nat⟩, Hom.ext fun U => Obj.Hom.ext fun y => ?_⟩
  have e := hd U U U.vb.id (q.app U y) y
  rw [map_id, map_id] at e
  exact e rfl

/-- Descend through the cokernel. -/
def desc (h : Short p q) (r : G.Hom K) (hz : r.comp p = 0) : H.Hom K :=
  (h.exists_desc r hz).choose

@[simp] theorem desc_comp : (h.desc r hz).comp q = r := (h.exists_desc r hz).choose_spec

end

section

variable {q' : G.Hom K} (h' : Short p q')

theorem inv_desc :
    (h'.desc q h.comp_zero).comp (h.desc q' h'.comp_zero) = H.id := by
  apply h.cancel
  rw [Hom.assoc, desc_comp, desc_comp, Hom.id_comp]

/-- Iso comparing cokernels. -/
def iso (h : Short p q) (h' : Short p q') : H.Iso K :=
  (h.desc q' h'.comp_zero).iso fun U =>
    Function.bijective_iff_has_inverse.mpr
      ⟨(h'.desc q h.comp_zero).app U,
        fun x => congrArg (fun t : H.Hom H => t.app U x) (h.inv_desc h'),
        fun x => congrArg (fun t : K.Hom K => t.app U x) (h'.inv_desc h)⟩

@[simp] theorem iso_comp : (h.iso h').hom.comp q = q' := h.desc_comp q' h'.comp_zero

end

theorem transfer {P : AddFun C D} [P.LExact] [P.RExact]
    {F' G' H' : LexMod S D}
    {l : Link P F F'} {m : Link P G G'} {n : Link P H H'}
    {p' : F'.Hom G'} {q' : G'.Hom H'}
    (hp : l.relHom m p p') (hq : m.relHom n q q') : Short p' q' := by
  refine ⟨fun U => (hp U).lexact (hq U) (h.lex U), fun U => ?_⟩
  obtain ⟨V, W, f, g, s, hs⟩ := h.local_surj U
  exact ⟨V, W, f, g, s, (n.rel_mapObj U V f).range_le (hq V).range hs⟩

theorem push (P : AddFun C D) [P.LExact] [P.RExact] :
    Short (p.push P) (q.push P) :=
  h.transfer (Link.rel_push P p) (Link.rel_push P q)

theorem transport {F' G' H' : LexMod S C}
    (e : F.Iso F') (f : G.Iso G') (g : H.Iso H')
    {p' : F'.Hom G'} {q' : G'.Hom H'}
    (hp : f.hom.comp p = p'.comp e.hom)
    (hq : g.hom.comp q = q'.comp f.hom) : Short p' q' := by
  apply h.transfer (P := AddFun.id C) (l := e) (m := f) (n := g)
  · exact (Link.relHom_iff_comm ..).mpr hp
  · exact (Link.relHom_iff_comm ..).mpr hq

theorem short_ker : Short q.ker.incl q :=
  ⟨q.lex_ker, h.local_surj⟩

theorem of_range {p' : K.Hom G} (hp' : ∀ U, Function.Injective (p'.app U))
    (he : p'.range hp' = q.ker) : Short p' q :=
  ⟨fun U => ⟨hp' U, congrArg (fun X : G.Cut => X.obj U) he⟩, h.local_surj⟩

theorem hasQuot : q.ker.HasQuot := ⟨_,_,h.short_ker⟩

theorem hasQuot_range : (p.range h.injective).HasQuot := h.range.symm ▸ h.hasQuot

end Short

theorem Hom.short_range (p : F.Hom G) (hp : ∀ U, Function.Injective (p.app U))
    (h : (p.range hp).HasQuot) : Short p (p.range hp).proj :=
  h.short.of_range hp h.ker_proj.symm

theorem Cut.le_ker_iff {X : F.Cut} {p : F.Hom G} :
    X ≤ p.ker ↔ p.comp X.incl = 0 :=
  ⟨fun h => Hom.ext fun U => Obj.Hom.ext fun x => h U x.2,
    fun h U x hx => congrArg (fun t : X.sub.Hom G => t.app U ⟨x,hx⟩) h⟩

namespace Hom

variable (p : F.Hom G) (X : F.Cut) (Y : G.Cut)
variable (hx : X.HasQuot) (hy : Y.HasQuot)

/-- Descend through a cut quotient. -/
def descend (hx : X.HasQuot) (he : X ≤ p.ker) : X.quot.Hom G :=
  hx.short.desc p (Cut.le_ker_iff.mp he)

@[simp] theorem descend_proj (he) : (p.descend X hx he).comp X.proj = p :=
  hx.short.desc_comp _ _

def quotMap (hx : X.HasQuot) (hy : Y.HasQuot) (he : X ≤ p.comap Y) :
    X.quot.Hom Y.quot :=
  (Y.proj.comp p).descend X hx (by rwa [ker_comp, hy.ker_proj])

@[simp] theorem quotMap_proj (he) :
    (p.quotMap X Y hx hy he).comp X.proj = Y.proj.comp p :=
  descend_proj ..

end Hom

namespace Cut.HasQuot

variable (P : AddFun C D) [P.LExact] [P.RExact] {X : F.Cut}

theorem short_push (hx : X.HasQuot) :
    Short (X.push P).incl (X.proj.push P) :=
  (hx.short.push P).transport (X.pushSubIso P) (.refl _) (.refl _) rfl rfl

theorem push (hx : X.HasQuot) : (X.push P).HasQuot := ⟨_,_,hx.short_push P⟩

def pushIso (hx : X.HasQuot) : (X.quot.push P).Iso (X.push P).quot :=
  (hx.short_push P).iso (hx.push P).short

@[simp] theorem pushIso_proj (hx : X.HasQuot) :
    (hx.pushIso P).hom.comp (X.proj.push P) = (X.push P).proj :=
  Short.iso_comp ..

end Cut.HasQuot

variable {k : Type} [CommRing k] [Over k S.X] {s : C.Scalars k}

theorem Short.isLinear {p : F.Hom G} {q : G.Hom H} (h : Short p q)
    (hl : G.IsLinear s) : H.IsLinear s :=
  hl.of_epi q (fun _ _ => h.cancel)

theorem IsLinear.cut (hl : F.IsLinear s) (X : F.Cut) : X.sub.IsLinear s :=
  hl.of_injective X.incl X.incl_injective

theorem IsLinear.quot (hl : F.IsLinear s) {X : F.Cut} (hx : X.HasQuot) :
    X.quot.IsLinear s := hx.short.isLinear hl

theorem IsLinear.quotStrict (hl : F.IsLinear s) {X : F.Cut} (hx : X.Exact) :
    (X.quotStrict hx).IsLinear s := (X.short_strict hx).isLinear hl

end OAI.NumberTheory.BSD.LexMod
