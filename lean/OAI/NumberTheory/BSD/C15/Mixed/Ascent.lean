module

public import OAI.NumberTheory.BSD.C15.Mixed.Detection
public import OAI.NumberTheory.BSD.Cat.InterchangeAssoc

/-!
# Checking external splitting on loose shapes

If a splitting with all the laws is given on loose shapes, any
extension across all valid shapes natural for section actions
is again a splitting with all the laws.
-/

@[expose] public section

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Function Filter

namespace OAI.NumberTheory.BSD.Mixed

open Horiz

namespace Shape

/-- Loose with specified auxiliary widths. -/
abbrev Free (s : Shape) (a : Axis → Width) : Prop :=
  s.Loose s.marker a

variable {s t r : Shape} {m : Width} {a : Axis → Width}

lemma Loose.free (h : s.Loose m a) : s.Free a :=
  show s.Loose s.marker a from h.marker.symm ▸ h

lemma Join.free (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) : r.Free a :=
  (j.loose hs ht).free

lemma Step.free (j : s.Step t m) (hs : s.Free a) : t.Free a :=
  (j.loose hs).free

end Shape

namespace Bank

variable {X : Case} {S : ArithSys} (F : Bank X S)

/-- External product on free pairs, with a global auxiliary-width family each time.
Naturality works across different auxiliary families; this implies the
output arrow *doesn't depend* on the family (see `Patch.uniq`). -/
structure Patch where
  iso {s t r : Shape} {a}
      (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) :
    F.obj r ≅ᵦ F.obj s ⊗ᵦ F.obj t
  comm {s t r : Shape} {a}
      (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) :
    Cocomm (iso j hs ht).fiber.hom (iso j.symm ht hs).fiber.hom
  assoc {s t u v w r : Shape} {a}
      (i : s.Join t v) (j : v.Join u r)
      (k : t.Join u w) (l : s.Join w r)
      (hs : s.Free a) (ht : t.Free a) (hu : u.Free a) :
    Coassoc (iso i hs ht).fiber.hom (iso j (i.free hs ht) hu).fiber.hom
      (iso k ht hu).fiber.hom (iso l hs (k.free ht hu)).fiber.hom
  mul {s t r s' t' r' : Shape} {a d e f g b c}
      (j : s.Join t r) (j' : s'.Join t' r')
      (ds : s.Step s' d) (dt : t.Step t' e)
      (hs : s.Free a) (ht : t.Free a)
      (hf : OK X.E d f b) (hg : OK X.E e g c) :
    Sq (F.mul r r' (f*g)) (F.mul s s' f ⊗ₕ F.mul t t' g)
      (iso j hs ht).fiber.hom (iso j' (ds.free hs) (dt.free ht)).fiber.hom
  nat {s t r s' t' r' : Shape} {a a' d e x y}
      (j : s.Join t r) (j' : s'.Join t' r')
      (ds : s.Diff s' d) (dt : t.Diff t' e)
      (hs : s.Free a) (ht : t.Free a)
      (hs' : s'.Free a') (ht' : t'.Free a')
      (hx : x ∈ marks X.E d) (hy : y ∈ marks X.E e) :
    Sq (F.act r r' (x*y)).fiber ((F.act s s' x).fiber ⊗ₕ (F.act t t' y).fiber)
      (iso j hs ht).fiber.hom (iso j' hs' ht').fiber.hom

variable {F}

/-- Extension of a patch. -/
structure Cover (P : F.Patch) where
  iso {s t r : Shape} (j : s.Join t r) :
    F.obj r ≅ᵦ F.obj s ⊗ᵦ F.obj t
  localEq {s t r : Shape} {a} (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) :
    iso j = P.iso j hs ht
  nat {s t r s' t' r' : Shape} {d e x y}
      (j : s.Join t r) (j' : s'.Join t' r')
      (ds : s.Diff s' d) (dt : t.Diff t' e)
      (hx : x ∈ marks X.E d) (hy : y ∈ marks X.E e) :
    Sq (F.act r r' (x*y)).fiber ((F.act s s' x).fiber ⊗ₕ (F.act t t' y).fiber)
      (iso j).fiber.hom (iso j').fiber.hom

variable {s t r s' t' r' : Shape}

open AC Obj

lemma Patch.uniq [MarkAPI] [AG.EncodeAPI] (P : F.Patch) {a a'}
    (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) (hs' : s.Free a') (ht' : t.Free a') :
    P.iso j hs ht = P.iso j hs' ht' := by
  have e := (P.nat j j (.refl j.left) (.refl j.right) hs ht hs' ht'
    (one_mem_sections ..) (one_mem_sections ..)).w
  simp only [mul_one, F.act_one, Bundle.id_fiber, id_tens_id, Hom.id_comp, Hom.comp_id] at e
  exact Bundle.Iso.ext_fiber (Iso.ext_hom e)

namespace Cover

variable {P : F.Patch} (C : Cover P)

variable [LexPSD]

lemma comm (j : s.Join t r) :
    Cocomm (C.iso j).fiber.hom (C.iso j.symm).fiber.hom := by
  obtain ⟨k, hs, ht⟩ := (j.left.eventually_rise.and j.right.eventually_rise).exists
  have ds := j.left.diff_high k
  have dt := j.right.diff_high k
  have i := j.high k
  have hi := P.comm i (j.left.high_loose k).free (j.right.high_loose k).free
  rw [← C.localEq, ← C.localEq] at hi
  refine ⟨F.test₂ dt ds ht hs (fun y hy x hx => ?_)⟩
  apply hi.test (C.nat j i ds dt hx hy)
  rw [mul_comm]
  exact C.nat j.symm i.symm dt ds hy hx

variable [MarkAPI]

lemma assoc {u v w : Shape}
    (i : s.Join t v) (j : v.Join u r)
    (k : t.Join u w) (l : s.Join w r) :
    Coassoc (C.iso i).fiber.hom (C.iso j).fiber.hom
      (C.iso k).fiber.hom (C.iso l).fiber.hom := by
  obtain ⟨n, hs, ht, hu⟩ := (i.left.eventually_rise.and
    (i.right.eventually_rise.and j.right.eventually_rise)).exists
  have ds := i.left.diff_high n
  have dt := i.right.diff_high n
  have du := j.right.diff_high n
  have i' := i.high n
  have j' := j.high n
  have k' := k.high n
  have l' := l.high n
  have hi := P.assoc i' j' k' l' (i.left.high_loose n).free
    (i.right.high_loose n).free (j.right.high_loose n).free
  rw [← C.localEq, ← C.localEq, ← C.localEq, ← C.localEq] at hi
  refine ⟨F.test₃ ds dt du hs ht hu (fun x hx y hy z hz => ?_)⟩
  apply hi.test (C.nat i i' ds dt hx hy)
    (C.nat j j' (i.diff i' ds dt) du (mul_mem_sections hx hy) hz)
    (C.nat k k' dt du hy hz)
  rw [mul_assoc]
  exact C.nat l l' ds (k.diff k' dt du) hx (mul_mem_sections hy hz)

variable [MulAPI] [OKAPI]

lemma mul {d e f g b c}
    (j : s.Join t r) (j' : s'.Join t' r')
    (ds : s.Step s' d) (dt : t.Step t' e)
    (hf : OK X.E d f b) (hg : OK X.E e g c) :
    Sq (F.mul r r' (f*g)) (F.mul s s' f ⊗ₕ F.mul t t' g)
      (C.iso j).fiber.hom (C.iso j').fiber.hom := by
  obtain ⟨k, hs, ht⟩ := (j'.left.eventually_rise.and j'.right.eventually_rise).exists
  have js := j'.left.diff_high k
  have jt := j'.right.diff_high k
  have i' := j'.high k
  have hd : GoodWidthIn (s'.high k).z d := (ds.same.1 ▸ ds.mark : GoodWidthIn s'.z d)
  have he : GoodWidthIn (t'.high k).z e := (dt.same.1 ▸ dt.mark : GoodWidthIn t'.z e)
  have i := i'.dec (hd.mono (s'.high k).sub_z) (he.mono (t'.high k).sub_z)
  have is := Shape.Step.dec i'.left hd
  have it := Shape.Step.dec i'.right he
  have hi := P.mul i i' is it (is.symm.free (j'.left.high_loose k).free)
    (it.symm.free (j'.right.high_loose k).free) hf hg
  rw [← C.localEq, ← C.localEq] at hi
  have hs' := ds.toDiff.complete' js is.toDiff
  have ht' := dt.toDiff.complete' jt it.toDiff
  refine ⟨F.test₂ js jt hs ht (fun x hx y hy => ?_)⟩
  have h₁ := C.nat j i hs' ht' hx hy
  have h₂ := C.nat j' i' js jt hx hy
  rw [Hom.tens_comp_tens_assoc, F.mulLaw.act ds is hs' hf hx, F.mulLaw.act dt it ht' hg hy,
      ← Hom.tens_comp_tens_assoc, h₁.w, hi.w_assoc,
      h₂.w_assoc,
      F.mulLaw.act (j.step j' ds dt) (i.step i' is it)
        (j.diff i hs' ht') (hf.mul hg) (mul_mem_sections hx hy)]

include C in
lemma splitLaw : F.SplitLaw F.split := by
  classical
  let p (s t r : Shape) := if j : s.Join t r then (C.iso j).hom else 0
  have e {s t r : Shape} (j : s.Join t r) : p s t r = (C.iso j).hom := dite_eq_left j
  refine F.split_spec ⟨p, {
    bij j := by
      rw [e j]
      exact (C.iso j).obj.bijective
    comm j := by
      rw [e j, e j.symm]
      exact Bundle.Hom.ext_fiber (C.comm j).w
    assoc i j k l := by
      rw [e i, e j, e k, e l]
      exact Bundle.Hom.ext_fiber (C.assoc i j k l).w
    act i j ds dt hx hy := by
      rw [e i, e j]
      exact Bundle.Hom.ext_fiber (C.nat i j ds dt hx hy).w.symm
    mul i j ds dt hf hg := by
      rw [e i, e j]
      exact (C.mul i j ds dt hf hg).w.symm
  }⟩

end Cover
end Bank
end OAI.NumberTheory.BSD.Mixed
