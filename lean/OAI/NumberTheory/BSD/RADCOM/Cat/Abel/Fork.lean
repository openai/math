module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map

/-!
# Presentations over generators

A presentation is a slice with specified host over a generator.
Two presentations and any arrow between their quotient objects
refine into a fork: a third presentation for the source from which
the identity and that arrow are both induced by host maps on generators.
This is used to lift natural isomorphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

open Slice
variable {C D E : Sheet}

structure Presentation (j : C.Map D) extends Slice D where
  X : C.Ob
  dom : j.Dom X
  host_eq : host = j.ob X
  valid : toSlice.Valid

namespace Presentation

variable {j : C.Map D}

/-- Trivial presentation. -/
def gen {X} (d : j.Dom X) : Presentation j :=
  ⟨(j.ob X).whole, X, d, rfl, valid_whole _⟩

lemma exists_obj (j : C.Map D) [j.Spans] (A : D.Ob) :
    ∃ P : Presentation j, P.obj = A := by
  obtain ⟨X,d,U,i,p,hi,mi,hp,ep⟩ := j.presents A
  let s : D.Slice := {host := j.ob X, mid := U, obj := A, i := i, p := p}
  exact ⟨⟨s, X, d, rfl, hi, hp, mi, ep⟩, rfl⟩

/-- A map induced by a generator arrow. -/
def Induced (P Q : Presentation j) (f : D.Arr) : Prop :=
  ∃ a, (a :ₒ P.X ⟶ Q.X) ∧ Over P.toSlice Q.toSlice (j.arr a) f

private lemma slice_fork [D.Reg] {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : f :ₒ s.obj ⟶ t.obj) :
    ∃ u, Over u s (s.host.fst t.host) s.obj.id ∧ Over u t (s.host.snd t.host) f := by
  let i := s.obj.id.pair f
  have hi : i :ₒ s.obj ⟶ s.obj ⊞ t.obj := On.pair (on_self _) hf
  let g : D.Slice := { host := s.obj ⊞ t.obj, obj := s.obj, mid := s.obj, i := i, p := s.obj.id }
  have hg : g.Valid := ⟨hi, on_self _, (mono_id _).pair_left f, epi_id _⟩
  have fl := (hs.plus ht).flatten hg rfl
  refine ⟨_, fl.over hs.flatten_whole (hs.over_fst ht) ?_,
    fl.over ht.flatten_whole (hs.over_snd ht) ?_⟩
  · refine ⟨hg, valid_whole _, on_self _, on_self _, s.obj.id, on_self _, ?_, rfl⟩
    exact (fst_comp_pair (tgt_id _) hf.tgt).trans (id_comp (tgt_id _)).symm
  · refine ⟨hg, valid_whole _, on_self _, hf, f, hf, ?_, ?_⟩
    · exact (snd_comp_pair (tgt_id _) hf.tgt hf.src.symm).trans (id_comp hf.tgt).symm
    · exact (comp_id hf.src).trans (id_comp hf.tgt).symm

lemma on_inv {r : D.Arr} {A B} (h : r :ₒ A ⟶ B) : r.inv :ₒ B ⟶ A := by
  simp [h.src, h.tgt]

private lemma rehost {u : D.Slice} (hu : u.Valid)
    {X} (d : j.Dom X) {r} (hr : r :ₒ j.ob X ⟶ u.host) (ir : r.Iso) :
    ∃ P : Presentation j, P.X = X ∧ Over P.toSlice u r u.obj.id := by
  let v : D.Slice := {u with host := j.ob X, i := r.inv ⊚ u.i}
  have k := on_inv hr
  have hv : v.Valid := ⟨k.comp hu.i, hu.p,
    ir.inv.mono.comp hu.mono (hu.i.tgt.trans k.src.symm), hu.epi⟩
  refine ⟨⟨v,X,d,rfl,hv⟩, rfl, hv, hu, hr, on_self _, u.mid.id, on_self _, ?_, ?_⟩
  · change r ⊚ (r.inv ⊚ u.i) = u.i ⊚ _
    rw [← comp_assoc, ir.comp_inv, hr.tgt, id_comp hu.i.tgt, comp_id hu.i.src]
  · exact (id_comp hu.p.tgt).trans (comp_id hu.p.src).symm

lemma fork [D.Reg] {P Q : Presentation j} {f} (hf : f :ₒ P.obj ⟶ Q.obj) :
    ∃ R : Presentation j, R.obj = P.obj ∧ R.Induced P P.obj.id ∧ R.Induced Q f := by
  obtain ⟨u,h,k⟩ := slice_fork P.valid Q.valid hf
  rw [P.host_eq, Q.host_eq] at h k
  have e : j.ob P.X ⊞ j.ob Q.X = u.host := h.arr.src
  have hr : j.addator P.X Q.X :ₒ j.ob (P.X ⊞ Q.X) ⟶ u.host :=
    ⟨j.src_addator .., (j.tgt_addator ..).trans e⟩
  obtain ⟨R,eq,t⟩ := rehost h.src (j.dom_plus P.dom Q.dom) hr (j.iso_addator P.dom Q.dom)
  have h' := h.comp t
  have k' := k.comp t
  rw [j.fst_addator, comp_id h.obj.src] at h'
  rw [j.snd_addator, comp_id k.obj.src] at k'
  exact ⟨R, h'.obj.src.symm, ⟨_, ⟨eq.symm,rfl⟩, h'⟩, ⟨_, ⟨eq.symm,rfl⟩, k'⟩⟩

end Presentation

/-- A slice arrow lifting an isomorphism compatible with interval endpoints. -/
lemma over_iso {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : f :ₒ s.host ⟶ t.host) (i : f.Iso)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    ∃ g, Over s t f g ∧ g.Iso :=
  let h := Span.over ⟨hs,ht,hf,lo.le,hi.le⟩
  ⟨_, h, h.iso i.mono lo hi⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
