module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Matrix
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# PP operations

Matrix kernels and PP terms over a base set of axes. Operations:
meet and preimage for kernels; also join and image for terms. Freezing,
shifting, enlarging the base. Presentation of terms by kernels.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t r : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}
variable {l : Lane C} {c d q : Carrier C} {f g : Ev C.Arr}
variable {u v : Ev C.Cut}

open Arr
open scoped Typing

theorem Mat.kernel (hf : Mat W s c d f) :
    Kernel W s c (fun t F A => (f t F A).ker) :=
  ⟨_, _, hf, fun _ _ _ _ => rfl⟩

theorem Mat.term (hf : Mat W s c q f) (hg : Mat W s d q g) :
    Term W s c (fun t F A => (f t F A).comap (g t F A).im) :=
  ⟨_, _, _, _, hf, hg, fun _ _ _ _ => rfl⟩

theorem Kernel.le (hu : Kernel W s c u) (h : W.Test s t F A) :
    u t F A ≤ (c.X W t F A).full := by
  obtain ⟨_, _, hf, e⟩ := hu
  rw [e h]
  wt


namespace Kernel

theorem congr (hu : Kernel W s c u)
    (e : ∀ ⦃t F A⦄, W.Test s t F A → u t F A = v t F A) : Kernel W s c v := by
  obtain ⟨_, _, hf, a⟩ := hu
  exact ⟨_, _, hf, fun _ _ _ h => (e h).symm.trans (a h)⟩

theorem freeze (hu : Kernel W s c u) (h : W.Test s t F A) :
    Kernel W t (c.freeze F A) (u.freeze F A) := by
  obtain ⟨_, _, hf, a⟩ := hu
  exact ⟨_, _, hf.freeze h, fun _ _ _ k => a (h.trans k)⟩

theorem shift (hu : Kernel W s c u) (h : W.Valid s A) :
    Kernel W s (c.shift A) (u.shift A) := by
  simpa using hu.freeze (.base hu.valid.has h)

theorem mono (hu : Kernel W s c u) (h : W.Above s t) : Kernel W t c u := by
  simpa using hu.freeze (.zero h)

theorem clamp (hu : Kernel W s c u) : Kernel W s c (u ⊓ c.full W) :=
  hu.congr fun _ _ _ h => (inf_eq_left.mpr (hu.le h)).symm

end Kernel

namespace Term

theorem congr (hu : Term W s c u)
    (e : ∀ ⦃t F A⦄, W.Test s t F A → u t F A = v t F A) : Term W s c v := by
  obtain ⟨_, _, _, _, hf, hg, a⟩ := hu
  exact ⟨_, _, _, _, hf, hg, fun _ _ _ h => (e h).symm.trans (a h)⟩

theorem freeze (hu : Term W s c u) (h : W.Test s t F A) :
    Term W t (c.freeze F A) (u.freeze F A) := by
  obtain ⟨_, _, _, _, hf, hg, a⟩ := hu
  exact ⟨_, _, _, _, hf.freeze h, hg.freeze h, fun _ _ _ k => a (h.trans k)⟩

theorem shift (hu : Term W s c u) (h : W.Valid s A) :
    Term W s (c.shift A) (u.shift A) := by
  simpa using hu.freeze (.base hu.valid.has h)

theorem mono (hu : Term W s c u) (h : W.Above s t) : Term W t c u := by
  simpa using hu.freeze (.zero h)

theorem clamp (hu : Term W s c u) : Term W s c (u ⊓ c.full W) :=
  hu.congr fun _ _ _ h => (inf_eq_left.mpr (hu.le h)).symm

end Term


theorem Kernel.comap (hu : Kernel W s d u) (hf : Mat W s c d f) :
    Kernel W s c (fun t F A => (f t F A).comap (u t F A)) := by
  obtain ⟨_, _, hg, e⟩ := hu
  refine (hg.comp hf).kernel.congr ?_
  intro _ _ _ h
  rwₒ [ker_comp, e h]

theorem Term.comap (hu : Term W s d u) (hf : Mat W s c d f) :
    Term W s c (fun t F A => (f t F A).comap (u t F A)) := by
  obtain ⟨_, _, _, _, hg, hi, e⟩ := hu
  refine ((hg.comp hf).term hi).congr ?_
  intro _ _ _ h
  rwₒ [comap_comp, e h]

namespace Typing

@[scoped wt_fwd]
theorem kernel (hu : Kernel W s c u) {t F A} (h : W.Test s t F A) :
    u t F A ≤ (c.X W t F A).full := hu.le h

end Typing

private theorem mapKer {C : Sheet} {X Y Z : C.Ob} {f g : C.Arr}
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Z) :
    (Y.inl Z).comap (f.pair g).im = f.map g.ker := by
  ext y
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hy,e⟩
    obtain ⟨x,hx,e⟩ := mem_im.mp e
    have a := congrArg (fun z => Y.fst Z z) e
    have b := congrArg (fun z => Y.snd Z z) e
    rwₒ [hf.pair_apply hg, Ob.fst_zip, Ob.fst_inl_apply, Ob.id_apply, Ob.id_apply] at a
    rwₒ [hf.pair_apply hg, Ob.snd_zip, Ob.snd_inl_apply, Ob.id_apply] at b
    exact ⟨x, mem_ker.mpr ⟨by wt, b⟩, a⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hx,e⟩ := mem_ker.mp hx
    refine ⟨by wt, mem_im.mpr ⟨x, by wt, ?_⟩⟩
    simp [hf.pair_apply hg, e]


variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

namespace Kernel

theorem bot (hc : c.Valid W s) : Kernel W s c ⊥ :=
  (Mat.id hc).kernel.congr fun _ _ _ _ => by simp

theorem full (hc : c.Valid W s) : Kernel W s c (c.full W) :=
  (Mat.zero hc hc).kernel.congr fun _ _ _ _ => by simp [Carrier.full_apply]

theorem term (hu : Kernel W s c u) : Term W s c u := by
  obtain ⟨_, _, hf, e⟩ := hu
  refine (hf.term (.zero hf.src hf.tgt)).congr ?_
  intro _ _ _ h
  simp [e h]

theorem map (hu : Kernel W s c u) (hf : Mat W s c d f) :
    Term W s d (fun t F A => (f t F A).map (u t F A)) := by
  obtain ⟨_, _, hg, e⟩ := hu
  refine ((Mat.inl hf.tgt hg.tgt).term (hf.pair hg)).congr ?_
  intro _ _ _ h
  rw [mapKer (hf.on h) (hg.on h), e h]

theorem inf (hu : Kernel W s c u) (hv : Kernel W s c v) :
    Kernel W s c (u ⊓ v) := by
  obtain ⟨_, _, hf, a⟩ := hu
  obtain ⟨_, _, hg, b⟩ := hv
  refine (hf.pair hg).kernel.congr ?_
  intro t F A h
  change _ = u t F A ⊓ v t F A
  rwₒ [ker_pair, a h, b h]


theorem box (hu : Kernel W s c u) (hv : Kernel W s d v) :
    Kernel W s (c ⊞ d) (fun t F A =>
      (c.X W t F A).box (d.X W t F A) (u t F A) (v t F A)) := by
  obtain ⟨_, _, hf, a⟩ := hu
  obtain ⟨_, _, hg, b⟩ := hv
  refine (hf.plus hg).kernel.congr ?_
  intro _ _ _ h
  rw [ker_plus, (hf.on h).src, (hg.on h).src, a h, b h]

end Kernel

namespace Term

theorem bot (hc : c.Valid W s) : Term W s c ⊥ := (Kernel.bot hc).term

theorem full (hc : c.Valid W s) : Term W s c (c.full W) := (Kernel.full hc).term

/-- Every PP term is the projection of a matrix kernel. -/
theorem presentation (hu : Term W s c u) :
    ∃ d v, d.Valid W s ∧ Kernel W s (c ⊞ d) v ∧
      ∀ ⦃t F A⦄, W.Test s t F A →
        u t F A = ((c.X W t F A).fst (d.X W t F A)).map (v t F A) := by
  obtain ⟨_, _, _, _, hf, hg, e⟩ := hu
  refine ⟨_, _, hg.src, (hf.copair hg).kernel, ?_⟩
  intro _ _ _ h
  rwₒ [e h, comap_im_via_ker, (hf.on h).src, (hg.on h).src]


theorem map (hu : Term W s c u) (hf : Mat W s c d f) :
    Term W s d (fun t F A => (f t F A).map (u t F A)) := by
  obtain ⟨_, _, h, hv, e⟩ := hu.presentation
  refine (hv.map (hf.comp (.fst hf.src h))).congr ?_
  intro _ _ _ k
  rw [map_comp, e k]

theorem box (hu : Term W s c u) (hv : Term W s d v) :
    Term W s (c ⊞ d) (fun t F A =>
      (c.X W t F A).box (d.X W t F A) (u t F A) (v t F A)) := by
  obtain ⟨_, _, _, _, a, b, e⟩ := hu
  obtain ⟨_, _, _, _, a', b', e'⟩ := hv
  refine ((a.plus a').term (b.plus b')).congr ?_
  intro _ _ _ h
  rw [im_plus, (b.on h).tgt, (b'.on h).tgt, (a.on h).comap_plus_box (a'.on h),
    e h, e' h]

theorem inf (hu : Term W s c u) (hv : Term W s c v) : Term W s c (u ⊓ v) := by
  have i := Mat.id hu.valid
  refine ((hu.box hv).comap (i.pair i)).congr ?_
  intro t F A h
  change _ = u t F A ⊓ v t F A
  rwₒ [comap_pair_box, Ob.comap_id, Ob.comap_id,
    inf_of_le_left (hu.le h), inf_of_le_left (hv.le h)]

theorem sup (hu : Term W s c u) (hv : Term W s c v) : Term W s c (u ⊔ v) := by
  have i := Mat.id hu.valid
  refine ((hu.box hv).map (i.copair i)).congr ?_
  intro t F A h
  change _ = u t F A ⊔ v t F A
  rwₒ [map_copair_box, Ob.map_id, Ob.map_id,
    inf_of_le_left (hu.le h), inf_of_le_left (hv.le h)]

variable {ι : Type*} {w : ι → Ev C.Cut}

theorem finset_sup {a : Finset ι} (hc : c.Valid W s)
    (hw : ∀ i ∈ a, Term W s c (w i)) :
    Term W s c (a.sup w) :=
  Finset.sup_induction (bot hc) (fun _ h _ => sup h) hw

theorem sup_finset {a : Finset ι} (hc : c.Valid W s)
    (hw : ∀ i ∈ a, Term W s c (w i)) :
    Term W s c (fun t F A => a.sup (w · t F A)) :=
  (finset_sup hc hw).congr fun _ _ _ _ => by
    rw [Finset.sup_apply, Finset.sup_apply, Finset.sup_apply]

end Term

theorem Mat.ker (hf : Mat W s c d f) : Term W s c (fun t F A => (f t F A).ker) :=
  hf.kernel.term

theorem Mat.im (hf : Mat W s c d f) : Term W s d (fun t F A => (f t F A).im) := by
  refine ((Term.full hf.src).map hf).congr ?_
  intro _ _ _ h
  rw [Carrier.full_apply, ← (hf.on h).src]
  rfl


theorem Lane.Valid.term (hl : l.Valid W s) : Term W s l.single (l.full W) :=
  Term.full hl.single

/-! ## Terms are stable under all active arrows -/

namespace Term

theorem stable (hu : Term W s c u) (ht : W.Above s t) :
    (c.grid W t).Stable (W.fresh s t) (u t) := by
  obtain ⟨_, _, _, _, hf, hg, e⟩ := hu
  have d := W.fresh_closed s t
  exact ((hf.gridHom ht).comap d (hf.src.typed ht) (hg.gridHom ht).im).congr d
    (fun _ _ x y => (e ⟨ht,x,y⟩).symm)

theorem arrow (hu : Term W s c u) (he : W.TestEdge s t e) :
    ((c.grid W t).arrow e).map (u t e.srcF e.srcA) ≤ u t e.tgtF e.tgtA :=
  (hu.stable he.above).map he.edge

theorem wall (hu : Term W s c u) {p : Wall ℤ}
    (h : W.Test s t F A) (hp : W.Step t p) :
    ((c.grid W t).d F p A).map (u t F A) ≤ u t F (A + p.wt) :=
  hu.arrow (h.wall hp)

theorem mark (hu : Term W s c u) (h : W.Test s t F A)
    (hb : W.k.Allows t B) {z} (hz : z ∈ T.H B) :
    ((c.grid W t).mark F B A z).map (u t F A) ≤ u t F (A + B) :=
  hu.arrow (h.mark hb hz)

theorem res (hu : Term W s c u) (h : W.Test s t F A)
    (hg : W.IsFace (t \ s) G) (hr : G.Refines F) :
    ((c.grid W t).res F G A).map (u t F A) ≤ u t G A :=
  hu.arrow (h.res hg hr)

end Term

end OAI.NumberTheory.BSD.RADCOM.C05.Post
