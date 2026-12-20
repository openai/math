module
public import OAI.NumberTheory.BSD.C09.Chart.SubquotSq
public import OAI.NumberTheory.BSD.Cat.Ultra.Corr

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link

open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D} [P.Exact]
variable {X Y Z X₂ Y₂ : ∀ i, (C i).Obj} {x y z x₂ y₂ : D.Obj}
variable {l : P.Link X x} {m : P.Link Y y} {n : P.Link Z z}

theorem relCorr.cover {R : ∀ i, Corr (X i) (Y i)} {r : Corr x y}
    (h : l.relCorr m R r) (hc : ∀ i, (R i).Cover) : r.Cover :=
  (h.rev.trans h).congr_eq m.rel_diag hc

section
variable (l m)

def subquot (Q : ∀ i, (X i).Subquot (Y i)) : x.Subquot y :=
  ⟨l.corr m (fun i => (Q i).r), (l.rel_corr m _).cover (fun i => (Q i).cover)⟩

def relSubquot (Q : ∀ i, (X i).Subquot (Y i)) (q : x.Subquot y) : Prop :=
  l.subquot m Q = q

theorem rel_subquot (Q) : l.relSubquot m Q (l.subquot m Q) := rfl

end

variable {l₂ : P.Link X₂ x₂} {m₂ : P.Link Y₂ y₂}
variable {Q : ∀ i, (X i).Subquot (Y i)} {q : x.Subquot y}

theorem relSubquot_iff :
    l.relSubquot m Q q ↔ l.relCorr m (fun i => (Q i).r) q.r :=
  ⟨fun h => congrArg Subquot.r h, fun h => Subquot.extR h⟩

namespace relSubquot

variable (h : l.relSubquot m Q q)
include h

theorem eq : l.subquot m Q = q := h

theorem unique {r} (k : l.relSubquot m Q r) : q = r := h.eq.symm.trans k.eq

theorem congr {R} (e : ∀ i, Q i = R i) : l.relSubquot m R q :=
  (funext e) ▸ h

theorem congr_eq {R r} (k : l.relSubquot m R r) (e : ∀ i, Q i = R i) : q = r :=
  (h.congr e).unique k

@[xfer]
theorem r : l.relCorr m (fun i => (Q i).r) q.r :=
  relSubquot_iff.mp h

@[xfer]
def span : P.Link (fun i => (Q i).span) q.span :=
  (l.prod m).sub h.r.cut

@[xfer]
theorem incl : h.span.relHom l (fun i => (Q i).incl) q.incl :=
  (l.rel_fst m).comp ((l.prod m).rel_incl h.r.cut)

@[xfer]
theorem proj : h.span.relHom m (fun i => (Q i).proj) q.proj :=
  (l.rel_snd m).comp ((l.prod m).rel_incl h.r.cut)

@[xfer]
theorem pull {U u} (hu : m.relCut U u) :
    l.relCut (fun i => (Q i).pull (U i)) (q.pull u) :=
  h.incl.map (h.proj.comap hu)

@[xfer]
theorem part {U u} (hu : l.relCut U u) :
    m.relCut (fun i => (Q i).part (U i)) (q.part u) :=
  h.proj.map (h.incl.comap hu)

@[xfer]
theorem trans {R r} (k : m.relSubquot n R r) :
    l.relSubquot n (fun i => (Q i).trans (R i)) (q.trans r) :=
  relSubquot_iff.mpr (h.r.trans k.r)

end relSubquot

@[xfer]
theorem rel_subquot_refl (l : P.Link X x) :
    l.relSubquot l (fun i => .refl (X i)) (.refl x) :=
  relSubquot_iff.mpr l.rel_diag

@[xfer]
theorem relHom.epi {f g} (h : l.relHom m f g) (hf : ∀ i, Function.Surjective (f i)) :
    l.relSubquot m (fun i => .epi (f i) (hf i)) (.epi g (h.surjective hf)) :=
  relSubquot_iff.mpr h.corr

@[xfer]
theorem relHom.mono {f g} (h : l.relHom m f g) (hf : ∀ i, Function.Injective (f i)) :
    m.relSubquot l (fun i => .mono (f i) (hf i)) (.mono g (h.injective hf)) :=
  relSubquot_iff.mpr h.corr.rev

@[xfer]
theorem relIso.subquot {f g} (h : l.relIso m f g) :
    l.relSubquot m (fun i => .iso (f i)) (.iso g) :=
  h.hom.epi fun i => (f i).surjective

@[xfer]
theorem relHom.ofSpan {f g f' g'}
    (h : n.relHom l f f') (k : n.relHom m g g')
    (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Surjective (g i)) :
    l.relSubquot m (fun i => .ofSpan (f i) (g i) (hf i) (hg i))
      (.ofSpan f' g' (h.injective hf) (k.surjective hg)) :=
  (h.mono hf).trans (k.epi hg)

@[xfer]
theorem relSubquot.prod (h : l.relSubquot m Q q) {R r} (k : l₂.relSubquot m₂ R r) :
    (l.prod l₂).relSubquot (m.prod m₂)
      (fun i => (Q i).prod (R i)) (q.prod r) :=
  (h.incl.prodMap k.incl).ofSpan (h.proj.prodMap k.proj) _ _

@[xfer]
theorem relCut.interval_corr {U V u v} (h : l.relCut U u) (k : l.relCut V v) :
    l.relCorr (l.interval h k)
      (fun i => .interval (U i) (V i)) (.interval u v) :=
  (l.rel_incl k).corr.rev.trans (l.rel_cls h k).corr

@[xfer]
theorem relCut.interval_subquot {U V u v} (h : l.relCut U u) (k : l.relCut V v) :
    l.relSubquot (l.interval h k)
      (fun i => .interval (U i) (V i)) (.interval u v) :=
  relSubquot_iff.mpr (h.interval_corr k)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
