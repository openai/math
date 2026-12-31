module

public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import OAI.NumberTheory.Langlands.AG.EQC.Tent
public import OAI.NumberTheory.Langlands.AG.EStamp

/-! # Linearization of regular stamps -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X}

namespace QIdeal.Stamp

structure Air (s : Stamp X) (G : GD X) : Prop where
  charted : Charted X
  airy : G.Airy
  dense : Dense s.ideal.good
  invariant : G.KeepsIdeal s.ideal

variable [StampAPI] {s : Stamp X}

namespace Air
variable (h : s.Air G)
include h

lemma regular : s.Regular := s.regular h.charted.blowTest h.dense

lemma regular_tgt : (s.pull G.tgt).Regular := by
  obtain ⟨hc,ho⟩ := h.airy.arr h.charted
  apply Stamp.regular _ hc.blowTest
  rw [ideal_pull,← h.invariant,good_pull]
  exact h.dense.preimage ho

def tent : EQC.Tent G s.L.sheaf where
  iso := h.regular_tgt.iso (t := s.pull G.src) h.invariant

lemma act_e {A} {x y : X A} {a} (i : G.Edge a x y) (v) :
    (s.e.app y (h.tent.act i v) : A) = s.e.app x v := by
  rcases i with ⟨rfl,rfl⟩
  exact congrArg (fun r => QC.Hom.app r a v)
    (h.regular_tgt.iso_hom (t := s.pull G.src) h.invariant)

lemma cocycle : h.tent.Cocycle := by
  let P := pb G.src G.tgt
  let a := pb.snd G.src G.tgt
  let b := pb.fst G.src G.tgt
  let c := G.stackArr a b (pb.isPullback _ _).w.symm
  let x := a ≫ G.src
  let y := a ≫ G.tgt
  let z := b ≫ G.tgt
  have hz : (s.pull z).Regular := by
    obtain ⟨hc,ho⟩ := h.airy.arr h.charted
    obtain ⟨hc',ho'⟩ := h.airy.pb G.tgt hc
    apply Stamp.regular _ hc'.blowTest
    rw [ideal_pull, ← h.invariant.pull, (pb.isPullback G.src G.tgt).w,
      ← h.invariant.pull,good_pull,ptMap_comp']
    exact h.dense.preimage (ho.comp ho')
  let e {A} (p : P A) : G.Edge (a.app p) (x.app p) (y.app p) := ⟨rfl,rfl⟩
  let f {A} (p : P A) : G.Edge (b.app p) (y.app p) (z.app p) := ⟨p.2,rfl⟩
  let g {A} (p : P A) : G.Edge (c.app p) (x.app p) (z.app p) := (e p).comp (f p)
  have t : h.tent.move a x y (@e) ≫ h.tent.move b y z (@f) = h.tent.move c x z (@g) := by
    apply hz.hom_ext
    apply QC.hom_ext
    exact fun _ p v => (h.act_e (f p) _).trans ((h.act_e (e p) v).trans (h.act_e (g p) v).symm)
  rintro A _ _ _ a b ⟨rfl,rfl⟩ ⟨hab,rfl⟩ v
  let p : P A := ⟨(b,a),hab⟩
  change h.tent.act (f p) (h.tent.act (e p) v) = h.tent.act (g p) v
  exact congrArg (fun r => QC.Hom.app r p v) t

/-- Equivariant enhancement. -/
def linearize : EStamp G where
  L := ⟨h.tent.build h.cocycle, s.L.isLine⟩
  e := ⟨s.e,fun i v => h.act_e i v⟩

lemma stamp_linearize : h.linearize.stamp = s := rfl

end Air
end QIdeal.Stamp

end OAI.NumberTheory.Langlands.AG
