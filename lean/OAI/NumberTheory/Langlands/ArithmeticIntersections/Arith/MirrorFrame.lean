module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MirrorSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
public import OAI.NumberTheory.Langlands.MulFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
# Bridge correspondence from a sandwich square
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MirrorFrame

section

variable {A B C D : Ac} [Tensor A] [Tensor B] [Tensor C] [Tensor D]
  {F : TFun A D} {L : TFun A B} {G : TFun B C} {R : TFun C D}
  (z : TI F ((L.seq G).seq R))
  {X X' : A} {Y Y' : B} {W W' : C}
  (a : IsoA (L X) Y) (b : IsoA (G Y) W) (a' : IsoA (L X') Y') (b' : IsoA (G Y') W')

def outIso : IsoA (F X) (R W) :=
  (z.app X).trans (R.iso (L.seqFrame G.toAF a b))

private theorem frame {V : D} (d : IsoA (R W) V) :
    (outIso z a b).trans d =
      (z.app X).trans ((L.seq G).seqFrame R.toAF (L.seqFrame G.toAF a b) d) :=
  IsoA.ext (Mor.seq_assoc ..)

private theorem as_frame :
    outIso z a b = (z.app X).trans
      ((L.seq G).seqFrame R.toAF (L.seqFrame G.toAF a b) (.refl _)) :=
  (IsoA.trans_refl _).symm.trans (frame z a b _)

theorem out_mor (f : Mor X X') :
    F.atMor (outIso z a b) (outIso z a' b') f =
      R.map (G.atMor b b' (L.atMor a a' f)) := by
  rw [as_frame, as_frame]
  erw [((L.seq G).seq R).atMor_ai _ _ z.toAI f, AF.seq_atMor,
    AF.atMor_refl, AF.seq_atMor]

omit [Tensor D] in
private theorem inv_comp {V W Y : D} (e : IsoA V W) (f : IsoA W Y) (g : IsoA V Y)
    (h : e = g.trans f.symm) : e.trans f = g := by rw [h]; exact IsoA.ext (by simp)

theorem out_mul :
    (F.mulFrame (outIso z a b) (outIso z a' b')).trans (R.mul W W') =
      outIso z (L.mulFrame a a') (G.mulFrame b b') := by
  apply inv_comp
  rw [as_frame z a, as_frame z a', frame, ← STFun.mulFrame_refl,
    STFun.seqFrame_mulFrame]
  erw [(L.seq G).seqFrame_mulFrame R.toSTFun]
  exact (((L.seq G).seq R).mulFrame_sti _ _ z.toSTI).symm

theorem out_unit :
    outIso z L.unit.symm G.unit.symm = F.unit.symm.trans R.unit := by
  symm
  apply inv_comp
  rw [frame]
  exact (((L.seq G).seq R).unit_ti z).symm

end

section

variable {A B C D : Ac} [Tensor A] [Tensor B] [Tensor C] [Tensor D]
  {F : TFun A D} {L : TFun A B.op} {G : TFun B C} {R : TFun C.op D}
  (z : TI F ((L.seq G.op).seq R))
  {X X' : A} {Y Y' : B} {W W' : C}

theorem out_mor_rev (a : IsoA (L X) Y.op) (a' : IsoA (L X') Y'.op)
    (b : IsoA (G Y) W) (b' : IsoA (G Y') W') (f : Mor X X') :
    F.atMor (outIso z a b.symm.op) (outIso z a' b'.symm.op) f =
      R.map (G.atMor b' b (a'.hom.unop ≫ₐ (L.map f).unop ≫ₐ a.inv.unop)).op := by
  set g := a'.hom.unop ≫ₐ (L.map f).unop ≫ₐ a.inv.unop
  have e : L.atMor a a' f = g.op :=
    Mor.seq_assoc a'.hom.unop (L.map f).unop a.inv.unop
  have k : G.op.atMor b.symm.op b'.symm.op g.op = (G.atMor b' b g).op :=
    Mor.seq_assoc b'.inv (G.map g) b.hom
  exact (out_mor z _ _ _ _ _).trans
    (congrArg _ ((congrArg (G.op.atMor _ _) e).trans k))

end

variable {I : Type} {U : UFrame I} {R R' : I → Arith} {S S' : Arith}
  {p : Passage U R S} {q : Passage U R' S'}
  {r : ∀ i, Reversal (R' i) (R i)} {s : Reversal S S'}

-- Includes double op; fix definally equal categories
@[implicit_reducible]
def send (p : Passage U R S) (q : Passage U R' S')
    (r : ∀ i, Reversal (R' i) (R i)) :
    TFun (UISeq q.closed) (UISeq p.closed).op :=
  (MirrorSeq.bT r q.closed p.closed).op

abbrev Square (p : Passage U R S) (q : Passage U R' S')
    (r : ∀ i, Reversal (R' i) (R i)) (s : Reversal S S') :=
  TI q.bundleT (((send p q r).seq p.bundleT.op).seq s.mirrorB)

variable (z : Square p q r s) {A : ∀ i, (R i).Bundle} {B : S.Bundle}
  (b : Bridge p A B)
  (A' : ∀ i, (R' i).Bundle)
  (e : ∀ i, IsoA (A i).obj ((r i).bundle (A' i)).obj)

include b e in
theorem source_ui : UI U A' :=
  (ui_reverse_iff r).mp (b.ui.alongIso e)

def src (q : Passage U R' S') :
    IsoA (send p q r (UISeq.of q.closed (source_ui b A' e))) b.source.op :=
  (p.closed.sub.liftIso (Ac.piIso fun i => isoObj (e i))).op

def mate : Bridge q A' (s.bundle B) :=
  ⟨source_ui b A' e, S'.obj.iso (outIso z (src b A' e q) b.frame.symm.op)⟩

theorem unit : mate z p.unit (fun i => (R' i).unit) (fun i => (r i).unitBundle) =
    q.unit.via s.unitBundle := by
  have h := congrArg IsoA.hom (out_unit z)
  exact Bridge.ext h

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle}
  (c : Bridge p C D)
  (C' : ∀ i, (R' i).Bundle)
  (f : ∀ i, IsoA (C i).obj ((r i).bundle (C' i)).obj)

theorem tensor :
    ((mate z b A' e).tensor (mate z c C' f)).via (s.mulBundle B D) =
      mate z (b.tensor c) (fun i => (A' i).tensor (C' i)) (fun i =>
        ((e i).tensor (f i)).trans ((r i).mulBundle (A' i) (C' i))) := by
  have h := congrArg IsoA.hom
    (out_mul z (src b A' e q) b.frame.symm.op (src c C' f q) c.frame.symm.op)
  exact Bridge.ext h

theorem mor (u : ∀ i, Mor (A' i).obj (C' i).obj) :
    (mate z b A' e).mor (mate z c C' f) u =
      s.map D B (c.mor b fun i =>
        (f i).hom ≫ₐ (r i).map (A' i) (C' i) (u i) ≫ₐ (e i).inv) :=
  out_mor_rev z (src b A' e q) (src c C' f q) b.frame c.frame (UISeq.mor _ _ u)

def subject : Bridge p (fun i => (r i).bundle (A' i)) B :=
  let u := b.ui.alongIso e
  let f : IsoA b.source (UISeq.of p.closed u) :=
    p.closed.sub.liftIso (Ac.piIso fun i => isoObj (e i))
  ⟨u, (S.obj.iso (p.bundleT.iso f)).symm.trans b.iso⟩

theorem mate_iso :
    (mate z b A' e).iso.hom =
      S'.obj.map (z.app (mate z b A' e).source).hom ≫ₐ
        s.map B (p.lim (subject b A' e).ui) (subject b A' e).iso.inv :=
  rfl

private theorem subject_mor : b.mor (subject b A' e) (fun i => (e i).hom) = aid _ :=
  let v := subject b A' e
  let f : IsoA b.source v.source :=
    p.closed.sub.liftIso (Ac.piIso fun i => isoObj (e i))
  let g := S.obj.iso (p.bundleT.iso f)
  show b.iso.inv ≫ₐ g.hom ≫ₐ g.inv ≫ₐ b.iso.hom = aid _ from by simp

theorem subject_cut (X : ∀ i, ((r i).bundle (A' i)).Cut) (Y : B.Cut) :
    (subject b A' e).Cut X Y ↔
      b.Cut (fun i =>
        ((A i).map ((r i).bundle (A' i)) (e i).hom).pull (X i)) Y := by
  have h := b.GenMor_mor (subject b A' e) (fun i => (e i).hom)
  rw [subject_mor, Bundle.map_aid] at h
  constructor
  · intro hx
    have t := h.pull hx
    rwa [Mor.aid_pull] at t
  · intro hx
    have t := h.push hx
    rw [Mor.aid_push, show (fun i =>
      ((A i).map ((r i).bundle (A' i)) (e i).hom).push
        (((A i).map ((r i).bundle (A' i)) (e i).hom).pull (X i))) = X
      from funext fun i => ((A i).mapIso _ (e i)).hom_epic.push_pull (X i)] at t
    exact t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MirrorFrame
