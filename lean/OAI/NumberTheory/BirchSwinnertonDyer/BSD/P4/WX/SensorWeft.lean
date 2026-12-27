module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftPure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SlotWeave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Runs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft.WeftAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PeelBox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Mirror.MirrorTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ScalarCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.One
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.ScalarOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitAccess

/-!
# Sensor verification for external comparisons

The test of a product point has a mirror equation: it is a product
of tests, after reordering word coordinates according to the weave.
This gives the coherence laws by those of the sensors. Finally
transfer everything through changes of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {V W : WX C}

variable (W)

/-- Handy shorthand, tested point in sense. -/
abbrev beam {x} (hx : W.Valid x) (t : W.Probe) (p : Pt (W.XG (.clear _) x)) :
    Pt (t.sense.X (x t.i)) :=
  ((W.scan hx).test t).pt p

lemma ext_beam {x} (hx : W.Valid x) {p q : Pt (W.XG (.clear _) x)}
    (deg : p.deg = q.deg) (test : ∀ t, W.beam hx t p = W.beam hx t q) :
    p = q :=
  (W.scan hx).ext_pt deg test

variable {W}

lemma Step.push_beam (s : V.Step W) (g : Glass C.R) {x z} (hx : V.Valid x) (e : s.word x = z)
    (p : Pt (V.XG (.clear _) x)) :
    (s.txnToG g hx e).pt ((V.pushX g x).pt p) =
      (W.pushX g z).pt ((s.txnToG (.clear _) hx e).pt p) :=
  s.pt_more (.clear _) g hx e p

lemma Step.runs_weft (s : V.Step W) (g : Glass C.R) {x z} (hx : V.Valid x) (e : s.word x = z) :
    Runs (s.pullG g) (s.txnToG g hx e).pt :=
  Runs.txn s.rays _

lemma Step.beam (s : V.Step W) {x} (hx : V.Valid x) (t : W.Probe)
    (p : Pt (V.XG (.clear _) x)) :
    W.beam (s.valid hx) t ((s.txnToG (.clear _) hx rfl).pt p) =
      ((s.probe t).sense.grow s.e (s.probe_sub t) _).pt (V.beam hx (s.probe t) p) :=
  (s.push_txn ..).pt _

namespace Limb.Weft

section
variable {A B D L M : W.Limb}
variable {a : W.α → Wrd A.I} {b : W.α → Wrd B.I} {d : W.α → Wrd D.I}
variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}
variable (w : Weft L M x y z)

lemma mirror (t : W.Probe) (p : Pt (L.wx.XG (.clear _) x)) (q : Pt (M.wx.XG (.clear _) y)) :
    t.sense.Mirror
      (((L.probe t).sense.stack _ _ (L.step.probe_sub t) (M.step.probe_sub t)
        (w.apart.probe_disjoint t) _ _).pt
          (L.wx.beam w.left (L.probe t) p) (M.wx.beam w.right (M.probe t) q))
      (W.beam w.final t ((w.stack (.clear _)).pt p q)) (w.w t.i).e := by
  rw [clear_pt]
  have e := W.station.weave_mirror w.valid_join w.final w.w t
    ((w.apart.chart w.left w.right rfl).pt p q)
  erw [(w.apart.stacks_chart w.left w.right w.valid_join rfl t).pt p q] at e
  exact e

private lemma thaw_clear (g : Glass C.R) :
    w.stack g = w.thaw (w.stack (.clear _)) g := by
  rw [stack_eq,stack_eq,stackImpl_clear]
  rfl

lemma push (g : Glass C.R) (p : Pt (L.wx.XG (.clear _) x)) (q : Pt (M.wx.XG (.clear _) y)) :
    (w.stack g).pt ((L.wx.pushX g _).pt p) ((M.wx.pushX g _).pt q) =
      (W.pushX g _).pt ((w.stack (.clear _)).pt p q) := by
  rw [thaw_clear, pt_thaw]

theorem moreImpl (g : Glass C.R) (k : g.Over)
    (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (w.stack (g.trans k)).pt ((L.wx.moreX g k x).pt p) ((M.wx.moreX g k y).pt q) =
      (W.moreX g k z).pt ((w.stack g).pt p q) := by
  rw [w.thaw_clear (g.trans k), w.thaw_clear g]
  exact w.thaw_more _ g k (fun U a => U.moreX_trans_pt (.clear _) a g k) _ _

theorem swapImpl (g : Glass C.R)
    (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (w.swap.stack g).pt q p = (w.stack g).pt p q := by
  rw [w.swap.thaw_clear g, w.thaw_clear g]
  refine w.thaw_swap _ _ ?_ _ _
  intro p q
  refine W.ext_beam w.final (joinMap_comm (L := M) (M := L) q.deg p.deg) (fun t => ?_)
  refine (w.swap.mirror t q p).unique ?_
  have a := (M.probe t).sense.stack_comm (M.step.probe_sub t)
    (L.step.probe_sub t) (w.swap.apart.probe_disjoint t)
    (M.wx.beam w.right (M.probe t) q) (L.wx.beam w.left (L.probe t) p)
  have b := a.trans (w.mirror t p q)
  exact b

section

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
private lemma agree {S : Sense R p I} {x y : Wrd I} {u : Pt (S.X x)}
    {v w : Pt (S.X y)} {e f : x.ι ≃ y.ι}
    (h : S.Mirror u v e) (k : S.Mirror u w f) (a : ∀ i, e i = f i) : v = w := by
  obtain rfl := Equiv.ext a
  exact h.unique k

end

theorem assocImpl
    (u : Under A L) (v : Under B L) (t : Under B M) (s : Under D M)
    (f : Weft u.limb v.limb a b x) (h : Weft L D x d z)
    (k : Weft t.limb s.limb b d y) (m : Weft A M a y z)
    (pair : ∀ i j l n, h.pair i (f.pair i (j,l),n) = m.pair i (j,k.pair i (l,n)))
    (g : Glass C.R)
    (p : Pt (A.wx.XG g a)) (q : Pt (B.wx.XG g b)) (r : Pt (D.wx.XG g d)) :
    (h.stack g).pt ((f.stack g).pt p q) r =
      (m.stack g).pt p ((k.stack g).pt q r) := by
  rw [h.thaw_clear g,f.thaw_clear g,m.thaw_clear g,k.thaw_clear g]
  refine thaw_assoc u v t s f h k m _ _ _ _ ?_ p q r
  intro i j l
  refine W.ext_beam h.final (joinMap_assoc u v t s i.deg j.deg l.deg) (fun n => ?_)
  let α := A.wx.beam m.left (A.probe n) i
  let β := B.wx.beam f.right (B.probe n) j
  let δ := D.wx.beam h.right (D.probe n) l
  have core := (A.probe n).sense.stack_assoc
    (u.limb.step.probe_sub (L.probe n)) (v.limb.step.probe_sub (L.probe n))
    (f.apart.probe_disjoint (L.probe n))
    (L.step.probe_sub n) (D.step.probe_sub n) (h.apart.probe_disjoint n)
    (t.limb.step.probe_sub (M.probe n)) (s.limb.step.probe_sub (M.probe n))
    (k.apart.probe_disjoint (M.probe n))
    (A.step.probe_sub n) (M.step.probe_sub n) (m.apart.probe_disjoint n)
    α β δ
  have left := (f.mirror (L.probe n) i j).stack (.refl δ)
    _ _ (L.step.probe_sub n) (D.step.probe_sub n) (h.apart.probe_disjoint n)
  have right := (Sense.Mirror.refl α).stack (k.mirror (M.probe n) j l)
    _ _ (A.step.probe_sub n) (M.step.probe_sub n) (m.apart.probe_disjoint n)
  have lhs := left.trans (h.mirror n ((f.stack (.clear _)).pt i j) l)
  have rhs := (core.trans right).trans (m.mirror n i ((k.stack (.clear _)).pt j l))
  refine agree lhs rhs ?_
  rintro ⟨⟨I,J⟩,K⟩
  exact pair n.i I J K

end

variable {s : V.Step W}
variable {L M : V.Limb} {L' M' : W.Limb}
variable {x : V.α → Wrd L.I} {y : V.α → Wrd M.I} {z : V.α → Wrd V.I}
variable {x' : W.α → Wrd L'.I} {y' : W.α → Wrd M'.I} {z' : W.α → Wrd W.I}

theorem stepClear
    (f : s.Link L L') (l : s.Link M M')
    (w : Weft L M x y z) (k : Weft L' M' x' y' z')
    (ex : f.step.word x = x') (ey : l.step.word y = y') (ez : s.word z = z')
    (pair : ∀ i a b a' b', HEq a a' → HEq b b' →
      HEq (w.pair (s.r i) (a,b)) (k.pair i (a',b')))
    (p : Pt (L.wx.XG (.clear _) x)) (q : Pt (M.wx.XG (.clear _) y)) :
    (s.txnToG (.clear _) w.final ez).pt ((w.stack (.clear _)).pt p q) =
      (k.stack (.clear _)).pt ((f.step.txnToG (.clear _) w.left ex).pt p) ((l.step.txnToG (.clear _) w.right ey).pt q) := by
  subst x' y' z'
  refine W.ext_beam k.final (f.joinMap l p.deg q.deg) (fun t => ?_)
  rw [Step.beam]
  have rhs := k.mirror t ((f.step.txnToG (.clear _) w.left rfl).pt p)
    ((l.step.txnToG (.clear _) w.right rfl).pt q)
  rw [Step.beam,Step.beam] at rhs
  let tv := s.probe t
  have lhs := (w.mirror tv p q).grow _ (s.probe_sub t)
  -- Pure stacks mirror.
  have a := L.step.probe_sub tv
  have b := M.step.probe_sub tv
  have c := L'.step.probe_sub t
  have d := M'.step.probe_sub t
  have e := f.step.probe_sub (L'.probe t)
  have i := l.step.probe_sub (M'.probe t)
  have o := s.probe_sub t
  have h := w.apart.probe_disjoint tv
  have h' := k.apart.probe_disjoint t
  have m := h'.mono_right i.subset
  let α := L.wx.beam w.left (L.probe tv) p
  let β := M.wx.beam w.right (M.probe tv) q
  let S := (L.probe tv).sense
  have first := S.grow_stack a b h α β o (a.trans o) (b.trans o)
  have second := S.stack_grow_left (a.trans o) (b.trans o) h α β c m e
  have third := (L'.probe t).sense.stack_grow_right c (b.trans o) m
    ((S.grow _ e _).pt α) β d h' i
  have op := ((first.trans second.symm).trans third.symm).trans rhs
  refine agree lhs op ?_
  rintro ⟨j,r⟩
  exact eq_of_heq (pair t.i j r j r .rfl .rfl)

theorem stepImpl
    (f : s.Link L L') (l : s.Link M M')
    (w : Weft L M x y z) (k : Weft L' M' x' y' z')
    (ex : f.step.word x = x') (ey : l.step.word y = y') (ez : s.word z = z')
    (pair : ∀ i a b a' b', HEq a a' → HEq b b' →
      HEq (w.pair (s.r i) (a,b)) (k.pair i (a',b')))
    (g : Glass C.R) (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (s.txnToG g w.final ez).pt ((w.stack g).pt p q) =
      (k.stack g).pt ((f.step.txnToG g w.left ex).pt p) ((l.step.txnToG g w.right ey).pt q) := by
  have out := s.runs_weft g w.final ez
  refine eq_pushX w.left k.final
    ((w.apart.runs_right (w.stack g) q).transAs out f.step_square)
    ((f.step.runs_weft g w.left ex).transStep (k.apart.runs_right (k.stack g) _)) ?_ p
  intro a
  refine eq_pushX w.right k.final
    ((w.apart.runs_left (w.stack g) _).transAs out l.step_square)
    ((l.step.runs_weft g w.right ey).transStep (k.apart.runs_left (k.stack g) _)) ?_ q
  intro b
  dsimp only
  rw [push,Step.push_beam,Step.push_beam,Step.push_beam,push,
    stepClear f l w k ex ey ez pair]

end Limb.Weft

variable (W)

private lemma beam_scalar (t : W.Probe) (p : Pt W.scalarMat) :
    W.beam (.one _ W.allows) t (W.ofScalar p) = t.scalarTest.pt p :=
  W.scan_scalar t p

private lemma scalar_unit_pushImpl (g : Glass C.R) :
    (W.pushX g _).pt (W.ofScalar W.scalarUnit) = W.unitPt g := by
  rw [UnitImpl.push, ← W.unitRep_eq]
  rfl

private lemma scalar_unitImpl :
    W.ofScalar W.scalarUnit = W.unitPt (.clear _) := by
  exact (W.moreX_id_pt (.clear _) _ _).symm.trans (W.scalar_unit_pushImpl _)

lemma test_unitImpl (t : W.Probe) :
    W.beam (.one _ W.allows) t (W.unitPt (.clear _)) = t.sense.unitPt := by
  rw [← scalar_unitImpl, beam_scalar]
  exact Plain.unit_test C.R t

lemma unit_moreImpl (g : Glass C.R) (k : g.Over) :
    (W.moreX g k _).pt (W.unitPt g) = W.unitPt (g.trans k) := by
  rw [← scalar_unit_pushImpl, ← scalar_unit_pushImpl]
  exact (W.moreX_trans_pt (.clear _) _ g k _).symm

private lemma unit_push (g : Glass C.R) :
    (W.pushX g _).pt (W.unitPt (.clear _)) = W.unitPt g :=
  W.unit_moreImpl (.clear _) g

variable {W}


lemma Step.unitImpl (s : V.Step W) (g : Glass C.R) :
    (s.txnToG g (.one _ V.allows) (show _ = fun _ => 1 from rfl)).pt (V.unitPt g) =
      W.unitPt g := by
  rw [← V.unit_push, Step.push_beam, ← W.unit_push]
  congr 1
  refine W.ext_beam (.one _ W.allows) s.tm_base (fun t => ?_)
  erw [s.beam (.one _ V.allows), test_unitImpl, test_unitImpl]
  exact (s.probe t).sense.grow_unit _

lemma Step.scalarImpl (s : V.Step W) (p : Pt V.scalarMat) :
    (s.txnToG (.clear _) (.one _ V.allows) (show _ = fun _ => 1 from rfl)).pt
      (V.ofScalar p) = W.ofScalar (s.scalarPt p) := by
  refine W.ext_beam (.one _ W.allows) ?_ (fun t => ?_)
  · exact LegTwist.inflate_plain W.ref s.e (Twist.reindexMap s.r s.linLe.lin p.deg)
  erw [s.beam (.one _ V.allows), beam_scalar, beam_scalar]
  have h := Plain.inflate_test C.R s.e (B := fun i => V.B (s.r i)) s.sub t
    ((Plain.reindex C.R V.B s.r s.linLe).pt p)
  rw [Plain.reindex_test] at h
  exact h.symm

variable {L M : W.Limb}

open LegTwist in
lemma Limb.Weft.scalarImpl
    (w : Limb.Weft L M (fun _ => 1) (fun _ => 1) (fun _ => 1))
    (p : Pt L.wx.scalarMat) (q : Pt M.wx.scalarMat) :
    (w.stack (.clear _)).pt (L.wx.ofScalar p) (M.wx.ofScalar q) =
      W.ofScalar (w.apart.scalarStack.pt p q) := by
  refine W.ext_beam w.final ?_ (fun t => ?_)
  · change (((plain p.deg).inflate W.ref L.e).boxplus W.ref
      ((plain q.deg).inflate W.ref M.e)) = _
    rw [inflate_plain,inflate_plain]
    apply LegTwist.ext
    · rfl
    · exact add_zero _
  rw [beam_scalar]
  refine Eq.trans ?_ (Plain.stack_test C.R L.e M.e L.sub M.sub w.apart t p q).symm
  have a := w.mirror t (L.wx.ofScalar p) (M.wx.ofScalar q)
  rw [beam_scalar, beam_scalar] at a
  have b := (L.probe t).sense.stack_square (L.step.probe_sub t) (M.step.probe_sub t)
    (w.apart.probe_disjoint t)
    ((L.probe t).scalarTest.pt p) ((M.probe t).scalarTest.pt q)
  exact Limb.Weft.agree a b (fun _ => rfl)

namespace Limb.Two

theorem unitImpl {x : W.α → Wrd L.I} {z : W.α → Wrd W.I}
    (t : Two L M x (fun _ => 1) z) (g : Glass C.R) (hx : L.wx.Valid x)
    (p : Pt (L.wx.XG g x)) :
    (t.stack g hx).pt p (M.wx.unitPt g) = (L.step.txnToG g hx t.word).pt p := by
  have he := t.word
  subst z
  refine eq_pushX hx (L.step.valid hx) (t.apart.runs_right (t.stack g hx) _)
    (L.step.runs_weft g hx rfl) ?_ p
  intro q
  dsimp only [Two.stack]
  rw [← unit_push, Weft.push, Step.push_beam]
  congr 1
  have d : L.joinMap M q.deg (.base W.ref) = L.step.tm q.deg :=
    congrArg (fun f : TMap _ _ => f q.deg) (L.joinMap_right_base M)
  refine W.ext_beam (L.step.valid hx) d (fun r => ?_)
  rw [Step.beam]
  have a := (t.weft hx).mirror r q (M.wx.unitPt (.clear _))
  rw [test_unitImpl] at a
  have b := (L.probe r).sense.stack_unit (L.step.probe_sub r) (M.step.probe_sub r)
    (t.apart.probe_disjoint r) (L.wx.beam hx (L.probe r) q)
  exact a.unique b

end Limb.Two
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
