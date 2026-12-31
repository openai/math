module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Retract
public import OAI.NumberTheory.Langlands.ArithPort
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RetractNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Reflect port equalities of countable cut families
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open CategoryTheory.Langlands

open Arith Filter
open scoped Ac

variable {I : Type} {l : Filter I}

private theorem sendIso {C D : Ac} (F : EAF l C D) {X Y : C} (e : IsoA X Y) :
    ∀ᶠ i in l, (F.map e.hom i).IsIso := by
  filter_upwards [F.map_seq e.hom e.inv, F.map_seq e.inv e.hom, F.map_aid X, F.map_aid Y]
    with i h h' x y
  exact ⟨F.map e.inv i, by rw [← h, IsoA.hom_inv, x], by rw [← h', IsoA.inv_hom, y]⟩

section Cuts

variable {C D : Ac} [Abel C] [Abel D] {F : EAF l C D} {X Y : C}

private def cut (F : EAF l C D) (U : Sb X) (i : I) : Sb (F X i) :=
  (F.map U.incl i).range

private theorem sendEpic (h : F.Exact) {f : Mor X Y} (e : f.Epic) :
    ∀ᶠ i in l, (F.map f i).Epic :=
  (h ⟨f.ker.incl_monic, f.exact_ker, e⟩).mono fun _ s => s.epic

private theorem cut_range (h : F.Exact) (f : Mor X Y) :
    ∀ᶠ i in l, cut F f.range i = (F.map f i).range := by
  filter_upwards [sendEpic h f.factor_epic, F.map_seq f.factor f.range.incl] with i e s
  rw [cut, ← e.range_seq, ← s, Mor.factor_incl]

private theorem cut_push (h : F.Exact) (U : Sb X) (f : Mor X Y) :
    ∀ᶠ i in l, cut F (f.push U) i = (F.map f i).push (cut F U i) := by
  filter_upwards [cut_range h (U.incl ≫ₐ f), F.map_seq U.incl f] with i a b
  rw [Mor.range_seq, Sb.range_incl, b, Mor.range_seq] at a
  exact a

private theorem cut_tensor [Tensor C] [Tensor D] [TensorExact D]
    {G : ETFun l C D} (h : G.Exact) (U : Sb X) (Y : C) :
    ∀ᶠ i in l, cut G.toEAF ((tRight Y).sub U) i =
      (G.mul X Y i).push ((tRight (G Y i)).sub (cut G.toEAF U i)) := by
  filter_upwards [cut_range h ((tRight Y).map U.incl), G.iso_mul U.obj Y,
    G.mul_nat U.incl (aid Y), G.map_aid Y] with i a b s y
  refine a.trans (Eq.symm ?_)
  rw [cut, (tRight_exact _).sub_range, ← Mor.range_seq]
  rw [y] at s
  exact (congrArg Mor.range s).trans (b.epic.range_seq _)

end Cuts

variable {R S : Arith} (F : EMap l S R)

private def bridge (A : S.Bundle) (i : I) : Mor (R.η (F.c A.obj i)) (F.g A.gen i) :=
  F.fiber A.obj i ≫ₐ F.g.map A.iso.hom i

private def Receives (A : S.Bundle) (i : I) : Prop :=
  IsBundle (F.c A.obj i) ∧ (bridge F A i).IsIso

private theorem receives (A : S.Bundle) : ∀ᶠ i in l, Receives F A i := by
  filter_upwards [F.bundle A.obj, F.iso_fiber A.obj, sendIso F.g.toEAF A.iso]
    with i a b c using ⟨a, b.seq c⟩

variable {F} {A B : S.Bundle} {i : I}

@[implicit_reducible]
private def receive (h : Receives F A i) : R.Bundle :=
  ⟨F.c A.obj i, F.g A.gen i, h.2.iso, h.1⟩

variable (F) (A B)

private theorem receive_map (f : Mor A.obj B.obj) :
    ∀ᶠ i in l, ∀ (a : Receives F A i) (b : Receives F B i),
      (receive a).map (receive b) (F.c.map f i) = F.g.map (A.map B f) i := by
  filter_upwards [F.fiber_nat f, F.g.map_seq (S.η.map f) B.iso.hom,
    F.g.map_seq A.iso.hom (A.map B f)] with i h s t
  intro a b
  apply (Bundle.map_eq_iff _ _).mpr
  change _ ≫ₐ bridge F B i = bridge F A i ≫ₐ _
  rw [bridge, bridge, ← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_assoc,
    ← s, ← t, Bundle.iso_seq_map]

private theorem bridge_mul :
    ∀ᶠ i in l,
      (R.ηT.mul _ _).hom ≫ₐ R.η.map (F.c.mul A.obj B.obj i) ≫ₐ bridge F (A.tensor B) i =
      bridge F A i ⊗ₐ bridge F B i ≫ₐ F.g.mul _ _ i := by
  filter_upwards [F.fiber_mul A.obj B.obj,
    F.g.map_seq (S.ηT.mul A.obj B.obj).hom (A.tensor B).iso.hom,
    F.g.mul_nat A.iso.hom B.iso.hom] with i h s t
  unfold bridge
  erw [← Mor.seq_assoc (R.η.map _), ← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_assoc,
    ← s, Bundle.mul_iso_tensor, ← t, ← Mor.seq_assoc, tMap_seq_tMap]

private theorem receive_mul :
    ∀ᶠ i in l, ∀ (a : Receives F A i) (b : Receives F B i) (c : Receives F (A.tensor B) i),
      ((receive a).tensor (receive b)).map (receive c) (F.c.mul A.obj B.obj i) =
        F.g.mul A.gen B.gen i := by
  filter_upwards [bridge_mul F A B] with i h
  intro a b c
  apply (Bundle.map_eq_iff _ _).mpr
  apply (R.ηT.mul _ _).hom_epic.cancel.mp
  erw [← Mor.seq_assoc _ ((receive a).tensor (receive b)).iso.hom, Bundle.mul_iso_tensor]
  exact h

variable {A B}
variable [CountableInterFilter l]

private theorem receive_port (p : BPort A B) (U : ℕ → A.Cut) :
    ∀ᶠ i in l, ∀ (a : Receives F A i) (b : Receives F B i),
      ∃ q : BPort (receive a) (receive b),
        ∀ n, q.cut (cut F.g.toEAF (U n) i) = cut F.g.toEAF (p.cut (U n)) i := by
  obtain ⟨D,e,rfl⟩ := p.exists_bmk
  filter_upwards [
    receives F D,
    receives F (A.tensor D),
    F.c.iso_mul A.obj D.obj,
    sendIso F.c.toEAF e,
    receive_mul F A D,
    receive_map F (A.tensor D) B e.hom,
    eventually_countable_forall.mpr fun n =>
      cut_tensor (G := F.g) F.exactG (U n) D.gen,
    eventually_countable_forall.mpr fun n =>
      cut_push F.exactG ((tRight D.gen).sub (U n)) ((A.tensor D).map B e.hom)]
    with i d ad m j r s h k
  intro a b
  refine ⟨.bmk (receive d) ((m.seq j).iso), fun n => ?_⟩
  rw [Port.cut_bmk, Port.cut_bmk, Bundle.mapIso_hom, Bundle.mapIso_hom]
  erw [k n, h n, Mor.IsIso.iso_hom,
    Bundle.map_seq _ (receive ad), r a d ad, s ad b, Mor.seq_push]
  rfl

variable {m : Map R S} (t : ERet l m)

omit [CountableInterFilter l] in
private theorem back_map (A : R.Bundle) :
    ∀ᶠ i in l, ∀ a : Receives t.toEMap (m.bundle A) i,
      (receive a).map A (t.backC A.obj i) = t.backG A.gen i := by
  filter_upwards [
    t.back_fiber A.obj,
    t.g.map_seq (m.fiber.app A.obj).hom (m.g.map A.iso.hom),
    t.naturalG A.iso.hom]
    with i h s r
  intro a
  apply (Bundle.map_eq_iff _ _).mpr
  change _ = (_ ≫ₐ t.g.map ((m.fiber.app A.obj).hom ≫ₐ m.g.map A.iso.hom) i) ≫ₐ _
  erw [← h, s, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, r]
  rfl

omit [CountableInterFilter l] in
private theorem back_cut {X : R.G} (U : Sb X) :
    ∀ᶠ i in l, (t.backG X i).push (cut t.g.toEAF (m.g.sub U) i) = U := by
  filter_upwards [t.isoG U.obj, t.naturalG U.incl, cut_range t.exactG (m.g.map U.incl)]
    with i h r a
  rw [AF.sub, a, ← Mor.range_seq, r, h.epic.range_seq, Sb.range_incl]

private theorem back_port (A : R.Bundle) (U : ℕ → A.Cut) :
    ∀ᶠ i in l, ∀ a : Receives t.toEMap (m.bundle A) i,
      ∃ p : BPort A (receive a), ∀ n, p.cut (U n) = cut t.g.toEAF (m.g.sub (U n)) i := by
  filter_upwards [t.isoC A.obj, back_map t A, eventually_countable_forall.mpr fun n =>
    back_cut t (U n)] with i h hm r
  intro a
  let e : IsoA (receive a).obj A.obj := h.iso
  refine ⟨.ofIso (isoObj e.symm), fun n => ?_⟩
  rw [Port.cut_ofIso]
  let f := (receive a).mapIso A e
  change f.inv.push (U n) = _
  have k : f.hom.push (cut t.g.toEAF (m.g.sub (U n)) i) = U n := by
    have s : f.hom = t.backG A.gen i := hm a
    erw [s]
    exact r n
  refine (congrArg f.inv.push k.symm).trans ?_
  rw [← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

private theorem reflect_port {A : R.Bundle} (p : BPort (m.bundle A) B) (U : ℕ → A.Cut) :
    ∀ᶠ i in l, ∀ b : Receives t.toEMap B i,
      ∃ q : BPort A (receive b),
        ∀ n, q.cut (U n) = cut t.g.toEAF (p.cut (m.g.sub (U n))) i := by
  filter_upwards [
    receives t.toEMap (m.bundle A),
    back_port t A U,
    receive_port t.toEMap p fun n => m.g.sub (U n)]
    with i a h s
  intro b
  obtain ⟨u,hu⟩ := h a
  obtain ⟨q,hq⟩ := s a b
  refine ⟨u.trans q, fun n => ?_⟩
  rw [Port.cut_trans, hu, hq]

theorem reflect_matching_ports (r : m.HasRet)
    {A B : R.Bundle} {C : S.Bundle}
    (p : BPort (m.bundle A) C) (q : BPort (m.bundle B) C)
    (hc : C.Neutral) (U : ℕ → A.Cut) (V : ℕ → B.Cut)
    (h : ∀ n, p.cut (m.g.sub (U n)) = q.cut (m.g.sub (V n))) :
    ∃ (D : R.Bundle) (p' : BPort A D) (q' : BPort B D),
      D.Neutral ∧ D.rank = C.rank ∧ ∀ n, p'.cut (U n) = q'.cut (V n) := by
  obtain ⟨I,l,_,_,⟨t⟩⟩ := r
  obtain ⟨i,c,d,rk,s,u⟩ :=
    ((receives t.toEMap C).and ((t.neutral_c hc.obj).and
      ((t.rank C.gen).and ((reflect_port t p U).and (reflect_port t q V))))).exists
  obtain ⟨p',hp⟩ := s c
  obtain ⟨q',hq⟩ := u c
  refine ⟨receive c, p', q', Bundle.neutral_iff.mpr d, rk, fun n => ?_⟩
  rw [hp, hq, h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
