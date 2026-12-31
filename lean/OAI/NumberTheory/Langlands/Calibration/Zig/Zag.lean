module

public import OAI.NumberTheory.Langlands.Calibration.Zig
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Practicing the zigzag after a move

To transport a relation, first take a span presenting it. Thus witnesses
are available also after an exact functor.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open scoped Ac
open LatticeModifications.Lifting

namespace Zig

variable {C : TriCat.{0}} {D : Ac.{0}} [Abel D]
variable (z : Zig C D) {X Y Z : C.ac} {g : Mor X Y} {h : Mor Y Z}

private lemma applied (t : C.tri g.untri h.untri) {P : D}
    {x : Mor P (z.K Z)} {y : Mor P (z.Q X)}
    (r : ∀ p, z.Rel g h (x p) (y p)) {R : AF D D} (e : R.Exact) (p : El (R P)) :
    ∃ a b, R.map (z.t.app Y) a = R.map (z.G.map g) b ∧
      R.map (z.F.map h) a = R.map (z.i.app Z) (R.map x p) ∧
      R.map (z.p.app X) b = R.map y p := by
  obtain ⟨_,a,b,l,k,t,i,k',span⟩ := z.span t
  have le : (bip.lift x y).range ≤ (bip.lift l k).range := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨u,h,j⟩ := (span ..).mp (r v)
    exact ⟨u, by rw [bip.lift_apply, bip.lift_apply, h, j]⟩
  have q := R.sub_mono le
  rw [e.sub_range, e.sub_range] at q
  obtain ⟨u,m⟩ := q (show _ ∈ _ from ⟨p,rfl⟩)

  have h := congrArg (fun v => R.map bip.fst v) m
  have j := congrArg (fun v => R.map bip.snd v) m
  simp only [← Mor.seq_apply, ← R.map_seq, bip.lift_fst, bip.lift_snd] at h j
  refine ⟨R.map a u, R.map b u, ?_, ?_, ?_⟩
  · rw [← Mor.seq_apply, ← R.map_seq, t, R.map_seq, Mor.seq_apply]
  · rw [← h, ← Mor.seq_apply, ← R.map_seq, i, R.map_seq, Mor.seq_apply]
  · rw [← j, ← Mor.seq_apply, ← R.map_seq, k']

variable {A : Ac.{0}} [Tensor A] {S : ActionA C.ac A} {T : ActionA D A}

def Moves {F G : AF C.ac D} (l : S.Move T F) (r : S.Move T G) (u : AT F G) : Prop :=
  ∀ (X : C.ac) (a : A),
    T.map (u.app X) (aid a) ≫ₐ (r.app X a).hom =
      (l.app X a).hom ≫ₐ u.app ((S.right a) X)

private lemma over {F G : AF C.ac D}
    {l : S.Move T F} {r : S.Move T G} {u : AT F G}
    (m : Moves l r u) (X : C.ac) (a : A) (x) :
    u.app ((S.right a) X) ((l.app X a).hom x) =
      (r.app X a).hom ((T.right a).map (u.app X) x) := by
  rw [← Mor.seq_apply, ← m, Mor.seq_apply]
  rfl

private lemma across {F : AF C.ac D} (l : S.Move T F) (g : Mor X Y) (a : A) (x) :
    F.map ((S.right a).map g) ((l.app X a).hom x) =
      (l.app Y a).hom ((T.right a).map (F.map g) x) := by
  rw [← Mor.seq_apply, ← Mor.seq_apply]
  exact congrArg (·.act x) (l.natural g (aid a)).symm

variable (f : S.Move T z.F) (m : S.Move T z.G) (k : S.Move T z.K) (q : S.Move T z.Q)
  (tf : Moves f m z.t) (ik : Moves k f z.i) (pq : Moves m q z.p)
  (exact : ∀ a, (T.right a).Exact)

include tf ik pq exact

private lemma act_rel (a : A) (t : C.tri g.untri h.untri) {P : D}
    {x : Mor P (z.K Z)} {y : Mor P (z.Q X)}
    (r : ∀ p, z.Rel g h (x p) (y p)) (p : El (T P a)) :
    z.Rel ((S.right a).map g) ((S.right a).map h)
      ((k.app Z a).hom ((T.right a).map x p)) ((q.app X a).hom ((T.right a).map y p)) := by
  obtain ⟨l,b,r,i,u⟩ := z.applied t r (exact a) p
  refine ⟨(f.app Y a).hom l, (m.app X a).hom b, ?_, ?_, ?_⟩
  · rw [over tf, across, r]
  · rw [across, over ik, i]
  · rw [over pq, u]

omit tf ik pq exact in
private lemma rel_last {x y} (r : z.Rel g h x y) {V} (w : Mor Z V) :
    z.Rel g (h ≫ₐ w) (z.K.map w x) y := by
  simpa using z.rel_map r (aid _) (aid _) w (g' := g) (h' := h ≫ₐ w)
    (by simp) (by simp)

theorem respects (s : ActionShift S) (j : S.Move T (s.shift.seq z.K))
    (comp : ∀ X a, (j.app X a).hom =
      (k.app (s.shift X) a).hom ≫ₐ z.K.map (s.move.app X a).hom) :
    (z.diff s.toTriShift).Respects S T j q := by
  intro a W X f' P x y r
  obtain ⟨Y,g,h,t⟩ := exists_full s.toTriShift f'
  rw [Cell.spec_iff] at r ⊢
  intro p
  have pre := z.act_rel f m k q tf ik pq exact a (s.tri (s.rot t))
    (fun u => (z.diff_rel _ t _ _).mp (r u)) p
  refine (z.diff_rel _ (s.map_full a t) _ _).mpr ?_
  rw [Mor.seq_apply, Mor.seq_apply, comp, Mor.seq_apply]
  exact z.rel_last pre (s.move.app W a).hom

end Zig
end OAI.NumberTheory.Langlands.Calibration
