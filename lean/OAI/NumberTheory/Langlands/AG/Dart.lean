module

public import OAI.NumberTheory.Langlands.AG.SpaceRed

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.QC.DenseTest

public import OAI.NumberTheory.Langlands.AG.Shadow
public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-!
# Refracting through a package of cutting coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {G : GD X} {H : GD Y} {f : Y ⟶ X} {ι : Type} [Finite ι]
open QC


abbrev mast (X : Space k) (ι : Type) [Finite ι] :=
  qsum (fun _ : ι => unit X)

structure Dart (m : H.Map G f) (s : EStamp H) (c : (mast X ι).Sec) where
  v : s.beam.val ⟶ mast Y ι
  paid : ∀ ⦃A⦄ (y : Y A), v.app y (s.ticket.eval y) = c.eval (f.app y)
  src : IsOpenMap (ptMap H.src)
  edges : ∀ ⦃A⦄ (y : Y A) a, G.src.app a = f.app y →
    ∃ b, H.src.app b = y ∧ m.arr.app b = a
  sample : ∀ {K : Type} [Field K] [Algebra k K] [PerfectRing K p]
    (x : X (CommAlgCat.of k K)), c.eval x = 0 → ∀ w : ι → K,
      ∃ y u, f.app y = x ∧ point y ⊥ ∈ s.afterglow ∧ v.app y u = w
  shift : ∀ ⦃A⦄ {x y z t : Y A} {a b} (e : H.Edge a x y) (e' : H.Edge b z t),
    m.arr.app a = m.arr.app b → ∀ u w, v.app x u = v.app z w →
      v.app y (s.beam.act e u) = v.app t (s.beam.act e' w)


omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
lemma mast_rank : (mast X ι).HasRank (Nat.card ι) := by
  classical
  let := Fintype.ofFinite ι
  exact fun A _ => HasRank.of_basis (Pi.basisFun A ι)

namespace Dart

variable {p} {m : H.Map G f} {s : EStamp H} {c : (mast X ι).Sec}
  (d : Dart p m s c)
  {K : Type} [Field K] [Algebra k K] [PerfectRing K p]

lemma flash (y : Y (CommAlgCat.of k K)) (u) :
    ∃ z w, f.app z = f.app y ∧ point z ⊥ ∈ s.afterglow ∧ d.v.app z w = d.v.app y u := by
  by_cases hz : c.eval (f.app y) = 0
  · exact d.sample _ hz _
  refine ⟨y,u,rfl,?_,rfl⟩
  rw [s.afterglow_eq]
  refine subset_closure ((s.ticket.nonvanishing_field y).mpr ?_)
  intro he
  exact hz (by rw [← d.paid,he]; exact Hom.app_zero _ _)

variable {N : QC X}
abbrev issue (j : mast X ι ⟶ N) : s.beam.val ⟶ (pull f).obj N :=
  d.v ≫ (pull f).map j

omit [Fact p.Prime] in
lemma issue_paid (j : mast X ι ⟶ N) (y : Y A) :
    (d.issue j).app y (s.ticket.eval y) = j.app _ (c.eval (f.app y)) :=
  congrArg _ (d.paid y)


lemma issue_congr (j r : mast X ι ⟶ N) (n : N.IsBundle)
    (h : c.map j = c.map r) (y : Y (CommAlgCat.of k K)) (u) :
    j.app (f.app y) (d.v.app y u) = r.app (f.app y) (d.v.app y u) := by
  obtain ⟨z,w,e,hz,hv⟩ := d.flash y u
  have hz := s.ticket_eq (n.pull f) (d.issue j) (d.issue r)
    (fun _ t => by rw [d.issue_paid,d.issue_paid]; exact congrArg (·.eval (f.app t)) h) z hz w
  change j.app (f.app z) (d.v.app z w) = r.app _ _ at hz
  rwa [hv,e] at hz

lemma lens (j : mast X ι ⟶ N) (r : N ⟶ mast X ι)
    (h : c.map (j ≫ r) = c)
    (y : Y (CommAlgCat.of k K)) (u) :
    r.app _ ((d.issue j).app y u) = d.v.app y u :=
  d.issue_congr _ (𝟙 _) mast_rank.isBundle h y u

include d in
lemma focus (j : mast X ι ⟶ N) (r : N ⟶ mast X ι) (h : c.map (j ≫ r) = c)
    (x : X (CommAlgCat.of k K)) (hx : c.eval x = 0) (w) :
    r.app x (j.app x w) = w := by
  obtain ⟨y,u,rfl,-,rfl⟩ := d.sample _ hx w
  exact d.lens _ _ h _ _


variable {E : EQC G} (n : E.val.IsBundle)
  (j : mast X ι ⟶ E.val)
  (h : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y),
    E.act e ((c.map j).eval x) = (c.map j).eval y)

private lemma same_arrow {a b} {x y x' y' : X A}
    (e : G.Edge a x y) (e' : G.Edge b x' y') (he : a = b) (v w) :
    E.act e (j.app x v) = j.app y w → E.act e' (j.app x' v) = j.app y' w := by
  subst b
  rcases e with ⟨rfl,rfl⟩
  rcases e' with ⟨rfl,rfl⟩
  exact id

include h n

lemma issue_act {x y : Y (CommAlgCat.of k K)} {a} (e : H.Edge a x y) (u) :
    E.act (e.push m) ((d.issue j).app x u) =
      (d.issue j).app y (s.beam.act e u) := by
  obtain ⟨z,w,fz,hz,hv⟩ := d.flash x u
  obtain ⟨b,ex,eb⟩ := d.edges z _ ((e.push m).1.trans fz.symm)
  let e' : H.Edge b z _ := ⟨ex,rfl⟩
  refine same_arrow j (e'.push m) (e.push m) eb _ _ ?_
  rw [← d.shift e' e eb w u hv,← hv]
  exact (s.ticket_balance (N := (EQC.pull m).obj E) d.src (n.pull f) (d.issue j)
    (fun _ _ _ _ e => by erw [d.issue_paid,d.issue_paid]; exact (h (e.push m)).symm)
    e' hz w).symm



def beacon (hr : Reduced H.arr) (n : E.val.IsBundle)
    (h : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y),
      E.act e ((c.map j).eval x) = (c.map j).eval y) :
    s.beam ⟶ (EQC.pull m).obj E where
  hom := d.issue j
  app_act := by
    have eq : gildStep s.beam ≫ (pull H.tgt).map (d.issue j) =
        (pull H.src).map (d.issue j) ≫ gildStep ((EQC.pull m).obj E) := by
      apply hom_ext_dense hr ((n.pull f).pull H.tgt)
      refine fun x => subset_closure ?_
      obtain ⟨_,_,_,_,_,_,a,rfl⟩ := pointAlgPerfect p x
      exact ⟨_,a,_,rfl,fun v => (d.issue_act n j h (a := a) ⟨rfl,rfl⟩ v).symm⟩
    rintro _ _ _ a ⟨rfl,rfl⟩ v
    exact congrArg (·.app a v) eq

end OAI.NumberTheory.Langlands.AG.Dart
