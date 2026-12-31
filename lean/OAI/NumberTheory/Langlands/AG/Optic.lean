module

public import OAI.NumberTheory.Langlands.AG.Dart
public import OAI.NumberTheory.Langlands.AG.QC.SecFactor
import OAI.NumberTheory.Langlands.AG.QC.DenseTest

/-!
# Routing equivariant payments through two-sided optics
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

open QC
variable {ι : Type} [Finite ι] {N : QC X}

/-- Two linear systems with the same base ideal. -/
structure Optic (c : (mast X ι).Sec) (s : N.Sec) where
  put : mast X ι ⟶ N
  get : N ⟶ mast X ι
  sends : c.map put = s
  reads : s.map get = c

namespace Optic
lemma exists_of (h : IsAffine X) (n : N.IsBundle)
    (c : (mast X ι).Sec) (s : N.Sec)
    (e : ∀ ⦃A⦄ (x : X A), c.eval x = 0 ↔ s.eval x = 0) :
    Nonempty (Optic c s) := by
  obtain ⟨j,ej⟩ := Sec.factor h mast_rank.isBundle n _ _ (fun _ x => (e x).mp)
  obtain ⟨r,er⟩ := Sec.factor h n mast_rank.isBundle _ _ (fun _ x => (e x).mpr)
  exact ⟨_,_,ej,er⟩

variable {c : (mast X ι).Sec} {s : N.Sec} (r : Optic c s)

lemma receipt : c.map (r.put ≫ r.get) = c :=
  (congrArg (·.map r.get) r.sends).trans r.reads

include r in
lemma zero (x : X A) : c.eval x = 0 ↔ s.eval x = 0 :=
  ⟨fun h => by rw [← r.sends]; exact (congrArg _ h).trans (Hom.app_zero ..),
   fun h => by rw [← r.reads]; exact (congrArg _ h).trans (Hom.app_zero ..)⟩


variable {p : ℕ} [Fact p.Prime] [ZeroCast k p]
    {G : GD X} {H : GD Y} {f : Y ⟶ X} {m : H.Map G f} {t : EStamp H}
    (d : Dart p m t c)

lemma roundtrip (h : Reduced Y) :
    d.issue r.put ≫ (pull f).map r.get = d.v := by
  apply hom_ext_dense h mast_rank.isBundle
  intro z
  obtain ⟨_,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect p z
  exact subset_closure ⟨_,y,_,rfl,d.lens _ _ r.receipt y⟩

lemma follow (h : Reduced Y) (y : Y A) (x : X A) (e : f.app y = x) (u) :
    r.get.app x (r.put.app x (d.v.app y u)) = d.v.app y u := by
  subst x; exact congrArg (·.app y u) (r.roundtrip d h)

variable {M : EQC G} {s : M.val.Sec}


lemma leg (r : Optic c s) (hr : Reduced H.arr) (n : M.val.IsBundle)
    (h : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y),
      M.act e (s.eval x) = s.eval y)
    {x x' : X A} {a} {y y' : Y A} {b} (e : G.Edge a x x') (z : H.Edge b y y')
    (q : m.arr.app b = a) (u) :
    r.put.app x' (d.v.app y' (t.beam.act z u)) = M.act e (r.put.app x (d.v.app y u)) := by
  subst a
  have he := z.push m
  obtain rfl : f.app y = x := he.1.symm.trans e.1
  obtain rfl : f.app y' = x' := he.2.symm.trans e.2
  exact (d.beacon r.put hr n (by rw [r.sends];exact h)).app_act z u

end OAI.NumberTheory.Langlands.AG.Optic

