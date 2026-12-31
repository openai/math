module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Mantle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.AcToCategory
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Changing presentation on a live Reader
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT _root_.CategoryTheory

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

lemma chooseClad (U : UFrame I) {p q p' q'} (f : MX M p q) (g : MX M p' q')
    (h : ∀ᶠ i in U.f, ∀ j, Clad (f.val i j) (g.val i j)) :
    ∃ (a : MX M p' p) (b : MX M q q'), ∃ a' b',
      (a.seq a').Same U (.id _ _) ∧ (MX.seq a' a).Same U (.id _ _) ∧
      (b.seq b').Same U (.id _ _) ∧ (MX.seq b' b).Same U (.id _ _) ∧
      (a.seq (f.seq b)).Same U g := by
  let H (i) := ∀ j, Clad (f.val i j) (g.val i j)
  have aux (i j) : ∃ a b a' b', H i → UnitPair a a' ∧ UnitPair b b' ∧
      Mat.seq a (g.val i j) = (f.val i j).seq b := by
    by_cases u : H i
    · obtain ⟨_,_,_,_,e⟩ := u j
      exact ⟨_,_,_,_,fun _ => e⟩
    · exact ⟨0,0,0,0,fun u' => (u u').elim⟩
  choose a b a' b' hab using aux
  refine ⟨a',b,a,b',?_,?_,?_,?_,?_⟩ <;>
    filter_upwards [h] with i hi j
  · exact (hab i j hi).1.2
  · exact (hab i j hi).1.1
  · exact (hab i j hi).2.1.1
  · exact (hab i j hi).2.1.2
  · change (a' i j).seq ((f.val i j).seq (b i j)) = g.val i j
    rw [← (hab i j hi).2.2, ← Mat.seq_assoc, (hab i j hi).1.2, Mat.id_seq]

public structure Clasp (e : Edict M D ι) (p q : Sheet M.N D) : Prop where
  left : Lit e.st e.head p
  right : Lit e.st e.head q
  year : ∀ᶠ i in e.st.U.f, p.tag.year i = q.tag.year i
  yaw : p.tag.yaw = q.tag.yaw

namespace Clasp

variable {e : Edict M D ι} {P : Passage M D} {r : Reader M D}
  (guard : e.guard = .any M) (z : e.head.eff 0)
  (v : P.Valid e) (read : P.Reads r e.st e.head)
  {p q : Sheet M.N D}

omit [AddCommGroup D] in
lemma symm (c : Clasp e p q) : Clasp e q p :=
  ⟨c.right,c.left,c.year.mono fun _ h => h.symm,c.yaw.symm⟩

include guard z v

lemma pass (c : Clasp e p q) (f : MX M p.box q.box) :
    P.pass false p q f := by
  apply v.growth _ _ f c.left c.right (c.year.mono fun _ h => h.le)
  · rw [Heading.relax,c.yaw,sub_self]; exact z
  · rw [guard]; exact Guard.ok_any f

include read

lemma split (c : Clasp e p q) {a : MX M p.box q.box} {b}
    (u : (a.seq b).Same e.st.U (.id _ _)) :
    (r.map p q a).cat ≫ (r.map q p b).cat = 𝟙 _ := by
  obtain ⟨s,h⟩ := read.seq c.left c.right c.left (c.pass guard z v a)
    (c.symm.pass guard z v b)
  exact h.symm.trans <| (read.same c.left c.left s u).2.trans (read.id _ c.left).2

lemma paired (c : Clasp e p q) {a : MX M p.box q.box} {b}
    (u : (a.seq b).Same e.st.U (.id _ _))
    (u' : (MX.seq b a).Same e.st.U (.id _ _)) :
    IsIso (r.map p q a).cat :=
  ⟨_,c.split guard z v read u,c.symm.split guard z v read u'⟩

public lemma iso {p' q'} (c : Clasp e p p') (d : Clasp e q q')
    {f : MX M p.box q.box} (pf : P.pass false p q f)
    (i : IsIso (r.map p q f).cat)
    {g : MX M p'.box q'.box}
    (h : ∀ᶠ s in e.st.U.f, ∀ j, Clad (f.val s j) (g.val s j)) :
    IsIso (r.map p' q' g).cat := by
  obtain ⟨a,b,_,_,u,U,w,W,H⟩ := chooseClad _ _ _ h
  have := c.symm.paired guard z v read u U
  have := d.paired guard z v read w W
  obtain ⟨t,t'⟩ := read.seq c.left d.left d.right pf (d.pass guard z v b)
  obtain ⟨k,k'⟩ := read.seq c.right c.left d.right (c.symm.pass guard z v a) t
  rw [← (read.same c.right d.right k H).2,k',t']
  change IsIso ((r.map p' p a).cat ≫ (r.map p q f).cat ≫ (r.map q q' b).cat)
  infer_instance

end Clasp
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
