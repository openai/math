module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport

/-!
# Shadow tailored to a reserved region

Refinement of Tide's exists_shadow, following its proof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector Filter
open scoped Ac
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b}

omit [Serre.Available] in
private lemma tailor (x : Lot K I) (i : I) (p : Pkt (x.M.N i) Grade)
    {r : (x.M.bench i).S.Region} (bank : (x.M.bench i).S.Bank r) :
    ∃ w : Pkt K Grade,
    ∃ f : Mat (x.M.R i) (x.M.bench i).A p (dressPkt x i w),
    ∃ g : Mat (x.M.R i) (x.M.bench i).A (dressPkt x i w) p,
      Covers x i → grades (dressPkt x i w) = grades p ∧
      f.seq g = Mat.id _ _ _ ∧ g.seq f = Mat.id _ _ _ ∧
      (x.M.bench i).s.Supports r (x.M.fire i f) := by
  by_cases h : Covers x i
  swap
  · exact ⟨.zero _ _,0,0,fun hh => (h hh).elim⟩
  choose a ha using fun j => h (p.term j).aux
  choose e he using fun j => (x.M.bench i).iso_bank bank (ha j).symm
  let w : Pkt K Grade := ⟨p.idx, fun j => ⟨(p.term j).g, a j⟩⟩
  refine ⟨w,Mat.rows (fun j => j) (fun j => Ent.ofEq _ _ rfl (e j).hom),
    Mat.rows (fun j => j) (fun j => Ent.ofEq _ _ rfl (e j).inv), fun _ => ⟨rfl,?_,?_,?_⟩⟩
  · erw [Mat.rows_seq_rows, Mat.id]
    apply congrArg
    funext j
    erw [Ent.ofEq_seq, IsoA.hom_inv]
    rfl
  · erw [Mat.rows_seq_rows, Mat.id]
    apply congrArg
    funext j
    erw [Ent.ofEq_seq, IsoA.inv_hom]
    rfl
  · apply Machine.supports_fire
    intro j k
    by_cases h : j = k
    · subst k
      erw [Mat.rows_same]
      -- as PIT.Straight ofEq_supports
      have aux {X Y : x.M.N i} {d d' : Grade}
          {g : Car (x.M.R i) (x.M.bench i).A d X Y}
          (h : (x.M.bench i).s.Supports r g.arr) (e : d = d') :
          (x.M.bench i).s.Supports r (g.regrade e).arr := by cases e; exact h
      exact aux ((he j).seq ((x.M.bench i).s.supports_passive _ _)) _
    · erw [Mat.rows_ne]
      · exact (x.M.bench i).s.supports_zero _ _ _
      · exact h


lemma tailored (u : P.Band) (covers : Spans x) (p : Batch x.M.N)
    (r : ∀ i, (x.M.bench i).S.Region)
    (bank : ∀ i, (x.M.bench i).S.Bank (r i)) :
    ∃ p', ∃ s : Shadow u p p', ∀ᶠ i in x.U.f, ∀ j,
      (x.M.bench i).s.Supports (r i) (s.go.fire i j) := by
  choose w f g h using fun i => tailor x i (p i) (bank i)
  exact ⟨_, {
    core := dress x w
    strip := printStrip u w
    ev := covers.mono fun i hi => (h i hi).1
    go := fun i _ => f i
    back := fun i _ => g i
    fst := covers.mono fun i hi _ => (h i hi).2.1
    snd := covers.mono fun i hi _ => (h i hi).2.2.1
  }, covers.mono fun i hi _ => (h i hi).2.2.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
