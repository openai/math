module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Direction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Attach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TotalSingle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace P2.Folio

universe w

variable {T : Type*} [AddCommGroup T] [Preorder T]

structure Inserts (p : Cut T) (x y : Folio T) : Prop where
  same : y.d = x.d
  perm : y.ps.Perm (p :: x.ps)

abbrev lowered (x : Folio T) (d : T) : Folio T := ⟨x.ps, x.d - d⟩

lemma Inserts.lowered {x y : Folio T} {p : Cut T} (h : Inserts p x y) (d : T) :
    Inserts p (x.lowered d) (y.lowered d) :=
  ⟨congrArg (· - d) h.same, h.perm⟩

variable [IsOrderedAddMonoid T]

lemma lower_mono (d : T) : Monotone (fun x : Folio T => x.lowered d) := by
  intro x y h
  refine ⟨sub_le_sub_right h.1 d, fun p hp => ?_⟩
  obtain ⟨q,hq,k⟩ := h.2 p hp
  refine ⟨q,hq,?_⟩
  change x.d - d - p ≤ y.d - d - q
  rw [sub_right_comm _ d, sub_right_comm _ d]
  exact sub_le_sub_right k d

lemma lowered_le (x : Folio T) (p : Cut T) : x.lowered p ≤ x :=
  le_of_subset (sub_le_self _ p.2) (fun _ => id)

/-- Certificate for insertion reduction of the cellular slot diagram
(used also on a prism, peeling off the prism direction first). -/
inductive Reduction : {I : Type w} → [Preorder I] → [Finite I] →
    (c : Cell I) → (I → Folio T) → (k : Folio T) → Prop
| stop {I} [Preorder I] [Finite I] {c : Cell I} (y : I → Folio T) (s : I)
    (one : Subsingleton I) (deg : c.deg s = 0) :
    Reduction c y (y s)
| step {I J} [Preorder I] [Preorder J] [Finite I] [Finite J]
    {c : Cell I} {d : Cell J} {y : I → Folio T} {k}
    (u : c.Direction d) (p : Cut T)
    (edge : ∀ s, Inserts p (y (u.bottom s)) (y (u.top s)))
    (next : Reduction d (fun s => (y (u.bottom s)).lowered p) k) :
    Reduction c y k

section
omit [IsOrderedAddMonoid T]
variable {ι : Type w}

/-- Pure insertion cube (with freedom to reorder the cuts). -/
structure Insertions (J : Finset ι) (y : Subsets J → Folio T) (p : ι → Cut T) : Prop where
  edge : ∀ ⦃i s t⦄, AddsFr i s t → Inserts (p i) (y s) (y t)

abbrev base (J : Finset ι) : Subsets J := ⟨∅, Finset.empty_subset _⟩

namespace Insertions
variable [LinearOrder ι] {J : Finset ι}
  {y : Subsets J → Folio T} {p : ι → Cut T}

/-- Reducing an insertion cube. -/
lemma reduces (h : Insertions J y p) :
    Reduction (cubeFr J) y ((y (base J)).lowered (∑ i ∈ J, (p i).1)) := by
  induction J using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, lowered, sub_zero]
    refine .stop y (base _) ⟨fun s t => Subtype.ext ?_⟩ (by simp [base])
    rw [Finset.subset_empty.mp s.property, Finset.subset_empty.mp t.property]
  | @insert i J hi ih =>
    let u : CubeFr.Slice (insert i J) J i := ⟨hi,rfl⟩
    rw [Finset.sum_insert hi, lowered, sub_add_eq_sub_sub]
    refine .step u.direction (p i) (fun s => h.edge ?_) ?_
    · exact Adds.of_notMem (u.absent s)
    · let z (s) := (y (u.bottom s)).lowered (p i)
      refine ih (y := z) ⟨fun j s t e => ?_⟩
      exact (h.edge (show AddsFr j (u.bottom s) (u.bottom t) from e)).lowered _

/-- Prism version, with one more insertion. -/
lemma prism {I : Type w} [Preorder I] [Finite I] {c : Cell I} {z : I → Folio T}
    (u : c.Direction (cubeFr J)) (q : Cut T)
    (edge : ∀ s, Inserts q (z (u.bottom s)) (z (u.top s)))
    (h : Insertions J (fun s => z (u.bottom s)) p) :
    Reduction c z ((z (u.bottom (base J))).lowered (q.1 + ∑ i ∈ J, (p i).1)) := by
  refine .step u q edge ?_
  have h' : Insertions J (fun s => (z (u.bottom s)).lowered q) p :=
    ⟨fun _ _ _ e => (h.edge e).lowered _⟩
  rw [lowered, sub_add_eq_sub_sub]
  exact h'.reduces

end Insertions
end

variable {A C : Type*} [Category* C] [Abelian C]
variable (X : Sh A T C)

def pages : Folio T ⥤ Chart A ⥤ C where
  obj x := x.page X
  map f := (sends X f.le).fwd
  map_id _ := Sends.fwd_self _
  map_comp _ _ := (Sends.fwd_comp _ _).symm

lemma pages_step {x y : Folio T} (s : QSlot.Step X x.d x.ps y.d y.ps)
    (f : x ⟶ y) : (pages X).map f = s.hom :=
  (sends X f.le).fwd_eq _ (s.π_hom.trans ((QSlot.π X _).naturality _).symm)

private lemma Inserts.ses {x y : Folio T} {p : Cut T} (h : Inserts p x y)
    (reg : QSlot.Regular X y.ps) (f : x ⟶ y) :
    IsSES ((pages X).map (homOfLE (x.lowered_le p))) ((pages X).map f) := by
  rcases x with ⟨ps,d⟩
  rcases y with ⟨qs,d'⟩
  have : d' = d := h.same
  subst d'
  let x : Folio T := ⟨ps,d⟩
  let y : Folio T := ⟨qs,d⟩
  let l := x.lowered p
  have stripe : QSlot.Stripe l.d x.d l.ps x.ps y.ps :=
    .perm (.cut (p := p) (sub_add_cancel _ _)) (.refl _) (.refl _) h.perm.symm
  rw [pages_step X (x := l) (y := x) stripe.fst.step,
    pages_step X (x := x) (y := y) stripe.snd.step]
  exact stripe.ses reg

variable [LinearOrder A] [Finite A]
variable {I J : Type w} [Preorder I] [Preorder J] [Finite I] [Finite J]
variable {c : Cell I} {y : I → Folio T}

abbrev complexes := pages X ⋙ (cech A).cochainFunctor

private lemma one_step {d : Cell J} (m : Monotone y) (u : c.Direction d) (p : Cut T)
    (edge : ∀ s, Inserts p (y (u.bottom s)) (y (u.top s)))
    (reg : ∀ s, QSlot.Regular X (y s).ps)
    (m' : Monotone (fun s => (y (u.bottom s)).lowered p)) :
    QRel (c.total (m.functor ⋙ complexes X)) (d.total (m'.functor ⋙ complexes X)) := by
  let i : m'.functor ⟶ u.lo m.functor := {
    app s := homOfLE ((y (u.bottom s)).lowered_le p)
    naturality := fun _ _ _ => Subsingleton.elim .. }
  let i' : m'.functor ⋙ complexes X ⟶ u.lo (m.functor ⋙ complexes X) :=
    Functor.whiskerRight i _
  have ses : IsSES i' (u.transition (m.functor ⋙ complexes X)) :=
    .of_app fun s => ((edge s).ses X (reg _) (homOfLE (m (u.le s)))).map
      (cech A).cochainFunctor
  exact .symm (.step _ (u.quasiIso_totalKernelIncl ses))

lemma Reduction.total {k} (r : Reduction c y k) (m : Monotone y)
    (reg : ∀ s, QSlot.Regular X (y s).ps) :
    QRel (c.total (m.functor ⋙ complexes X)) ((cech A).cochain (k.page X)) := by
  induction r with
  | stop y s one deg => exact .iso (Cell.unitIso _ _ s deg)
  | step u p edge _ ih =>
    exact (one_step X m u p edge reg ((lower_mono p.val).comp (m.comp u.bottom.monotone))).trans
      (ih ((lower_mono p.val).comp (m.comp u.bottom.monotone)) (fun _ => reg _))

/-- The concentrated vertices can be replaced by their sections. -/
lemma Reduction.sections {k} (r : Reduction c y k) (m : Monotone y)
    (reg : ∀ s, QSlot.Regular X (y s).ps)
    (conc : ∀ s, Concentrated (QSlot X (y s).ps) (y s).d) :
    QRel (c.cochain (m.functor ⋙ values X)) ((cech A).cochain (k.page X)) := by
  refine QRel.trans (QRel.symm ?_) (r.total X m reg)
  let D := m.functor ⋙ complexes X
  have h (s) : InZero (D.obj s) := conc s
  let e : D ⋙ HomologicalComplex.homologyFunctor C _ 0 ≅ m.functor ⋙ values X :=
    Functor.isoWhiskerLeft (m.functor ⋙ pages X) (Cech.zeroNatIso A C)
  refine (c.qRel_total (.single D 0 (fun s => (h s).1) (fun s => (h s).2))).trans ?_
  exact .iso ((c.totalSingle₀ (D ⋙ HomologicalComplex.homologyFunctor C _ 0)) ≪≫
    c.cochainFunctor.mapIso e)

end P2.Folio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
