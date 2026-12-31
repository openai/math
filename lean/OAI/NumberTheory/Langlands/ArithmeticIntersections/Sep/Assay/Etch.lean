module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.PageOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Displays

/-!
# Fixed arrays as pages
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B}
  {p : B → ℕ+} {A D E A' D' : Row s.C}
  {R T C R' T' C' : Type}
  {r : ∀ K, R ≃ s.I A.obj K} {t : T ≃ s.Tape p A.grade}
  {X : Tri F R T C} {x : s.Page p A}

/-- Etching a fixed array on a page: the page at each scale is the
given array reindexed, with prescribed row and tape correspondences. -/
def Etch (r : ∀ K, R ≃ s.I A.obj K) (t : T ≃ s.Tape p A.grade)
    (X : Tri F R T C) (x : s.Page p A) : Prop :=
  ∀ K, ∃ c, X.Displays (x.tri K) (r K) t c

lemma exists_etch [NumberField F] [Fintype R] [Fintype T] [Fintype C]
    (r : ∀ K, R ≃ s.I A.obj K) (t : T ≃ s.Tape p A.grade)
    (h : X.Full) : ∃ x, Etch r t X x := by
  refine ⟨{
    code := .fin (fun _ => Fintype.card C)
    tri K := X.reindex (r K) t (Fintype.equivFin C)
    prepared := (Prepared.const h).reindex _ _ _
  }, fun _ => ⟨_, .reindex⟩⟩

namespace Etch

lemma sound [Fintype T] [Fintype C] (h : Etch r t X x) : X.Sound := by
  obtain ⟨_,k⟩ := h 1
  rw [k.symm.eq]
  exact (x.sound 1).reindex ..

lemma small [NumberField F] [Finite R] [Finite T] [Finite C]
    (h : Etch r t X x) : x.Small := by
  refine (MatBD.const (r := .slow) X.mat).mono fun K i j => ?_
  obtain ⟨c,k⟩ := h K
  right
  rw [k.eq]
  exact ⟨_,_,rfl⟩

lemma trans {Y : Tri F R' T' C'} {i b c}
    (k : Etch r t X x) (h : Y.Displays X i b c) :
    Etch (fun K => i.trans (r K)) (b.trans t) Y x := by
  intro K
  obtain ⟨_,k⟩ := k K
  exact ⟨_, h.trans k⟩

lemma base (r : ∀ K, R ≃ s.I A.obj K) (t : T ≃ s.Tape p A.grade) :
    Etch r t (.base ..) (.base ..) :=
  fun _ => ⟨_,Tri.Displays.base⟩

lemma shift (h : Etch r t X x) (d : ℝ) :
    Etch r t (X.shift d) (x.shift d) :=
  fun K => (h K).imp fun _ k => k.shift d

lemma cat {Y : Tri F R T C'} {y : s.Page p A}
    (h : Etch r t X x) (k : Etch r t Y y) :
    Etch r t (X.cat Y) (x.cat y) := by
  intro K
  obtain ⟨_,h⟩ := h K
  obtain ⟨_,k⟩ := k K
  exact ⟨_, h.cat k⟩

lemma pair (a : A.Same D) {Y : Tri F R' T C'} {r'} {y : s.Page p D}
    (h : Etch r t X x) (k : Etch r' (t.trans (tapeCast p a)) Y y) :
    Etch (A := a.sum) (fun K => ((r K).sumCongr (r' K)).trans (s.bipI ..)) t
      (X.pair Y) (x.pair a y) := by
  intro K
  obtain ⟨_,h⟩ := h K
  obtain ⟨c,k⟩ := k K
  have l : Y.Displays ((y.tri K).reindex (.refl _) (tapeCast p a.symm) (.refl _))
      (r' K) t c := by
    constructor
    · intro i j z
      exact k.mat ..
    · exact k.score
  exact ⟨_, (h.pair l).trans .reindex⟩

lemma proj [Fintype R] (h : Etch r t X x) (π : A.Proj D)
    (r' : ∀ K, R' ≃ s.I D.obj K) (M : Matrix R' R F)
    (m : ∀ K i j, s.ev π.hom K (r' K i) (r K j) = M i j) :
    Etch r' (t.trans (tapeCast p π.same)) (X.row M) (x.proj π) := by
  intro K
  obtain ⟨_,h⟩ := h K
  exact ⟨_, (h.row (m K)).trans .reindex⟩

end Etch
end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
