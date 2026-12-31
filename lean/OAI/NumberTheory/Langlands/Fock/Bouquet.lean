module

public import OAI.NumberTheory.Langlands.Fock.Pile
public import OAI.NumberTheory.Langlands.PiAbel
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.BiAF.BiPre
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Finite bouquets

Exact assembly and restriction of additive and biadditive functors on
finite bouquets (products of categories).
-/

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

noncomputable section

variable {I J : Type}

section

variable (C D E : Ac.{0})

@[expose] public def blank : AF C D where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero D).symm
  map_seq := by simp
  map_add := by simp

@[expose] public def blankBi : BiAF C D E where
  obj _ _ := 0
  map _ _ := 0
  map_aid _ _ := (Mor.aid_zero E).symm
  map_seq := by simp
  add_map := by simp
  map_add := by simp

public lemma blank_exact [Abel C] [Abel D] : (blank C D).Exact := by
  have h (x : El (0 : D)) : x = 0 := by
    rw [← Mor.aid_apply x, Mor.aid_zero, Mor.zero_apply]
  intro _ _ _ _ _ _
  exact ⟨fun {x y} _ => (h x).trans (h y).symm,
    fun y => iff_of_true (h _) ⟨0,(h _).trans (h y).symm⟩,
    fun y => ⟨0,(h _).trans (h y).symm⟩⟩

public lemma blankBi_exact [Abel C] [Abel D] [Abel E] : (blankBi C D E).Exact where
  left _ := blank_exact ..
  right _ := blank_exact ..

end

namespace Bouquet

variable {C : I → Ac.{0}}

open Classical in
private def slot (i j : I) : AF (C i) (C j) :=
  if h : i = j then by subst h; exact .id _ else blank _ _

public def inAt (C : I → Ac.{0}) (i : I) : AF (C i) (Ac.pi C) :=
  AF.pi (slot i)

private lemma slot_diag (i : I) : (inAt C i).seq (Ac.eval C i) = AF.id _ := by
  change slot i i = _
  simp [slot]

public def diag (C : I → Ac.{0}) (i : I) :
    AI ((inAt C i).seq (Ac.eval C i)) (.id (C i)) := by
  rw [slot_diag]
  exact ⟨fun _ => .refl _, by simp⟩

public lemma off {i j : I} (e : i ≠ j) (X : C i) : IsZeroA (inAt C i X j) := by
  change IsZeroA (slot i j X)
  rw [slot, dite_eq_right e]
  exact IsZeroA.zero _

public lemma exact [∀ i, Abel (C i)] (i : I) : (inAt C i).Exact := by
  apply AF.pi_exact
  intro j
  unfold slot
  split
  · subst j; exact AF.Exact.id _
  · exact blank_exact ..

public lemma apart {i j : I} (e : i ≠ j) {X Y}
    (f : Mor (inAt C i X) (inAt C j Y)) : f = 0 := by
  apply Mor.pi_ext
  intro k
  by_cases h : i = k
  · subst k; exact (off e.symm Y).eq_to _
  exact (off h X).eq_from _

public lemma full (i : I) {X Y} (f : Mor (inAt C i X) (inAt C i Y)) :
    ∃ g, (inAt C i).map g = f := by
  let T := (inAt C i).seq (Ac.eval C i)
  have h : Function.Surjective (fun g : Mor X Y => T.map g) := by
    unfold T
    rw [slot_diag]
    exact Function.surjective_id
  obtain ⟨g,hg⟩ := h (f.coord i)
  refine ⟨g, Mor.pi_ext (fun j => ?_)⟩
  by_cases e : i = j
  · subst j; exact hg
  exact ((off e X).eq_from _).trans ((off e X).eq_from _).symm

variable [Finite I]

public def scatter (X : Ac.pi C) : IsoA X (bipro (fun i => inAt C i (X i))) :=
  Ac.piIso (fun i =>
    (((Ac.eval C i).biproIso _).trans
      ((unpile _ i (fun _ h => off h _)).trans ((diag C i).app (X i)))).symm)

public lemma build {P : Ac.pi C → Prop} (a : AddClosed P) (X : Ac.pi C)
    (h : ∀ i, P (inAt C i (X i))) : P X :=
  a.iso (scatter X) (a.pile h)

variable [Finite J] {D : J → Ac.{0}} {E : Ac.{0}}
    [∀ i, Abel (C i)] [∀ j, Abel (D j)] [Abel E]

public lemma glue (F : ∀ i, AF (C i) E) (e : ∀ i, (F i).Exact) :
    ∃ G : AF (Ac.pi C) E, G.Exact ∧ ∀ i, Nonempty (AI ((inAt C i).seq G) (F i)) := by
  let H (i) := (Ac.eval C i).seq (F i)
  refine ⟨pile H, pile_exact (fun i => (Ac.eval_exact ..).seq (e i)), fun i => ?_⟩
  let q := unpileAI (fun j => (inAt C i).seq (H j)) i
    (fun _ j h => (F j).map_isZero (off h.symm _))
  exact ⟨q.trans ((diag C i).post (F i))⟩

public lemma glueBi (F : ∀ i j, BiAF (C i) (D j) E) (e : ∀ i j, (F i j).Exact) :
    ∃ G : BiAF (Ac.pi C) (Ac.pi D) E, G.Exact ∧
      ∀ i j, Nonempty (BiAI (G.pre (inAt C i) (inAt D j)) (F i j)) := by
  let H (p : I × J) := (F p.1 p.2).pre (Ac.eval C p.1) (Ac.eval D p.2)
  have ex (p : I × J) : (H p).Exact := {
    left X := by
      rw [BiAF.pre_left]
      exact (Ac.eval_exact ..).seq ((e _ _).left _)
    right Y := by
      rw [BiAF.pre_right]
      exact (Ac.eval_exact ..).seq ((e _ _).right _)
  }
  refine ⟨pileBi H, pileBi_exact ex, fun i j => ?_⟩
  let q := unpileBi (fun p => (H p).pre (inAt C i) (inAt D j)) (i,j) (by
    rintro X Y ⟨u,v⟩ h
    change IsZeroA (F u v (inAt C i X u) (inAt D j Y v))
    by_cases k : i = u
    · subst u
      exact ((F i v).left _).map_isZero (off (fun e => h (by rw [e])) _)
    · exact ((F u v).right _).map_isZero (off k _))
  exact ⟨q.trans ((F i j).preAI (diag C i) (diag D j))⟩

end Bouquet
end
end OAI.NumberTheory.Langlands.Fock
