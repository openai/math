module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Homotopy
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.RTransfer
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Tester

/-! # Pencil relation -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Tester
open Place RatFunc

variable {Ω M T : Type} [Field Ω] [Field M] [Field T]
  {R : Subring Ω} {n : ℕ}

abbrev base (j : PS Ω →+* M) : Ω →+* M := j.comp PowerSeries.C

open scoped Classical in
def probe (j : PS Ω →+* M) (α : H R n) (x : Ω →+* PS Ω) : H (R.map (base j)) n :=
  if h : R ≤ (full (j.comp x)).pre (R.map (base j))
  then act h α else 0

lemma probe_eq {j : PS Ω →+* M} {x : Ω →+* PS Ω} (α : H R n)
    (h : R ≤ (full (j.comp x)).pre (R.map (base j))) :
    probe j α x = act h α := dite_eq_left h

lemma probe_mul {α : H R n} {m : ℕ} (h : m • α = 0)
    (j : PS Ω →+* M) (x : Ω →+* PS Ω) : m • probe j α x = 0 := by
  rw [probe]
  split
  · rw [← map_nsmul,h,map_zero]
  · exact smul_zero _

private lemma transport {L : Type} [Field L] [Algebra L T] [CharZero L] [IsAlgClosed T]
    (f : Ω →+* L) (P : Pool R)
    {A : Deck Ω} (h : A.Covers R) {I J : Type} [Fintype I] [Fintype J]
    {x : J → Ω} (a : Based A R x)
    (σ : I → (Ω →+* T))
    (r : ∀ i y, y ∈ R → σ i y = algebraMap L T (f y))
    (perm : ∀ g : Gal(T/L), ∃ e : Equiv.Perm I, ∀ i t, g (σ i (x t)) = σ (e i) (x t))
    {S} (e : R.map f = S)
    (hp : ∀ i, R ≤ (full (σ i)).pre (S.map (algebraMap L T)))
    (z : (A.cech R).H n) :
    ∑ i, act (hp i) (h.germ z) ∈ (act (full_mem (algebraMap L T) S)).range := by
  subst S
  exact transfer f P h a (fun i => full (σ i)) (fun i y m => ⟨trivial,r i y m⟩) (fun _ _ => trivial) perm hp z

variable [CharZero M] [IsAlgClosed M]
  [Algebra (RatFunc M) T] [IsAlgClosed T]
  {j : PS Ω →+* M} {A : Deck Ω} {I J : Type} [Fintype I] [Fintype J]
local notation "inc" => algebraMap (RatFunc M) T

theorem relation (P : Pool R) (h : A.Covers R) {x : J → Ω} (a : Based A R x)
    (z : (A.cech R).H n)
    (S : Screen j T) (σ : I → (Ω →+* family Ω))
    (r : ∀ i y, y ∈ R → σ i y = const Ω (PowerSeries.C y))
    (perm : ∀ g : T ≃ₐ[RatFunc M] T, ∃ e : Equiv.Perm I,
      ∀ i t, g (S.showFamily (σ i (x t))) = S.showFamily (σ (e i) (x t))) :
    ∑ i, probe j (h.germ z) ((atPt 1).comp (σ i)) =
      ∑ i, probe j (h.germ z) ((atPt 0).comp (σ i)) := by
  let D := R.map (base j)
  let f := C.comp (base j)
  let τ i := S.showFamily.comp (σ i)
  have rt (i y) (m : y ∈ R) : τ i y = inc (f y) := by
    change S.showFamily (σ i y) = _
    rw [r i y m, S.here]
    rfl
  have hp i : R ≤ (full (τ i)).pre ((D.map C).map inc) :=
    fun y m => ⟨trivial,f y,⟨base j y,⟨_,m,rfl⟩,rfl⟩,(rt i y m).symm⟩
  obtain ⟨y,m⟩ := transport f P h a τ rt perm (Subring.map_map _ _ _).symm hp z
  obtain ⟨y,rfl⟩ := homotopy (P.map (base j)) n y

  let ct := (inc).comp C
  have hc : D ≤ (full ct).pre ((D.map C).map inc) :=
    fun x h => ⟨trivial,C x,⟨_,h,rfl⟩,rfl⟩
  rw [then_eq (full_mem C D) (full_mem inc _) hc (fun _ _ => ⟨⟨trivial,trivial⟩,trivial,rfl⟩)] at m
  suffices ∀ t, y = ∑ i, probe j (h.germ z) ((atPt t).comp (σ i)) from
    (this 1).symm.trans (this 0)
  intro t
  have ht : (D.map C).map inc ≤ (S.place t).pre D := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨(S.base t a).1,(S.base t a).2.symm ▸ ha⟩
  have d : D ≤ (Place.id M).pre D := by simp
  rw [← id_act d y, ← then_eq hc ht d (fun a _ =>
    ⟨⟨trivial,(S.base t a).1⟩,trivial,(S.base t a).2⟩), m,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have u : R ≤ (full (j.comp ((atPt t).comp (σ i)))).pre D := by
    intro b hb
    refine ⟨trivial,_,hb,?_⟩
    change _ = j (atPt t (σ i b))
    rw [r i b hb, at_const]; rfl
  rw [probe_eq _ u]
  exact then_eq (hp i) ht u (fun _ _ =>
    ⟨⟨trivial,(S.view t _).1⟩,trivial,(S.view t _).2⟩) _

end Tester
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

