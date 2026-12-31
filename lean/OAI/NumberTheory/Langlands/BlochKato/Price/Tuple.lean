module

public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceGeo
public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseResult
import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpacePull
import OAI.NumberTheory.Langlands.BlochKato.Price.ProfileProof
import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpaceReindex
import OAI.NumberTheory.Langlands.BlochKato.Price.PullWidth
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Tuple condition compactness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Profile

/-- A closed condition on the profile on a finite tuple.

Upward closure required at fixed ordinary prices.
Domain: profiles occurring in rooms (thus allowing all environments in the
room, even if there are extra positions not named by the tuple).
-/
structure Condition (k I : Type) [NormedField k] [IsUltrametricDist k] where
  n : ℕ
  tuple : Fin (n + 1) → I
  P : Set (Profile k (Fin (n + 1)))
  closed : IsClosed {x : {φ : Profile k (Fin (n + 1)) // φ.Occurs Set.univ} | x.val ∈ P}
  up {φ ψ : Profile k (Fin (n + 1))} :
    φ.Occurs Set.univ → ψ.Occurs Set.univ → φ ≤ ψ →
      (∀ a : Plain k (Fin (n + 1)), φ a.test = ψ a.test) →
      φ ∈ P → ψ ∈ P

end Profile

/-- For any family of such constraints on a nonempty label set, with
finite bounds on the distances, assume finite fragments can be
witnessed in rooms. Then solve the system in a phase space. -/
def TupleCompactness (k : Type) [NormedField k] [IsUltrametricDist k] : Prop :=
  ∀ (I : Type) [Nonempty I] (G : Set (Profile.Condition k I)) (d : I → I → ℝ),
    (∀ (F : Finset (Profile.Condition k I)), (↑F : Set _) ⊆ G →
      ∀ p : Finset I,
      ∃ φ : Profile k I, φ.Occurs Set.univ ∧
        (∀ c ∈ F, φ.pull c.tuple ∈ c.P) ∧
        ∀ a ∈ p, ∀ b ∈ p, φ.dist a b ≤ d a b) →
    ∃ φ : Profile k I, φ.Space Set.univ ∧
      (∀ c ∈ G, φ.pull c.tuple ∈ c.P) ∧
      ∀ a b, φ.dist a b ≤ d a b

/-! ## Reducing to general compactness -/

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

namespace Profile.Condition

variable (c : Condition k I)

private lemma occurrence {φ : Profile k I} (h : φ.Occurs Set.univ) :
    (φ.pull c.tuple).Occurs Set.univ := by
  simpa using h.restrict (show Set.MapsTo c.tuple Set.univ Set.univ from fun _ _ => trivial)

private def lift : Set (Profile k I) := {φ | φ.pull c.tuple ∈ c.P}

private lemma mono {φ ψ : Profile k I}
    (h : φ.Occurs Set.univ) (g : ψ.Occurs Set.univ) (le : φ ≤ ψ) :
    φ ∈ c.lift → ψ ∈ c.lift := by
  have x := c.occurrence h
  have y := c.occurrence g
  have z := pull_mono le c.tuple
  exact c.up x y z (fun _ => x.ordinary y z fun _ _ => Set.subset_univ _)

private lemma good : Upward Set.univ c.lift where
  closed := by
    let f (φ : {φ : Profile k I // φ.Regular Set.univ}) :
        {ψ : Profile k (Fin (c.n + 1)) // ψ.Occurs Set.univ} :=
      ⟨_, c.occurrence φ.property.realized.occurs⟩
    have cont : Continuous f := by
      refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
      exact (continuous_apply (u.push c.tuple)).comp continuous_subtype_val
    exact c.closed.preimage cont
  up h g := c.mono h.realized.occurs g.realized.occurs

end Profile.Condition

theorem PhaseResult.tuple (R : PhaseResult k) : TupleCompactness k := by
  intro I _ G d h
  have feasible : Profile.Feasible Set.univ d (Profile.Condition.lift '' G) := by
    intro p _ F sub
    choose c hc ec using fun x : F => sub x.property
    obtain ⟨φ, occ, ok, bound⟩ := h (Finset.univ.image c) (by simpa [Set.range_subset_iff] using hc) p
    refine ⟨φ, occ, bound, fun ψ reg le x hx => ?_⟩
    let y : F := ⟨x, hx⟩
    rw [← show (c y).lift = x from ec y]
    exact (c y).mono occ reg.realized.occurs le (ok _ (by simp))
  obtain ⟨φ, space, solves, bound⟩ := R.compact Set.univ_nonempty d _
    (by rintro _ ⟨c, -, rfl⟩; exact c.good) feasible
  exact ⟨φ, space, fun c hc => solves _ (Set.mem_image_of_mem _ hc),
    fun _ _ => bound _ trivial _ trivial⟩

/-! ## Companion on tuples and phase embeddings

Preserving profiles on every tuple is precisely preserving the table.
-/

namespace Profile

/-- Width in an occurrence corresponds to the ordinary diagonal coordinate.
In particular the log in its definition has positive argument. -/
theorem Occurs.diagonal {φ : Profile k I} {s : Set I} (h : φ.Occurs s)
    {p} (hp : Active s p) :
    φ (Plain.test (.two p)) = (2 : ℝ) ^ φ.width p := by
  obtain ⟨J, t, C, f, hf, rfl⟩ := h
  have active : Active t (p.image f) := by
    refine ⟨hp.1.image _, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact hf (hp.2 hx)
  rw [cut_width _ hp.2, cut_of (Plain.on_two hp.2).test, pull_width, pull,
    Plain.push_test, Plain.push_two, C.profile_width active.2,
    C.profile_plain (Plain.on_two active.2), C.price_two, ← C.h_bill_eq (C.bill_wire_two _)]
  exact C.charge.wire_two active

theorem Occurs.tuples {J : Type} {s : Set I} {t : Set J} {φ : Profile k I} {ψ : Profile k J}
    (p : φ.Occurs s) (q : ψ.Occurs t)
    (f : I → J) {u : Set I} (ne : u.Nonempty) :
    (ψ.pull f).cut u = φ.cut u ↔
      ∀ (A : Type) [Finite A] [Nonempty A] (a : A → I),
        (∀ i, a i ∈ u) → ψ.pull (f ∘ a) = φ.pull a := by
  constructor
  · intro e A _ _ a ha
    rw [← q.comp, ← face_pull _ ha, e, face_pull _ ha]
  intro all
  ext v
  by_cases hv : v.On u
  swap
  · rw [cut_missing hv, cut_missing hv]
  rw [cut_of hv, cut_of hv]
  obtain ⟨r, hr, on⟩ := hv.exists_active ne
  have : Nonempty r := ⟨⟨_, hr.1.choose_spec⟩⟩
  let a : r → I := Subtype.val
  have eq := all r a fun i => hr.2 i.property
  let g (i : I) : r := if h : i ∈ r then ⟨i, h⟩ else Classical.arbitrary _
  have fix : Set.EqOn (a ∘ g) id (r : Set I) := fun i h => by
    simp [a, g, show i ∈ r from h]
  have back : Set.EqOn ((f ∘ a) ∘ g) f (r : Set I) := fun _ h => congrArg f (fix h)
  rw [pull, ← Test.push_congr on back]
  change ψ.pull ((f ∘ a) ∘ g) v = _
  rw [← q.comp, eq, p.comp, pull, Test.push_congr on fix, Test.push_id]

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
