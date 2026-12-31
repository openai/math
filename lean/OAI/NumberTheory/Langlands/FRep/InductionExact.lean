module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Exactness of finite-index induction
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H] {X Y Z : FRep k H}
variable {f : H →* G} [f.range.FiniteIndex] (hf : Function.Injective f)

theorem indCoords_ind (s : CosetSection f) (m : X.Hom Y) (x : X.ind f) (i : G ⧸ f.range) :
    Y.indCoords f s (m.ind f x) i = m (X.indCoords f s x i) :=
  indEval_ind ..

include hf

theorem Hom.mem_range_ind (s : CosetSection f) (m : X.Hom Y) (y : Y.ind f) :
    y ∈ Set.range (m.ind f) ↔ ∀ i, Y.indCoords f s y i ∈ Set.range m := by
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [indCoords_ind]
    exact ⟨_, rfl⟩
  · intro h
    choose x hx using h
    obtain ⟨z, hz⟩ := X.indCoords_surjective f hf s x
    exact ⟨z, Y.indCoords_injective f s (funext fun i => by rw [indCoords_ind, hz, hx])⟩

theorem Hom.ind_surjective {m : X.Hom Y} (h : Function.Surjective m) :
    Function.Surjective (m.ind f) :=
  fun y => (m.mem_range_ind hf default y).mpr fun _ => h _

theorem Hom.ind_exact {m : X.Hom Y} {p : Y.Hom Z} (h : Function.Exact m p) :
    Function.Exact (m.ind f) (p.ind f) := by
  let s : CosetSection f := default
  intro y
  rw [m.mem_range_ind hf s, ← (Z.indCoords_injective f s).eq_iff, map_zero]
  simp only [funext_iff, indCoords_ind, Pi.zero_apply, h _]

theorem ShortExact.ind {m : X.Hom Y} {p : Y.Hom Z} (h : ShortExact m p) :
    ShortExact (m.ind f) (p.ind f) :=
  ⟨Hom.ind_injective f h.injective, Hom.ind_surjective hf h.surjective, Hom.ind_exact hf h.exact⟩

theorem SES.ind : X.SES Y Z → (X.ind f).SES (Y.ind f) (Z.ind f)
  | ⟨_, _, h⟩ => ⟨_, _, h.ind hf⟩

theorem IsSubquotient.ind (h : X.IsSubquotient Y) :
    (X.ind f).IsSubquotient (Y.ind f) :=
  h.map_of_exact (fun x => x.ind f) (SES.ind hf)

end OAI.NumberTheory.Langlands.FRep
