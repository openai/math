module

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.Space
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.SheafBasic

/-!
# Perfect-QP and charted spaces

Small class of perfect algebraic spaces for top-dimensional cycles
(P4 wall intersections). Restrict to algebraic spaces with immersion
diagonal admitting a surjective étale atlas, the perfection of a
quasi-projective scheme.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Isomorphic to the perfection of a quasi-projective scheme,
over a perfect field in positive characteristic. -/
def PerfectQP (X : Space k) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p) (_ : PerfectRing k p),
    ∃ Y : Space k, QP Y ∧ Nonempty (X ≅ Y.perfection p)

/-- A chart for an algebraic space, not necessarily surjective. -/
structure PQPChart (f : X ⟶ Y) : Prop where
  domain : PerfectQP X
  etale : Etale f

/-- Class of perfect algebraic spaces for étale cycles. -/
structure Charted (X : Space k) : Prop where
  fpqcSheaf : FpqcSheaf X
  diagonal : Immersion (Space.diagonal (toPt X))
  atlas : ∃ (U : Space k) (f : U ⟶ X), PQPChart f ∧ Function.Surjective (ptMap f)

/-- Pullbacks to perfect-QP schemes are perfect-QP schemes. -/
def PQPRep (f : X ⟶ Y) : Prop :=
  ∀ ⦃U V : Space k⦄ ⦃a : U ⟶ X⦄ ⦃g : U ⟶ V⦄
    ⦃b : V ⟶ Y⦄,
    IsPullback a g f b → PerfectQP V → PerfectQP U

structure PQPProper (f : X ⟶ Y) : Prop where
  rep : PQPRep f
  separated : Separated f
  universallyClosed : UniversallyClosed f

lemma PerfectQP.of_iso (e : X ≅ Y) (hy : PerfectQP Y) : PerfectQP X := by
  obtain ⟨p, hp, hcp, hk, Z, hZ, ⟨j⟩⟩ := hy
  exact ⟨p, hp, hcp, hk, Z, hZ, ⟨e ≪≫ j⟩⟩

section
variable (p : ℕ) [Fact p.Prime] [hp : CharP k p] [PerfectRing k p]

lemma PerfectQP.exists_model (hx : PerfectQP X) :
    ∃ Y : Space k, QP Y ∧ Nonempty (X ≅ Y.perfection p) := by
  obtain ⟨q, hq, hcq, hk, h⟩ := hx
  obtain rfl : q = p := CharP.eq k hcq hp
  exact h

lemma QP.perfection (h : QP X) : PerfectQP (X.perfection p) :=
  ⟨p, inferInstance, inferInstance, inferInstance, X, h, ⟨Iso.refl _⟩⟩

end

namespace PQPRep

variable {f : X ⟶ Y} {T : Space k}

lemma domain (h : PQPRep f) (hy : PerfectQP Y) : PerfectQP X :=
  h .of_id_fst hy

lemma base (h : PQPRep f) {a : T ⟶ X} {f' : T ⟶ Z} {b : Z ⟶ Y}
    (sq : IsPullback a f' f b) : PQPRep f' :=
  fun _ _ _ _ _ s => h (s.paste_horiz sq)

lemma pb_snd (h : PQPRep f) (b : Z ⟶ Y) : PQPRep (pb.snd f b) :=
  h.base (pb.isPullback ..)

lemma pb_fst (h : PQPRep f) (b : Z ⟶ Y) : PQPRep (pb.fst b f) :=
  h.base (pb.isPullback ..).flip

lemma of_isIso (g : X ⟶ Y) [IsIso g] : PQPRep g := by
  intro _ _ _ g' _ sq
  have : IsIso g' := sq.isIso_snd_of_isIso
  exact PerfectQP.of_iso (asIso g')

lemma comp (h : PQPRep f) {g : Y ⟶ Z} (h' : PQPRep g) : PQPRep (f ≫ g) := by
  intro U V a q b sq hV
  have w : (a ≫ f) ≫ g = q ≫ b := by rw [Category.assoc, sq.w]
  have t : IsPullback a (pb.lift _ _ w) f (pb.fst g b) :=
    .of_bot (by exact sq) rfl (pb.isPullback ..)
  exact h t (h' (pb.isPullback ..) hV)

end PQPRep

end OAI.NumberTheory.Langlands.AG
