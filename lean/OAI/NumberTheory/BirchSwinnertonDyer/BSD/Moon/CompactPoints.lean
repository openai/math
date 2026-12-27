module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RulerCore

/-! Towers of finite and projective line maps; separating points with coordinates. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace BSD.Moon
open Land

variable {X Y Z W : Land}

/-- Towers of finite and projective line maps. -/
inductive Beam : {X Y : Land} → (X ⟶ Y) → Prop
  | finite {X Y : Land} {f : X ⟶ Y} (hf : FinMap f) : Beam f
  | ray {X Y : Land} {f : X ⟶ Y} (hf : IsP f) : Beam f
  | comp {X Y Z : Land} {f : X ⟶ Y} {g : Y ⟶ Z}
      (hf : Beam f) (hg : Beam g) : Beam (f ≫ g)

variable {f : X ⟶ Y}

lemma Beam.proper (h : Beam f) : Proper f := by
  induction h with
  | finite hf => exact hf.proper
  | ray hf => exact hf.proper
  | comp _ _ ih ik => exact ih.comp ik

lemma Beam.bc (h : Beam f) {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y}
    (sq : PB a b f g) : Beam b := by
  induction h generalizing W Z with
  | finite hf => exact .finite (hf.bc sq)
  | ray hf => exact .ray (hf.bc sq)
  | comp hf hg ih ik =>
    obtain ⟨T, c, d, sq'⟩ := hg.proper.ft.pb g
    obtain ⟨e, sq'', rfl⟩ := sq.factorVert sq'
    exact (ih sq'').comp (ik sq')

lemma Beam.pack (f : X ⟶ Y) (s : Finset (X ⟶ ruler)) :
    ∃ (P : Land) (v : X ⟶ P) (p : P ⟶ Y),
      v ≫ p = f ∧ Beam p ∧ ∀ c ∈ s, ∃ d, v ≫ d = c := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨_, f, 𝟙 _, rfl, .finite (.id _), by simp⟩
  | @insert c s _ ih =>
    obtain ⟨P, v, p, w, hp, cs⟩ := ih
    obtain ⟨T, d, q, h⟩ := ruler.ft.pb P.endpt
    obtain ⟨t, hd, hq⟩ := h.exists_lift c v (Subsingleton.elim _ _)
    have hqP : IsP q := ⟨d, ⟨h⟩⟩
    subst v
    refine ⟨T, t, q ≫ p, w, (Beam.ray hqP).comp hp, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ⟨_, hd⟩
    · obtain ⟨a, e⟩ := cs b hb
      exact ⟨q ≫ a, e⟩

/-- Arrows to the line separate points in every fiber. -/
def Sight (f : X ⟶ Y) : Prop :=
  ∀ ⦃a b : X.Pt⦄, f a = f b → (∀ c : X ⟶ ruler, c a = c b) → a = b

lemma Sight.affine (f : X ⟶ Y) [IsAffine X.scm] : Sight f :=
  fun _ _ _ h => pt_ext_of_ruler h

lemma ruler_mismatch (c d : X ⟶ ruler) :
    ∃ U : X.scm.Opens, ∀ x : X.Pt, x.top ∈ U ↔ c x ≠ d x := by
  obtain ⟨V, h⟩ := ruler.proper.sepMap.eq_locus (a := c) (b := d) (Subsingleton.elim _ _)
  exact ⟨⟨_, V.isClosed.isOpen_compl⟩, fun x => not_congr (h x).symm⟩

lemma Sight.finite (h : Sight f) (hf : Ft f) :
    ∃ s : Finset (X ⟶ ruler), ∀ a b : X.Pt, a ≠ b → f a = f b → ∃ c ∈ s, c a ≠ c b := by
  obtain ⟨P, i, j, sq⟩ := hf.pb f
  choose U hu using fun c : X ⟶ ruler => ruler_mismatch (i ≫ c) (j ≫ c)
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact
    (⋃ c, (U c : Set P.scm))).elim_finite_subcover _ (fun c => (U c).isOpen) .rfl
  refine ⟨s, fun a b ne eq => ?_⟩
  obtain ⟨p, rfl, rfl⟩ := sq.exists_pt a b eq
  have : ∃ c : X ⟶ ruler, c (i p) ≠ c (j p) := by
    by_contra! he
    exact ne (h eq he)
  obtain ⟨c, hc⟩ := this
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (hs (Set.mem_iUnion.mpr ⟨c, (hu c p).mpr hc⟩))
  obtain ⟨dm, hd⟩ := Set.mem_iUnion.mp hd
  exact ⟨d, dm, (hu d p).mp hd⟩

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
