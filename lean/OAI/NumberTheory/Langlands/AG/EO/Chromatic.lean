module

public import OAI.NumberTheory.Langlands.AG.EO.Focus
public import OAI.NumberTheory.Langlands.AG.Rep

/-! # Testing EO equalities on a stable clopen cover -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EO
open _root_.CategoryTheory Space locus

variable {k : Type} [Field k] {X : Space k} {G : GD X} {s : Set X.Pt}
variable [ChowBM k] [Biv (Space k)] [BMLaws (Space k)] [CycleAPI k]

lemma ext_closure {a b : EO G s}
    (h : ∀ {S T : Space k} [Good T] (x : T.Pt)
      (P : Profile G S) {v} (e : P.Cut s v) (f : T ⟶ S),
      let g := incl (closure {x}) ≫ f
      (P.base g).act (e.base g) a = (P.base g).act (e.base g) b) : a = b := by
  apply ext'
  intro S P v e
  apply Op.ext
  intro T U _ f _ _ q z
  induction z using ch_induction with
  | zero => simp
  | add _ _ g g' => rw [map_add,map_add,g,g']
  | smul _ _ g => rw [map_smul,map_smul,g]
  | cl x =>
    let D := closure ({x} : Set T.Pt)
    have : Good (locus D) := locus.good isClosed_closure
    let g := incl D ≫ f
    have hp : (P.base g).act (e.base g) a = (P.base g).act (e.base g) b := h x P e f
    have p := (locus.pb g v).flip
    rw [← (P.over_base g).act _ e rfl, ← (P.over_base g).act _ e rfl,
      SupOp.pull_eq _ rfl p,SupOp.pull_eq _ rfl p] at hp
    obtain ⟨_,q',i⟩ := map_pb p q (show incl D ≫ f = g from rfl)

    have r : BProper (incl D) := proper isClosed_closure
    rw [cl,Op.natural _ p q r rfl i q'.w,Op.natural _ p q r rfl i q'.w,
      ← Op.base_eval, ← Op.base_eval,hp]


lemma ext_cover {a b : EO G s} {ι : Type*} (U : ι → Set X.Pt)
    (cov : ∀ x, ∃ i, x ∈ U i) (cs : ∀ i, IsClosed (U i)) (st : ∀ i, G.Stable (U i))
    (h : ∀ i {T} [Good T] (P : Profile G T), P.Cut (U i) Set.univ →
      ∀ {u} (e : P.Cut s u), P.act e a = P.act e b) :
    a = b := by
  refine ext_closure ?_
  intro S T _ x P v e f g
  obtain ⟨y,hy⟩ := P.surj.fpqc.pt (ptMap f x)
  obtain ⟨i,hi⟩ := cov (ptMap P.f y)
  let V := P.loc (U i)
  have d : P.Cut (U i) V := P.cut (st i)
  have j : closure {x} ⊆ ptMap f ⁻¹' V :=
    closure_minimal (Set.singleton_subset_iff.mpr (show ptMap f x ∈ V from ⟨y,hi,hy⟩))
      ((d.closed (cs i)).preimage (continuous_ptMap f))
  have u : ptMap g ⁻¹' V = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p => by
      change ptMap (_ ≫ f) p ∈ V
      rw [ptMap_comp]
      exact j (mem p)
  have : Good (locus (closure {x})) := locus.good isClosed_closure
  exact h i (P.base g) (u ▸ d.base g) _


lemma ext_clopen {a b : EO G s} {U : Set X.Pt} (c : IsClopen U) (st : G.Stable U)
    (h : ∀ {T} [Good T] (P : Profile G T), (P.Cut U Set.univ ∨ P.Cut Uᶜ Set.univ) →
      ∀ {u} (e : P.Cut s u), P.act e a = P.act e b) : a = b := by
  refine ext_cover (cond · U Uᶜ) ?_ ?_ ?_ ?_
  · intro x
    by_cases m : x ∈ U
    · exact ⟨true,m⟩
    · exact ⟨false,m⟩
  · rintro (_|_)
    · exact c.compl.isClosed
    · exact c.isClosed
  · rintro (_|_)
    · exact st.compl
    · exact st
  · rintro (_|_) _ _ P d _ e
    · exact h P (.inr d) e
    · exact h P (.inl d) e

end OAI.NumberTheory.Langlands.AG.EO
