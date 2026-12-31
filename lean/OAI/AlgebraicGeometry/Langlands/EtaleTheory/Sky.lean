module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adjunction

/-! # Acyclic skyscraper images -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site

variable {S : Site} {X Z : Spc}

private lemma stalk (A : Psh X) (q : S.Pt X)
    (h : ∀ N : S.Nhd q.x, ∃ N' : S.Nhd q.x, Nonempty (N ⟶ N') ∧ Bijective (A.ρ N'.u)) :
    Bijective (A.η S q.x) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨N, hN⟩ := (A.η_eq_zero ..).mp hx
    obtain ⟨N',⟨g⟩,hg⟩ := h N
    apply hg.1
    rw [← A.res_ρ g.map g.over, hN, map_zero, map_zero]
  · intro y
    obtain ⟨N, x, rfl⟩ := A.exists_germ y
    obtain ⟨N',⟨g⟩,hg⟩ := h N
    obtain ⟨z,e⟩ := hg.2 (A.res _ g.over x)
    exact ⟨z, by rw [← A.germ_ρ N', e, A.germ_res]⟩

public lemma Sh.pullH_iso (A : Sh S Z) (g : X ⟶ Z) [IsIso g] (i) :
    Bijective (A.pullH g i) :=
  Cx.Hom.qi_of_bijective _ (A.resolved.res_bijective g (Category.comp_id g)) i

open NumberTheory.Langlands.AG.Space

/-- All points have neighborhoods pulling back isomorphically. -/
@[expose] public def Sky (S : Site) (f : Z ⟶ X) : Prop :=
  ∀ (q : S.Pt X) (N : S.Nhd q.x), ∃ N' : S.Nhd q.x,
    Nonempty (N ⟶ N') ∧ IsIso (pb.fst f N'.u)

variable {f : Z ⟶ X}

public lemma Sky.edge (h : Sky S f) (A : Sh S Z) (q : S.Pt X) (i) :
    Bijective (fun x => (A.edge f i x).val q) := by
  refine (stalk _ q ?_).comp (A.toPre_bijective f i)
  intro N
  obtain ⟨N',g,hg⟩ := h q N
  refine ⟨N',g, ((A.toPre_bijective f i).of_comp_iff _).mp ?_⟩
  rw [show _ ∘ _ = _ from funext (A.r_toPre f N'.u i)]
  exact A.pullH_iso _ _

public lemma Sky.const (h : Sky S f) (A : Sh S Z) (i) :
    (Sh.const S X (A.H i)).Iso (A.image f i) := by
  let ev (q : S.Pt X) : A.H i →+ (A.image f i).pt q :=
    { toFun := fun x => (A.edge f i x).val q
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intros; rw [map_add]; rfl }
  exact ⟨Sh.fromConst ev (fun x => (A.edge f i x).prop), fun q => h.edge A q i⟩

public lemma Sky.zero (h : Sky S f) (A : Sh S Z)
    (van : ∀ i, Subsingleton (A.H (i+1))) (i) :
    Subsingleton ((Sh.const S X (A.H 0)).H (i+1)) := by
  have : (A.image f 0).AcyclicAdjoint f (A.review f) :=
    A.acyclic_review f (fun i p => (h.edge A p _).2.subsingleton)
  obtain ⟨a,ha⟩ := h.const A 0
  exact ((this.H _).comp (ha.H _)).1.subsingleton

public lemma Sky.inject (h : Sky S f) (B : Sh S X) (q : S.Pt Z) :
    ∃ b : B.Hom (Sh.const S X ((B.pull f).H 0)), Injective (b.pt (q.map f)) := by
  let A := B.pull f
  obtain ⟨a,ha⟩ := h.const A 0
  refine ⟨ha.symm.comp (B.adjoint f A.id), (ha.bijective_symm _).1.comp ?_⟩
  apply Injective.of_comp (f := (A.review f).pt q)
  exact (congrArg (fun b => Injective (b.pt q)) (B.review_adjoint f A.id)).mpr injective_id

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
