module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GoodSupport
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Stratum
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Noetherian dévissage of good systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic

open CategoryTheory NumberTheory.Langlands.AG Space Set TopologicalSpace

variable {ℓ : ℕ} {S : Site} {X Y : Spc} {A B C : Adic ℓ S X}

lemma cut_iso {j : Y ⟶ X} (h : S.Chart j) (p : S.Pt X) (hp : p.Hit j) :
    ((A.uncut h).pt p).Bijective := by
  obtain ⟨q,rfl⟩ := hp
  exact fun n => A.pull_uncut h n q

lemma Hom.ses_quot (f : A.Hom B) (i : f.Injective) : SES f f.range.π :=
  fun n p => ⟨i n p,f.exact_quot n p,f.range.surjective n p⟩

private def Dies (A : Adic ℓ S X) (p : S.Pt X) : Prop :=
  ∀ n, Subsingleton ((A.obj n).pt p)

private lemma peel_lt (z : Closeds X.Pt) {u : Set X.Pt} (hu : IsOpen u)
    {T : CommAlgCat.{0} ℤ} [IsDomain T] (i : Spec T ⟶ X)
    (e : range (ptMap i) = (z : Set X.Pt) ∩ u) :
    (⟨(z : Set X.Pt) ∩ uᶜ, z.isClosed.inter hu.isClosed_compl⟩ : Closeds X.Pt) < z := by
  have h := e.le (mem_range_self (origin T))
  exact lt_of_le_not_ge inter_subset_left (fun b => (b h.1).2 h.2)

variable [Fact ℓ.Prime] [NoetherianScheme X]

lemma Good.few [S.Spatial] (a : A.Good) : A.Few := by
  classical
  suffices ∀ z : Closeds X.Pt, ∃ F : Finset (S.Pt X), ∀ p : S.Pt X, p.loc ∈ z →
      ∃ q ∈ F, ∃ f : (A.pt q).Hom (A.pt p), f.Bijective by
    obtain ⟨F,h⟩ := this ⊤
    exact ⟨F,fun p => h p trivial⟩
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    by_cases ne : (z : Set X.Pt).Nonempty
    · obtain ⟨T,_,_,i,hi,l,u,hu,e⟩ := a.stratified.peel z.isClosed ne
      obtain ⟨F,h⟩ := ih _ (peel_lt z hu i e)
      obtain ⟨p,-⟩ := S.loc_surjective (Spec T) (origin T)
      refine ⟨insert (p.map i) F,fun q hq => ?_⟩
      by_cases qu : q.loc ∈ u
      · have hit : q.Hit i := (Site.Pt.hit_immersion hi).mpr (e.ge ⟨hq,qu⟩)
        obtain ⟨r,rfl⟩ := hit
        obtain ⟨w⟩ := (S.pathBase (Spec T)).journey p r
        exact ⟨_, Finset.mem_insert_self ..,_,l.via_bijective w⟩
      · obtain ⟨r,hr,k⟩ := h q ⟨hq,qu⟩
        exact ⟨r,Finset.mem_insert_of_mem hr,k⟩
    · exact ⟨∅,fun p hp => (ne ⟨_,hp⟩).elim⟩

/--
Dévissage, stripping off strata one at a time. On a leaf, we are the
extension by zero along an immersion from an integral noetherian affine
scheme, of a good system whose levels are in a formation.
-/
lemma Good.devise [S.Spatial] (a : A.Good) (P : Adic ℓ S X → Prop)
    (zero : ∀ B, B.Good → B.Vanishes → P B)
    (step : ∀ ⦃B C D : Adic ℓ S X⦄ ⦃f : B.Hom C⦄ ⦃g : C.Hom D⦄,
      SES f g → B.Good → C.Good → D.Good → P B → P D → P C)
    (leaf : ∀ (T : CommAlgCat.{0} ℤ) [IsDomain T] [IsNoetherianRing T] (i : Spec T ⟶ X),
      Immersion i → ∀ (B : Adic ℓ S X) (C : Adic ℓ S (Spec T)), B.Good → C.Good →
      B.Extension i C → Sh.Formation ℓ C.obj → P B) : P A := by
  suffices ∀ (z : Closeds X.Pt) (A : Adic ℓ S X), A.Good →
      (∀ p : S.Pt X, p.loc ∉ z → Dies A p) → P A from
    this ⊤ A a (fun _ h => (h trivial).elim)
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro A a s
    by_cases ne : (z : Set X.Pt).Nonempty
    swap
    · exact zero A a (fun n p => s p (fun h => ne ⟨_,h⟩) n)
    obtain ⟨T,_,_,i,hi,fo,u,hu,e⟩ := a.control.stratified.peel z.isClosed ne
    let j := (X.onSet u).ι
    have hj : OpenImm j := openImm_onSet hu
    have c := Site.Spatial.chart (S := S) hj
    have hit (p : S.Pt X) : p.Hit j ↔ p.loc ∈ u := by
      rw [Site.Pt.hit_open hj, range_ptMap_onSet]
    have b := a.cut hj.immersion c
    let f := A.uncut c
    have d := b.coker a f
    refine step (f.ses_quot (A.injective_uncut c)) b a d
      (leaf T i hi _ _ b (a.pull i) ?_ fo)
      (ih _ (peel_lt z hu i e) _ d ?_)
    · constructor
      · intro n p h
        by_cases qu : p.loc ∈ u
        · have z' := s p (fun hz => h ((Site.Pt.hit_immersion hi).mpr (e.ge ⟨hz,qu⟩))) n
          exact (A.injective_uncut c n p).subsingleton
        · exact A.supported_cut c n p (mt (hit p).mp qu)
      · refine ⟨f.pull i,fun n p => cut_iso c _ ?_ n⟩
        exact (hit _).mpr (by rw [Site.Pt.loc_map]; exact (e.le (mem_range_self _)).2)
    · intro p h n
      constructor
      intro x y
      rw [← sub_eq_zero]
      obtain ⟨v,e⟩ := f.range.surjective n p (x-y)
      refine e.symm.trans ((f.exact_quot n p v).mpr ?_)
      by_cases qu : p.loc ∈ u
      · exact (cut_iso c p ((hit _).mpr qu) n).2 v
      · exact ⟨0,(s p (fun hz => h ⟨hz,qu⟩) n).allEq ..⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic
