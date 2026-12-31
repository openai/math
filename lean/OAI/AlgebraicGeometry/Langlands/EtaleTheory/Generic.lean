module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Constructible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Exact

/-!
# Generic finite local constancy

Constructibility is closed under arbitrary subquotients on sites with sufficiently many open immersions.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site Filter Topology NumberTheory.Langlands.AG Space

/-- Any neighborhood in probe points of an integral Noetherian affine
contains a nonempty open subspace. -/
class Site.Generic (S : Site) : Prop where
  point (A : CommAlgCat.{0} ℤ) [IsDomain A] [IsNoetherianRing A] :
    Nonempty (S.Pt (Spec A))
  shrink {A : CommAlgCat.{0} ℤ} [IsDomain A] [IsNoetherianRing A]
    {p : S.Pt (Spec A)} {P : S.Pt (Spec A) → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∃ B : CommAlgCat.{0} ℤ, IsDomain B ∧ IsNoetherianRing B ∧
      ∃ v : Spec B ⟶ Spec A, OpenImm v ∧ ∀ q, P (Pt.map q v)

private lemma argmin {T : Type*} [Nonempty T] (f : T → ℕ) :
    ∃ p, ∀ q, f p ≤ f q := by
  obtain ⟨p,hp⟩ := wellFounded_lt.min_mem _ (Set.range_nonempty f)
  exact ⟨p,fun q => hp.le.trans (WellFoundedLT.min_le (Set.mem_range_self q))⟩

namespace Sh

variable {S : Site} {X U : Spc} {F G H : Sh S X}

lemma CoveredBy.base {u : U ⟶ X} (h : F.CoveredBy u) {V} (v : V ⟶ U) :
    F.CoveredBy (v ≫ u) := by
  obtain ⟨J,hJ,t,ht,e⟩ := h
  exact ⟨J,hJ,_,fun i => F.mem_pull (ht i) v,fun q => e (q.map v)⟩

lemma LocBounded.pull (h : F.LocBounded) (u : U ⟶ X) :
    (F.pull u).LocBounded := by
  intro p
  obtain ⟨_,v,hv,c,q,e⟩ := h (p.map u)
  obtain ⟨r,rfl,_⟩ := Pt.through e.symm
  refine ⟨_,_,S.fst u hv,?_,r,rfl⟩
  change F.CoveredBy (pb.fst u v ≫ u)
  rw [pb.condition]
  exact c.base _

lemma SES.constructible {f : F.Hom G} {g : G.Hom H} (e : SES f g)
    (a : F.Constructible) (c : H.Constructible) : G.Constructible :=
  (a.stratified.and c.stratified).mono fun _ u h =>
    (show SES (f.pull u) (g.pull u) from fun _ => e _).lisse h.1 h.2

variable [S.Generic]

/-- A weaker test: finite local generation on a dense open suffices. -/
lemma Constructible.of_bounded
    (h : ∀ (A : CommAlgCat.{0} ℤ) [IsDomain A] [IsNoetherianRing A]
      (u : Spec A ⟶ X),
      ∃ B : CommAlgCat.{0} ℤ, IsDomain B ∧ IsNoetherianRing B ∧
      ∃ v : Spec B ⟶ Spec A, OpenImm v ∧ (F.pull (v ≫ u)).LocBounded) :
    F.Constructible := by
  refine constructible_iff.mpr (fun A _ _ u => ?_)
  obtain ⟨B,_,_,v,hv,hb⟩ := h A u
  let c := (F.pull (v ≫ u)).mass
  have := Generic.point (S := S) B
  obtain ⟨p,hp⟩ := argmin c

  obtain ⟨_,i,j,w,hw,k⟩ := Generic.shrink (hb.mass_le p)
  exact ⟨_,i,j,_,hw.comp hv,(hb.pull w).lisse fun q =>
    Eventually.of_forall fun r => (k q).trans (hp (r.map w))⟩

lemma LocBounded.constructible (h : F.LocBounded) : F.Constructible :=
  .of_bounded fun A i j u => ⟨A,i,j,𝟙 _,OpenImm.of_isIso _,h.pull u⟩

lemma Constructible.quotient (h : F.Constructible) (f : F.Hom G) (hf : f.Surjective) :
    G.Constructible := by
  refine .of_bounded fun A _ _ u => ?_
  obtain ⟨_,i,j,v,hv,l⟩ := constructible_iff.mp h u
  exact ⟨_,i,j,v,hv,l.locBounded.quotient (f.pull _) (fun _ => hf _)⟩

lemma Constructible.sub (h : G.Constructible) (f : F.Hom G) (hf : f.Injective) :
    F.Constructible := by
  refine constructible_iff.mpr fun A _ _ u => ?_
  obtain ⟨B,_,_,v,hv,l⟩ := constructible_iff.mp h u
  let F' := F.pull (v ≫ u)
  let G' := G.pull (v ≫ u)
  have apart : F'.Apart := l.apart.sub (f.pull _) (fun _ => hf _)
  have := l.finite
  have fin p : Finite (F'.pt p) := Finite.of_injective ((f.pull _).pt p) (hf _)
  have := Generic.point (S := S) B
  obtain ⟨p,hp⟩ := argmin (fun q => G'.mass q - F'.mass q)
  have fix : ∀ᶠ q in 𝓝 p, F'.mass q = F'.mass p := by
    filter_upwards [apart.le_mass fin p, l.card p] with q ge eq
    have le : F'.mass q ≤ G'.mass q :=
      Nat.card_le_card_of_injective ((f.pull _).pt q) (hf _)
    change G'.mass q = G'.mass p at eq
    specialize hp q
    omega
  obtain ⟨_,i,j,w,hw,k⟩ := Generic.shrink fix
  exact ⟨_,i,j,_,hw.comp hv,(fun q => fin (q.map w)),
    (fun q => Eventually.of_forall fun r => (k r).trans (k q).symm), apart.pull w⟩

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
