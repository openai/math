module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Closed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pages
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Triangle
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion

/-! # Pullback of open-supported coefficients: excision and transfer -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function CategoryTheory NumberTheory.Langlands.AG Space Site

variable {X Y U V : Spc}

namespace Pages

variable {f : X ⟶ Y} {A B : Sh etale Y} (b : (B.pull f).Hom (A.pull f))

def transport (q : etale.Pt X) {p} (e : q.map f = p) :
    B.pt p →+ A.pt p := e ▸ b.pt q

lemma here (p : etale.Pt Y) (i : Leaf f p) : i.point.map f = p := by
  cases p
  exact congrArg _ i.prop

def entry {p : etale.Pt Y} (i : Leaf f p) :
    B.pt p →+ A.pt p := transport b i.point (here p i)

lemma mem_entry {u : U ⟶ Y} (s : U ⟶ X) (e : s ≫ f = u)
    {x} (h : B.Mem u x) :
    A.Mem u (fun p => entry b (mark s e p) (x p)) := by
  subst u
  exact b.mem (u := s) h

variable [Concrete] [∀ p, Fintype (Leaf f p)]

set_option backward.isDefEq.respectTransparency.types false in
def transfer (hp : Proper f) (hf : etale.Chart f) : B.Hom A where
  pt p := {
    toFun x := ∑ i, entry b i x
    map_zero' := by simp
    map_add' := by simp [Finset.sum_add_distrib] }
  mem := by
    intro U u x h
    apply A.mem_local
    intro p
    obtain ⟨V,v,hv,⟨s,e,g⟩,q,eq⟩ := split hp hf u p
    refine ⟨V,v,hv,?_,q,eq⟩
    let z i r := entry b (mark (s i) (e i) r) (x (r.map v))
    have t : A.Mem (v ≫ u) (∑ i, z i) :=
      (A.sec (v ≫ u)).sum_mem (fun i _ => mem_entry b (s i) (e i) (B.mem_pull h v))
    convert t using 1
    funext r
    rw [Finset.sum_apply]
    exact (Equiv.sum_comp (Equiv.ofBijective _ (g r))
      (fun i => entry b i (x (r.map v)))).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma retraction (hp : Proper f) (hf : etale.Chart f)
    (a : A.Hom B) (g : b.comp (a.pull f) = Sh.id _)
    (d) (hd : ∀ p, Nat.card (Leaf f p) = d) :
    (transfer b hp hf).comp a = d • A.id := by
  have t q p (e : Pt.map q f = p) x : transport b q e (a.pt p x) = x := by
    cases e
    exact congrArg (fun m => m.pt q x) g
  ext p x
  rw [Sh.Hom.nsmul_pt]
  change (∑ i, entry b i (a.pt p x)) = d • x
  simp only [entry,t,Finset.sum_const,Finset.card_univ, ← Nat.card_eq_fintype_card,hd]

end Pages

namespace Sh

def SplitsAfter (f : X ⟶ Y) {A B : Sh etale Y} (a : A.Hom B) :=
  ∃ b : (B.pull f).Hom (A.pull f), b.comp (a.pull f) = Sh.id _

lemma SplitsAfter.pre {f : X ⟶ Y} {A B : Sh etale Y} {a : A.Hom B}
    (h : SplitsAfter f a) (g : U ⟶ X) :
    SplitsAfter (g ≫ f) a := by
  obtain ⟨b,e⟩ := h
  exact ⟨b.pull g, congrArg (·.pull g) e⟩

variable [ProperBC] [IsScheme Y] {f : X ⟶ Y} {j : V ⟶ Y}
  {ℓ : ℕ} [Fact ℓ.Prime] (inv : InvertibleOn Y ℓ)
  (hf : Proper f) (hj : OpenImm j) {A : Sh etale Y}

include inv hf hj in
lemma open_image {n} (s : A.Supported j) (k : A.Killed (ℓ^n)) (i) :
    ((A.pull f).image f i).Supported j := by
  intro p h
  refine (ProperBC.bc hf (k.pull f) inv).blank p (fun q e => s (q.map f) ?_) _
  rwa [Pt.hit_open hj,Pt.loc_map,e,← Pt.hit_open hj]

include inv hf hj in
lemma open_higher [IsScheme V] {v : U ⟶ X} {g : U ⟶ V}
    (sq : IsPullback v g f j) (hg : IntegralMap g)
    {n} (s : A.Supported j) (k : A.Killed (ℓ^n)) (i : ℕ) (p) :
    Subsingleton (((A.pull f).image f (i+1)).pt p) := by
  by_cases h : p.Hit j
  · obtain ⟨q,rfl⟩ := h
    have := (IntegralBC.acyclic hg ((A.pull f).pull v)).higher i q
    exact (ProperBC.base hf (k.pull f) sq (inv.pull j) (i+1) q).1.subsingleton
  · exact open_image inv hf hj s k _ p h

include inv hf hj in
public lemma compact_kernel [Concrete] [ConnectedSpace V.Pt] [IsScheme V]
    {v : U ⟶ X} {g : U ⟶ V} (sq : IsPullback v g f j)
    (hg : FiniteMap g) (he : Etale g) (hs : Surjective (ptMap g)) :
    ∃ d : ℕ, 0 < d ∧
      ∀ {A : Sh etale Y} {n}, A.Supported j → A.Killed (ℓ^n) →
        ∀ i x, A.pullH f i x = 0 → d • x = 0 := by
  have c := etChart he
  obtain ⟨d,hd,count⟩ := Pages.constant_positive hg.proper c hs
  refine ⟨d,hd,fun {A n} s k i x h => ?_⟩
  let F := A.pull f
  let B := F.image f 0
  let a : A.Hom B := A.adjoint f F.id
  have e : (F.review f).comp (a.pull f) = F.id := review_adjoint ..
  have z : a.H i x = 0 := by
    have w := open_higher inv hf hj sq hg.integralMap s k
    apply ((F.acyclic_review f w).H i).1
    rw [map_zero,AddMonoidHom.comp_apply,a.pullH,h,map_zero,map_zero]
  obtain ⟨b,eb⟩ : SplitsAfter g (a.pull j) := by
    change SplitsAfter (g ≫ j) a
    rw [← sq.w]
    exact SplitsAfter.pre ⟨_,e⟩ v
  have := Pages.finite hg.proper c
  let := fun p => Fintype.ofFinite (Pages.Leaf g p)
  obtain ⟨r,er⟩ := (open_image inv hf hj s k 0).lift
    (Spatial.chart hj) (embedded_open hj) (Pages.transfer b hg.proper c (A := A.pull j))
  have u : r.comp a = d • A.id := by
    apply s.ext
    rw [Hom.pull_comp,er,Pages.retraction _ _ _ _ eb d count]
    ext p y
    change _ = (d • A.id).pt (p.map j) y
    rw [Hom.nsmul_pt,Hom.nsmul_pt]
    rfl
  change (d • AddMonoidHom.id _) x = 0
  rw [← id_H,← Hom.nsmul_H,← u,Hom.comp_H,AddMonoidHom.comp_apply,z,map_zero]

include inv hf hj in
public lemma compact_iso
    (iso : ∀ ⦃W⦄ (g : W ⟶ Y), Set.range (ptMap g) ⊆ Set.range (ptMap j) →
      ∃! l : W ⟶ X, l ≫ f = g)
    {n} (s : A.Supported j) (k : A.Killed (ℓ^n)) (i) :
    Bijective (A.pullH f i) := by
  obtain ⟨v,hv,-⟩ := iso j (Set.Subset.refl _)
  change v ≫ f = j at hv
  subst j
  let F := A.pull f
  have t : F.Supported v := by
    intro p h
    refine s (p.map f) (fun ht => h ?_)
    rw [Pt.hit_iff] at ht ⊢
    obtain ⟨q,hq⟩ := ht
    change etale.space p.probe ⟶ V at q
    refine ⟨q,(iso _ ?_).unique (show (q ≫ v) ≫ f = q ≫ v ≫ f from rfl) hq.symm⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨ptMap q x,by simp⟩
  have bc := ProperBC.bc hf (k.pull f) inv
  suffices h : A.AcyclicAdjoint f F.id by
    have g : Bijective (((A.pull f).id.H i).comp _) := h.H i
    rw [id_H] at g
    exact g
  refine ⟨s.bijective (open_image inv hf hj s k 0) ?_,
    triangle_higher hf hj.immersion bc t⟩
  intro p
  apply ((triangle_review hf hj.immersion bc t p).of_comp_iff' _).mp
  refine (congrArg (@Bijective ((F.pull v).pt p) _) ?_).mpr bijective_id
  funext x
  exact congrArg (fun u => u.pt (p.map v) x) (review_adjoint A f F.id)

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
