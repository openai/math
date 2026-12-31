module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Margin
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Edge
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Probe
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint

/-!
# Finiteness, exact sections and vanishing on finite closed support
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function
set_option autoImplicit false

namespace Sh

variable {X : Spc} {A B C : Sh etale X}
variable {K : Type} [Field K] [IsAlgClosed K] {f : X ⟶ spec K}

lemma margin_finite (hf : LocallyFiniteType f) (sep : Separated f)
    {Z : Set X.Pt} (hZ : IsClosed Z) (fin : Z.Finite)
    (h : ∀ p : etale.Pt X, p.loc ∉ Z → Subsingleton (A.pt p)) :
    A.Margin f := by
  choose i e hi using fun x : Z => finite_closed_rational hf sep hZ fin _ x.property
  have := fin.fintype
  exact margin_of i e fun p hp => h p (fun z => hp ⟨⟨p.loc,z⟩, hi ⟨_,z⟩⟩)

lemma margin_all (hf : LocallyFiniteType f) (sep : Separated f) [Finite X.Pt] (A : Sh etale X) :
    A.Margin f :=
  margin_finite hf sep isClosed_univ Set.finite_univ (by simp)

lemma eval_spec [Concrete] (A : Sh etale (spec K)) (p : etale.Pt (spec K)) :
    Bijective (fun x : A.Γ => x.val p) :=
  A.split_eval p (split_probe (S := etale) (GeoFld.of K) p)

lemma injective_edge_here (A : Sh etale X) (f : X ⟶ spec K) (i : ℕ) :
    Injective (fun x => (A.edge f i x).val ⟨GeoFld.of K,𝟙 _⟩) :=
  (A.split_edge_at f ⟨GeoFld.of K,𝟙 _⟩ (fun N => ⟨N.t,rfl,N.w⟩) i).injective

variable [IsScheme X] [IntegralBC]

lemma Margin.absolute (h : A.Margin f) (hf : Separated f) (i : ℕ) :
    Subsingleton (A.H (i+1)) := by
  have := h.vanish hf i ⟨GeoFld.of K,𝟙 _⟩
  exact (A.injective_edge_here f _).subsingleton

lemma Margin.gamma (h : A.Margin f) (hf : Separated f)
    {b : A.Hom B} (s : b.Surjective) : Surjective b.gamma := by
  have := (h.sub _ b.ker.injective).absolute hf 0
  intro y
  obtain ⟨x,e⟩ := ((SES.of_surj s).exact_right 0 (B.enter y)).mp (Subsingleton.elim ..)
  obtain ⟨x,rfl⟩ := A.enter_bijective.surjective x
  rw [b.H_enter] at e
  exact ⟨x,B.enter_bijective.injective e⟩

lemma Margin.exact (h : A.Margin f) (hf : Separated f)
    {a : A.Hom B} {b : B.Hom C} (s : Exact a b) : Function.Exact a.gamma b.gamma := by
  let l := b.ker.lift a (fun p x => (s p _).mpr ⟨x,rfl⟩)
  have sl : l.Surjective := by
    rintro p ⟨y,e⟩
    obtain ⟨x,rfl⟩ := (s p y).mp e
    exact ⟨x,rfl⟩
  intro y
  constructor
  · intro e
    let z : b.ker.obj.Γ := ⟨fun p => ⟨y.val p,congrArg (fun t : C.Γ => t.val p) e⟩, y.property⟩
    obtain ⟨x,hx⟩ := h.gamma hf sl z
    exact ⟨x,congrArg b.ker.ι.gamma hx⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (funext fun p => (s p _).mpr ⟨x.val p,rfl⟩)

lemma Margin.pull_gamma (h : A.Margin f) (hf : Separated f) {Z : Spc} {i : Z ⟶ X}
    (hi : ClosedImm i) : Surjective (A.gammaPull i) := by
  intro x
  obtain ⟨y,ey⟩ := (gamma_review (A.pull i) i).surjective x
  obtain ⟨z,rfl⟩ := h.gamma hf (mask_surj hi A) y
  refine ⟨z,?_⟩
  rw [← ey]
  exact (congrArg (fun a => a.gamma (A.gammaPull i z))
    (A.review_adjoint i (A.pull i).id)).symm

lemma Margin.eval [Concrete] (h : A.Margin f) (hf : Separated f) (p : etale.Pt X) :
    Surjective (fun x : A.Γ => x.val p) := by
  obtain ⟨s,e,g⟩ := h
  by_cases hp : ∃ i ∈ s, p.loc ∈ Set.range (ptMap i)
  · obtain ⟨i,hi,hp⟩ := hp
    have ci := closed_section hf (e i hi)
    obtain ⟨q,rfl⟩ := etale.lift_integral ci.finiteMap.integralMap p hp
    exact ((A.pull i).eval_spec q).surjective.comp
      (Margin.pull_gamma ⟨s,e,g⟩ hf ci)
  · exact fun _ => ⟨0,(g p hp).allEq ..⟩

omit [IsScheme X] [IntegralBC] in
lemma Margin.finite [Concrete] (h : A.Margin f) (hf : Separated f)
    (hfin : ∀ p, Finite (A.pt p)) : Finite A.gammaObj := by
  obtain ⟨s,e,g⟩ := h
  let q : etale.Pt (spec K) := ⟨GeoFld.of K,𝟙 _⟩
  refine Finite.of_injective (fun x (i : s) => x.val (q.map i.val)) ?_
  intro x y he
  refine Subtype.ext (funext fun p => ?_)
  by_cases hp : ∃ i ∈ s, p.loc ∈ Set.range (ptMap i)
  · obtain ⟨i,hi,hp⟩ := hp
    have ci := closed_section hf (e i hi)
    obtain ⟨t,rfl⟩ := etale.lift_integral ci.finiteMap.integralMap p hp
    have : A.gammaPull i x = A.gammaPull i y :=
      ((A.pull i).eval_spec q).injective (congrFun he ⟨i,hi⟩)
    exact congrArg (·.val t) this
  · exact (g p hp).allEq ..

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
