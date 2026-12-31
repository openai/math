module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.View
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Terminal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Principal

/-!
# Finite-way lifting

Vertical-local claims admit witnesses over extensions with elementwise finite
support. Then cases of fppf-local comparison can be reduced to the case on
principal covers at a closed test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


open Opposite

namespace Oculus

/-- Finite support lifting for maps out of S over R (here only needed with
continuum bounds). -/
def Generated (f : R ⟶ S) : Prop :=
  ∀ {T : CommAlgCat.{0} k} (g : S ⟶ T), ∀ᶠ v in views T, ∀ l : R ⟶ v.A,
    f ≫ g = l ≫ v.f → ∃ g' : S ⟶ v.A, g = g' ≫ v.f ∧ f ≫ g' = l

lemma generated_id : Generated (𝟙 R) := fun _ =>
  Eventually.of_forall fun _ l e => ⟨l,by simpa using e,Category.id_comp _⟩

lemma Generated.comp {T : CommAlgCat.{0} k} {f : R ⟶ S} {g : S ⟶ T}
    (hf : Generated f) (hg : Generated g) : Generated (f ≫ g) := by
  intro _ h
  filter_upwards [hg h,hf (g ≫ h)] with v q p l e
  obtain ⟨j,hj,hj'⟩ := p l (by rwa [← Category.assoc])
  obtain ⟨k,hk,hk'⟩ := q j hj
  exact ⟨_,hk,by rw [Category.assoc,hk',hj']⟩

variable {f : R ⟶ S}

lemma generated_principal {a} (h : IsPrincipal f.op a) : Generated f := by
  intro T g
  have u : IsUnit ((f ≫ g) a) := h.map_unit.map g.hom
  filter_upwards [sees_unit u] with v hv l e
  obtain ⟨g',hg⟩ := h.exists_lift l (hv _ (ConcreteCategory.congr_hom e.symm a))
  refine ⟨g',?_,hg⟩
  have := h.epi
  rw [← cancel_epi f,← Category.assoc,hg,e]

lemma generated_free (h : PositiveFree f.op) : Generated f := by
  let := f.hom.toRingHom.toAlgebra
  obtain ⟨n,⟨b⟩⟩ : ∃ n : ℕ, Nonempty (Module.Basis (Fin (n+1)) R S) := h
  intro T g
  filter_upwards [sees_count (fun i => g (b i))]
  rintro v ⟨c,hc⟩ l e
  let k' (x : S) := ∑ i, l (b.repr x i) * c i
  have hk x : v.f (k' x) = g x := by
    have eq (a : R) : v.f (l a) = g (algebraMap _ _ a) := ConcreteCategory.congr_hom e.symm a
    unfold k'
    simp_rw [map_sum,map_mul,hc,eq,← map_mul,← map_sum,← Algebra.smul_def]
    rw [b.sum_repr]
  let k'' : S →ₐ[k] v.A := {
    toFun := k'
    map_zero' := v.inj (by simp [hk])
    map_one' := v.inj (by simp [hk])
    map_add' _ _ := v.inj (by simp [hk])
    map_mul' _ _ := v.inj (by simp [hk])
    commutes' _ := v.inj (by simp [hk]) }

  refine ⟨CommAlgCat.ofHom k'', ?_, ?_⟩
  · ext x; exact (hk x).symm
  · ext x; exact v.inj ((hk _).trans (ConcreteCategory.congr_hom e x))

variable {D : Display k} [IsSite D] {X : D.Test}

lemma leaf {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} (h : Locally X P) :
    Locally X (fun _ f => ∃ Y, ∃ g : Y ⟶ X, Cartesian g ∧ Generated (baseMap g).unop ∧ P g ∧
      ∃ l, l ≫ g = f) := by
  have H := h.induction (fun Y f =>
    Locally Y (fun _ j => ∃ Z, ∃ g : Z ⟶ Y, Cartesian g ∧ Generated (baseMap g).unop ∧ P (g ≫ f) ∧
      ∃ l, l ≫ g = j)) ?_ ?_
  · simpa using H
  · intro Y f _ p
    exact .all (fun _ j => ⟨_,𝟙 Y, Cartesian.id _, by rw [baseMap_id, unop_id]; exact generated_id, by simpa using p,
      j,Category.comp_id _⟩)
  · intro Y f _ c ih
    apply c.covering.locally_trans
    intro i
    refine (ih i).mono ?_
    rintro _ _ ⟨Z,g,cg,hg,p,l,rfl⟩
    refine ⟨_,g ≫ c.f i, cg.comp (c.cartesian i), ?_,by rwa [Category.assoc], l, by rw [Category.assoc]⟩
    rw [baseMap_comp, unop_comp]
    refine Generated.comp ?_ hg
    rcases c.basic with ⟨_,_,h⟩|⟨_,h⟩
    · exact generated_principal (h i)
    · exact generated_free (h i)

lemma sprout {P : ∀ {B}, (S ⟶ B) → Prop}
    (h : Locally (terminalTest (op S)) (fun _ j => P (baseMap j).unop))
    (g : S ⟶ R) (hc : FppfClosed R) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → R), Ideal.span (Set.range x) = ⊤ ∧
      ∀ i, ∃ B, ∃ l : S ⟶ B, Generated l ∧ P l ∧
        ∃ j, l ≫ j = g ≫ toAway R (x i) := by
  obtain ⟨t,ht,H⟩ := ((leaf h).pull (terminalArrow g.op)).principal_finset hc
  change Finset R at t
  refine ⟨t, inferInstance, Subtype.val, by simpa using! ht, fun i => ?_⟩
  obtain ⟨Y,f,_cf,hf,p,j,e⟩ := Locally.holds
    (H i.val i.property (terminalArrow (toAway R i.val).op) (toAway_unit ..))
  exact ⟨_,_,hf,p,(baseMap j).unop,by
    rw [← unop_comp,← baseMap_comp,e,baseMap_comp]; rfl⟩

/-- Invoke eventual properties at each member of a finite principal cover. -/
lemma around {ι : Type} [Finite ι] {x : ι → R} (hx : Ideal.span (Set.range x) = ⊤)
    {P : ∀ i, Oculus (away R (x i)) → Prop}
    (h : ∀ i, ∀ᶠ w in views (away R (x i)), P i w) :
    ∀ᶠ v in views R, ∃ (a : ι → v.A) (e : ∀ i, v.f (a i) = x i),
      Ideal.span (Set.range a) = ⊤ ∧ ∀ i, P i (v.localView _ (e i)) := by
  filter_upwards [countably (fun i => localizing (h i)), sees_count x, sees_span _ hx]
  rintro v hv ⟨a,ea⟩ H
  exact ⟨a,ea,H _ ea,fun i => hv i _ _⟩

lemma local_factor {x : R} (v : Oculus R) (a : v.A) (e : v.f a = x)
    {g : S ⟶ R} (j : S ⟶ v.A) (h : g = j ≫ v.f) :
    g ≫ toAway R x = (j ≫ toAway _ a) ≫ (v.localView _ e).f := by
  rw [Category.assoc,localView_comm, h, Category.assoc]

lemma terminal_cover {ι : Type} [Finite ι] {x : ι → R} (hx : Ideal.span (Set.range x) = ⊤) :
    Covering (fun i => terminalArrow (toAway R (x i)).op) :=
  BasicCover.covering (X := terminalTest (op R)) {
    ι := ι
    Y _ := terminalTest _
    f i := terminalArrow (toAway R (x i)).op
    cartesian _ := terminal_cartesian _
    basic := Or.inl ⟨x,hx,fun _ => principal_toAway ..⟩ }

end Oculus
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
