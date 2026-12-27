module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Induction
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Reduction to components

In dimension at most one, distinct irreducible components meet
only at closed points. The induction principle `components` reduces
a property of schemes finite over a fixed base to the integral and
zero-dimensional cases, provided the property descends along pairs
of finite maps satisfying `Duo`.
-/

/-!
## Support on closed points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box.Kummer
open AlgebraicGeometry CategoryTheory Land Set TopologicalSpace

variable {X Y : Land} {K : Type} [Field K] [Countable K]

/-- Generic points (here in quotes): any point which isn't closed. -/
def Wild (x : X.Pt) : Prop := ¬ IsClosed {x.top}

open Topology

lemma finite_closed_locus (s : Set X.scm) (hs : IsConstructible s)
    (c : ∀ x ∈ s, IsClosed {x}) : s.Finite := by
  -- As in Mathlib's induction principle for a basis
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun _ a _ b => ⟨a.1.union b.1, a.2.union b.2⟩,
      fun _ a _ b => ⟨a.1.inter b.1,a.2.inter_isOpen b.2 b.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty,.empty⟩
  | top_mem => exact ⟨isOpen_univ,.univ⟩
  | sup _ _ _ _ a b =>
    exact (a fun x hx => c x (.inl hx)).union (b fun x hx => c x (.inr hx))
  | sdiff U u V v =>
    obtain ⟨S,f,d,r,e⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible v.1.isClosed_compl
    have := f.to_subtype
    refine (finite_range (fun i : S => (r i i.2).genericPoint)).subset ?_
    rintro x ⟨a,b⟩
    obtain ⟨i,h,z⟩ : x ∈ ⋃₀ S := by rw [← e]; exact b
    have g := (r i h).isGenericPoint_genericPoint (d i h)
    have m := g.specializes z
    have l : (r i h).genericPoint ∈ Vᶜ := by rw [e]; exact ⟨i,h,g.mem⟩
    have n := m.mem_closed (c _ ⟨m.mem_open u.1 a,l⟩) rfl
    exact ⟨⟨i,h⟩,(mem_singleton_iff.mp n).symm⟩

lemma finite_support {g : X ⟶ spec K} (k : Ft g) {s : Set X.scm} (hs : IsConstructible s)
    (c : ∀ x ∈ s, IsClosed {x}) :
    ∃ (Z : Land) (i : Z ⟶ X), Cl i ∧ FinMap (i ≫ g) ∧
      ∀ x : X.Pt, x.top ∈ s → x ∈ range i := by
  have f := finite_closed_locus s hs c
  have d : IsClosed s := by simpa using f.isClosed_biUnion c
  obtain ⟨Z,i,h,-,e⟩ := X.closed_reduced ⟨s,d⟩
  change range i.scm = s at e
  refine ⟨Z,i,h,?_,fun x a => (h.ft.mem_range x).mpr (by rwa [e])⟩
  have b := f.preimage i.scm.isEmbedding.injective.injOn
  rw [← e,preimage_range] at b
  have := h.ft.comp k
  have : LocallyQuasiFinite (i ≫ g).scm := .of_finite_preimage_singleton _
    (fun _ => b.subset (subset_univ _))
  have : IsLocallyArtinian (spec K).scm := inferInstanceAs (IsLocallyArtinian (Spec (.of K)))
  exact IsFinite.of_locallyQuasiFinite _

end Box.Kummer
end BSD.Moon

/-!
## Splitting away from closed points
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Set

variable {X Y Z X' Y' Z' : Land} {f : Y ⟶ X} {g : Z ⟶ X}

lemma Wild.map {y : Y.Pt} (w : Wild y) (hf : LQF f) : Wild (f y) := by
  intro h
  rw [apply_top] at h
  let s := f.scm ⁻¹' {f.scm y.top}
  have c : IsClosed s := h.preimage f.scm.continuous
  have : DiscreteTopology s := (f.scm.isDiscrete_preimage_singleton _).1
  have d := c.isClosedMap_subtype_val {⟨y.top,rfl⟩} isClosed_singleton
  rw [image_singleton] at d
  exact w d

lemma lift_one {a : Y' ⟶ Y} {b : Y' ⟶ X'} {k : X' ⟶ X} (p : PB a b f k)
    {x : X'.Pt} (h : ∃! y, f y = k x) : ∃! y, b y = x := by
  obtain ⟨y,e,u⟩ := h
  obtain ⟨z,rfl,rfl⟩ := p.exists_pt y x e
  exact ⟨z,rfl,fun t d => p.pt_ext (u _ ((p.apply t).trans (congrArg _ d))) d⟩

/-- Binary split (singleton fiber over each nonclosed point). -/
structure Duo (f : Y ⟶ X) (g : Z ⟶ X) : Prop where
  left : FinMap f
  right : FinMap g
  one : ∀ x, Wild x →
    ((∃! y, f y = x) ∧ x ∉ range g) ∨ ((∃! z, g z = x) ∧ x ∉ range f)

lemma Duo.bc (d : Duo f g) {k : X' ⟶ X} (hk : LQF k)
    {a : Y' ⟶ Y} {f' : Y' ⟶ X'} (p : PB a f' f k)
    {b : Z' ⟶ Z} {g' : Z' ⟶ X'} (q : PB b g' g k) :
    Duo f' g' where
  left := d.left.bc p
  right := d.right.bc q
  one x w := by
    rcases d.one _ (w.map hk) with h|h
    · exact .inl ⟨lift_one p h.1,fun e => h.2 ((q.mem_range x).mp e)⟩
    · exact .inr ⟨lift_one q h.1,fun e => h.2 ((p.mem_range x).mp e)⟩

lemma duo_solo (hf : FinMap f) (w : ∀ x, Wild x → ∃! y, f y = x) :
    ∃ (Z : Land) (g : Z ⟶ X), (∀ _ : Z.Pt, False) ∧ Duo f g := by
  obtain ⟨Z,g,h,e⟩ := X.closed ⊥
  have b (x) : x ∉ range g := by rw [e]; exact id
  exact ⟨Z,g,fun z => b _ ⟨z,rfl⟩,hf,h.finMap,fun x t => .inl ⟨w x t,b x⟩⟩

end Box.Kummer
end BSD.Moon

/-!
## Breaking up curves
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory AlgebraicGeometry Land Set TopologicalSpace

variable {X : Land} {x : X.Pt}

lemma Wild.component (w : Wild x) (d : topologicalKrullDim X.scm ≤ 1)
    {s : Set X.scm} (c : IsClosed s) (i : IsIrreducible s) (h : x.top ∈ s) :
    closure {x.top} = s := by
  let k (y : X.scm) : IrreducibleCloseds X.scm :=
    ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  rcases Order.krullDim_le_one_iff.mp d (k x.top) with l|l
  · refine False.elim (w (isClosed_of_closure_subset ?_))
    intro y e
    have u : k y ≤ k x.top := closure_minimal (singleton_subset_iff.mpr e) isClosed_closure
    exact ((specializes_iff_mem_closure.mpr e).antisymm
      (specializes_iff_mem_closure.mpr ((l u) (subset_closure rfl)))).symm.eq
  · have u : k x.top ≤ (⟨s,i,c⟩ : IrreducibleCloseds X.scm) :=
      closure_minimal (singleton_subset_iff.mpr h) c
    exact Subset.antisymm u (l u)

lemma Wild.generic (w : Wild x) (d : topologicalKrullDim X.scm ≤ 1)
    [IrreducibleSpace X.scm] : x.top = genericPoint X.scm :=
  (show IsGenericPoint x.top univ from w.component d isClosed_univ (IrreducibleSpace.isIrreducible_univ _) trivial).eq
    (genericPoint_spec _)

lemma pieces (d : topologicalKrullDim X.scm ≤ 1) (w : Wild x) :
    ∃ (Y Z : Land) (i : Y ⟶ X) (j : Z ⟶ X),
      AlgebraicGeometry.IsIntegral Y.scm ∧ Duo i j ∧ Cl j ∧ x.top ∉ range j.scm := by
  obtain ⟨S,f,c,a,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (α := X.scm) isClosed_univ
  let T := {s ∈ S | x.top ∉ s}
  have t := (f.subset (show T ⊆ S from fun _ h => h.1)).isClosed_biUnion (fun s h => c s h.1)
  obtain ⟨Y,i,u,r,h⟩ := X.closed_reduced ⟨_, isClosed_closure (s := {x.top})⟩
  obtain ⟨Z,j,v,-,k⟩ := X.closed_reduced ⟨_,t⟩
  change range i.scm = closure {x.top} at h
  change range j.scm = ⋃ s ∈ T, s at k
  refine ⟨Y,Z,i,j,?_,⟨u.finMap,v.finMap,?_⟩,v,?_⟩
  · have : IrreducibleSpace Y.scm := by
      rw [i.scm.isEmbedding.toHomeomorph.irreducibleSpace_iff,
        ← isIrreducible_iff_irreducibleSpace,h]
      exact isIrreducible_singleton.closure
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · intro y wy
    by_cases l : y ∈ range i
    · left; refine ⟨?_,?_⟩
      · obtain ⟨z,rfl⟩ := l; exact ⟨z,rfl, fun _ b => u.injective b⟩
      rw [u.ft.mem_range,h] at l
      rw [v.ft.mem_range,k]
      intro p
      obtain ⟨s,b,m⟩ := mem_iUnion₂.mp p
      apply b.2
      rw [← wy.component d (c s b.1) (a s b.1) m,
        wy.component d isClosed_closure isIrreducible_singleton.closure l]
      exact subset_closure rfl
    · right; refine ⟨?_,l⟩
      rw [u.ft.mem_range,h] at l
      have p : y ∈ range j := by
        rw [v.ft.mem_range,k]
        obtain ⟨s,b,m⟩ : y.top ∈ ⋃₀ S := by rw [← e]; trivial
        exact mem_iUnion₂.mpr ⟨s,⟨b,fun n => l ((w.component d (c s b)
          (a s b) n).symm ▸ m)⟩,m⟩
      obtain ⟨z,rfl⟩ := p
      exact ⟨z,rfl,fun _ b => v.injective b⟩
  · rw [k]
    intro p
    obtain ⟨_,b,m⟩ := mem_iUnion₂.mp p
    exact b.2 m

/-- Curve induction by components, for finite schemes over a base. -/
lemma components {S : Land} (P : ∀ {X}, (X ⟶ S) → Prop)
    (dim : ∀ {X} (f : X ⟶ S), FinMap f → topologicalKrullDim X.scm ≤ 1)
    (points : ∀ {X} (f : X ⟶ S), FinMap f → (∀ x : X.Pt, ¬ Wild x) → P f)
    (duo : ∀ {X} (f : X ⟶ S), FinMap f → ∀ {Y Z : Land} {i : Y ⟶ X} {j : Z ⟶ X},
      Duo i j → P (i ≫ f) → P (j ≫ f) → P f)
    (whole : ∀ {X} (f : X ⟶ S), FinMap f → AlgebraicGeometry.IsIntegral X.scm → P f)
    (f : X ⟶ S) (hf : FinMap f) : P f := by
  suffices ∀ s : Closeds X.scm, ∀ {W : Land} (g : W ⟶ X), Cl g →
      range g.scm ⊆ (s : Set X.scm) → P (g ≫ f) from
    this ⊤ (𝟙 X) (Cl.id _) (subset_univ _)
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro W g h sub
    have k := h.finMap.comp hf
    by_cases t : ∃ x : W.Pt, Wild x
    · obtain ⟨x,w⟩ := t
      obtain ⟨Y,Z,i,j,a,b,c,e⟩ := pieces (dim _ k) w
      apply duo _ k b (whole _ (b.left.comp k) a)
      have := c.comp h
      let U : Closeds X.scm := ⟨_,(j ≫ g).scm.isClosedEmbedding.isClosed_range⟩
      have l : U < s := by
        apply lt_of_le_not_ge
        · intro y m
          change y ∈ range (j ≫ g).scm at m
          rw [comp_scm] at m
          obtain ⟨y,rfl⟩ := m
          exact sub ⟨_,rfl⟩
        · intro m
          have r : g.scm x.top ∈ range (j ≫ g).scm := m (sub ⟨_,rfl⟩)
          rw [comp_scm] at r
          obtain ⟨z,n⟩ := r
          exact e ⟨z,g.scm.isEmbedding.injective n⟩
      exact ih U l _ this (Subset.refl _)
    · exact points _ k (not_exists.mp t)

end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
