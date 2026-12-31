module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Arched.ArcCube
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSupport
import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Compact
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Trim

/-!
# Arcs over affine bases
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Sh
set_option autoImplicit false

variable {X Y : Spc}

lemma chart_bound [IsScheme X] [CompactSpace X.Pt] (P : Chart X → ℕ → Prop)
    (h : ∀ i, ∃ d, ∀ d', d ≤ d' → P i d') :
    ∃ d, ∃ s : Finset (Chart X), (∀ i ∈ s, P i d) ∧
      ∀ p : etale.Pt X, ∃ i ∈ s, p.Hit i.ι := by
  choose n hn using h
  obtain ⟨s,e⟩ := isCompact_univ (X := X.Pt) |>.elim_finite_subcover
    Chart.range Chart.isOpen_range (fun p _ => Set.mem_iUnion.mpr (Chart.cover p))
  refine ⟨s.sup n,s,fun i hi => hn i _ (Finset.le_sup hi), fun p => ?_⟩
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (e (Set.mem_univ p.loc))
  exact ⟨i,hi,(hit_immersion i.openImm.immersion p).mpr (i.range_ptMap.symm ▸ h)⟩

namespace Arched

variable [Concrete]

lemma of_chart [IsScheme X] [CompactSpace X.Pt] (f : X ⟶ Y) (ℓ : ℕ) (abs : Prop)
    (h : ∀ i : Chart X, ∃ d, ∀ {A : Sh etale X} {n : ℕ},
      A.Supported i.ι → A.Killed (ℓ^n) → A.Constructible → A.Arc f d abs) :
    ∃ d, Arched f ℓ d abs := by
  classical
  obtain ⟨d,s,w,g⟩ := chart_bound (fun i : Chart X => fun d =>
    ∀ {A : Sh etale X} {n : ℕ}, A.Supported i.ι → A.Killed (ℓ^n) →
      A.Constructible → A.Arc f d abs) (fun i =>
      let ⟨n,hn⟩ := h i; ⟨n,fun _ e _ _ a k c => (hn a k c).mono e⟩)
  refine ⟨d,?_⟩
  intro n A k c
  have a : ∀ p : etale.Pt X, (¬ ∃ i ∈ s, p.Hit i.ι) → Subsingleton (A.pt p) :=
    fun p hp => (hp (g p)).elim
  clear g
  induction s using Finset.induction_on generalizing A with
  | empty => exact Blank.arc (fun p => a p (by simp))
  | @insert i s _ ih =>
    have hi := Site.Spatial.chart (S := etale) i.openImm
    refine (A.rim_ses hi).arc (w i (Finset.mem_insert_self ..) (A.supported_cut hi)
      (k.cut hi) (c.sub _ (A.injective_uncut hi)))
      (ih (fun j hj => w j (Finset.mem_insert_of_mem hj)) (k.rim hi) (c.rim hi) ?_)
    intro p hp
    by_cases e : p.Hit i.ι
    · exact A.rim_hit hi e
    have := a p (by simpa [e] using hp)
    exact ((A.cutSub hi).surjective p).subsingleton

variable [ProperBC] [LynFacts] [LynBeam] [ChowLemma]
variable {R : CommAlgCat.{0} ℤ} {f : X ⟶ Spec R} {ℓ : ℕ} [Fact ℓ.Prime]

theorem affine (hf : Proper f) (inv : InvertibleOn (Spec R) ℓ) :
    ∃ d, Arched f ℓ d (IsField R) := by
  have lx := hf.finiteType.locallyFiniteType
  have := lx.representable.scheme
  have := ((quasiCompact_affine f (.spec R)).mp hf.finiteType.quasiCompact).compact
  apply of_chart
  intro i
  have hi := i.openImm.immersion
  have ft : FiniteType (i.ι ≫ f) :=
    ⟨(lft_immersion hi).comp lx,
      (quasiCompact_affine _ (.spec R)).mpr (IsAffine.spec i.A).isQuasiCompact⟩
  obtain ⟨m,j,hj,e⟩ := ChowLemma.embed (.spec _) (.spec _) ft
  refine ⟨2*m,?_⟩
  intro A n s k c
  have p := ChowLemma.properCube m (Spec R)
  have l := p.finiteType.locallyFiniteType
  have := l.representable.scheme
  have b := (A.pull i.ι).extension (border hj)
  have arc := cube (abs := IsField R) inv m ((k.pull i.ι).extend (border hj))
    (b.constructible hj (c.pull _))
  refine arc.transfer (fun t => ?_) (fun hR q nq => ?_)
  · obtain ⟨a,h⟩ := compact_image hi hj hf p e.symm inv (k.pull i.ι) ⟨s,.refl _⟩ b t
    exact ⟨a,fun _ => (h _).injective⟩
  · have : q.Hit j := by
      by_contra qj
      exact not_nontrivial_iff_subsingleton.mpr (b.support q qj) nq
    obtain ⟨q,rfl⟩ := this
    obtain ⟨a,h⟩ := b.iso
    refine ⟨q.map i.ι, ?_, ?_⟩
    · exact @Function.Injective.nontrivial _ _ nq _ (h q).injective
    · rw [Site.Pt.loc_map, Site.Pt.loc_map]
      refine le_trans ?_ (dimCl_le_of_inducing i.openImm.pt.isInducing q.loc)
      have lj : LocallyFiniteType (j ≫ Cube.π m _) := (lft_immersion hj).comp l
      have d := lj.locallyFiniteExpansion.dimCl_add'
        l.locallyFiniteExpansion hR q.loc _ rfl
      exact le_trans le_self_add d.ge

end Arched

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
