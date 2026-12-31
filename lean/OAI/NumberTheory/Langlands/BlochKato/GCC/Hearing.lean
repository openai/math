module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Playbook
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.Continuous
import all OAI.NumberTheory.Langlands.BlochKato.GCC.Palette

/-! # Row traces have same range -/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open MeasureTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
open _root_.MeasureTheory FRep Palette

section char
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] {X : FRep ℂ G}

omit [IsTopologicalGroup G] in
lemma char_star (c : X.IsContinuous) (g : G) : star (X.char g) = X.dual.char g := by
  obtain ⟨U,i⟩ := c.unitary
  rw [char_dual,i.char,U.char_rep,U.char_inv]
  rfl

variable [MeasurableSpace G] [BorelSpace G]

lemma char_vanish (c : X.IsContinuous) (s : X.Simple) (e : ¬ X.Iso 1) :
    μ G ⟨_,c.continuous_char⟩ = 0 := by
  have v a x : μ G (view c a x) = 0 := by
    let f : X.Hom 1 := ⟨(μ G).toLinearMap ∘ₗ view c a,fun g =>
      LinearMap.ext fun x =>
        rotate _ _ g (view_ρ c a x g)⟩
    have : f = 0 := by
      by_contra ne
      exact e ((s.homDim_pos_iff simple_one).mp
        (s.embeds_iff.mp ⟨_,s.injective ne⟩))
    exact DFunLike.congr_fun this x
  let b := Module.finBasis ℂ X
  have h : (⟨_,c.continuous_char⟩ : C(G,ℂ)) =
      ∑ i, view c (b.coord i) (b i) := by
    apply ContinuousMap.ext; intro g
    rw [ContinuousMap.sum_apply]
    change LinearMap.trace ℂ X (X.ρ g) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
    simp only [Matrix.diag_apply,LinearMap.toMatrix_apply]
    rfl
  rw [h, map_sum]
  simp [v]

lemma μ_char (c : X.IsContinuous) : (∫ g, X.char g ∂haarProb G) = X.homDim 1 := by
  refine c.unitary.semisimple.induction (P := fun X : FRep ℂ G => X.IsContinuous →
    (∫ g, X.char g ∂haarProb G) = X.homDim 1) ?_ ?_ ?_ c
  · intro U V i h c
    rw [← i.homDim (.refl _),← i.char]
    exact h (i.isContinuous_iff.mpr c)
  · simp
  · intro U V s _ h c
    have u := c.of_embeds (ses_prod ..).embeds
    have v := c.of_embeds ((ses_prod ..).embeds.trans (prod_comm ..).embeds)
    rw [homDim_prod_left,char_prod]
    have hu := Palette.integrable ⟨_,u.continuous_char⟩
    have hv := Palette.integrable ⟨_,v.continuous_char⟩
    simp only [Pi.add_apply]
    rw [integral_add (f := U.char) (g := V.char) hu hv,h v,Nat.cast_add]
    congr 1
    by_cases i : U.Iso 1
    · rw [i.homDim (.refl _),simple_one.homDim_self,i.char]
      simp
    · rw [s.homDim_zero simple_one i,Nat.cast_zero]
      exact char_vanish u s i

end char

lemma linear_eq {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (s : Set C(Z, ℂ)) (ones : 1 ∈ s)
    (mul : ∀ f ∈ s, ∀ g ∈ s, f*g ∈ s) (st : ∀ f ∈ s, star f ∈ s)
    (sep : ∀ x y : Z, (∀ f ∈ s, f x = f y) → x = y)
    (l r : C(Z, ℂ) →L[ℂ] ℂ) (eq : ∀ f ∈ s, l f = r f) (f) : l f = r f := by
  let M := Submodule.span ℂ s
  have sub : s ⊆ M := Submodule.subset_span
  let S : StarSubalgebra ℂ C(Z, ℂ) :=
    { carrier := M
      add_mem' := M.add_mem
      algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact M.smul_mem _ (sub ones)
      mul_mem' := by
        intro x y hx hy
        induction hx, hy using Submodule.span_induction₂ with
        | mem_mem => exact sub (mul _ (by assumption) _ (by assumption))
        | zero_left => rw [zero_mul]; exact M.zero_mem
        | zero_right => rw [mul_zero]; exact M.zero_mem
        | add_left => rw [add_mul]; exact M.add_mem ‹_› ‹_›
        | add_right => rw [mul_add]; exact M.add_mem ‹_› ‹_›
        | smul_left => rw [smul_mul_assoc]; exact M.smul_mem _ ‹_›
        | smul_right => rw [mul_smul_comm]; exact M.smul_mem _ ‹_›

      star_mem' := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem => exact sub (st _ ‹_›)
        | zero => rw [star_zero]; exact M.zero_mem
        | add => rw [star_add]; exact M.add_mem ‹_› ‹_›
        | smul => rw [star_smul]; exact M.smul_mem _ ‹_› }
  have hf : f ∈ closure (M : Set C(Z,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
    · trivial
    intro x y ne
    by_contra! h
    exact ne (sep x y fun g hg => h _ ⟨g,sub hg,rfl⟩)
  refine closure_minimal ?_ (isClosed_eq l.continuous r.continuous) hf
  exact show M ≤ l.toLinearMap.eqLocus r.toLinearMap from Submodule.span_le.mpr (fun _ => eq _)

open FRep Function TopologicalSpace
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]
variable [PeriodRings] {ι : QpBar p ≃+* ℂ}
variable {A : Label p G} {B : Label p K}
variable [GeoAPI]

public lemma hear (a : Accurate ι A) (b : Accurate ι B)
    (e : ClosureHom ℚ F) (g : KF G e) :
    ∃ k : KF K e, ∀ X, Eligible X → (A.row e X).char g = (B.row e X).char k := by
  borelize (KF G e : Type) (KF K e : Type)
  let I := {X : FRep (QpBar p) (AbsGal F) // Eligible X}
  let u : KF G e → I → ℂ := fun t i => (A.row e i.1).char t
  let v : KF K e → I → ℂ := fun t i => (B.row e i.1).char t
  have cu : Continuous u := continuous_pi fun i => (a.continuous e i.2).continuous_char
  have cv : Continuous v := continuous_pi fun i => (b.continuous e i.2).continuous_char
  let Z := Set.range u ∪ Set.range v
  have : CompactSpace Z :=
    isCompact_iff_compactSpace.mp ((isCompact_range cu).union (isCompact_range cv))
  let L : C(KF G e,Z) :=
    ⟨_,cu.subtype_mk (fun t => Or.inl (Set.mem_range_self t))⟩
  let R : C(KF K e,Z) :=
    ⟨_,cv.subtype_mk (fun t => Or.inr (Set.mem_range_self t))⟩
  let χ (i : I) : C(Z,ℂ) := ⟨_,(continuous_apply i).comp continuous_subtype_val⟩
  have ext {f h : C(Z,ℂ)} (l : ∀ t, f (L t) = h (L t)) (r : ∀ t, f (R t) = h (R t)) :
      f = h := by
    apply ContinuousMap.ext
    rintro ⟨_,⟨t,rfl⟩|⟨t,rfl⟩⟩
    · exact l t
    · exact r t
  have int (f : C(Z,ℂ)) : μ _ (f.comp L) = μ _ (f.comp R) := by
    refine linear_eq (Set.range χ) ?_ ?_ ?_ ?_
      ((μ _).comp (ContinuousMap.compCLM ℂ ℂ L))
      ((μ _).comp (ContinuousMap.compCLM ℂ ℂ R)) ?_ f
    · refine ⟨⟨_,eligible_one⟩,ext (fun t => ?_) (fun t => ?_)⟩
      · exact congrFun ((a.one e).char.trans char_one) t
      · exact congrFun ((b.one e).char.trans char_one) t
    · rintro _ ⟨⟨X,x⟩,rfl⟩ _ ⟨⟨Y,y⟩,rfl⟩
      exact ⟨⟨_,x.tensor y⟩,ext
        (congrFun ((a.tensor e x y).char.trans (char_tensor ..)))
        (congrFun ((b.tensor e x y).char.trans (char_tensor ..)))⟩
    · rintro _ ⟨⟨X,x⟩,rfl⟩
      exact ⟨⟨_,x.dual⟩,ext
        (fun t => (congrFun (a.dual e x).char t).trans
          (char_star (a.continuous e x) t).symm)
        (fun t => (congrFun (b.dual e x).char t).trans
          (char_star (b.continuous e x) t).symm)⟩
    · exact fun _ _ h => Subtype.ext (funext fun i => h _ ⟨i,rfl⟩)
    · rintro _ ⟨⟨X,x⟩,rfl⟩
      refine (μ_char (a.continuous e x)).trans (Eq.trans ?_
        (μ_char (b.continuous e x)).symm)
      rw [← Iso.homDim (.refl _) (a.one e),← Iso.homDim (.refl _) (b.one e),
        a.homDim e x eligible_one,b.homDim e x eligible_one]
  suffices h : L g ∈ Set.range R by
    obtain ⟨k,hk⟩ := h
    exact ⟨k,fun X x => congrArg (χ ⟨X,x⟩) hk.symm⟩
  by_contra n
  obtain ⟨f,r,l,-⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_range R.continuous).isClosed isClosed_singleton (Set.disjoint_singleton_right.mpr n)
  let j : C(Z,ℂ) := ⟨_,Complex.continuous_ofReal.comp f.continuous⟩
  have z : j.comp R = 0 := ContinuousMap.ext fun t => by
    simpa [j] using r (Set.mem_range_self t)
  have o : j (L g) = 1 := by simpa [j] using l (Set.mem_singleton _)
  apply zero_ne_one (α := ℂ)
  refine (μ_faithful (j.comp L) ?_ g).symm.trans o
  refine (int (j * star j)).trans ?_
  change μ _ (j.comp R * star (j.comp R)) = 0
  rw [z,zero_mul,map_zero]
