module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Criterion

/-!
# Linear projections to projective space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace Dimension

open TopologicalSpace Order

variable {A : Scheme.{0}} [NoetherianSpace A] {ι : Type*}

lemma cover_aux (U : ι → A.Opens)
    (h : ∀ s : Set A, s.Finite → ∃ i, ∀ x ∈ s, x ∈ U i)
    {n : ℕ} {Z : Set A} (hz : IsClosed Z) (ht : ∀ x ∈ Z, height x < n) :
    ∃ v : Fin n → ι, ∀ x ∈ Z, ∃ j, x ∈ U (v j) := by
  induction n generalizing Z with
  | zero =>
    refine ⟨Fin.elim0, fun x hx => ?_⟩
    simpa using ht x hx
  | succ n ih =>
    obtain ⟨D,hf,hc,hir,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hz
    choose p hp using fun d hd => QuasiSober.sober (hir d hd) (hc d hd)
    have := hf.to_subtype
    obtain ⟨i,hi⟩ := h _ (Set.finite_range (fun d : D => p d.val d.property))
    have ht' : ∀ x ∈ Z ∩ (U i : Set A)ᶜ, height x < n := by
      rintro x ⟨hx,hx'⟩
      rw [e] at hx
      obtain ⟨d,hd,hxd⟩ := hx
      have hlt : x < p d hd :=
        lt ((hp d hd).specializes hxd) (by
          rintro rfl
          exact hx' (hi _ ⟨⟨d,hd⟩,rfl⟩))
      have b := ht _ (e.symm ▸ (show p d hd ∈ ⋃₀ D from ⟨d,hd,(hp d hd).mem⟩))
      by_contra! bad
      exact b.not_ge (by rw [Nat.cast_succ]; exact (add_le_add_left bad _).trans (height_add_one_le hlt))
    obtain ⟨v,hv⟩ := ih (hz.inter (U i).isOpen.isClosed_compl) ht'
    refine ⟨Fin.cons i v, fun x hx => ?_⟩
    by_cases hx' : x ∈ U i
    · exact ⟨0, hx'⟩
    obtain ⟨j,hj⟩ := hv _ ⟨hx,hx'⟩
    exact ⟨j.succ, by simpa using hj⟩

lemma cover (U : ι → A.Opens)
    (h : ∀ s : Set A, s.Finite → ∃ i, ∀ x ∈ s, x ∈ U i)
    {n : ℕ} (hn : topologicalKrullDim A ≤ n) :
    ∃ v : Fin (n+1) → ι, ∀ x, ∃ j, x ∈ U (v j) := by
  rw [points, ← WithBot.coe_natCast] at hn
  simpa using cover_aux U h (n := n+1) isClosed_univ
    (fun x _ => (WithBot.coe_le_coe.mp ((height_le_krullDim x).trans hn)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self n))

end Dimension

variable {ι κ : Type} [Fintype ι]
variable {K : Type} [Field K]

namespace LineBundle

variable {X : Sch R} {L : LineBundle X}

def intSection (s : ι → L.Section) (a : ι → ℤ) : L.Section where
  app x := ∑ i, a i • (s i).app x
  naturality _ _ _ := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, (s i).naturality]

lemma intSection_eq (s : ι → L.Section) (a : ι → ℤ) :
    intSection s a = ∑ i, (a i : R) • s i := by
  ext _ _ _ x
  change (∑ i, a i • (s i).app x) = L.evalSection x _
  rw [map_sum]
  simp [Int.cast_smul_eq_zsmul]
  rfl

section

open Filter

variable {X : Sch K} {L : LineBundle X} [CharZero K]

lemma eventually_perturb (s t : L.Section) (p : X.scheme.left)
    (h : p ∈ s.basicOpen.opens ∨ p ∈ t.basicOpen.opens) :
    ∀ᶠ n : ℤ in cofinite, p ∈ (s + (n : K) • t).basicOpen.opens := by
  obtain ⟨F,_,b,x,rfl⟩ := Sch.exists_support_field p
  simp only [← Sch.OpenSub.contains_local, Section.mem_basicOpen_field, Section.add_app,
    Section.smul_app] at h ⊢
  by_cases ht : t.app x = 0
  · simp [ht,h.resolve_right (not_not.mpr ht)]
  rw [eventually_cofinite]
  apply Set.Subsingleton.finite
  simp only [ne_eq, not_not]
  intro m hm n hn
  apply Int.cast_injective (α := K)
  exact b.injective (smul_left_injective F ht (add_left_cancel (hm.trans hn.symm)))

lemma Generated.exists_avoiding {s : ι → L.Section} (h : Generated s)
    (D : Set X.scheme.left) (hD : D.Finite) :
    ∃ a, ∀ p ∈ D, p ∈ (intSection s a).basicOpen.opens := by
  classical
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ hp => hp.elim⟩
  | @insert p D _ hD ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨i,hi⟩ := generated_iff_cover.mp h p
    have hb : ∀ᶠ n : ℤ in cofinite, ∀ q ∈ insert p D,
        q ∈ (intSection s a + (n : K) • s i).basicOpen.opens := by
      rw [eventually_all_finite (hD.insert p)]
      rintro q (rfl|hq)
      · exact eventually_perturb _ _ _ (.inr hi)
      · exact eventually_perturb _ _ _ (.inl (ha _ hq))
    obtain ⟨n,hn⟩ := hb.exists
    refine ⟨fun j => a j + if i = j then n else 0, ?_⟩
    simpa [intSection_eq, add_smul, Finset.sum_add_distrib, apply_ite Int.cast, ite_smul]
      using hn


lemma Generated.exists_cover [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom]
    {s : ι → L.Section} (h : Generated s) :
    ∃ A : Fin (X.dim+1) → ι → ℤ, Generated (fun i => intSection s (A i)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  have : AlgebraicGeometry.IsNoetherian X.scheme.left := ⟨⟩
  obtain ⟨A,hA⟩ := Dimension.cover _ h.exists_avoiding ((X.tdim_le_iff _).mpr le_rfl)
  exact ⟨A, generated_iff_cover.mpr hA⟩

end

lemma Generated.finite_toPS [Finite κ] {s : κ → L.Section}
    (h : Generated s) (ha : L.IsAmpleClosed) : IsFinite h.toPS.scheme.left := by
  rw [IsFinite.iff_isProper_and_isAffineHom]
  have : IsProper (h.toPS.scheme.left ≫ (PS R κ).scheme.hom) := by
    rw [Over.w]
    exact ha.isProper
  refine ⟨IsProper.of_comp _ (PS R κ).scheme.hom,
    isAffineHom_of_forall_exists_isAffineOpen _ (fun p => ?_)⟩
  obtain ⟨i,hi⟩ := PS.isAtlas R κ p
  refine ⟨_,hi,(PS.aff R i).isAffineOpen,?_⟩
  have e : (s i).basicOpen = (PS.coord R i).basicOpen.pull h.toPS :=
    Sch.OpenSub.ext fun x => (h.inChart_iff x i).symm
  rw [← openPS, ← Sch.OpenSub.opens_pull, ← e]
  exact ha.isAffineOpen _

end LineBundle

namespace PS

open LineBundle

variable {X Y : Sch R}

def form (σ : X ⟶ PS R ι) (a : ι → ℤ) : ((hyperplane R ι).pull σ).Section :=
  intSection (fun i => (coord R i).pull σ) a

/-- Everywhere-defined linear projection. -/
structure Regular (σ : X ⟶ PS R ι) (A : κ → ι → ℤ) : Prop where
  generated : Generated (fun i => form σ (A i))

namespace Regular

variable {σ : X ⟶ PS R ι} {A : κ → ι → ℤ} (h : Regular σ A)

def toPS (h : Regular σ A) : X ⟶ PS R κ :=
  Generated.toPS h.generated

include h

lemma bc (a : R →+* S) : Regular (σ.bc a) A :=
  ⟨Generated.bc h.generated a⟩

lemma pull (u : Y ⟶ X) : Regular (u ≫ σ) A :=
  ⟨Generated.pull h.generated u⟩

lemma bc_toPS (a : R →+* S) : (h.bc a).toPS = h.toPS.bc a := rfl

lemma pull_toPS (u : Y ⟶ X) : (h.pull u).toPS = u ≫ h.toPS := rfl

lemma finite [Finite κ] [hs : IsClosedImmersion σ.scheme.left] :
    IsFinite h.toPS.scheme.left :=
  Generated.finite_toPS h.generated
    (((presents R ι).isVeryAmpleClosed.pull σ hs).isAmpleClosed)

lemma coords {f : R →+* S} {x : X.pt f} {v : ι → S}
    (hv : Point.Coords (σ.app _ x) v) :
    Point.Coords (h.toPS.app _ x) (fun i => (fun j => (A i j : S)) ⬝ᵥ v) := by
  refine ⟨((Generated.rep h.generated x).equiv.trans hv.frame.coord), fun i => ?_⟩
  refine (congrArg hv.frame.coord ((Generated.rep h.generated x).equiv_coord i)).trans ?_
  change hv.frame.coord (∑ j, A i j • Point.coord (σ.app _ x) j) = _
  simp [hv.frame_coord, dotProduct]

end Regular

lemma proper_of_closed (σ : X ⟶ PS R ι) [IsClosedImmersion σ.scheme.left] :
    IsProper X.scheme.hom := by
  rw [← Over.w σ.scheme]
  infer_instance

variable {X : Sch K}

lemma exists_regular [CharZero K] (σ : X ⟶ PS K ι) [IsClosedImmersion σ.scheme.left] :
    ∃ A : Fin (X.dim+1) → ι → ℤ, Regular σ A := by
  have := proper_of_closed σ
  obtain ⟨A,h⟩ := Generated.exists_cover (Generated.pull (generated K ι) σ)
  exact ⟨A,⟨h⟩⟩

lemma Regular.surjective {σ : X ⟶ PS K ι} [IsClosedImmersion σ.scheme.left]
    [Finite κ] [Nonempty X.scheme.left] {A : κ → ι → ℤ} (h : Regular σ A)
    (d : Nat.card κ = X.dim + 1) :
    Surjective h.toPS.scheme.left := by
  have : Nonempty κ := (Nat.card_pos_iff.mp (by omega)).1
  have := proper_of_closed σ
  have := integral κ K
  have := h.finite
  have := smoothOfRelativeDimension K κ
  have e := (PS K κ).topologicalKrullDim_eq (Nat.card κ - 1)
  rw [d, Nat.add_sub_cancel] at e
  have : IsDominant h.toPS.scheme.left := by
    by_contra hn
    exact (Dimension.lt_of_not_dom _ hn e.le).ne X.tdim_eq
  infer_instance

end PS

open Filter LineBundle

namespace RingNet

variable {X : Sch R} {L : LineBundle X} {s : κ → L.Section}

lemma generated_bc_iff (a : R →+* S) :
    Generated (fun i => (s i).bc a) ↔
      X.bcProj a ⁻¹ᵁ ⊤ ≤ X.bcProj a ⁻¹ᵁ (⨆ i, (s i).basicOpen.opens) := by
  simp only [generated_iff_cover, Section.basicOpen_bc, Sch.OpenSub.opens_bc, Scheme.Hom.preimage_iSup]
  exact ⟨fun h p _ => TopologicalSpace.Opens.mem_iSup.mpr (h p),
    fun h p => TopologicalSpace.Opens.mem_iSup.mp (h (show p ∈ _ from trivial))⟩

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

variable {D : RingNet I S} {a : R →+* S} (b : D.Base a)

lemma Base.eventually_generated [QuasiCompact X.scheme.hom]
    (h : Generated (fun i => (s i).bc a)) :
    ∀ᶠ j in atTop, Generated (fun i => (s i).bc (b.of j)) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  exact (b.eventually_le_open _ _ isCompact_univ ((generated_bc_iff _).mp h)).mono
    fun _ => (generated_bc_iff _).mpr

lemma Base.eventually_regular [QuasiCompact X.scheme.hom] {σ : X ⟶ PS R ι} {A : κ → ι → ℤ}
    (h : PS.Regular (σ.bc a) A) :
    ∀ᶠ j in atTop, PS.Regular (σ.bc (b.of j)) A :=
  (b.eventually_generated (s := fun i => PS.form σ (A i)) h.generated).mono fun _ hj => ⟨hj⟩

omit [Fintype ι] in
private lemma realize {r : R →+* S} {k : S →+* K} {a : R →+* K} (ha : k.comp r = a)
    {G : GS K} {H : GS R} (σ : G.space ⟶ PS K ι)
    (e : H.bc a ≅ G)
    (τ : H.space.bc r ⟶ (PS R ι).bc r)
    (h : τ.bcMap k ha = e.hom.space ≫ σ) :
    ∃ e' : (H.bc r).bc k ≅ G, e'.hom.space ≫ σ = τ.bc k := by
  subst a
  exact ⟨e,h.symm⟩

omit [Fintype ι] in
/-- Spread out the embedded variety as an embedded abelian scheme. -/
lemma eventually_projective [CharZero K] [Finite ι] (D : RingNet I K)
    (G : GS K) [G.IsAV] (σ : G.space ⟶ PS K ι) [IsClosedImmersion σ.scheme.left] :
    ∀ᶠ i in atTop, ∃ (H : GS (D.obj i)) (e : H.bc (D.ι i) ≅ G)
      (τ : H.space ⟶ PS (D.obj i) ι),
      H.AbDim G.dim ∧ IsClosedImmersion τ.scheme.left ∧ e.hom.space ≫ σ = τ.bc (D.ι i) := by
  obtain ⟨i,H,h,⟨e⟩⟩ := (D.eventually_abDim G).exists
  have fp : (PS (D.obj i) ι).FP := ⟨inferInstance,inferInstance,inferInstance⟩
  have : IsIso e.hom.space.scheme.left := (GS.isIso_scheme_iff e.hom).mpr inferInstance
  have hc : IsClosedImmersion (e.hom.space ≫ σ).scheme.left := by
    rw [Sch.scheme_comp, Over.comp_left]; infer_instance
  apply Base.eventually_tail (i := i)
  refine (spreadable_isClosedImmersion.eventually_hom (D.tailBase i) h.fp fp _ hc).mono ?_
  rintro j ⟨τ,c,et⟩
  obtain ⟨e',he⟩ := realize _ σ e τ et
  exact ⟨H.bc (D.map j.le), e', τ, h.bc _, c, he⟩

end RingNet
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
