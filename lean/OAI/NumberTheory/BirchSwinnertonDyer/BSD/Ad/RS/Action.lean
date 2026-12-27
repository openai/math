module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ArenaCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface

/-! # The arena action and period groups

`Slice`: an injective slice (no nontrivial overlaps).
`IsPeriod` and `FinPeriod` helpers for functions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

section
variable {R Γ : Type} [Group Γ] [MulAction Γ R]
  {s t : Set R}

def Slice (Γ : Type) [Group Γ] [MulAction Γ R] (s : Set R) : Prop :=
  ∀ ⦃x : R⦄, x ∈ s → ∀ g : Γ, g • x ∈ s → g = 1

lemma Slice.mono (h : Slice Γ s) (ht : t ⊆ s) :
    Slice Γ t := fun _ hx g hx' ↦ h (ht hx) g (ht hx')

end

namespace Arena
variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  (a : Arena R Γ)

include a

lemma continuous_smul (g : Γ) : Continuous ((g • ·) : R → R) :=
  continuous_iff_continuousAt.mpr fun x ↦ (a.hol g x).continuousAt

lemma ét_smul (g : Γ) (x : R) : ÉtAt (g • ·) x :=
  (a.hol g x).étAt (a.hol g⁻¹ _) (Eventually.of_forall fun _ ↦ inv_smul_smul ..)
    (Eventually.of_forall fun _ ↦ smul_inv_smul ..)

lemma free_eq {g h : Γ} {x : R} (he : g • x = h • x) : g = h :=
  (inv_mul_eq_one.mp (a.free x (g⁻¹*h) (by rw [mul_smul, ← he, inv_smul_smul])))

lemma continuousConstSMul : ContinuousConstSMul Γ R := ⟨a.continuous_smul⟩

lemma emb [MeasurableSpace R] [BorelSpace R] (g : Γ) :
    MeasurableEmbedding ((g • ·) : R → R) := by
  let := a.continuousConstSMul
  exact (Homeomorph.smul g).measurableEmbedding

lemma proper_local [T2Space R] (x y : R) :
    ∀ᶠ p : R × R in 𝓝 x ×ˢ 𝓝 y, ∀ g : Γ, g • p.1 = p.2 → g • x = y := by
  let := Surface.locallyCompact R
  obtain ⟨s,hs,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨t,ht,hy⟩ := exists_compact_mem_nhds y
  have h : ∀ᶠ p : R × R in 𝓝 x ×ˢ 𝓝 y,
      ∀ g ∈ {g : Γ | ∃ z ∈ s ∪ t, g • z ∈ s ∪ t}, g • p.1 = p.2 → g • x = y := by
    refine (eventually_all_finite (a.proper _ (hs.union ht))).mpr fun g _ ↦ ?_
    rw [← nhds_prod_eq]
    by_cases he : g • x = y
    · exact Eventually.of_forall fun _ _ ↦ he
    · filter_upwards [(isClosed_eq ((a.continuous_smul g).comp continuous_fst)
        continuous_snd).isOpen_compl.mem_nhds (x:=(x,y)) he] with p hp using fun h ↦ (hp h).elim
  filter_upwards [h, prod_mem_prod hx hy] with p hp hp' g he using
    hp g ⟨_,Or.inl hp'.1, by rw [he]; exact Or.inr hp'.2⟩ he

lemma exists_slice [T2Space R] (x : R) :
    ∃ s ∈ 𝓝 x, Slice Γ s := by
  obtain ⟨s,hs,h⟩ := Filter.mem_prod_same_iff.mp (a.proper_local x x)
  exact ⟨s,hs,fun y hy g hy' ↦ a.free x g (h (a:=(y,g • y)) ⟨hy,hy'⟩ g rfl)⟩

end Arena

variable {R Γ : Type} [Group Γ] [MulAction Γ R] {M N : Type*}
  {f : R → M} {h : R → N}
  {K L : Subgroup Γ}

namespace IsPeriod

lemma mono (hf : IsPeriod K f) (h : L ≤ K) :
    IsPeriod L f := fun g hg => hf g (h hg)

protected lemma prodMk (hf : IsPeriod K f) (hh : IsPeriod K h) :
    IsPeriod K (fun x ↦ (f x,h x)) :=
  fun g hg x ↦ Prod.ext (hf g hg x) (hh g hg x)

lemma of_eq (hf : IsPeriod K f) (he : ∀ x y, f x = f y → h x = h y) :
    IsPeriod K h := fun g hg x ↦ he _ _ (hf g hg x)

lemma comp (hf : IsPeriod K f) (p : M → N) :
    IsPeriod K (p ∘ f) := hf.of_eq fun _ _ ↦ congrArg p

lemma pre_smul [hK : K.Normal] (hf : IsPeriod K f) (g : Γ) :
    IsPeriod K (f ∘ (g • ·)) := by
  intro u hu x
  simpa [mul_smul] using hf _ (hK.conj_mem u hu g) (g • x)


lemma pi {ι : Type*} {X : ι → Type*} {f : (i : ι) → R → X i}
    (hf : ∀ i, IsPeriod K (f i)) : IsPeriod K (fun x i ↦ f i x) :=
  fun g hg x ↦ funext fun i ↦ hf i g hg x

lemma finPeriod [K.FiniteIndex] (hf : IsPeriod K f) :
    FinPeriod Γ f :=
  ⟨K.normalCore,inferInstance,inferInstance,hf.mono K.normalCore_le⟩

end IsPeriod

namespace FinPeriod

lemma of_inv (h : ∀ g : Γ, ∀ x, f (g • x) = f x) : FinPeriod Γ f :=
  ⟨⊤,inferInstance,inferInstance,fun g _ ↦ h g⟩

lemma of_eq (hf : FinPeriod Γ f) (he : ∀ x y, f x = f y → h x = h y) :
    FinPeriod Γ h := by
  obtain ⟨K,hK,hK',hf⟩ := hf
  exact (hf.of_eq he).finPeriod

lemma comp (hf : FinPeriod Γ f) (p : M → N) :
    FinPeriod Γ (p ∘ f) := hf.of_eq fun _ _ ↦ congrArg p

lemma pre_smul (hf : FinPeriod Γ f) (g : Γ) :
    FinPeriod Γ (f ∘ (g • ·)) := by
  obtain ⟨_,_,_,hf⟩ := hf
  exact (hf.pre_smul g).finPeriod

protected lemma prodMk (hf : FinPeriod Γ f) (hh : FinPeriod Γ h) :
    FinPeriod Γ (fun x ↦ (f x,h x)) := by
  obtain ⟨K,_,_,hf⟩ := hf
  obtain ⟨L,_,_,hh⟩ := hh
  exact ((hf.mono (show K ⊓ L ≤ K from inf_le_left)).prodMk (hh.mono inf_le_right)).finPeriod

lemma pi {ι : Type*} [Finite ι] {X : ι → Type*} {f : (i : ι) → R → X i}
    (hf : ∀ i, FinPeriod Γ (f i)) : FinPeriod Γ (fun x i ↦ f i x) := by
  choose K _ hK hf using hf
  have := Subgroup.finiteIndex_iInf hK
  exact (IsPeriod.pi fun i ↦ (hf i).mono (iInf_le (f:=K) i)).finPeriod


lemma of_finite (h : (range fun g : Γ ↦ f ∘ (g • ·)).Finite) :
    FinPeriod Γ f := by
  let K : Subgroup Γ :=
    { carrier := {g | ∀ x, f (g • x) = f x}
      one_mem' := by intro x; rw [one_smul]
      mul_mem' := by
        rintro g h (hg : ∀ x, _ = _) (hh : ∀ x, _ = _) x
        rw [mul_smul, hg, hh]
      inv_mem' := by
        intro g hg x
        simpa using (hg (g⁻¹ • x)).symm }
  let r := range fun g : Γ ↦ f ∘ (g • ·)
  have : Finite r := h
  have : Finite (Γ ⧸ K) := by
    refine Finite.of_injective (fun q ↦ (⟨_, mem_range_self q.out⁻¹⟩ : r)) ?_
    intro q p e
    have hqp : q.out⁻¹ * p.out ∈ K := by
      intro x
      rw [mul_smul]
      exact (congrFun (congrArg Subtype.val e) (p.out • x)).trans (by simp)
    simpa using (QuotientGroup.eq.mpr hqp)
  have : K.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  exact IsPeriod.finPeriod (K:=K) fun _ h ↦ h

end FinPeriod

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
