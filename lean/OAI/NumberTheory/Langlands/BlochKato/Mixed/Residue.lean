module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Index
public import OAI.NumberTheory.Langlands.BlochKato.Mixed.ResidueMap
import OAI.NumberTheory.Langlands.FRep.PeriodLift
import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.Admissible
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.WD.FssBasic

/-!
# Residue exact sequence

To check that kernel implies finite local condition we just
compare dimensions: in the extension, WD-fixed space has dimension
additive, hence crystalline fixed periods (or Galois invariants,
away) sees no obstruction to lifting 1.

The rest, including image and other inclusion, follows formally
from the global increment we know already by duality.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open Function Module FRep Connection

private theorem onto {k A B D : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module k A] [Module k B] [Module k D]
    [FiniteDimensional k B] [FiniteDimensional k D]
    (f : A →ₗ[k] B) (g : B →ₗ[k] D)
    (i : Injective f) (e : Exact f g)
    (d : finrank k B = finrank k A + finrank k D) : Surjective g := by
  have := g.finrank_range_add_finrank_ker
  rw [e.linearMap_ker_eq, LinearMap.finrank_range_of_inj i] at this
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_iff_finrank_eq.mpr
  omega

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

section

variable {E : Type} [Field E] [Algebra ℚ_[p] E]
  {G : Type} [Group G] (i : G →* Gp p)
  {X Y Z : FRep E G}

private theorem comm (f : X.Hom Y) (x) :
    PT.crisPhi p E Y (PT.map f.toLinearMap LinearMap.id x) =
      PT.map f.toLinearMap LinearMap.id (PT.crisPhi p E X x) := by
  unfold PT.crisPhi
  rw [PT.map_map, PT.map_map]
  rfl

private def fixedMap (f : X.Hom Y) : X.DCrisFixed i →ₗ[E] Y.DCrisFixed i :=
  (PT.map f.toLinearMap LinearMap.id).restrict fun _ hx => by
    obtain ⟨mem,φ⟩ := (X.mem_DCrisFixed i).mp hx
    exact (Y.mem_DCrisFixed i).mpr ⟨map_left_mem_periods f mem, by rw [comm, φ]⟩

private theorem onto_fixed
    [FiniteDimensional E (Y.DCrisFixed i)] [FiniteDimensional E (Z.DCrisFixed i)]
    {f : X.Hom Y} {g : Y.Hom Z} (h : ShortExact f g)
    (d : finrank E (Y.DCrisFixed i) =
      finrank E (X.DCrisFixed i) + finrank E (Z.DCrisFixed i)) :
    Surjective (fixedMap i g) := by
  have inj : Injective (PT.map (k := ℚ_[p]) (A := BCris p) f.toLinearMap LinearMap.id) :=
    PT.map_injective h.injective injective_id
  refine onto (fixedMap i f) _ (fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))) ?_ d
  rintro ⟨y,hy⟩
  rw [Subtype.ext_iff]
  change PT.map _ _ y = 0 ↔ _
  rw [PT.exact_left _ _ (f := f.toLinearMap) (g := g.toLinearMap) h.exact]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨⟨x,?_⟩,rfl⟩
    obtain ⟨mem,φ⟩ := (Y.mem_DCrisFixed i).mp hy
    rw [comm] at φ
    exact (X.mem_DCrisFixed i).mpr ⟨(map_left_mem_periods_iff f h.injective).mp mem, inj φ⟩
  · rintro ⟨x,hx⟩
    exact ⟨x.val,congrArg Subtype.val hx⟩

variable [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalRing E]

private theorem finite_at (c : X.Z1)
    [FiniteDimensional E (c.extension.DCrisFixed i)]
    [FiniteDimensional E ((1 : FRep E G).DCrisFixed i)]
    (d : finrank E (c.extension.DCrisFixed i) =
      finrank E (X.DCrisFixed i) + finrank E ((1 : FRep E G).DCrisFixed i)) :
    X.mkH1 c ∈ X.pCondition i .f := by
  rw [pCondition_f, c.mem_trivialized_iff_lift _ (fun g => smul_one (i g))]
  let z : (1 : FRep E G).DCrisFixed i :=
    ⟨PT.tmul ℚ_[p] E (1 : E) 1, by
      rw [mem_DCrisFixed, PT.crisPhi_tmul, map_one (BCris.phi p)]
      refine ⟨fun g => ?_,rfl⟩
      rw [diag_tmul, show BCris.rep i g 1 = _ from smul_one (i g)]
      rfl⟩
  obtain ⟨x,hx⟩ := onto_fixed i c.shortExact d z
  exact ⟨x.val,x.prop.1,congrArg Subtype.val hx⟩

end

private theorem finite_local
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {X : FRep (QpBar p) (AbsGal L)} (c : X.Z1)
    (one : (1 : FRep (QpBar p) (AbsGal L)).poleDim = 1)
    (d : c.extension.poleDim = X.poleDim + 1) :
    X.mkH1 c ∈ X.localCondition p .f := by
  rw [← one] at d
  by_cases hp : (resChar L).val = p
  · simp only [poleDim_at _ hp] at d one
    have := FiniteDimensional.of_finrank_pos (lt_of_lt_of_eq Nat.zero_lt_one one.symm)
    have := FiniteDimensional.of_finrank_pos (lt_of_lt_of_eq (by rw [one]; omega) d.symm)
    rw [localCondition_at _ hp]
    exact finite_at _ _ d
  · simp only [poleDim_away _ hp, h0, homDim_one] at d
    obtain ⟨z,hz⟩ := onto _ _ (c.incl.pushH0_injective c.shortExact.injective)
      c.shortExact.exact_pushH0 d ⟨(1 : QpBar p), fun _ => rfl⟩
    rw [c.mkH1_eq_zero_iff_fixed.mpr ⟨z.val,congrArg Subtype.val hz,z.prop⟩]
    exact Submodule.zero_mem _

variable [LocalWDData]
  {F : Type} [Field F] [NumberField F] {X : FRep (QpBar p) (AbsGal F)}

@[expose] public section

/-- Kernel space in WD(1); choose coordinates to normalize. -/
abbrev UnitLine (p : ℕ) [Fact p.Prime] (v : FinPlace F) :=
  K ((1 : FRep (QpBar p) (AbsGal F)).wd v)

/-- The exact sequence of `mx:residue`, with connecting map formula
on extensions. -/
def ResidueSES (X : FRep (QpBar p) (AbsGal F)) (T : Finset (FinPlace F))
    (e : (v : FinPlace F) → QpBar p ≃ₗ[QpBar p] UnitLine p v) : Prop :=
  X.selmer ∅ ≤ X.selmer T ∧
  ∃ d : X.selmer T →ₗ[QpBar p] ((v : T) → C (X.wd v)),
    Surjective d ∧
    (∀ z, d z = 0 ↔ z.val ∈ X.selmer ∅) ∧
    ∀ (z) (c : X.Z1), X.mkH1 c = z.val → ∀ v : T,
      Boundary (X.wdMap v c.incl) (c.extension.wdMap v c.proj) (e v 1) (d z v)

end

variable [LocalWDTheory]

public theorem coords (v : FinPlace F) :
    Nonempty (QpBar p ≃ₗ[QpBar p] UnitLine p v) :=
  ⟨LinearEquiv.ofFinrankEq _ _ (by rw [finrank_self]; exact (k_dim_one (wd_one v)).symm)⟩

variable [Fss] [PeriodRingFacts] [LocalWDCrisAPI]

private theorem loc_pole (h : X.Geometric) (v : FinPlace F) :
    (X.loc v).poleDim = finrank (QpBar p) (K (X.wd v)) :=
  (pole (h.loc v)).trans ((one_count (Fss.wd h v)).symm.trans (k_count h v).symm)

variable [GeoAPI] [BK.Geo] (h : X.Geometric)

private theorem finite_if (z : X.geomExt) (v : FinPlace F)
    (e : QpBar p ≃ₗ[QpBar p] UnitLine p v)
    (zero : residue h v (e 1) z = 0) :
    X.locH1 v z.val ∈ (X.loc v).localCondition p .f := by
  obtain ⟨c,ec⟩ := X.mkH1_surjective z.val
  have g := (c.mkH1_mem_geomExt h).mp (ec.symm ▸ z.prop)
  have seq := (h.wdMap_shortExact g geometric_one _ _ v).mpr c.shortExact
  have ss := (Fss.wd g v).semisimple
  have b := boundary seq ss (e 1)
  obtain ⟨y,x,hy,hx⟩ := b.1
  have d₁ : connect ss seq (e 1) = 0 := by
    rw [← zero, b.2 y x hy hx, (residue_boundary h v (e 1) z c ec).2 y x hy hx]
  have d₀ : connect ss seq = 0 := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨a,rfl⟩ := e.surjective w
    rw [show a = a • (1 : QpBar p) by simp, map_smul, map_smul, d₁, smul_zero]
    rfl
  have d := dim_connect seq ss
  rw [d₀,LinearMap.range_zero,finrank_bot,add_zero,k_dim_one (wd_one v),
    ← loc_pole g, ← loc_pole h] at d
  rw [← ec]
  exact finite_local (X.locZ1 v c)
    ((loc_pole (p := p) geometric_one v).trans (k_dim_one (wd_one v))) d

section
omit [PeriodRings] [LocalWDData] [LocalWDTheory] [Fss] [PeriodRingFacts]
  [LocalWDCrisAPI] [GeoAPI] [BK.Geo]

private theorem finish {k H D : Type} [Field k]
    [AddCommGroup H] [AddCommGroup D] [Module k H] [Module k D]
    {A B : Submodule k H}
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k D]
    (f : B →ₗ[k] D)
    (d : finrank k B = finrank k A + finrank k D)
    (ker : ∀ z, f z = 0 → z.val ∈ A) :
    Surjective f ∧ ∀ z, f z = 0 ↔ z.val ∈ A := by
  have sub : f.ker.map B.subtype ≤ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ker x hx
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_map_subtype_eq B f.ker
  have := f.range.finrank_le
  have := f.finrank_range_add_finrank_ker
  refine ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_iff_finrank_eq.mpr (by omega)),
    fun z => ⟨ker z, fun hz => ?_⟩⟩
  rw [← Submodule.eq_of_le_of_finrank_eq sub (by omega)] at hz
  obtain ⟨x,hx,e⟩ := hz
  rw [← show x = z from Subtype.ext e]
  exact hx
end

include h

variable (T : Finset (FinPlace F))
  (e : (v : FinPlace F) → QpBar p ≃ₗ[QpBar p] UnitLine p v)

omit [PeriodRingFacts] [LocalWDCrisAPI] in
@[expose] public def res : X.selmer T →ₗ[QpBar p] ((v : T) → C (X.wd v)) :=
  LinearMap.pi (fun v : T => residue h v (e v 1) ∘ₗ Submodule.inclusion (X.selmer_le_geomExt T))

variable [GlobalBK]

public theorem ses_res :
    Surjective (res h T e) ∧ ∀ z, res h T e z = 0 ↔ z.val ∈ X.selmer ∅ := by
  have := h.finite_selmer ∅
  have := h.finite_selmer T
  let j := Submodule.inclusion (X.selmer_le_geomExt T)
  have ker (z) (zero : res h T e z = 0) : z.val ∈ X.selmer ∅ := by
    rw [mem_selmer_empty]
    intro v
    by_cases hv : v ∈ T
    · exact finite_if h (j z) v (e v) (congrFun zero ⟨v,hv⟩)
    · have := (X.mem_selmer T _).mp z.prop v
      rwa [BK.gOn_notMem hv] at this
  have dim : finrank (QpBar p) (X.selmer T) =
      finrank (QpBar p) (X.selmer ∅) + finrank (QpBar p) ((v : T) → C (X.wd v)) := by
    have d := increment h T
    unfold selmerChi hSelmer at d
    rw [← Nat.cast_sum] at d
    rw [finrank_pi_fintype]
    rw [← T.sum_attach, show T.attach = Finset.univ from rfl] at d
    omega
  exact finish _ dim ker

public theorem ses : ResidueSES X T e := by
  refine ⟨X.selmer_mono (Finset.empty_subset _), res h T e, ?_⟩
  obtain ⟨surj, iff⟩ := ses_res h T e
  let j := Submodule.inclusion (X.selmer_le_geomExt T)
  exact ⟨surj, iff, fun z c ec v => residue_boundary h v (e v 1) (j z) c ec⟩

end OAI.NumberTheory.Langlands.BlochKato.Mixed
