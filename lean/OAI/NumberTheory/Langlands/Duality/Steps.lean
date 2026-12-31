module

public import OAI.NumberTheory.Langlands.Duality.Close
public import OAI.NumberTheory.Langlands.Duality.LocalP
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.NumberTheory.Langlands.DMaps
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions

/-! Period comparisons for rationalization -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open ArithmeticGeometry.Langlands

open Module Function

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E] (i : G →* Gp p)
variable {X Y : FRep E G}

omit [PeriodRings] in
private theorem iso_rank {A : Type} [AddCommGroup A] [Module ℚ_[p] A]
    {S : Submodule E (PT ℚ_[p] E X A)} {T : Submodule E (PT ℚ_[p] E Y A)}
    (e : X.Iso Y)
    (H : ∀ f : X.Hom Y, Injective f →
      ∀ x, PT.map f.toLinearMap LinearMap.id x ∈ T ↔ x ∈ S) :
    finrank E S = finrank E T := by
  obtain ⟨g⟩ := e
  let f := g.toIntertwiningMap
  have hf : Bijective f.toLinearMap := g.toLinearEquiv.bijective
  let L : PT ℚ_[p] E X A ≃ₗ[E] PT ℚ_[p] E Y A :=
    .ofBijective (PT.map f.toLinearMap LinearMap.id)
      ⟨PT.map_injective hf.1 injective_id, PT.map_surjective hf.2 surjective_id⟩
  refine (L.ofSubmodules _ _ ?_).finrank_eq
  have h : S = T.comap L.toLinearMap := Submodule.ext fun x => (H f hf.1 x).symm
  rw [h, Submodule.map_comap_eq_of_surjective L.surjective]

private theorem iso_pole (e : X.Iso Y) :
    finrank E (X.DCrisFixed i) = finrank E (Y.DCrisFixed i) := by
  refine iso_rank e fun f hf x => ?_
  have hf' : Injective f.toLinearMap := hf
  rw [FRep.mem_DCrisFixed, FRep.mem_DCrisFixed]
  refine and_congr (FRep.map_left_mem_periods_iff f hf) ?_
  rw [PT.crisPhi, ← PT.map_swap]
  exact (PT.map_injective hf' (g := LinearMap.id) injective_id).eq_iff

private theorem iso_fil (e : X.Iso Y) :
    finrank E (X.DdRFil i 0) = finrank E (Y.DdRFil i 0) := by
  refine iso_rank e fun f hf x => and_congr (FRep.map_left_mem_periods_iff f hf) ?_
  change _ ∈ PT.fil p E Y 0 ↔ x ∈ PT.fil p E X 0
  rw [PT.mem_fil_iff, PT.mem_fil_iff, ← PT.map_swap]
  exact map_eq_zero_iff _ (PT.map_injective (f := f.toLinearMap) hf (g := LinearMap.id) injective_id)

variable {d : ℕ}
variable {M : FRep (QpBar p) G} {N : FRep ℚ_[p] G}

private theorem dr_iff (h : Bridge d M N) : M.DRAdmissible i ↔ N.DRAdmissible i := by
  obtain ⟨L,_,Z,_,e,f⟩ := h
  rw [← e.dRAdmissible_iff, ← f.dRAdmissible_iff,
    FRep.dRAdmissible_baseChange_iff, FRep.dRAdmissible_restrict_iff]

omit [PeriodRings] in
private theorem rate {k L Ω A B Z : Type} [Field k] [Field L] [Field Ω]
    [Algebra k L] [Algebra L Ω] [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
    [Module k A] [Module Ω B] [Module k Z] [Module L Z] [IsScalarTower k L Z]
    (u : A ≃ₗ[k] Z) (v : TensorProduct L Ω Z ≃ₗ[Ω] B) :
    finrank k A = finrank k L * finrank Ω B := by
  rw [u.finrank_eq, ← v.finrank_eq, finrank_baseChange, finrank_mul_finrank]

private theorem dc_eq (h : Bridge d M N) :
    finrank ℚ_[p] (N.DCrisFixed i) = d * finrank (QpBar p) (M.DCrisFixed i) := by
  obtain ⟨L,_,Z,rfl,e,f⟩ := h
  rw [← iso_pole i e, ← iso_pole i f]
  exact rate (Z.restrictDCrisFixed ℚ_[p] i) (Z.baseChangeDCrisFixed (QpBar p) i)

omit [PeriodRings] in
private theorem iso_period {A : Type} [AddCommGroup A] [Module ℚ_[p] A]
    (σ : Representation ℚ_[p] G A) (e : X.Iso Y) :
    finrank E (X.periods σ) = finrank E (Y.periods σ) :=
  iso_rank e (fun f hf _ => FRep.map_left_mem_periods_iff f hf)

omit [PeriodRings] in
private theorem pd_eq {A : Type} [AddCommGroup A] [Module ℚ_[p] A]
    (σ : Representation ℚ_[p] G A) (h : Bridge d M N) :
    finrank ℚ_[p] (N.periods σ) = d * finrank (QpBar p) (M.periods σ) := by
  obtain ⟨L,_,Z,rfl,e,f⟩ := h
  rw [← iso_period _ e, ← iso_period _ f]
  exact rate (Z.restrictPeriods ℚ_[p] σ) (Z.baseChangePeriods (QpBar p) σ)

private theorem fil_eq (h : Bridge d M N) :
    finrank ℚ_[p] (N.DdRFil i 0) = d * finrank (QpBar p) (M.DdRFil i 0) := by
  obtain ⟨L,_,Z,rfl,e,f⟩ := h
  rw [← iso_fil i e, ← iso_fil i f]
  exact rate (Z.restrictDdRFil ℚ_[p] i 0) (Z.baseChangeDdRFil (QpBar p) i 0)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {Xb : FRep (QpBar p) (AbsGal K)} {Yq : FRep ℚ_[p] (AbsGal K)}

private theorem pole_eq (h : Bridge d Xb Yq) : pole p Yq = d * Xb.poleDim := by
  by_cases hk : (resChar K).val = p
  · rw [pole, dite_eq_left hk, Xb.poleDim_at hk, dc_eq _ h]
  · rw [pole, dite_eq_right hk, Xb.poleDim_away hk, h.h0]

variable [PeriodRingFacts]

private theorem tan_eq (h : Bridge d Xb Yq) (x : Xb.LocalGeometric) :
    tangent p Yq = d * Xb.localPosHT := by
  by_cases hk : (resChar K).val = p
  · let j := pGal K p hk
    let c := pClosure K p hk
    have ha := isometry_pClosure K p hk
    have pd : finrank ℚ_[p] (Yq.DdR j) = d * finrank (QpBar p) (Xb.DdR j) := pd_eq (BdR.rep j) h
    have ho : IsOpen (Set.range j) := c.isOpen_range (c.finite_of_padic ha)
    rw [tangent, dite_eq_left hk, pd, fil_eq _ h, ← Nat.mul_sub, (x.dRAdmissible hk).codim_DdRFil ho 0]
    let e : PEmbedding p K ≃ (fixedBase j →ₐ[ℚ_[p]] QpBar p) := c.labelEquiv ha
    rw [← finsum_comp_equiv e, neg_zero]
    simp only [FRep.localPosHT, Multiset.countP_eq_card_filter]
    rfl
  · rw [tangent, dite_eq_right hk, Xb.localPosHT_away hk, mul_zero]

variable [LocalP.Inputs] [LocalP.PotOfDR]

private theorem dagger_dr (cY : Yq.IsContinuous) (dy : deRhamHere p Yq) :
    deRhamHere p (Yq.daggerOver p) := by
  rw [dagger_eq]
  intro hk
  let a := pClosure K p hk
  have ha := isometry_pClosure K p hk
  have hf := a.finite_of_padic ha
  have hi := a.injective_galMap hf
  have ho : IsOpenMap a.galMap.toMonoidHom := Topology.IsOpenEmbedding.isOpenMap
    ⟨(a.galMap.continuous.isClosedEmbedding hi).isEmbedding, a.isOpen_range hf⟩
  let Z := Yq.dual.twist (cycloQ K p).toMonoidHom
  have cZ : Z.IsContinuous := cY.dual.twist _ (cycloQ K p).continuous
  obtain ⟨_, _, H⟩ := Form.dual_lattices cY cZ _ (evaluation_bijective ..)
  exact (LocalP.info H a ha (LocalP.PotOfDR.pot hk cY dy)).pot.dR hi ho

public theorem steps : Steps where
  changes h g := by
    have c := h.continuous g.isContinuous
    refine ⟨(fun hk => (dr_iff _ h).mp (g.dRAdmissible hk)), ?_, tan_eq h g, pole_eq h,
      pole_eq h.dagger⟩
    exact dagger_dr c (fun hk => (dr_iff _ h).mp (g.dRAdmissible hk))

end OAI.NumberTheory.Langlands.Duality
