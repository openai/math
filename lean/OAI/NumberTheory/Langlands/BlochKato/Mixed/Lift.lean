module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.WD
public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Pole
public import OAI.NumberTheory.Langlands.SelmerGeometric
import OAI.NumberTheory.Langlands.BlochKato.Mixed.Invariant
import OAI.NumberTheory.Langlands.FRep.PeriodLift
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Localization strengthens f to e

Lift the unit to a fixed vector / fixed period by
semisimplicity on the geometric extension.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open ArithmeticGeometry.Langlands

open Module Function FRep

private theorem lift_fixed {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : End k V} {g : End k W}
    (h : f.IsSemisimple) {p : V →ₗ[k] W} (c : ∀ x, p (f x) = g (p x))
    {w : W} (hw : g w = w) (lift : ∃ x, p x = w) :
    ∃ x, p x = w ∧ f x = x := by
  have ker : p.ker ∈ f.invtSubmodule := by
    intro x hx
    change p x = 0 at hx
    change p (f x) = 0
    rw [c, hx, map_zero]
  obtain ⟨q,fq,comp⟩ := End.isSemisimple_iff.mp h _ ker
  obtain ⟨x,hx⟩ := lift
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ p.ker ⊔ q from comp.sup_eq_top ▸ trivial)
  change p y = 0 at hy
  rw [map_add, hy, zero_add] at hx
  refine ⟨z,hx,sub_eq_zero.mp ?_⟩
  refine Submodule.disjoint_def.mp comp.disjoint _ ?_ (q.sub_mem (fq hz) hz)
  rw [LinearMap.mem_ker, map_sub, c, hx, hw, sub_self]

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

section Cris

variable [PeriodRingFacts]
  {E : Type} [Field E] [Algebra ℚ_[p] E]
  {G : Type} [Group G] (i : G →* Gp p)
  {X : FRep E G}

private theorem upgrade (q : X.Hom 1) (sem : (X.DCrisPhi i).IsSemisimple)
    (lift : ∃ w ∈ X.periods (BCris.rep i),
      PT.map q.toLinearMap LinearMap.id w = PT.tmul ℚ_[p] E (1 : E) 1) :
    ∃ w ∈ X.periods (Be.rep i),
      PT.map q.toLinearMap LinearMap.id w = PT.tmul ℚ_[p] E (1 : E) 1 := by
  let Q : X.DCris i →ₗ[E] PT ℚ_[p] E E (BCris p) :=
    PT.map q.toLinearMap LinearMap.id ∘ₗ (X.DCris i).subtype
  have c (x) : Q (X.DCrisPhi i x) = PT.crisPhi p E E (Q x) := by
    change PT.map _ _ (PT.crisPhi p E X x.val) = PT.crisPhi p E E (PT.map _ _ x.val)
    unfold PT.crisPhi
    rw [PT.map_map, PT.map_map]
    rfl
  obtain ⟨w,hw,l⟩ := lift
  obtain ⟨x,hx,φ⟩ := lift_fixed sem c (by rw [PT.crisPhi_tmul, map_one (BCris.phi p)]) ⟨⟨w,hw⟩, l⟩
  let j : Be p →ₗ[ℚ_[p]] BCris p := (beSub p).val.toLinearMap
  have inj : Injective j := Subtype.val_injective
  have e : Exact j ((BCris.phi p).toLinearMap - LinearMap.id : BCris p →ₗ[ℚ_[p]] BCris p) := by
    intro z
    change BCris.phi p z - z = 0 ↔ _
    rw [sub_eq_zero, ← mem_beSub (fun g y => (BCris.smul_phi g y).symm)]
    exact ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.prop⟩
  obtain ⟨y,hy⟩ := (PT.exact_right E X e x.val).mp (by
    rw [PT.map_sub_right, PT.map_id, LinearMap.sub_apply, sub_eq_zero]
    exact congrArg Subtype.val φ)
  refine ⟨y, ?_, ?_⟩
  · rw [← map_right_mem_periods_iff (τ := BCris.rep i) j (fun _ _ => rfl) inj, hy]
    exact x.prop
  · apply PT.map_injective (f := LinearMap.id) injective_id inj
    change PT.map _ _ x.val = _ at hx
    rw [← hy, PT.map_map] at hx
    rw [PT.map_map, PT.map_tmul]
    exact hx

private theorem cris [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace G]
    (c : X.Z1) (sem : (c.extension.DCrisPhi i).IsSemisimple) :
    X.mkH1 c ∈ X.pCondition i .f → X.mkH1 c ∈ X.pCondition i .e := by
  rw [pCondition_f, pCondition_e, c.mem_trivialized_iff_lift _ (fun g => smul_one (i g)),
    c.mem_trivialized_iff_lift _ (fun g => smul_one (i g))]
  exact upgrade i c.proj sem

end Cris

variable [LocalWDData] [LocalWDTheory] [PeriodRingFacts] [LocalWDCrisAPI]

private theorem local_upgrade
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)}
    (c : X.Z1) (h : c.extension.LocalGeometric)
    (ss : c.extension.localWD.Fss) :
    X.mkH1 c ∈ X.localCondition p .f → X.mkH1 c ∈ X.localCondition p .e := by
  by_cases hp : (resChar K).val = p
  · rw [localCondition_at _ hp]
    exact cris _ c ((h.localWDCris _ (isometry_pClosure _ p hp)).semisimple ss)
  rw [localCondition_away _ hp, awayCondition_f, awayCondition_e,
    mkH1_mem_unramH1, Submodule.mem_bot, c.mkH1_eq_zero_iff_fixed]
  rintro ⟨x,hx⟩
  let Y := (c.extension.fixed (AbsGal.inertia K)).comp (LocalWeil.toGalois K).toMonoidHom
  have sem : Y.Semisimple :=
    (h.localWD_eulerPart hp).semisimple.mp (euler_ss _ ss)
  let q : Y.Hom 1 := .mk' _ _
    (c.proj.toLinearMap ∘ₗ (c.extension.fixedSubrep (AbsGal.inertia K)).toSubmodule.subtype)
    (fun _ _ => rfl)
  let y : Y := ⟨(-x,1), by
    rintro ⟨g,hg⟩
    change c.extension.ρ g (-x,1) = _
    rw [Z1.extension_action, hx g hg, one_smul, map_neg]
    congr 1
    abel⟩
  obtain ⟨z,hz,e⟩ := lift_inv sem q y (fun _ => rfl)
  exact ⟨z.val,e,dense_fix h.isContinuous (LocalWeil.denseRange_toGalois _) _
    (fun g => congrArg Subtype.val (hz g))⟩

public theorem upgrade_loc [Fss] [BK.Geo]
    {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)}
    (h : X.Geometric) (v : FinPlace F) (z : X.H1) :
    z ∈ X.selmer ∅ → X.locH1 v z ∈ (X.loc v).localCondition p .e := by
  induction z using H1.inductionOn with
  | mk c =>
    intro hc
    have g := (c.mkH1_mem_geomExt h).mp (X.selmer_le_geomExt _ hc)
    exact local_upgrade (X.locZ1 v c) (g.loc v) (Fss.wd g v)
      ((X.mem_selmer_empty _).mp hc v)

end OAI.NumberTheory.Langlands.BlochKato.Mixed
