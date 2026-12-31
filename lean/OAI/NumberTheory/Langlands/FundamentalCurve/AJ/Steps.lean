module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductAtlasAxes
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-! # Regular steps are Dates -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open MeasureTheory.Langlands

open _root_.Filter _root_.Topology _root_.MeasureTheory Set TimeGroup ArithmeticIntersections Tower

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]

/-- Regular steps: positive-height bars on short bands × cells,
and their lattice closure, up to ae equality. -/
public inductive RegularStep : Profile G → Prop
  | zero : RegularStep 0
  | bar (b : Box (1/50)) {s D γ} (hs : ThinBoundary s D γ) :
      RegularStep (b.bar hs.measurableSet)
  | sup {f g} : RegularStep f → RegularStep g → RegularStep (f ⊔ g)
  | inf {f g} : RegularStep f → RegularStep g → RegularStep (f ⊓ g)
  | ae {f g} : RegularStep f → f.toFun =ᵐ[kappa G] g.toFun → RegularStep g

private theorem null {s : Set G} {D γ} (hs : ThinBoundary s D γ) :
    (haarProb G) (frontier s) = 0 := by
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  refine le_antisymm ?_ measureReal_nonneg
  have h : Tendsto (fun r : ℝ => D * r ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have f : Continuous (fun r : ℝ => D * r ^ γ) :=
      continuous_const.mul (continuous_id'.rpow_const fun _ => .inr hs.pos.le)
    simpa [Real.zero_rpow hs.pos.ne'] using (f.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine le_trans (measureReal_mono ?_) (hs.bound hr)
  exact fun x hx => ⟨0, by simpa using hr.le, by simpa using hx⟩

private theorem rep {f : Profile G} (hf : RegularStep f) :
    ∃ g : Profile G, f.toFun =ᵐ[kappa G] g.toFun ∧ LowerSemicontinuous g.toFun := by
  induction hf with
  | zero => exact ⟨0,.rfl,lowerSemicontinuous_const⟩
  | @bar b s _ _ hs =>
    let u := (Multiplicative.toAdd ⁻¹' Ioo b.band.lo b.band.hi) ×ˢ interior s
    have o : IsOpen u := (isOpen_Ioo.preimage (by fun_prop)).prod isOpen_interior
    have sub : u ⊆ rect b.band.lo b.band.hi s :=
      fun _ h => ⟨Ioo_subset_Ioc_self h.1,interior_subset h.2⟩
    refine ⟨Profile.strip o.measurableSet
      (isCompact_closure_rect.of_isClosed_subset isClosed_closure (closure_mono sub))
      b.age.toNNReal, ?_, ?_⟩
    · rw [Box.bar,Profile.bar,Profile.coe_strip,Profile.coe_strip]
      exact (indicator_ae_eq_of_ae_eq_set (Measure.set_prod_ae_eq
        (preserving_toAdd.quasiMeasurePreserving.ae_eq_comp Ioo_ae_eq_Ioc)
        (interior_ae_eq_of_null_frontier (null hs)))).symm
    · rw [Profile.coe_strip]
      intro z c hc
      by_cases hz : z ∈ u
      · rw [indicator_of_mem hz] at hc
        filter_upwards [o.mem_nhds hz] with y hy
        rwa [indicator_of_mem hy]
      · rw [indicator_of_notMem hz] at hc
        exact Eventually.of_forall (fun _ => hc.trans_le
          (indicator_nonneg (fun _ _ => NNReal.coe_nonneg _) _))
  | sup _ _ h k =>
    obtain ⟨f,a,b⟩ := h
    obtain ⟨g,c,d⟩ := k
    exact ⟨f ⊔ g,a.sup c,b.sup d⟩
  | inf _ _ h k =>
    obtain ⟨f,a,b⟩ := h
    obtain ⟨g,c,d⟩ := k
    exact ⟨f ⊓ g,a.inf c,b.inf d⟩
  | ae _ h i =>
    obtain ⟨f,a,b⟩ := i
    exact ⟨f,h.symm.trans a,b⟩

private theorem add_of_bars {g : Profile G} (hg : RegularStep g)
    (bars : ∀ (b : Box (1/50)) {s D γ} (hs : ThinBoundary s D γ),
      RegularStep (b.bar hs.measurableSet + g))
    {f} (hf : RegularStep f) :
    RegularStep (f + g) := by
  induction hf with
  | zero => rwa [zero_add]
  | bar b hs => exact bars b hs
  | sup _ _ h k =>
    exact (h.sup k).ae (Eventually.of_forall fun _ => max_add_add_right ..)
  | inf _ _ h k =>
    exact (h.inf k).ae (Eventually.of_forall fun _ => min_add_add_right ..)
  | ae _ a h => exact h.ae (a.add (.refl _ g.toFun))

public theorem RegularStep.add {f g : Profile G} (hf : RegularStep f) (hg : RegularStep g) :
    RegularStep (f + g) := by
  refine add_of_bars hg ?_ hf
  intro b _ _ _ hs
  rw [add_comm]
  refine add_of_bars (RegularStep.bar b hs) ?_ hg
  intro a _ _ _ ht
  have p := add_pos a.pos b.pos
  refine (((RegularStep.bar ⟨a.band, _,p⟩ ht).inf (RegularStep.bar ⟨b.band, _,p⟩ hs)).sup
    ((RegularStep.bar a ht).sup (RegularStep.bar b hs))).ae (Eventually.of_forall fun z => ?_)
  simp only [Profile.sup_apply,Profile.inf_apply,Profile.add_apply,Box.bar,Profile.coe_bar,
    max_eq_left a.pos.le,max_eq_left b.pos.le,max_eq_left p.le,indicator]
  split_ifs <;> grind [a.pos,b.pos]

end

@[expose] public def StepDate : Prop :=
  ∀ {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    (A : T.Atlas) [A.Valid]
    (q : LieQuotient T.K) {f : Profile q.G},
    RegularStep f → ∀ {w : NNReal}, f.mass < w →
    ∃ d : Date A (.lie q) w, d.f = f

public theorem stepDate_of (h : AtlasAxes) : StepDate := by
  intro B _ T _ A v q f hf
  have t := A.proj_isTape (.lie q)
  have r : (A.label.post q.proj).Regular f := by
    induction hf with
    | zero => exact t.label.regular_zero t.tape
    | @bar b _ D γ hs =>
      obtain ⟨_,_,c⟩ := h.cells q D γ
      exact (c (A.simultaneous_iff.mpr v) b (b.band.short.trans (by norm_num)) hs).1
    | sup _ _ i j => exact i.sup t.label t.tape j
    | inf _ _ i j => exact i.inf t.label t.tape j
    | ae _ a i => exact i.congr t.label t.tape a
  intro w m
  obtain ⟨g,a,c⟩ := rep hf
  exact ⟨⟨f,m,r,g,(Profile.dist_eq_zero_iff _ _).mpr a,c⟩,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
