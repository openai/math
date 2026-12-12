module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Frame
import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology

/-!
# Closed images in positive-weight locus

Scaling orbits give a closed equivalence relation there. Using cocompactness,
the image of our frame functions together with the projection is closed
there as well.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

namespace ScalingOrbit

variable {I : Type} (d : I → ℕ)

def Scale (a b : I → ℂ) (t : ℂ) : Prop := ∀ i, b i = t ^ d i * a i

/-- Common scaling orbit, completed by degenerations. -/
def Linked (a b : I → ℂ) : Prop :=
  ∃ t ∈ Metric.closedBall (0 : ℂ) 1, Scale d a b t ∨ Scale d b a t

def Good (a : I → ℂ) : Prop := ∃ i, 0 < d i ∧ a i ≠ 0

section
omit [Needs] [DomainLaws]

variable {a b : I → ℂ} {t : ℂ} {d}

lemma Scale.rev (h : Scale d a b t) (ht : t ≠ 0) : Scale d b a t⁻¹ := by
  intro i
  rw [h i,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ht)]

lemma Scale.linked (h : Scale d a b t) (ht : t ≠ 0) : Linked d a b := by
  rcases le_total ‖t‖ 1 with h'|h'
  · exact ⟨t,by simpa, .inl h⟩
  · exact ⟨t⁻¹,by simpa using inv_le_one_of_one_le₀ h',.inr (h.rev ht)⟩

lemma Scale.ne (h : Scale d a b t) (hb : Good d b) : t ≠ 0 := by
  rintro rfl
  obtain ⟨i,hi,hb⟩ := hb
  exact hb (by rw [h i,zero_pow hi.ne',zero_mul])

lemma Linked.scale (h : Linked d a b) (ha : Good d a) (hb : Good d b) :
    ∃ t ≠ 0, Scale d a b t := by
  obtain ⟨t,-,h|h⟩ := h
  · exact ⟨_,h.ne hb,h⟩
  · exact ⟨_,inv_ne_zero (h.ne ha),h.rev (h.ne ha)⟩

variable (d)

lemma closed_linked : IsClosed {p : (I → ℂ) × (I → ℂ) | Linked d p.1 p.2} := by
  have h : IsClosed {p : ((I → ℂ) × (I → ℂ)) × Metric.closedBall (0 : ℂ) 1 |
      Scale d p.1.1 p.1.2 p.2 ∨ Scale d p.1.2 p.1.1 p.2} := by
    simp_rw [Scale,ofPred_or,ofPred_forall]
    exact (isClosed_iInter (fun i => isClosed_eq (by fun_prop) (by fun_prop))).union
      (isClosed_iInter (fun i => isClosed_eq (by fun_prop) (by fun_prop)))
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext p
  exact ⟨fun ⟨t,ht,h⟩ => ⟨(p,⟨t,ht⟩),h,rfl⟩, by
    rintro ⟨⟨_,t⟩,h,rfl⟩; exact ⟨_,t.prop,h⟩⟩

lemma defined_good [Finite I] : Defined {a | Good d a} := by
  rintro σ a ⟨i,hi,h⟩
  exact ⟨i,hi,by rwa [qconj_pi_apply,qconj_complex,map_ne_zero_iff _ σ.injective]⟩

lemma zo_good [Finite I] : ZO {a | Good d a} := by
  have e : {a | Good d a} = ⋃ i, ⋃ (_ : 0 < d i), {a | a i ≠ 0} := by ext; simp [Good]
  rw [e]
  exact zo_iUnion (fun i => zo_iUnion (fun _ => zc_singleton.compl.preimage (Morph.id.apply i)))

/-- Closed shadow using a compact set. -/
lemma closed_shadow {Y K : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace K] [CompactSpace K] {a : K → Y} {b : K → I → ℂ}
    (ha : Continuous a) (hb : Continuous b) :
    IsClosed {p : Y × (I → ℂ) | ∃ x, a x = p.1 ∧ Linked d (b x) p.2} := by
  have h : IsClosed {z : (Y × (I → ℂ)) × K | a z.2 = z.1.1 ∧ Linked d (b z.2) z.1.2} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((closed_linked d).preimage ((hb.comp continuous_snd).prodMk continuous_fst.snd))
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext p
  exact ⟨fun ⟨x,h⟩ => ⟨(p,x),h,rfl⟩, by rintro ⟨z,h,rfl⟩; exact ⟨_,h⟩⟩

end
end ScalingOrbit

namespace Frame

variable {T} [QForm T.Y] (F : T.Frame)

variable (B : Set F.I)

def degrees (i : B) := F.wt i
def values (x : T.X) (i : B) := F.g i x
def map (x : F.U) := (T.R x, F.values B x)
def target : Set (T.Y × (B → ℂ)) := F.O ×ˢ {a | ScalingOrbit.Good (F.degrees B) a}

lemma defined_target [Finite B] : Defined (F.target B) :=
  F.good.defined.prod (ScalingOrbit.defined_good _)

lemma zo_target [Finite B] : ZO (F.target B) :=
  F.good.opens.prod (ScalingOrbit.zo_good _)

variable {B}

lemma map_injective (hB : F.Separates B) : Function.Injective (F.map B) := by
  intro x y e
  obtain ⟨er,ev⟩ := Prod.mk.inj e
  exact Subtype.ext (hB x x.prop y y.prop er (fun i hi => congrFun ev ⟨i,hi⟩))

lemma map_mem (hB : F.Separates B) (x) : F.map B x ∈ F.target B := by
  obtain ⟨i,hi,h⟩ := F.nonvanishing hB x.prop
  exact ⟨x.prop,⟨i,hi⟩,h⟩

lemma mem_range (hB : F.Separates B)
    {p} (hp : p ∈ F.target B) (hc : p ∈ closure (range (F.map B))) :
    p ∈ range (F.map B) := by
  obtain ⟨C,hC,cov⟩ := T.cocompact p.1
  obtain ⟨V,hv,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (F.good.opens.isOpen.mem_nhds hp.1)
  let K := C ∩ T.R ⁻¹' V
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hC.inter_right (hcl.preimage T.morph.continuous))
  have mem (x : K) : x.val ∈ F.U := hsub x.prop.2
  have cv : Continuous (fun x : K => F.values B x) :=
    continuous_pi (fun i => continuous_iff_continuousAt.mpr (fun x =>
      (F.hol i (mem x)).continuousAt.comp continuous_subtype_val.continuousAt))
  have cl := ScalingOrbit.closed_shadow (F.degrees B) (T.morph.continuous.comp continuous_subtype_val) cv
  have hm : ∃ x : K, T.R x = p.1 ∧ ScalingOrbit.Linked (F.degrees B) (F.values B x) p.2 := by
    apply Frequently.mem_of_closed _ cl
    have e := continuous_fst.continuousAt (x := p)
    refine ((mem_closure_iff_frequently.mp hc).and_eventually
      (e.tendsto.eventually (cov.and (eventually_mem_set.mpr hv)))).mono ?_
    rintro _ ⟨⟨y,rfl⟩,h,hv⟩
    obtain ⟨z,hz,t,ht,he⟩ := h y rfl
    have e : T.R z = (F.map B y).1 := by rw [← T.R_scale t,he]; rfl
    let x : K := ⟨z,hz,show T.R z ∈ V from e.symm ▸ hv⟩
    refine ⟨x,e,ScalingOrbit.Scale.linked (fun i => ?_) ht⟩
    change F.g i y = _
    rw [← he,F.wt_scale i (mem x) ht]
    rfl
  obtain ⟨x,r,l⟩ := hm
  obtain ⟨t,ht,h⟩ := l.scale (F.map_mem hB ⟨x.val,mem x⟩).2 hp.2
  refine ⟨⟨T.scale t x,(F.scale_mem t).mpr (mem x)⟩, ?_⟩
  exact Prod.ext ((T.R_scale t _).trans r)
    (funext (fun i => (F.wt_scale i (mem x) ht).trans (h i).symm))

end Frame
end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
