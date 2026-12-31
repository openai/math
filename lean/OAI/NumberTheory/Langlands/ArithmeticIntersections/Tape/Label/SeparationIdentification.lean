module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Identification of separator conventions under fullness

Lean separation uses pointwise inequalities on the open band and
width-zero slot degree. Under fullness this is equivalent to a.e.
inequalities and the height asymptotic (`transfer:phase`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open _root_.MeasureTheory Filter Topology TimeGroup
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Separation using ξ and a.e. inequalities, with open intervals
for the bands. -/
def SeparationXi (l : t.Label G) : Prop :=
  ∀ (K U : Set G), IsCompact K → IsOpen U → K ⊆ U →
    ∃ δ > 0, ∀ x, 0 < x → x ≤ δ →
      ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 0) ∧
        ∀ B : Box L, B.band.len = x →
          ∃ (f : Profile G) (ξ : ℝ),
            l.Regular f ∧ LowerSemicontinuous f.toFun ∧
            B.interiorBar K ≤ᵐ[kappa G] f.toFun ∧
            f.toFun ≤ᵐ[kappa G] B.interiorBar U ∧
            Tendsto (fun w => (l.source.height w f).toReal - w * f.moment)
              atTop (𝓝 ξ) ∧
            ξ ≤ B.band.lower * B.age * c B.age

omit [Group G] [IsTopologicalGroup G] in
private lemma open_strip (B : Box L) {U : Set G} (o : IsOpen U) :
    ∃ f : Profile G, f.toFun = B.interiorBar U ∧
      LowerSemicontinuous f.toFun ∧ f ≤ B.profile := by
  let s : Set (TimeGroup G) := {z | z.1.toAdd ∈ B.band.interior ∧ z.2 ∈ U}
  have os : IsOpen s := (isOpen_Ioo.preimage (by fun_prop)).inter (o.preimage continuous_snd)
  let f := B.profile.restrict os.measurableSet
  have mem (z) (h : z ∈ s) : f z = B.age := (indicator_of_mem h _).trans
    (B.bar_mem _ ⟨⟨h.1.1,h.1.2.le⟩,mem_univ _⟩)
  have out (z) (h : z ∉ s) : f z = 0 := indicator_of_notMem h _
  refine ⟨f, ?_, ?_, ?_⟩
  · ext z
    change _ = s.indicator _ z
    by_cases h : z ∈ s
    · rw [indicator_of_mem h, mem z h]
    rw [indicator_of_notMem h,out z h]
  · intro z b hb
    by_cases h : z ∈ s
    · filter_upwards [os.mem_nhds h] with y hy
      rwa [mem y hy, ← mem z h]
    rw [out z h] at hb
    exact .of_forall fun _ => hb.trans_le (nonneg_apply ..)
  · intro z
    change s.indicator _ z ≤ _
    unfold indicator; split
    · exact le_rfl
    exact nonneg_apply ..

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma mono_strip (B : Box L) {s t : Set G} (sub : s ⊆ t) :
    B.interiorBar s ≤ B.interiorBar t := by
  intro z
  unfold Box.interiorBar indicator
  split
  · rename_i hz
    rw [ite_eq_left (show z ∈ {z : TimeGroup G | z.1.toAdd ∈ B.band.interior ∧ z.2 ∈ t} from ⟨hz.1,sub hz.2⟩)]
  split
  · exact B.pos.le
  exact le_rfl

variable [LengthComplete R.G] [T2Space G] {l : t.Label G}

lemma separation_iff_xi (hl : l.Valid) (ht : t.Valid) (full : t.Full) :
    l.Separation ↔ l.SeparationXi := by
  constructor
  · intro h K U k o i
    obtain ⟨δ,p,j⟩ := h K U k o i
    refine ⟨δ,p,fun x hx le => ?_⟩
    obtain ⟨c,tc,b⟩ := j x hx le
    refine ⟨c,tc,fun B len => ?_⟩
    obtain ⟨f,s⟩ := b B len
    exact ⟨f,_,s.regular,s.lsc,Eventually.of_forall s.le,Eventually.of_forall s.upper,
      s.regular.tendsto_height_sub hl ht full s.fit,s.cost⟩
  intro h K U k o i
  obtain ⟨V,v,j,sub⟩ := normal_exists_closure_subset k.isClosed o i
  obtain ⟨δ,p,h'⟩ := h (closure V) U isClosed_closure.isCompact o sub
  refine ⟨δ,p,fun x hx le => ?_⟩
  obtain ⟨c,tc,b⟩ := h' x hx le
  refine ⟨c,tc,fun B len => ?_⟩
  obtain ⟨f,ξ,r,lf,low,upp,tξ,cost⟩ := b B len
  obtain ⟨a,ea,la,_⟩ := open_strip B v
  obtain ⟨d,ed,ld,fit⟩ := open_strip B o
  let F := (a ⊔ f) ⊓ d
  have eq : F.toFun =ᵐ[kappa G] f.toFun := by
    filter_upwards [low,upp] with z lo hi
    change min (max (a z) (f z)) (d z) = _
    rw [ea,ed,max_eq_right ((mono_strip B subset_closure z).trans lo),min_eq_left hi]
  have reg : l.Regular F := by
    intro C w
    rw [(hl.slot_laws ht C w).of_ae_eq eq]
    exact r C w
  refine ⟨F,reg,(la.sup lf).inf ld,?_,?_,?_⟩
  · intro z
    change _ ≤ min (max (a z) (f z)) (d z)
    rw [ea, ed]
    exact le_min (le_max_of_le_left (mono_strip B j z)) (mono_strip B i z)
  · rw [← ed]
    exact fun z => min_le_right ..
  have tF := reg.tendsto_height_sub hl ht full
    (show F ≤ B.profile from inf_le_right.trans fit)
  have mom : F.moment = f.moment := by
    apply integral_congr_ae
    filter_upwards [eq] with z ez using congrArg (_ * ·) ez
  rw [mom] at tF
  have q : l.qdeg B 0 F = ξ := by
    apply tendsto_nhds_unique _ tξ
    refine tF.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with w hw
    have ker : l.kernel w F = l.kernel w f :=
      (hl.kernel_laws ht hw).of_ae_eq eq
    simp only [KernelSource.height,ker]
  rwa [q]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
