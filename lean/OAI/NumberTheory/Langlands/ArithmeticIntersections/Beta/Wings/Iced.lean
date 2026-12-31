module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.CollarWings

/-!
# Frozen inputs and their restrictions

We retain witnesses for frozen ramps as the `Iced` predicate. This will
allow arbitrary local saturated restrictions: by maximum principle,
excess vanishing on the quotient at all sites likewise vanishes on
the trunk.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings

open CategoryTheory.Langlands

open BLine Filter Topology LForm Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {b : Box K} {c : K}
  {P Q R : FG C} {L : LForm P}

def Iced (W : Wings b (FB.system C)) (h : pt c ∈ b.trunk) (x : Places b → Cell L) : Prop :=
  ∃ y, CellMarkOn b.trunk W.gens y ∧ (placeStage h).Link x y

variable {W : Wings b (FB.system C)} {h : pt c ∈ b.trunk}
  {x : Places b → Cell L}

lemma Iced.insign (hx : W.Iced h x) (σ) :
    W.Insign (collarStage h) σ (fun i => x (site i)) := by
  obtain ⟨y,hy,l⟩ := hx
  refine Sign.insign ⟨?_,_,hy.signed σ,⟨l.center,?_⟩⟩
  · intro v hv
    rw [collar_germ h _ v hv]
    exact CellSignedOn.const (x (some ⟨_,hv⟩))
  · intro v hv
    have d := l.near v hv
    rw [place_germ h _ v hv] at d
    rw [collar_germ h _ v hv]
    exact d

lemma iced_of_link {A : Row (FB C)} {x : Places b → FB.system C A} {y : K → FB.system C A}
    (hy : y ∈ W.gens A) (l : (placeStage h).Link x y) :
    W.Iced h (fun i => A.asCell (x i)) :=
  ⟨_, cellMarkOn_of_signed (fun σ => ((W.on.markOn hy).signed σ).asCell),
   l.map (φ := A.asCell) (by
    change UniformContinuous (fun x => A.asCell x)
    simp only [← place_baseCoord]
    exact (baseCoord A).lip_place.uniformContinuous)⟩

variable [IsAlgClosed K] [CompleteSpace K]

omit [GenericKit] [LMS.CompletionTheory] in
private lemma maximum {A : Type*} [PseudoMetricSpace A] {u : Places b → A} {y : K → A}
    (l : (placeStage h).Link u y) (f : A → ℝ) (cf : Continuous f)
    (hu : ∀ i, f (u i) = 0) (hy : WPSHOn b.trunk (fun z => f (y z)))
    {z : K} (hz : pt z ∈ b.trunk) : f (y z) ≤ 0 := by
  simpa using Box.trunk_compare hy (c := fun _ => 0) (by
    intro v hv a ha
    have d := l.near v hv
    rw [place_germ h _ v hv] at d
    have t : Tendsto y (v.cn ⊓ 𝓟 (pt ⁻¹' b.trunk)) (𝓝 (u (some ⟨_,hv⟩))) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_comm] using d)
    have t' := (cf.tendsto _).comp t
    rw [hu] at t'
    exact eventually_inf_principal.mp (t'.eventually (ge_mem_nhds ha))) hz

/-- Restrict to *any* saturated subbundle containing the varying part
(projection criterion). -/
lemma Iced.restrict [Rack.NatTransferWorks.{0,0}] (hx : W.Iced h x)
    {j : Mor Q P} {g : Mor P R} (s : ShortExactA j g)
    (hx0 : ∀ i, 0 ≤ x i) (proj : ∀ i, Cell.project s.epic (x i) = 0) :
    W.Iced h (fun i => Cell.restrict s.monic (x i)) := by
  obtain ⟨y,hy,l⟩ := hx
  have vanish (z : K) (hz : pt z ∈ b.trunk) : Cell.project s.epic (y z) = 0 := by
    have hlo := (CellSignedOn.const 0).gap (hy.signed .neg) b.isOpen_trunk W.on
    have hhi := ((hy.signed .pos).project s.epic).gap
      (CellSignedOn.const 0) b.isOpen_trunk W.on
    have low : 0 ≤ y z := gap_eq_zero.mp <| le_antisymm
      (maximum l (gap 0) (BTMetric.continuous_gap.comp (continuous_const.prodMk continuous_id))
        (fun i => gap_eq_zero.mpr (hx0 i)) hlo hz)
      (gap_nonneg ..)
    apply le_antisymm
    · exact gap_eq_zero.mp <| le_antisymm (maximum l
        (fun t => gap (Cell.project s.epic t) 0)
        (BTMetric.continuous_gap.comp ((Cell.continuous_project s.epic).prodMk continuous_const))
        (by simp [proj]) hhi hz) (gap_nonneg ..)
    · simpa using Cell.mono_project s.epic low
  refine ⟨_, ((hy.signed .neg).restrict s.monic).mark ?_,
    l.map (Cell.lip_restrict s.monic).uniformContinuous⟩
  apply (hy.rank b.isOpen_trunk W.on).congr
  intro p hp
  filter_upwards [(tendsto_pt_cn p).eventually (b.isOpen_trunk.mem_nhds hp)] with z hz
  rw [Cell.rk_restrict_project s (y z), vanish z hz]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings
