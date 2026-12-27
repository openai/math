module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV

/-! # Lower semicontinuous representatives -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory

namespace BSD.P2.Profile

variable {F : Level} {p q : Profile}

theorem Phase.basic (hp : p.Phase F) : p.Basic := ⟨hp.nonneg, hp.compact⟩

private theorem envelope {X : Type*} [TopologicalSpace X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ g : X → ℝ, LowerSemicontinuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧
      ∀ x, ContinuousAt f x → g x = f x := by
  let S (x : X) := {r : ℝ | ∀ᶠ y in 𝓝 x, r ≤ f y}
  have hmem (x : X) : 0 ∈ S x := Eventually.of_forall hf
  have htop (x : X) {r} (hr : r ∈ S x) : r ≤ f x := (show ∀ᶠ y in 𝓝 x, r ≤ f y from hr).self_of_nhds
  let g (x : X) := sSup (S x)
  have hg (x : X) : g x ≤ f x := csSup_le ⟨_, hmem x⟩ (fun _ => htop x)
  have le_g (x : X) {r} (hr : r ∈ S x) : r ≤ g x :=
    le_csSup (show BddAbove (S x) from ⟨_, fun _ => htop x⟩) hr
  refine ⟨g, ?_, fun x => le_g x (hmem x), hg, ?_⟩
  · intro x r hr
    obtain ⟨a, ha, h⟩ := exists_lt_of_lt_csSup (show (S x).Nonempty from ⟨_, hmem x⟩) hr
    filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
    exact h.trans_le (le_g y hy)
  · intro x hx
    refine le_antisymm (hg x) <| le_of_forall_lt_imp_le_of_dense fun a ha => le_g x ?_
    exact hx.eventually (le_mem_nhds ha)

theorem Phase.exists_lower (hp : p.Phase F) :
    ∃ q : Profile, q.Lsc ∧ q.AtLevel F ∧ q ≤ p ∧ q =ᵐ[volume] p := by
  obtain ⟨f, hl, h0, hle, hc⟩ := envelope (p.down F) (fun z => hp.nonneg _)
  have hm (g) : Measurable (fun t => f ⟨t,g⟩) :=
    hl.measurable.comp (TimeType.continuous_mk continuous_id' continuous_const).measurable
  have ht : Tail f := (p.tail_down F).mono fun z => by
    rw [abs_of_nonneg (h0 z)]
    exact (hle z).trans (le_abs_self _)
  let q := ofLevel F f hm ht
  have hq : 0 ≤ q := fun _ => h0 _
  have hqp : q ≤ p := fun z => (hle _).trans_eq (hp.level.down_resTime z)
  have hqc : q.Compact :=
    hp.compact.mono fun z hz => le_antisymm ((hqp z).trans_eq hz) (hq z)
  refine ⟨q, ⟨⟨hq,hqc⟩, hl.comp F.continuous_resTime⟩, atLevel_ofLevel .., hqp, ?_⟩
  have mp : MeasurePreserving F.resTime :=
    TimeType.measurePreserving_map F.res F.continuous_res F.surjective_res
  filter_upwards [mp.quasiMeasurePreserving.ae (hp.bv.ae_continuousAt_down F)] with z hz
  exact (hc _ hz).trans (hp.level.down_resTime z)

end BSD.P2.Profile

namespace BSD.P2.Edges
variable {p q : Profile}

theorem mu_congr (h : p =ᵐ[volume] q) : p.mu = q.mu := integral_congr_ae h

theorem nu_congr (h : p =ᵐ[volume] q) : p.nu = q.nu := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

theorem transpose_congr (h : p =ᵐ[volume] q) :
    p.transpose =ᵐ[volume] q.transpose := by
  filter_upwards [(Measure.measurePreserving_inv volume).quasiMeasurePreserving.ae h] with z hz
  simp [hz]

theorem left_congr (h : p =ᵐ[volume] q) (z : TimeAxis) : p.left z =ᵐ[volume] q.left z :=
  (measurePreserving_mul_left volume z⁻¹).quasiMeasurePreserving.ae h

end BSD.P2.Edges

end OAI.NumberTheory.BirchSwinnertonDyer
