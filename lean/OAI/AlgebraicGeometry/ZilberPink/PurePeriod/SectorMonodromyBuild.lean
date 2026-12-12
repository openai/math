module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectorMonodromy
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftLower
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftFill

/-!
# Sector data construction

The through coordinates in b will use ordinary disc coordinates.
For the other coordinates we use differences of disc coordinates
(subtracting a shared dummy coordinate). This allows working on
a full corner to use prior results. The extra log monodromies
(including that of the dummy) vanish.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}
variable [DecidableEq I]

lemma tunnel {π : (I → ℂ) → C.T}
    (h : ∀ w, High 0 w → HolAt π (qexp w) ∧ π (qexp w) ∈ range C.u) :
    ∃ t : TubeLift V I, ∀ w, High 0 w → C.p (t.f w) = π (qexp w) := by
  let g := Function.invFun C.u ∘ π
  have e q (hm : π q ∈ range C.u) : C.u (g q) = π q :=
    Function.invFun_eq hm
  obtain ⟨t,ht⟩ := V.tunnel (g := g) (fun w hw => by
    obtain ⟨hp,hm⟩ := h w hw
    apply C.openImm.imm.regAt_comp_iff.mp
    exact hp.congr ((hp.continuousAt.eventually
      (C.openImm.isOpenEmbedding.isOpen_range.mem_nhds hm)).mono fun q hq => (e q hq).symm))
  exact ⟨t, fun w hw => (congrArg C.u (ht w hw)).trans (e _ (h _ hw).2)⟩

namespace SNCChart

variable (h : C.SNCChart z b x)

private def fill (b : Finset I) (c : I → ℂ) (r : ℝ) (q : Option I → ℂ) (i : I) :=
  c i + r * (q (some i) - if i ∈ b then 0 else q none)

private lemma fill_small (b : Finset I) {c : I → ℂ} {P : (I → ℂ) → Prop}
    (hm : ∀ᶠ y in 𝓝 c, P y) :
    ∃ r > 0, ∀ q, ‖q‖ < 1 → P (fill b c r q) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨ε / 2, by positivity, fun q hq => he ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
  intro i
  rw [Pi.sub_apply, fill, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
  have lt j := (norm_le_pi_norm q j).trans_lt hq
  suffices ‖q (some i) - if i ∈ b then 0 else q none‖ < 2 by
    exact (mul_lt_mul_of_pos_left this (by positivity : 0 < ε / 2)).trans_eq (by ring)
  apply (norm_sub_le ..).trans_lt
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_lt_add (lt _) (by split; simp; exact lt _)

private def slice (b : Finset I) (c : I → ℂ) (r d : ℝ)
    (w : I → ℂ) : Option I → ℂ
  | none => d
  | some i => (w i - c i) / r + if i ∈ b then 0 else (d:ℂ)

include h

private lemma slice_data (hz : ∀ i ∈ b, z x i = 0) {r} (hr : 0 < r)
    {P : (Option I → ℂ) → Prop} (hP : ∀ᶠ p in 𝓝 0, P p) :
    ∃ q : C.T → Option I → ℂ, HolAt q x ∧
      (∀ y, fill b (z x) r (q y) = z y) ∧
      (∀ y, ∀ i ∈ b, q y (some i) = z y i / (r:ℂ)) ∧
      (∀ j, j ∉ some '' (b : Set I) → q x j ∈ Complex.slitPlane) ∧
      (∀ᶠ y in 𝓝 x, P (q y)) := by
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have t : Tendsto (fun d => slice b (z x) r d (z x)) (𝓝 0) (𝓝 0) := by
    have c : Tendsto (fun d : ℝ => (d : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    apply tendsto_pi_nhds.mpr
    rintro (_|i)
    · exact c
    · by_cases hi : i ∈ b
      · simp [slice,hi]
      · simpa [slice,hi] using c
  obtain ⟨d,hd,hp⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((t.eventually hP.eventually_nhds).filter_mono nhdsWithin_le_nhds)).exists
  have dgood : (d : ℂ) ∈ Complex.slitPlane := Or.inl hd
  have hol : HolAt (fun y => slice b (z x) r d (z y)) x := by
    apply RegAt.pi
    rintro (_|i)
    · exact regAt_const
    · exact (((h.iso.holAt.apply i).sub regAt_const).div regAt_const rn).add regAt_const
  refine ⟨_,hol,?_,?_,?_,hol.continuousAt.eventually hp⟩
  · intro y
    funext i
    rw [fill, slice, slice, add_sub_cancel_right, mul_div_cancel₀ _ rn]
    ring
  · intro y i hi
    simp [slice,hi,hz i hi]
  · rintro (_|i) hi
    · exact dgood
    · have ni : i ∉ b := fun h => hi ⟨_,h,rfl⟩
      simpa [slice,ni] using dgood

private lemma base_data (hz : ∀ i ∈ b, z x i = 0) :
    ∃ r > (0:ℝ),
      let π := localInv z x ∘ fill b (z x) r
      ∀ q, ‖q‖ < 1 → HolAt π q ∧
        (π q ∈ range C.u ↔ ∀ j ∈ some '' (b : Set I), q j ≠ 0) := by
  obtain ⟨r,hr,e⟩ := fill_small b <|
    (holIsoAt_localInv h.iso).eventually.and <|
      (localInv_right h.iso).and ((tendsto_localInv h.iso).eventually h.base)
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨r,hr,?_⟩
  intro π q hq
  obtain ⟨hol,eq,m⟩ := e q hq
  refine ⟨hol.holAt.comp ?_,m.trans ?_⟩
  · apply RegAt.pi
    intro i
    by_cases hi : i ∈ b <;> simp only [fill, hi, ↓reduceIte] <;> fun_prop
  · change z (π q) ∈ away b ↔ _
    rw [show z (π q) = fill b (z x) r q from eq, forall_mem_image]
    exact forall₂_congr (fun i hi => by simp [fill,hi,hz i hi,rn])

lemma vortex (hz : ∀ i ∈ b, z x i = 0) : Nonempty (C.SectorMonodromy z b x) := by
  obtain ⟨r,hr,base⟩ := h.base_data hz
  let π := localInv z x ∘ fill b (z x) r
  obtain ⟨t,e⟩ := tunnel (π := π) (fun w hw => by
    obtain ⟨hol,m⟩ := base (qexp w) (by simpa using high_iff.mp hw)
    exact ⟨hol,m.mpr fun _ _ => Complex.exp_ne_zero _⟩)
  have supp := t.support (b := some '' (b : Set I)) ((eventually_high 0).mono e)
    ((eventually_mem_set.mpr (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun _ hq => base _ (mem_ball_zero_iff.mp hq))
  obtain ⟨A,k,up⟩ := t.upper
  obtain ⟨D,-,lo⟩ := t.lower
  obtain ⟨u,hol,adapt,-⟩ := t.extension
  obtain ⟨q,hq,eq,scale,extra,good⟩ := h.slice_data hz hr <| hol.and <|
    eventually_comap.mp <| (eventually_high 0).and (adapt.and (up.and lo))
  obtain ⟨hol0,unit⟩ := good.self_of_nhds.1
  refine ⟨⟨h,t,q,hq,r,hr,scale,extra,supp,u ∘ q,(holAt_iff.mpr hol0).comp hq,unit,
    ?_, ⟨A,k,?_⟩, ⟨D,?_⟩⟩⟩
  · filter_upwards [localInv_left h.iso,good] with y hy g w ew
    obtain ⟨high,adapt,-⟩ := g.2 w ew
    rw [ew] at adapt
    refine ⟨high,(e w high).trans ?_,adapt⟩
    simp only [π, Function.comp_apply, ew, eq]
    exact hy
  · exact good.mono fun _ g w ew => (g.2 w ew).2.2.1
  · exact good.mono fun _ g w ew i hi =>
      (g.2 w ew).2.2.2 _ ((supp _).mpr ⟨_,hi,rfl⟩)

lemma exists_vortex : ∃ a, (∀ i, i ∈ a ↔ i ∈ b ∧ z x i = 0) ∧ Nonempty (C.SectorMonodromy z a x) := by
  obtain ⟨a,ha,m⟩ := h.through
  exact ⟨a,m,ha.vortex (fun i hi => ((m i).mp hi).2)⟩

end SNCChart
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
