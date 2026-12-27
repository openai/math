module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Cost

/-!
Strong continuity for the controlled action. In addition to ordinary orbit
continuity we need control on varying pulses converging to a fixed gate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CAT Set _root_.Filter Filter Topology

variable {S : World} {X G : Type} [Finite X] [Nonempty X] [Finite G] [Nonempty G]
variable {H : Subgroup (X → MatU G)}

namespace Neb

/-- Smooth for the internal action of a group of controlled gates:
small displacement under pulses pointwise in a suitable neighborhood of 1. -/
@[expose] def Smooth (H : Subgroup (X → MatU G)) (z : S.Mix X G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s ∈ 𝓝[H] (1 : X → MatU G),
    ∀ p : Pulse X G, (∀ m i, p m i ∈ s) → dist z (z.pulse p) ≤ ε

theorem closed_smooth : IsClosed {z : S.Mix X G | z.Smooth H} := by
  refine isClosed_of_closure_subset fun z hz ε hε => ?_
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hz _ (show 0 < ε/4 by positivity)
  obtain ⟨s,hs,h⟩ := hy (ε/2) (by positivity)
  refine ⟨s,hs,fun p hp => (dist_triangle4 _ y (y.pulse p) _).trans ?_⟩
  rw [dist_pulse, dist_comm y z]
  linarith [h p hp]

theorem mixClosed_smooth : MixClosed {z : S.Mix X G | z.Smooth H} := by
  constructor
  intro t ht x y hx hy ε hε
  obtain ⟨s,hs,h⟩ := hx ε hε
  obtain ⟨r,hr,h'⟩ := hy ε hε
  refine ⟨_,inter_mem hs hr,fun p hp => ?_⟩
  rw [(isometry_pulse p).catMix]
  exact (dist_mix_mix_le ht ..).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h p (fun m i => (hp m i).1)) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (h' p (fun m i => (hp m i).2)) ht.1)).trans_eq (by ring))

namespace Smooth

variable {z : S.Mix X G} {f : X → MatU G}

theorem mono (hz : z.Smooth H) {H' : Subgroup (X → MatU G)} (hle : H' ≤ H) : z.Smooth H' := by
  intro ε hε
  obtain ⟨s,hs,h⟩ := hz ε hε
  exact ⟨s,nhdsWithin_mono _ hle hs,h⟩

theorem wave (hz : z.Smooth H) (hf : f ∈ H) :
    (z.wave f).Smooth H := by
  intro ε hε
  obtain ⟨s,hs,h⟩ := hz ε hε
  have c : Tendsto (fun g => f⁻¹ * g * f) (𝓝[H] (1 : X → MatU G))
      (𝓝[H] (f⁻¹ * 1 * f)) :=
    (continuousWithinAt_const.mul continuousWithinAt_id |>.mul continuousWithinAt_const).tendsto_nhdsWithin
      (fun _ hg => H.mul_mem (H.mul_mem (H.inv_mem hf) hg) hf)
  rw [mul_one, inv_mul_cancel] at c
  refine ⟨_,c hs,fun p hp => ?_⟩
  rw [← dist_wave _ _ f⁻¹, wave_inv_wave, Neb.wave, Neb.wave,
    ← pulse_mul, ← pulse_mul]
  exact h _ hp

theorem at_gate (hz : z.Smooth H) (hf : f ∈ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ 𝓝[H] f, ∀ p : Pulse X G, (∀ᶠ m in deep, ∀ᶠ i in S.e.u, p m i ∈ s) →
      dist (z.wave f) (z.pulse p) ≤ ε := by
  classical
  obtain ⟨s,hs,h⟩ := hz ε hε
  have c : Tendsto (fun g => f⁻¹ * g) (𝓝[H] f) (𝓝[H] (f⁻¹ * f)) :=
    (continuousWithinAt_const.mul continuousWithinAt_id).tendsto_nhdsWithin
      (fun _ hg => H.mul_mem (H.inv_mem hf) hg)
  rw [inv_mul_cancel] at c
  refine ⟨_,c hs,fun p hp => ?_⟩
  rw [← dist_wave _ _ f⁻¹, wave_inv_wave, Neb.wave, ← pulse_mul]
  let q := (Pulse.const f⁻¹) * p
  obtain ⟨a,ha,b⟩ := q.bound_pos
  let r : Pulse X G := ⟨fun m i => if q m i ∈ s then q m i else 1, a, by
    intro m i y
    split
    · exact b m i y
    · exact MatU.Bound.one.mono ha.le⟩
  rw [pulse_congr z (p:=q) (q:=r) (hp.mono fun _ hm => hm.mono fun _ hi => (_root_.ite_eq_left hi).symm)]
  exact h r (fun m i => by
    dsimp [r]
    split
    · assumption
    · exact mem_of_mem_nhdsWithin H.one_mem hs)

theorem pulse_eq (hz : z.Smooth H) (hf : f ∈ H) {p : Pulse X G}
    (ht : ∀ s ∈ 𝓝[H] f, ∀ᶠ m in deep, ∀ᶠ i in S.e.u, p m i ∈ s) :
    z.pulse p = z.wave f := by
  symm
  refine dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  obtain ⟨s,hs,h⟩ := hz.at_gate hf ε hε
  exact h p (ht _ hs)

theorem continuousOn (hz : z.Smooth H) :
    ContinuousOn (fun f => z.wave f) H := by
  intro f hf
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr (fun ε hε => ?_)
  obtain ⟨s,hs,h⟩ := hz.at_gate hf ε hε
  filter_upwards [hs] with g hg
  rw [Metric.mem_closedBall, dist_comm]
  exact h (.const g) (Eventually.of_forall fun _ => Eventually.of_forall fun _ => hg)

theorem tendsto (hz : z.Smooth H) (hf : f ∈ H)
    {ι : Type*} {l : Filter ι} {g : ι → X → MatU G} {w : ι → S.Mix X G}
    (hg : Tendsto g l (𝓝[H] f)) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => (w i).wave (g i)) l (𝓝 (z.wave f)) := by
  have h := (hz.continuousOn f hf).tendsto.comp hg
  apply (tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (z.wave (g i)) _) ?_
  simpa [Function.comp] using
    (tendsto_iff_dist_tendsto_zero.mp hw).add (tendsto_iff_dist_tendsto_zero.mp h)

end Smooth
end Neb

variable (X) (P : Type) [Finite P]

/-- Controlled bit blocks (GL₂). -/
@[expose] def chambers : Subgroup (X → MatU (P × Fin 2)) where
  carrier := {f | ∃ u, f = fun a => MatU.block (u a)}
  one_mem' := ⟨fun _ _ => 1, funext fun _ => MatU.block_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, funext fun a => (MatU.block_mul (u a) (v a)).symm⟩
  inv_mem' := by
    rintro _ ⟨u,rfl⟩
    exact ⟨_, funext fun a => (MatU.block_inv (u a)).symm⟩

/-- Controlled bit blocks (SL₂). -/
@[expose] def special : Subgroup (X → MatU (P × Fin 2)) where
  carrier := {f | ∃ u, f = (fun a => MatU.block (u a)) ∧ ∀ a p, (u a p).det = 1}
  one_mem' := ⟨fun _ _ => 1, funext fun _ => MatU.block_one.symm, fun _ _ => MatU.det_one⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    refine ⟨_, funext (fun a => (MatU.block_mul (u a) (v a)).symm), ?_⟩
    simp [MatU.det_mul, hu,hv]
  inv_mem' := by
    rintro _ ⟨u,rfl,hu⟩
    refine ⟨_, funext (fun a => (MatU.block_inv (u a)).symm), ?_⟩
    simp [MatU.det_inv, hu]

omit [Finite X] [Nonempty X] in
theorem special_le : special X P ≤ chambers X P := fun _ ⟨_,e,_⟩ => ⟨_,e⟩

variable {X P} [Nonempty P]

namespace Sky

private theorem smooth_bit {x : S.Sky X} {t : ℝ}
    {U : Subgroup (X → MatU (P × Fin 2))} {R : (X → P → MatU (Fin 2)) → Prop}
    (rep : ∀ f ∈ U, ∃ u, f = (fun a => MatU.block (u a)) ∧ R u)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ → ℕ → X → P → MatU (Fin 2),
      (∀ m i a p, dist (u m i a p) 1 ≤ δ) → (∀ m i, R (u m i)) →
      x.Pays t (fun m i a => MatU.block (u m i a)) ε) :
    (x.fog _ t).Smooth U := by
  let := Fintype.ofFinite X
  intro ε hε
  obtain ⟨δ,hδ,h'⟩ := h ε hε
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ hδ))
    self_mem_nhdsWithin,fun p hp => (pays_pulse p).mp ?_⟩
  choose u eu ru using fun m i => rep _ (hp m i).2
  refine (h' u ?_ ru).congr fun m i a => congrFun (eu m i).symm a
  intro m i a
  have hb := (hp m i).1
  rw [eu, Metric.mem_closedBall, dist_pi_le_iff hδ.le] at hb
  refine (MatU.dist_block_le_iff _ (fun _ => 1) hδ.le).mp ?_
  rw [MatU.block_one]
  exact hb a

theorem smooth_chambers_of {x : S.Sky X} {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ → ℕ → X → P → MatU (Fin 2),
      (∀ m i a p, dist (u m i a p) 1 ≤ δ) →
      x.Pays t (fun m i a => MatU.block (u m i a)) ε) :
    (x.fog _ t).Smooth (chambers X P) := by
  apply smooth_bit (U:=chambers X P) (R:=fun _ => True) (fun _ ⟨u,e⟩ => ⟨u,e,trivial⟩)
  intro ε he
  obtain ⟨δ,hd,h'⟩ := h ε he
  exact ⟨δ,hd,fun u hu _ => h' u hu⟩

theorem smooth_special_of {x : S.Sky X} {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ → ℕ → X → P → MatU (Fin 2),
      (∀ m i a p, dist (u m i a p) 1 ≤ δ) → (∀ m i a p, (u m i a p).det = 1) →
      x.Pays t (fun m i a => MatU.block (u m i a)) ε) :
    (x.fog _ t).Smooth (special X P) :=
  smooth_bit (R:=fun u => ∀ a p, (u a p).det = 1) (fun _ h => h) h

end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
