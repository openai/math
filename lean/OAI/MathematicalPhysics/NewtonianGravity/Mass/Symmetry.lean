module

import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs

/-!
# Types of ends: symmetries

All four predicates (`Normal`, `Super`, `Explosive`, `Collision`) are invariant under:
time flow, Galilean translations, rotations, time reversal (switching ends), relabeling
(also of masses), and similarity.

We handle all transformations uniformly in `transfers_of_change`. It suffices for positions
near the end to be related by time reparametrization (asymptotically linear), a linear map
(respecting coincidences and scaling the diameter), and an affine-in-time translation.
We only have to prove implications; then apply them also to inverse symmetries.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Filter Topology

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {s : Side} {z : Phase ι d}

section

variable {κ : Type} [Fintype κ] {n : Mass κ} {s' : Side} {y : Phase κ d}

private structure Transfers (m : Mass ι) (s : Side) (z : Phase ι d)
    (n : Mass κ) (s' : Side) (y : Phase κ d) : Prop where
  normal : m.Normal s z → n.Normal s' y
  super : m.Super s z → n.Super s' y
  explosive : m.Explosive s z → n.Explosive s' y
  collision : m.Collision s z → n.Collision s' y

private structure Same (m : Mass ι) (s : Side) (z : Phase ι d)
    (n : Mass κ) (s' : Side) (y : Phase κ d) : Prop where
  normal : n.Normal s' y ↔ m.Normal s z
  super : n.Super s' y ↔ m.Super s z
  explosive : n.Explosive s' y ↔ m.Explosive s z
  collision : n.Collision s' y ↔ m.Collision s z

private lemma same_of_transfers (h : Transfers m s z n s' y) (h' : Transfers n s' y m s z) :
    Same m s z n s' y :=
  ⟨⟨h'.normal, h.normal⟩, ⟨h'.super, h.super⟩, ⟨h'.explosive, h.explosive⟩,
    ⟨h'.collision, h.collision⟩⟩

private noncomputable def qs (m : Mass ι) (s : Side) (z : Phase ι d) (t : ℝ) :=
  ((m.vf d).flow (s.time t) z).1

omit [Fintype ι] [Fintype κ] in
private lemma mean_limit
    {q : ℝ → Config ι d} {q' : ℝ → Config κ d}
    {p : Config ι d} (hp : Tendsto (fun t => t⁻¹ • q t) atTop (𝓝 p))
    {τ : ℝ → ℝ} {k : ℝ} (hτ : Tendsto τ atTop atTop)
    (hk : Tendsto (fun t => τ t / t) atTop (𝓝 k))
    {L : Config ι d →L[ℝ] Config κ d} {u v : V d}
    (h : ∀ᶠ t in atTop, q' t = L (q (τ t)) + constConfig (u + t • v)) :
    ∃ p', Tendsto (fun t => t⁻¹ • q' t) atTop (𝓝 p') := by
  have h₁ := hk.smul ((L.continuous.tendsto p).comp (hp.comp hτ))
  have h₂ : Tendsto (fun t : ℝ => t⁻¹ • u + v) atTop (𝓝 ((0 : ℝ) • u + v)) :=
    (tendsto_inv_atTop_zero.smul_const u).add_const v
  refine ⟨_, (h₁.add ((constConfig.continuous.tendsto _).comp h₂)).congr' ?_⟩
  filter_upwards [h, hτ.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with t ht htτ ht0
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ht, smul_add,
    ← map_smul, smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ htτ.ne', mul_one,
    ← map_smul, ← map_smul, smul_add, inv_smul_smul₀ ht0.ne']

private lemma super_limit
    {D D' : ℝ → ℝ} (hD : Tendsto (fun t => D t / t) atTop atTop)
    {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    {τ : ℝ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hτ' : Tendsto (fun t => τ t / t) atTop (𝓝 k))
    (h : ∀ᶠ t in atTop, D' t = c * D (τ t)) :
    Tendsto (fun t => D' t / t) atTop atTop := by
  refine ((hτ'.pos_mul_atTop hk (hD.comp hτ)).const_mul_atTop hc).congr' ?_
  filter_upwards [h, hτ.eventually (eventually_gt_atTop 0)] with t ht ht'
  rw [Function.comp_apply, ht, div_mul_eq_mul_div, mul_div_cancel₀ _ ht'.ne',
    mul_div_assoc]

private lemma transfers_of_change
    (ho : z ∈ ordinary → y ∈ ordinary)
    (hl : (n.vf d).life s' y = ⊤ ↔ (m.vf d).life s z = ⊤)
    (L : Config ι d →L[ℝ] Config κ d)
    (hr : ∀ x, L x ∈ regularConfig ↔ x ∈ regularConfig)
    {c : ℝ} (hc : 0 < c) (hd : ∀ x, diameter (L x) = c * diameter x)
    (τ : ℝ → ℝ)
    (ht : Tendsto τ ((n.vf d).endFilter s' y) ((m.vf d).endFilter s z))
    {k : ℝ} (hk : 0 < k) (ht' : Tendsto (fun t => τ t / t) atTop (𝓝 k))
    (u v : V d)
    (hq : z ∈ ordinary → ∀ᶠ t in (n.vf d).endFilter s' y,
      qs n s' y t = L (qs m s z (τ t)) + constConfig (u + t • v)) :
    Transfers m s z n s' y := by
  have he (hlz : (m.vf d).life s z = ⊤) : (n.vf d).endFilter s' y = atTop := by
    rw [VF.endFilter, hl.mpr hlz, endFilter_top]
  have htTop (hlz : (m.vf d).life s z = ⊤) : Tendsto τ atTop atTop := by
    rwa [he hlz, VF.endFilter, hlz, endFilter_top] at ht
  have hD (hz : z ∈ ordinary) : ∀ᶠ t in (n.vf d).endFilter s' y,
      diameter (qs n s' y t) = c * diameter (qs m s z (τ t)) :=
    (hq hz).mono fun t h => by rw [h, diameter_add_constConfig, hd]
  constructor
  · rintro ⟨hz, hlz, p, hp⟩
    have h := hq hz
    rw [he hlz] at h
    exact ⟨ho hz, hl.mpr hlz, mean_limit (q := qs m s z) hp (htTop hlz) ht' h⟩
  · rintro ⟨hz, hlz, hp⟩
    have h := hD hz
    rw [he hlz] at h
    exact ⟨ho hz, hl.mpr hlz, super_limit hp hk hc (htTop hlz) ht' h⟩
  · rintro ⟨hz, hlz, hp⟩
    exact ⟨ho hz, mt hl.mp hlz, ((hp.comp ht).const_mul_atTop hc).congr'
      ((hD hz).mono fun _ h => h.symm)⟩
  · rintro ⟨hz, hlz, x, hx, hp⟩
    have h₁ : Tendsto (fun t => L (qs m s z (τ t))) _ (𝓝 (L x)) :=
      (L.continuous.tendsto _).comp (hp.comp ht)
    let T := ((n.vf d).life s' y).toReal
    have hT : Tendsto id ((n.vf d).endFilter s' y) (𝓝 T) := by
      rw [VF.endFilter, endFilter_of_ne_top (mt hl.mp hlz)]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    have hy := h₁.add ((constConfig.continuous.tendsto _).comp ((hT.smul_const v).const_add u))
    refine ⟨ho hz, mt hl.mp hlz, _, ?_, hy.congr' ((hq hz).mono fun _ h => h.symm)⟩
    rwa [add_constConfig_mem, hr]

private lemma ratio_id : Tendsto (fun t : ℝ => id t / t) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ ht => (div_self ht.ne').symm)

private lemma transfers_linear
    (ho : y ∈ ordinary ↔ z ∈ ordinary)
    (hl : (n.vf d).life s' y = (m.vf d).life s z)
    (L : Config ι d →L[ℝ] Config κ d)
    (hr : ∀ x, L x ∈ regularConfig ↔ x ∈ regularConfig)
    (hd : ∀ x, diameter (L x) = diameter x)
    (hq : ∀ t, qs n s' y t = L (qs m s z t)) :
    Transfers m s z n s' y := by
  refine transfers_of_change ho.mpr (by rw [hl]) L hr zero_lt_one
    (fun x => by rw [one_mul, hd]) id ?_ zero_lt_one ratio_id 0 0 ?_
  · rw [VF.endFilter, hl]
    exact tendsto_id
  · exact fun _ => Eventually.of_forall fun t => by
      rw [hq, smul_zero, add_zero, map_zero, add_zero]; rfl

end

private lemma transfers_flow {t : ℝ} (h : t ∈ (m.vf d).times z) :
    Transfers m s z m s ((m.vf d).flow t z) := by
  have hy := (m.vf d).flow_mem h
  refine transfers_of_change (fun _ => hy) ((m.vf d).life_flow_eq_top s h) 1 (fun _ => .rfl)
    zero_lt_one (fun x => (one_mul (diameter x)).symm)
    _ ((m.vf d).map_endFilter s h).le zero_lt_one ?_ 0 0 ?_
  · simp only [add_div]
    exact (add_zero (1 : ℝ)) ▸ ratio_id.add (tendsto_const_nhds.div_atTop tendsto_id)
  · intro _
    refine ((m.vf d).eventually_time_mem_times s hy).mono fun u hu => ?_
    rw [smul_zero, add_zero, map_zero, add_zero, qs, qs, s.time_add, s.time_time,
      ((m.vf d).flow_add_pair h hu.2).2]
    rfl

private lemma same_flow {t : ℝ} (h : t ∈ (m.vf d).times z) :
    Same m s z m s ((m.vf d).flow t z) := by
  obtain ⟨ht, he⟩ := (m.vf d).neg_pair h
  have hr := transfers_flow (s := s) ht
  rw [he] at hr
  exact same_of_transfers (transfers_flow h) hr

lemma normal_flow {t : ℝ} (h : t ∈ (m.vf d).times z) :
    m.Normal s ((m.vf d).flow t z) ↔ m.Normal s z :=
  (same_flow h).normal

lemma super_flow {t : ℝ} (h : t ∈ (m.vf d).times z) :
    m.Super s ((m.vf d).flow t z) ↔ m.Super s z :=
  (same_flow h).super

lemma explosive_flow {t : ℝ} (h : t ∈ (m.vf d).times z) :
    m.Explosive s ((m.vf d).flow t z) ↔ m.Explosive s z :=
  (same_flow h).explosive

lemma collision_flow {t : ℝ} (h : t ∈ (m.vf d).times z) :
    m.Collision s ((m.vf d).flow t z) ↔ m.Collision s z :=
  (same_flow h).collision

private lemma transfers_galilean (m : Mass ι) (s : Side) (w : V d × V d) (z : Phase ι d) :
    Transfers m s z m s (galilean w z) := by
  refine transfers_of_change (galilean_mem w).mpr (by rw [life_galilean]) 1 (fun _ => .rfl)
    zero_lt_one (fun x => (one_mul (diameter x)).symm)
    id ?_ zero_lt_one ratio_id w.1 (s.time 1 • w.2) ?_
  · rw [VF.endFilter, life_galilean]
    exact tendsto_id
  · rw [VF.endFilter, life_galilean]
    refine fun hz => ((m.vf d).eventually_time_mem_times s hz).mono fun t ht => ?_
    have h : t * s.time 1 = s.time t := by cases s <;> simp
    rw [qs, flow_galilean m w ht.2, smul_smul, h]
    rfl

private lemma same_galilean (m : Mass ι) (s : Side) (w : V d × V d) (z : Phase ι d) :
    Same m s z m s (galilean w z) := by
  have h := transfers_galilean m s (-w) (galilean w z)
  rw [galilean_galilean, neg_add_cancel, galilean_zero] at h
  exact same_of_transfers (transfers_galilean ..) h

lemma normal_galilean (m : Mass ι) (s : Side) (w : V d × V d) (z : Phase ι d) :
    m.Normal s (galilean w z) ↔ m.Normal s z :=
  (same_galilean m s w z).normal

lemma super_galilean (m : Mass ι) (s : Side) (w : V d × V d) (z : Phase ι d) :
    m.Super s (galilean w z) ↔ m.Super s z :=
  (same_galilean m s w z).super

lemma explosive_galilean (m : Mass ι) (s : Side) (w : V d × V d) (z : Phase ι d) :
    m.Explosive s (galilean w z) ↔ m.Explosive s z :=
  (same_galilean m s w z).explosive

lemma collision_galilean (m : Mass ι) (s : Side) (w : V d × V d) (z : Phase ι d) :
    m.Collision s (galilean w z) ↔ m.Collision s z :=
  (same_galilean m s w z).collision

private lemma transfers_reverse (m : Mass ι) (s : Side) (z : Phase ι d) :
    Transfers m s.flip z m s (reversePhase z) := by
  refine transfers_linear .rfl (m.life_reversePhase s z) 1 (fun _ => .rfl) (fun _ => rfl)
    (fun t => ?_)
  rw [qs, qs, flow_reversePhase, s.time_flip]
  rfl

private lemma same_reverse (m : Mass ι) (s : Side) (z : Phase ι d) :
    Same m s.flip z m s (reversePhase z) := by
  have h := transfers_reverse m s.flip (reversePhase z)
  rw [s.flip_flip, reversePhase_reversePhase] at h
  exact same_of_transfers (transfers_reverse ..) h

lemma normal_reversePhase (m : Mass ι) (s : Side) (z : Phase ι d) :
    m.Normal s (reversePhase z) ↔ m.Normal s.flip z :=
  (same_reverse m s z).normal

lemma super_reversePhase (m : Mass ι) (s : Side) (z : Phase ι d) :
    m.Super s (reversePhase z) ↔ m.Super s.flip z :=
  (same_reverse m s z).super

lemma explosive_reversePhase (m : Mass ι) (s : Side) (z : Phase ι d) :
    m.Explosive s (reversePhase z) ↔ m.Explosive s.flip z :=
  (same_reverse m s z).explosive

lemma collision_reversePhase (m : Mass ι) (s : Side) (z : Phase ι d) :
    m.Collision s (reversePhase z) ↔ m.Collision s.flip z :=
  (same_reverse m s z).collision

private lemma transfers_rotate {R : V d →L[ℝ] V d} (h : IsRot R) :
    Transfers m s z m s (rotatePhase R z) := by
  have hr := h.norm_map
  refine transfers_linear (rotatePhase_mem hr) (m.life_rotatePhase hr s z) (rotateConfig R)
    (fun _ => rotateConfig_mem hr) (diameter_rotateConfig hr) (fun t => ?_)
  rw [qs, qs, flow_rotatePhase m hr, rotatePhase_fst]

private lemma same_rotate {R : V d →L[ℝ] V d} (h : IsRot R) :
    Same m s z m s (rotatePhase R z) := by
  have he := transfers_rotate (m := m) (s := s) (z := rotatePhase R z) h.vadj
  rw [rotatePhase_rotatePhase, h.isOrth.vadj_mul, rotatePhase_one] at he
  exact same_of_transfers (transfers_rotate h) he

lemma normal_rotatePhase {R : V d →L[ℝ] V d} (h : IsRot R) :
    m.Normal s (rotatePhase R z) ↔ m.Normal s z :=
  (same_rotate h).normal

lemma super_rotatePhase {R : V d →L[ℝ] V d} (h : IsRot R) :
    m.Super s (rotatePhase R z) ↔ m.Super s z :=
  (same_rotate h).super

lemma explosive_rotatePhase {R : V d →L[ℝ] V d} (h : IsRot R) :
    m.Explosive s (rotatePhase R z) ↔ m.Explosive s z :=
  (same_rotate h).explosive

lemma collision_rotatePhase {R : V d →L[ℝ] V d} (h : IsRot R) :
    m.Collision s (rotatePhase R z) ↔ m.Collision s z :=
  (same_rotate h).collision

private lemma transfers_relabel {κ : Type} [Fintype κ] (e : ι ≃ κ)
    (m : Mass ι) (s : Side) (z : Phase ι d) :
    Transfers m s z (m.relabel e) s (relabelPhase e z) := by
  refine transfers_linear (relabelPhase_mem e) (m.life_relabelPhase e s z) (relabelConfig e)
    (fun _ => relabelConfig_mem e) (diameter_relabelConfig e) (fun t => ?_)
  rw [qs, qs, flow_relabelPhase, relabelPhase_fst]

private lemma same_relabel {κ : Type} [Fintype κ] (e : ι ≃ κ) :
    Same m s z (m.relabel e) s (relabelPhase e z) := by
  have h := transfers_relabel e.symm (m.relabel e) s (relabelPhase e z)
  rw [relabel_relabel_symm, relabelPhase_symm_apply_apply] at h
  exact same_of_transfers (transfers_relabel ..) h

lemma normal_relabelPhase {κ : Type} [Fintype κ] (e : ι ≃ κ)
    (m : Mass ι) (s : Side) (z : Phase ι d) :
    (m.relabel e).Normal s (relabelPhase e z) ↔ m.Normal s z :=
  (same_relabel e).normal

lemma super_relabelPhase {κ : Type} [Fintype κ] (e : ι ≃ κ)
    (m : Mass ι) (s : Side) (z : Phase ι d) :
    (m.relabel e).Super s (relabelPhase e z) ↔ m.Super s z :=
  (same_relabel e).super

lemma explosive_relabelPhase {κ : Type} [Fintype κ] (e : ι ≃ κ)
    (m : Mass ι) (s : Side) (z : Phase ι d) :
    (m.relabel e).Explosive s (relabelPhase e z) ↔ m.Explosive s z :=
  (same_relabel e).explosive

lemma collision_relabelPhase {κ : Type} [Fintype κ] (e : ι ≃ κ)
    (m : Mass ι) (s : Side) (z : Phase ι d) :
    (m.relabel e).Collision s (relabelPhase e z) ↔ m.Collision s z :=
  (same_relabel e).collision

lemma rescale_endpoint {r : ℝ} (hr : 0 < r) (T : ENNReal) :
    (ENNReal.ofReal r * T = ⊤ ↔ T = ⊤) ∧
    Tendsto (fun t => t / r) (endFilter (ENNReal.ofReal r * T)) (endFilter T) := by
  have h : ENNReal.ofReal r * T = ⊤ ↔ T = ⊤ := by
    rw [ENNReal.mul_eq_top, and_iff_right (ENNReal.ofReal_pos.mpr hr).ne']
    exact or_iff_left (fun h => ENNReal.ofReal_ne_top h.1)
  exact ⟨h, (map_div_endFilter hr T).le⟩

private lemma transfers_similarity {a : ℝ} (h : 0 < a) :
    Transfers m s z m s (similarity a z) := by
  have h₂ := pow_pos h 2
  have h₃ := pow_pos h 3
  obtain ⟨hl, ht⟩ := rescale_endpoint h₃ ((m.vf d).life s z)
  rw [← life_similarity m h] at hl ht
  refine transfers_of_change (similarity_mem h).mpr hl (a ^ 2 • 1)
    (fun x => smul_regularConfig h₂.ne') h₂ ?_ _ ht (div_pos zero_lt_one h₃) ?_ 0 0 ?_
  · intro x
    change diameter (a ^ 2 • x) = _
    rw [diameter_smul, abs_of_pos h₂]
  · exact (ratio_id.div_const _).congr (fun t => div_right_comm ..)
  · refine fun _ => Eventually.of_forall (fun t => ?_)
    have he : s.time t / a ^ 3 = s.time (t / a ^ 3) := by cases s <;> simp [neg_div]
    rw [smul_zero, add_zero, map_zero, add_zero, qs, flow_similarity m h, he]
    rfl

private lemma same_similarity {a : ℝ} (h : 0 < a) :
    Same m s z m s (similarity a z) := by
  have he := transfers_similarity (m := m) (s := s) (z := similarity a z) (inv_pos.mpr h)
  rw [similarity_similarity, inv_mul_cancel₀ h.ne', similarity_one] at he
  exact same_of_transfers (transfers_similarity h) he

lemma normal_similarity {a : ℝ} (h : 0 < a) :
    m.Normal s (similarity a z) ↔ m.Normal s z :=
  (same_similarity h).normal

lemma super_similarity {a : ℝ} (h : 0 < a) :
    m.Super s (similarity a z) ↔ m.Super s z :=
  (same_similarity h).super

lemma explosive_similarity {a : ℝ} (h : 0 < a) :
    m.Explosive s (similarity a z) ↔ m.Explosive s z :=
  (same_similarity h).explosive

lemma collision_similarity {a : ℝ} (h : 0 < a) :
    m.Collision s (similarity a z) ↔ m.Collision s z :=
  (same_similarity h).collision

end OAI.MathematicalPhysics.NewtonianGravity.Mass
