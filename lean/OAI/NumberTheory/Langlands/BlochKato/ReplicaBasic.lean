module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicationReplica
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled

/-!
# Replica realization lemmas

The embeddings have dense union, and the images increase with the
stage, hence every point can be realized even with ordinary convergence.
The predicate `RepTo` only asks for convergence along a free ultrafilter.
It respects all state operations.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Geometry.Langlands Langlands

open Langlands.Lab Langlands.EN _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B : Lab K} (d : PosReal)
variable [ReplicaAPI] {n : ℕ}

section Embed

theorem dist_repEmbed (x y : State G (rep n A)) :
    dist (repEmbed d x) (repEmbed d y) = repScale d n * dist x y :=
  (ReplicaAPI.isReplica d G).dist_embed ..

theorem lon_repEmbed (x : State G (rep n A)) :
    lon (repEmbed d x) = repScale d n ^ 2 * lon x :=
  (ReplicaAPI.isReplica d G).lon_embed ..

theorem rate_replica (G : Geo K) (A : Lab K) :
    rate (replica d G) A = d.val ^ 2 * rate G A :=
  (ReplicaAPI.isReplica d G).rate ..

theorem repEmbed_zero (G : Geo K) (A : Lab K) (n : ℕ) :
    repEmbed d (0 : State G (rep n A)) = 0 :=
  (ReplicaAPI.isReplica d G).embed_zero ..

theorem repEmbed_push (e : Gate A B) (x : State G (rep n A)) :
    repEmbed d (push ((rep n).gate e) x) = push e (repEmbed d x) :=
  (ReplicaAPI.isReplica d G).embed_push ..

theorem repEmbed_tens (x : State G (rep n A)) (y : State G (rep n B)) :
    repEmbed d (repTens x y) = repEmbed d x ⊗ₑ repEmbed d y :=
  (ReplicaAPI.isReplica d G).embed_tens ..

theorem repEmbed_warm (x : State G (rep n A)) (t) :
    repEmbed d (warm x t) = warm (repEmbed d x) t :=
  (ReplicaAPI.isReplica d G).embed_warm ..

theorem repEmbed_anchor (G : Geo K) (A : Lab K) (n : ℕ) (t) :
    repEmbed d (anchor G (rep n A) t) = anchor (replica d G) A t := by
  rw [anchor, repEmbed_warm, repEmbed_zero]
  rfl

theorem pairing_repEmbed (x y : State G (rep n A)) :
    pairing (repEmbed d x) (repEmbed d y) = repScale d n ^ 2 * pairing x y := by
  rw [pairing, ← repEmbed_zero d G A n, dist_repEmbed, dist_repEmbed, dist_repEmbed, pairing]
  ring

theorem repEmbed_next (x : State G (rep n A)) :
    repEmbed d (repNext x) = repEmbed d x :=
  (ReplicaAPI.isReplica d G).embed_next ..

theorem repEmbed_further (x : State G (rep n A)) {m} (h : n ≤ m) :
    repEmbed d (repFurther x m) = repEmbed d x := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self]
  | succ m h ih => rw [repFurther_succ _ h, repEmbed_next, ih]

private theorem isometry_rescaled (G : Geo K) (A : Lab K) (n : ℕ) :
    Isometry (fun x : Rescaled ⟨_, repScale_pos d n⟩ (State G (rep n A)) => repEmbed d x.val) :=
  Isometry.of_dist_eq (fun _ _ => dist_repEmbed ..)

theorem repEmbed_interp (x y : State G (rep n A)) (t) :
    repEmbed d (interp x y t) = interp (repEmbed d x) (repEmbed d y) t := by
  simpa only [Rescaled.val_interp] using (isometry_rescaled d G A n).interp ⟨x⟩ ⟨y⟩ t

theorem repEmbed_dilate [IsCone G] (t) (x : State G (rep n A)) :
    repEmbed d (dilate t x) = dilate t (repEmbed d x) := by
  simpa only [Rescaled.val_dilate] using
    (isometry_rescaled d G A n).dilate (repEmbed_zero ..) t ⟨x⟩

end Embed

theorem repTo_zero (G : Geo K) (A : Lab K) :
    RepTo (fun _ => 0) (0 : State (replica d G) A) := by
  simp only [RepTo, repEmbed_zero]
  exact tendsto_const_nhds

theorem repTo_further (x : State G (rep n A)) :
    RepTo (repFurther x) (repEmbed d x) :=
  tendsto_const_nhds.congr'
    (UFrame.omega_le_atTop ((eventually_ge_atTop n).mono (fun _ h => (repEmbed_further d x h).symm)))

variable {d}

theorem approx_repEmbed (x : State (replica d G) A) {ε} (hε : 0 < ε) :
    ∃ n, ∃ y : State G (rep n A), dist x (repEmbed d y) < ε := by
  obtain ⟨_, h, hy⟩ := ((ReplicaAPI.isReplica d G).dense A).exists_dist_lt x hε
  obtain ⟨_, _, rfl⟩ := Set.mem_iUnion.mp h
  exact ⟨_, _, hy⟩

theorem exists_tendsto_repEmbed (x : State (replica d G) A) :
    ∃ u : RepSeq G A, Tendsto (fun n => repEmbed d (u n)) atTop (𝓝 x) := by
  obtain ⟨δ, -, hδ, hδ'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let f (n) (y : State G (rep n A)) := dist x (repEmbed d y)
  have h n : ∃ y, ∀ z, f n y < f n z + δ n := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty (f n)) (lt_add_of_pos_right _ (hδ n))
    exact ⟨y, fun z => hy.trans_le (add_le_add_left
      (csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ (Set.mem_range_self (f := f n) z)) _)⟩
  choose u hu using h
  refine ⟨u, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨n, y, hy⟩ := approx_repEmbed x (half_pos hε)
  filter_upwards [eventually_ge_atTop n, hδ'.eventually (gt_mem_nhds (half_pos hε))]
    with m hm hm'
  rw [dist_comm]
  refine (hu m (repFurther y m)).trans ?_
  unfold f
  rw [repEmbed_further _ _ hm]
  exact (add_lt_add hy hm').trans_eq (add_halves _)

theorem repTo_realizer (x : State (replica d G) A) : RepTo (repRealizer x) x := by
  obtain ⟨u, hu⟩ := exists_tendsto_repEmbed x
  exact Classical.epsilon_spec (p := fun u => RepTo u x)
    ⟨u, hu.mono_left UFrame.omega_le_atTop⟩

variable {u v : RepSeq G A} {x y : State (replica d G) A}
variable {s : ℕ → ℝ} {t : ℝ}

omit [ReplicaAPI] in
theorem RepTo.tendsto (h : RepTo u x) :
    Tendsto (fun n => repEmbed d (u n)) UFrame.omega.f (𝓝 x) := h

omit [ReplicaAPI] in
theorem RepTo.limit (h : RepTo u x) : repLimit d u = x :=
  tendsto_nhds_unique (Classical.epsilon_spec (p := RepTo u) ⟨x, h⟩).tendsto h.tendsto

theorem RepTo.dist (h : RepTo u x) (h' : RepTo v y) :
    Tendsto (fun n => repScale d n * dist (u n) (v n)) UFrame.omega.f (𝓝 (dist x y)) := by
  simpa only [dist_repEmbed] using h.tendsto.dist h'.tendsto

theorem RepTo.iff_dist (h : RepTo u x) :
    RepTo v x ↔ Tendsto (fun n => repScale d n * Dist.dist (v n) (u n)) UFrame.omega.f (𝓝 0) := by
  refine ⟨fun h' => dist_self x ▸ h'.dist h, fun hv => h.tendsto.congr_dist ?_⟩
  simpa only [dist_repEmbed, dist_comm] using hv

theorem RepTo.lon (h : RepTo u x) :
    Tendsto (fun n => repScale d n ^ 2 * lon (u n)) UFrame.omega.f (𝓝 (lon x)) := by
  simpa only [lon_repEmbed] using h.tendsto.lon

theorem RepTo.pairing (h : RepTo u x) (h' : RepTo v y) :
    Tendsto (fun n => repScale d n ^ 2 * pairing (u n) (v n)) UFrame.omega.f (𝓝 (pairing x y)) := by
  simpa only [pairing_repEmbed] using h.tendsto.pairing h'.tendsto

theorem RepTo.push (h : RepTo u x) (e : Gate A B) :
    RepTo (fun n => push ((rep n).gate e) (u n)) (push e x) := by
  simp only [RepTo, repEmbed_push]
  exact h.tendsto.pushState _

theorem RepTo.tens {v : RepSeq G B} {y} (h : RepTo u x) (h' : RepTo v y) :
    RepTo (fun n => repTens (u n) (v n)) (x ⊗ₑ y) := by
  simp only [RepTo, repEmbed_tens]
  exact h.tendsto.tens h'.tendsto

theorem RepTo.warm (h : RepTo u x) (ht : Tendsto s UFrame.omega.f (𝓝 t)) :
    RepTo (fun n => warm (u n) (s n)) (warm x t) := by
  simp only [RepTo, repEmbed_warm]
  exact h.tendsto.warm ht

theorem repTo_anchor (d : PosReal) (G : Geo K) (A : Lab K)
    (ht : Tendsto s UFrame.omega.f (𝓝 t)) :
    RepTo (fun n => anchor G (rep n A) (s n)) (anchor (replica d G) A t) :=
  (repTo_zero ..).warm ht

theorem RepTo.interp (h : RepTo u x) (h' : RepTo v y)
    (ht : Tendsto s UFrame.omega.f (𝓝 t)) :
    RepTo (fun n => interp (u n) (v n) (s n)) (interp x y t) := by
  simp only [RepTo, repEmbed_interp]
  exact h.tendsto.interp h'.tendsto ht

theorem RepTo.dilate [IsCone G] (h : RepTo u x) (ht : Tendsto s UFrame.omega.f (𝓝 t)) :
    RepTo (fun n => dilate (s n) (u n)) (dilate t x) := by
  simp only [RepTo, repEmbed_dilate]
  exact ht.dilate h.tendsto

end OAI.NumberTheory.Langlands.BlochKato
