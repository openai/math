module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Layer.Dime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.MeshLength

/-!
# Comparing rays to samples on ribbons

Our main use of mesh approximation is to transfer from plate
models (available at ribbons) to homogeneous positive models (rays).

Here we prove general criteria for a ray level to be tracked by its
sample levels. The ray at s+c takes samples using ribbons of slope s,
intercept J.lo • c on interval J. At each frequency the profile
discrepancy thus amounts to scalar multiples of c only: the s term is
common. In particular to estimate the ray by a relaxed sample it
suffices to relax along any e ≥ c, e ≥ 0.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Layer

variable {R : Type} [CommRing R] {A : Spectrum R}
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable (L : Layer A U) {I : Band}

/-- Samples at left endpoints, using fixed background slope s. -/
abbrev sample (s c : U) (J : Band) : AddSubgroup R :=
  L.ribbon J s (J.lo • c)

theorem le_sample_relaxed {s c e : U} (he : 0 ≤ e) (hc : c ≤ e) :
    L.ray I (s+c) ≤ L.ribbon I s (I.lo • c + I.span • e) := by
  refine L.family_mono le_rfl (fun r hr => ?_)
  rw [smul_add]
  refine add_le_add le_rfl ?_
  rw [← sub_le_iff_le_add', ← sub_smul]
  exact (smul_le_smul_of_nonneg_left hc (sub_nonneg.mpr hr.1)).trans
    (smul_le_smul_of_nonneg_right (sub_le_sub_right hr.2 _) he)

theorem le_gather_sample (hi : I.Pos) {s c e : U} (he : 0 ≤ e) (hc : c ≤ e)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : I.Tree in I.fine, L.ray I (s+c) ≤ t.gather (L.sample s (c + δ • e)) := by
  have hg := Band.eventually_fine (I := I)
    (P := fun J => L.ray J (s+c) ≤ L.sample s (c + δ • e) J)
    (mul_pos hi hδ) (fun J hj hs => by
      refine (L.le_sample_relaxed he hc).trans (L.family_mono le_rfl fun r _ => ?_)
      rw [smul_add, smul_smul]
      exact add_le_add le_rfl (add_le_add le_rfl (smul_le_smul_of_nonneg_right
        (hs.trans (mul_le_mul_of_nonneg_right hj.1 hδ.le)) he)))
  refine hg.mono fun _ ht x hx => ?_
  rw [← A.mem_part.mp hx.1]
  exact Band.Tree.gather_mem_of_every (ht.mono fun _ _ h => h (L.slice_mem_family _ hx))

theorem gather_sample_le (s c : U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : I.Tree in I.fine, t.gather (L.sample s c) ≤ L.ribbon I (s+c) (δ • |c|) := by
  refine ⟨δ,hδ,fun t ht => Band.Tree.gather_le (ht.mono fun J hj hs =>
    L.family_mono hj fun r hr => ?_)⟩
  rw [smul_add, add_assoc]
  exact add_le_add le_rfl ((J.lipBound_smul c).small hs J.lo_mem hr)

variable {L} {E : Point} [Module E.R R] [A.Resonates E]

theorem Measured.shadows_ray (m : L.Measured E) (hc : L.Closed) (hi : I.Pos) (s c : U) :
    A.Shadows E I (L.ray I (s+c)) (L.sample s c) where
  tidy := m.tidy_ray hi _
  sample _ hj := m.tidy_ribbon (hi.mono hj) ..
  part _ _ := L.family_le_part ..
  upper := by
    rw [tendsto_order]
    refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (E.loss_nonneg ..),
      fun ε hε => ?_⟩
    obtain ⟨δ,hδ,g⟩ := m.exists_slack hc hi (I.lip_smul (s+c)) (abs_nonneg c)
      (lt_add_of_pos_left _ hε)
    have t := m.tidy_ribbon hi (s+c) (δ • |c|)
    have h : L.ray I (s+c) ≤ L.ribbon I (s+c) (δ • |c|) :=
      L.family_mono le_rfl fun _ _ =>
        le_add_of_nonneg_right (smul_nonneg hδ.le (abs_nonneg c))
    refine (L.gather_sample_le s c hδ).mono fun _ ht =>
      (t.loss_mono ht le_rfl).trans_lt ?_
    rwa [← add_lt_add_iff_right (E.dime (L.ray I (s+c))),
      ← t.dime_eq (m.tidy_ray hi _) h]

/-- Tracking from lengths of ray and samples. -/
theorem Measured.tracks_of_mass (m : L.Measured E) (hc : L.Closed) (hi : I.Pos)
    {s c : U} (d : ℕ) (v : ℝ)
    (hx : E.dime (L.ray I (s+c)) ≤ v * I.mass 0)
    (hy : ∀ J ≤ I, E.dime (L.sample s c J) = v * J.weight d) :
    A.Tracks E I (L.ray I (s+c)) (L.sample s c) :=
  (m.shadows_ray hc hi s c).tracks_weight hi d v hy hx

/-- Tracking from pullback comparison to a tracked ambient. -/
theorem Measured.tracks_pull (m : L.Measured E) (hc : L.Closed) (hi : I.Pos)
    {s c : U} {W : AddSubgroup R} {Y : Band → AddSubgroup R}
    (k : A.Tracks E I W Y) (hx : L.ray I (s+c) ≤ W)
    {e : U} (he : 0 ≤ e) (he' : c ≤ e)
    (hp : ∀ J ≤ I, L.ribbon J s (J.lo • c + J.span • e) ⊓ Y J ≤ L.sample s c J) :
    A.Tracks E I (L.ray I (s+c)) (L.sample s c) := by
  refine (m.shadows_ray hc hi s c).tracks_pull k hx
    (Eventually.of_forall fun t x h => ?_)
  rw [← A.mem_part.mp h.1.1]
  exact Band.Tree.gather_mem_of_every
    ((Band.Tree.gather_every (t.every k.part) h.2).mono fun J hj g =>
      hp J hj ⟨L.le_sample_relaxed he he' (L.slice_mem_family _ h.1), g⟩)

/-- Tracking from lengths of samples, continuous along a single positive direction. -/
theorem Measured.tracks_cont (m : L.Measured E) (hc : L.Closed) (hi : I.Pos)
    {s c e : U} (he : 0 ≤ e) (he' : c ≤ e)
    (d : ℕ) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hy : ∀ δ : ℝ, 0 ≤ δ → ∀ J ≤ I,
      E.dime (L.sample s (c + δ • e) J) = f δ * J.weight d) :
    A.Tracks E I (L.ray I (s+c)) (L.sample s c) := by
  refine m.tracks_of_mass hc hi d (f 0) ?_ (by simpa using hy 0 le_rfl)
  refine ge_of_tendsto (hf.mul_const (I.mass 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  have g := m.shadows_ray hc hi s (c + δ • e)
  refine ge_of_tendsto (Band.tendsto_mul_weight hi d (f δ))
    ((L.le_gather_sample hi (s := s) he he' hδ).mono fun t ht => ?_)
  refine ((Band.Tree.tidy_gather (t.every g.sample)).dime_le ht).trans ?_
  rw [Band.Tree.dime_gather (t.every g.sample) (t.every g.part)]
  exact (t.total_congr (hy δ hδ.le)).le

end OAI.NumberTheory.Langlands.BlochKato.TP.Layer
