module

public import OAI.AlgebraicGeometry.Langlands.Berk.Comparison
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clip

/-! Lower comparison on arcs, and clipping. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Berk

open Filter Topology Set
open NumberTheory.Langlands.LatticeModifications.Sampling

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]

/-- Local lower comparison, on classical points.

Lower semicontinuous; lower minorants (harmonic) on collars of
compact sets remain minorants throughout. Harmonic minorants
use the `HarmOn` definition: locally real spans of constants and
logs of analytic functions.
-/
def Low (x : Berk A) (u : (A →ₐ[K] K) → EReal) : Prop :=
  ∃ U ∈ 𝓝 x,
    (∀ z, pt z ∈ U → LowerSemicontinuousAt u z) ∧
    ∀ C ⊆ U, IsCompact C → ∀ h, HarmOn C h →
      (∀ y ∈ frontier C, ∀ᶠ z in y.cn K, ↑(h z) ≤ u z) →
      ∀ z, pt z ∈ C → ↑(h z) ≤ u z

namespace Low

variable {x : Berk A} {u v : (A →ₐ[K] K) → EReal} {f : (A →ₐ[K] K) → ℝ}

omit [IsAlgClosed K] in
lemma inf_closed (hu : Low x u) (hv : Low x v) : Low x (fun z => min (u z) (v z)) := by
  obtain ⟨U,m,u₁,u₂⟩ := hu
  obtain ⟨V,n,v₁,v₂⟩ := hv
  refine ⟨_,inter_mem m n,?_,?_⟩
  · intro z hz b hb
    obtain ⟨u',v'⟩ := lt_min_iff.mp hb
    exact ((u₁ z hz.1 _ u').and (v₁ z hz.2 _ v')).mono fun _ h => lt_min_iff.mpr h
  · intro C s k h hh l z hz
    exact le_min
      (u₂ C (s.trans inter_subset_left) k h hh
        (fun y hy => (l y hy).mono fun _ h => (le_min_iff.mp h).1) z hz)
      (v₂ C (s.trans inter_subset_right) k h hh
        (fun y hy => (l y hy).mono fun _ h => (le_min_iff.mp h).2) z hz)

lemma of_wpsh (h : WPSHAt x f) : Low x (fun z => ↑(- f z)) := by
  obtain ⟨U,m,_,usc,c⟩ := (collarComparison_iff_wpshat h.covered).mpr h
  refine ⟨U,m,?_,?_⟩
  · intro z hz b hb
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hb
    exact ((usc z hz).neg _ (EReal.coe_lt_coe_iff.mp hr')).mono
      fun _ h => hr.trans (EReal.coe_lt_coe h)
  · intro C s k g hg l z hz
    rw [EReal.coe_le_coe_iff,le_neg]
    exact c C s k (-g) hg.neg (fun y hy => (l y hy).mono
      fun _ h => le_neg.mp (EReal.coe_le_coe_iff.mp h)) z hz

lemma to_wpsh (h : Low x (fun z => ↑(f z))) (cx : Covered K x)
    (hb : ∀ᶠ y in 𝓝 x, ∃ b, ∀ᶠ z in y.cn K, |f z| ≤ b) :
    WPSHAt x (fun z => - f z) := by
  obtain ⟨U,m,lsc,c⟩ := h
  refine (collarComparison_iff_wpshat cx).mp ⟨_, inter_mem m hb,?_,?_,?_⟩
  · simpa only [abs_neg] using (fun y hy => hy.2)
  · intro z hz
    have : LowerSemicontinuousAt f z := fun _ hb =>
      (lsc z hz.1 _ (EReal.coe_lt_coe hb)).mono fun _ => EReal.coe_lt_coe_iff.mp
    exact this.neg
  · intro C s k g hg l z hz
    rw [neg_le,← EReal.coe_le_coe_iff]
    exact c C (s.trans inter_subset_left) k _ hg.neg (fun y hy => (l y hy).mono
      fun _ h => EReal.coe_le_coe (neg_le.mp h)) z hz

/-- If u compares from below after stopping (possibly at ∞)
and correcting by a subharmonic f, it still does after any
further stopping. -/
lemma stopped {c : ℝ} (hu : ∀ z, ↑c ≤ u z) (hf : WPSHAt x f)
    {b : EReal} (h : Low x (fun z => min b (u z) - f z)) {m : ℝ} (hm : ↑m ≤ b) :
    WPSHAt x (fun z => f z - clip m (u z)) := by
  have ne (z) : u z ≠ ⊥ := (EReal.bot_lt_coe c).trans_le (hu z) |>.ne'
  have k : Low x (fun z => ↑(clip m (u z) - f z)) := by
    convert (of_wpsh (hf.add_harm (HarmAt.const (-m)))).inf_closed h using 1
    ext z
    rw [EReal.coe_sub, coe_clip (ne z),show -(f z + -m) = m - f z by abel,EReal.coe_sub]
    have s : Monotone (fun t : EReal => t - f z) := fun _ _ e => add_le_add_left e _
    rw [← s.map_min, ← min_assoc,min_eq_left hm]
  conv => arg 2; ext; rw [← neg_sub]
  refine k.to_wpsh hf.covered (hf.eventually.mono fun y hy => ?_)
  obtain ⟨r,hr⟩ := hy.bounded
  refine ⟨max (- min m c) m + r, hr.mono fun z hz => (abs_sub _ _).trans
    (add_le_add (abs_le.mpr ⟨?_,?_⟩) hz)⟩
  · exact (neg_le.mp (le_max_left ..)).trans
      ((le_clip (ne z)).mpr ⟨min_le_left ..,(EReal.coe_le_coe (min_le_right ..)).trans (hu z)⟩)
  · exact (clip_le (ne z)).trans (le_max_right ..)

lemma clipped {c : ℝ} (hu : ∀ z, ↑c ≤ u z) (h : Low x u) (cx : Covered K x)
    (m : ℝ) : WPSHAt x (fun z => - clip m (u z)) := by
  simpa using stopped hu ((HarmAt.const 0).wpshAt cx)
    (b := ⊤) (by simpa using h) (m := m) le_top

end Low

end OAI.AlgebraicGeometry.Langlands.Berk
