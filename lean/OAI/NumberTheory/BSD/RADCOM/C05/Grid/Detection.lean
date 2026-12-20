module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pass
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score

/-!
# A positive score detects a uniform gap

Normalize by tensoring. A sequence approaching volume fullness at a single
width gives an ultralimit full there (upper semicontinuity via finite
restriction tests), hence full everywhere by volume propagation; so its
score vanishes. But that score too is given by a finite restriction test.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Grid Sheet Filter Topology

variable [UPTheory] [HMat.RegionTheory] [SectionsTheory] [VolumeTheory]

namespace ScoreTest.Balanced

variable {T : Tower} [T.Laws] {C : Sheet}
  [C.Length] [C.Ab] [C.Linear KB] [C.Complete] [C.HonestMeets]
  {k : Kinds} {s : Shape k} {S : ScoreTest}

private theorem limit_score (v : S.Balanced s)
    (U : Ultrafilter ℕ) [FreeUl U]
    {W : ℕ → Grid T C} (w : ∀ i, (W i).IsGrid s false 1)
    {b : ℕ → ℝ} (hb : Tendsto b U (𝓝 1))
    (hle : ∀ i, b i ≤ (W i).vol s ∅ s.I) :
    Tendsto (fun i => S.eval (W i) 1) U (𝓝 0) := by
  have p := passes_of_isGrid U w
  have g := p.isGrid
  have he := s.face_empty
  have ha := s.valid_self false
  have full := vol_passed_ge U w he ha hb hle
  have upper := g.vol_le he ha
  rw [s.cap_empty_self, one_mul] at upper
  rw [← v.zero g (fun _ => g.full_of_unit (le_antisymm upper full))]
  have h := p.len_shift v.valid v.width
  rw [add_zero] at h
  exact (((h.div_const 1).const_mul S.scale).add_const S.offset)

private theorem gap_one (v : S.Balanced s) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ W : Grid T C,
      W.IsGrid s false 1 → ε ≤ S.eval W 1 → W.vol s ∅ s.I ≤ 1 - δ := by
  by_contra! h
  obtain ⟨u, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose W w high full using fun i => h _ (pos i)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
  have hb : Tendsto (fun i => 1 - u i) U (𝓝 1) := by
    simpa only [sub_zero] using (lim.const_sub 1).mono_left (Ultrafilter.of_le _)
  have lo := v.limit_score U w hb (fun i => (full i).le)
  exact he.not_ge (ge_of_tendsto' lo high)

end ScoreTest.Balanced

theorem scoreDetection : ScoreDetection where
  detect {k} {s} {S} v T _ {C} _ _ _ _ _ _ _ _ _ _ scales {ε} he := by
    obtain ⟨δ, pos, gap⟩ := v.gap_one (T := T) (C := C) he
    refine ⟨δ, pos, ?_⟩
    intro W m w hm high
    obtain ⟨X, rk⟩ := scales m⁻¹ (by positivity)
    have e : X.rk * m = 1 := by rw [rk, inv_mul_cancel₀ hm.ne']
    have wx := w.tensorLeft X
    have val := v.tensorLeft w (X := X) (by rw [rk]; positivity)
    rw [e] at wx val
    have h := gap _ wx (by rwa [val])
    rw [w.vol_tensorLeft X s.face_empty (s.valid_self false), rk] at h
    rwa [Grid.ratio, s.cap_empty_self, mul_one, div_eq_inv_mul]

end OAI.NumberTheory.BSD.RADCOM.C05
