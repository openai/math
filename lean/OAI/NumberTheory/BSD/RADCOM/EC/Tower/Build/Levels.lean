module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Seeds
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Levels and transitions from seeds
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space Filter

variable {T : Tower} [T.CoreBridge] {D D' n : ℕ} {W V : HMat ℕ} {a b : T.A}

lemma realize (h : Valid D W) {s : T.X.Fn} (hs : s ∈ (T.levelLine D W).sects)
    (e : T.ofLevel D W s = a) :
    a ∈ T.level D W ∧ T.levelSection D W a = s := by
  cases e
  exact ⟨T.ofLevel_mem h.1 h.2 _, T.levelSection_ofLevel h.1 h.2 hs⟩

lemma realize_canon (h : Valid D W) {L : Line T.X} (hL : T.Strict L)
    (r : (T.levelLine D W - L).Ready 0)
    {s : T.X.Fn} (hs : s ∈ L.sects) (e : T.ofSection D L s = a) :
    a ∈ T.level D W ∧ T.levelSection D W a = (T.levelLine D W - L).canon 0 * s := by
  have ht := Line.mul_mem r.rigid.mem hs
  rw [sub_add_cancel] at ht
  exact realize h ht ((T.ofSection_canon h.1 hL (T.levelLine_strict h.2)
    (Line.ready_sub.mp r).2 hs).trans e)

variable [Seeds T]

lemma transition [CubeLaw] (hn : 0 < n) (ha : a ∈ T.level D W) :
    a ∈ T.level (D*n) W ∧
    T.levelSection (D*n) W a =
      T.E.widthPullN kbI color (D ^ 2 • W) n (T.levelSection D W a) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := Seeds.valid ha h0
  have hl := T.levelLine_strict h.2
  have r : (T.levelLine (D*n) W - (T.levelLine D W).pull (n • 𝟙 T.X)).Ready 0 := by
    rw [levelLine, scale]
    exact T.E.ready_width_nsmul kbI h.2 n
  rw [Curve.widthPullN, ← scale, Line.cpull_def]
  exact realize_canon (h.up hn) (hl.pull_nsmul n) r (Line.comap_mem _ _ (T.levelSection_mem ..))
    ((T.ofSection_transition h.1 hn hl (T.levelSection_mem ..)).trans
      (T.ofLevel_levelSection ha))

private lemma mul_lvl (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    a*b ∈ T.level D (W+V) := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain rfl | hb0 := eq_or_ne b 0
  · simp
  obtain ⟨hD,hW⟩ := Seeds.valid ha ha0
  obtain ⟨-,hV⟩ := Seeds.valid hb hb0
  rw [← T.ofLevel_levelSection ha, ← T.ofLevel_levelSection hb,
    ← T.ofLevel_mul hD hW hV (T.levelSection_mem ..) (T.levelSection_mem ..)]
  exact T.ofLevel_mem hD (by rw [smul_add]; exact hW.add hV) _

omit [Seeds T] in
private lemma lvl_zero (hD : 0 < D) : T.level D 0 = 1 := by
  apply le_antisymm
  · intro a ha
    let s := T.levelSection D 0 a
    have h : s ∈ T.X.Reg := by
      rw [← Line.mem_zero, ← T.levelLine_zero D]
      exact T.levelSection_mem ..
    -- Same argument as Coord/BandFrame, one_for.
    let c : KB := s (0 : T.X (.self KB))
    have e : c • (1 : T.X.Fn) = s := by
      rw [Algebra.smul_def, mul_one]
      refine Fn.ext _ _ ?_
      intro R x
      let g : Grid (fun _ : Unit => LR.self KB) R := .one (Algebra.ofId KB R)
      have hx := reg_const h (T.X.map g (fun _ => 0)) x
      rw [mem_Reg.mp h g] at hx
      exact hx
    have he := congrArg (T.ofLevel D 0) e
    rw [map_smul, T.ofLevel_one hD, Algebra.smul_def, mul_one] at he
    exact (Submodule.mem_one).mpr ⟨c, he.trans (T.ofLevel_levelSection ha)⟩
  · rw [Submodule.one_le, ← T.ofLevel_one hD]
    exact T.ofLevel_mem hD (by rw [smul_zero]; exact .zero) _

lemma levels [CubeLaw] [Curve.WidthRank] : T.Levels where
  level_le D W a ha := by
    obtain rfl | ha0 := eq_or_ne a 0
    · exact Submodule.zero_mem _
    have h := Seeds.valid ha ha0
    rw [← T.ofLevel_levelSection ha]
    exact T.ofSection_mem h.1 (T.levelLine_strictWidth h.2) _
  eventually_level := Seeds.mem.mp
  finite_level D W := by
    by_cases h : Valid D W
    · have : Module.Finite KB (T.levelLine D W).sects := Curve.WidthRank.finite ..
      exact Module.Finite.equiv (T.levelEquiv h.1 h.2).symm
    have hz : T.level D W = ⊥ := eq_bot_iff.mpr fun a ha =>
      (Submodule.mem_bot _).mpr (not_not.mp fun hn => h (Seeds.valid ha hn))
    rw [hz]; infer_instance
  mul_level := mul_lvl
  level_zero := lvl_zero
  level_mono hD' e W a ha := by
    obtain ⟨n,rfl⟩ := e
    exact (transition (Nat.pos_of_mul_pos_left hD') ha).1
  level_standard := Seeds.valid

lemma mul_mem (ha : a ∈ T.H W) (hb : b ∈ T.H V) :
    a*b ∈ T.H (W+V) :=
  Seeds.mem.mpr (((Seeds.mem.mp ha).and (Seeds.mem.mp hb)).mono fun _ h => mul_lvl h.1 h.2)

lemma h_zero : T.H 0 = 1 := by
  ext a
  rw [Seeds.mem]
  exact ((eventually_congr (divFilter.eventually_pos.mono fun D hD =>
    show a ∈ T.level D 0 ↔ a ∈ (1 : Submodule KB T.A) by rw [lvl_zero hD])).trans eventually_const)

lemma allowed (ha : a ∈ T.H W) (h0 : a ≠ 0) : W.Allowed :=
  let ⟨_,hl⟩ := (Seeds.mem.mp ha).exists
  (Seeds.valid hl h0).allowed

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
