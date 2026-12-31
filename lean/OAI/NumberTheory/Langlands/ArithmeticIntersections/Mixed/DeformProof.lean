module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unity
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.Cyc.Thread
import OAI.NumberTheory.Langlands.Cyc.Family.Regular
import OAI.NumberTheory.Langlands.Study.StudyWittOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-! A good flow gives cyclotomic deformation. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Cyc Arith

variable {B : Base} {s : Spindle B.R} {T : PlaceTower}
  {p : Nat.Primes} {w : ℝ} {m : SoloLeg}

private theorem solo_mean (m : SoloLeg) (p : ℕ) :
    (m.req p).mean = (m.a - m.b/2) * m.ℓ := by
  rw [Request.mean, m.area]
  simp [SoloLeg.req]

private theorem solo_ramp (k : ℤ) :
    m.ramp s p w k = (s.target w p (m.req p)).ramp k 1 := by
  have : Subsingleton (⊥ : GField).G := by
    constructor
    intro a b
    ext x
    obtain ⟨q, rfl⟩ := LField.botEquiv.symm.surjective x
    rw [← Rat.cast_id q, map_ratCast, map_ratCast, map_ratCast]
  simp only [SoloLeg.ramp, Target.ramp, Spindle.target, solo_mean,
    LayerRamp.mk.injEq, true_and]
  funext u
  simp only [Request.level, Request.leg, SoloLeg.req, zero_add,
    (show {(1 : (⊥ : GField).G)} = Set.univ from
      Set.eq_univ_of_forall fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim ..))]

private theorem thick {S : Study (K p)} {U} {f : K p → K p} {t}
    (h : S.Domain U) (hf : S.RegOn U f) (ht : BLine.HarmOn U t)
    {r H : ℝ} (hr : 0 < r) (hr' : r < 1) (hH : 0 < H)
    (hb : ∀ z, BLine.pt z ∈ U → ‖f z‖ ≤ r ∧ t z ∈ Set.Icc 0 H) :
    ∃ a, (Cue.mk (thread ∘ f) t).Good S U a := by
  have hd z hz := (hb z hz).1.trans_lt hr'
  have hp := Cyc.psub p.val
  obtain ⟨δ,hδ,hq⟩ := exists_rat_btwn (div_pos
    (mul_pos hp (neg_pos.mpr (Real.log_neg hr hr'))) (logpos p.val))
  have hδ' := Rat.cast_pos.mp hδ
  refine ⟨⟨δ,hδ',H,hH,∅⟩, ?_, ht, ?_, fun hz => (hb _ hz).2⟩
  · exact (Study.wRegOn_const _).sub (Family.of_open h.sub h.isOpen hf hd).reg_B
  · intro z hz
    apply thread_thick hδ'.le
    rcases eq_or_ne (f z) 0 with h0 | h0
    · rw [h0]
      exact .zero
    · apply Tall.mono (Good.tall ⟨hd z hz, h0⟩)
      exact ((lt_div_iff₀ (logpos _)).mp hq).le.trans (mul_le_mul_of_nonneg_left
        (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr h0) (hb z hz).1)) hp.le)

private theorem contact_rate (h : m.Fits p w) {t q : ℝ} (ht : 0 ≤ t)
    (hi : t < m.b * Real.exp m.x * q) :
    ∃ d : ℚ, 0 ≤ d ∧ d * Real.log p ≤ q ∧ t ≤ (m.req p).rate p * d := by
  have h0 := mul_pos h.pos (Real.exp_pos m.x)
  have hp := logpos p.val
  have hi' : t / (m.req p).rate p < q / Real.log p := by
    change t / (m.b * Real.exp m.x * Real.log p) < _
    rw [← div_div, div_lt_div_iff_of_pos_right hp]
    rwa [div_lt_iff₀' h0]
  have h1 : 0 < (m.req p).rate p := mul_pos h0 hp
  obtain ⟨d,hd,hq⟩ := exists_rat_btwn hi'
  exact ⟨d, Rat.cast_nonneg.mp ((div_nonneg ht h1.le).trans hd.le),
    ((lt_div_iff₀ hp).mp hq).le, ((div_lt_iff₀' h1).mp hd).le⟩

variable [LMS.RevalueAPI.{0}]
    [BoxBranchAPI] [HaveCanSpec] [EvalRank]
    [Full B.R] [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

public theorem Flow.Good.unified
    {d : Flow B s} (hd : d.Good T) (hs : s.Valid B.pal Set.univ 1)
    {M : Marking B} (hm : d.marking T ≤ M) : d.Unified M := by
  intro w p e m h
  let v : AbovePrime (T.K 0) p := ⟨_, B.p_sector p e _⟩
  let i := Flow.soloEmbedding p
  have he : B.Matches T e i := ⟨0, bot_le, v, B.picks_sector .., SoloLeg.hom_ext ..⟩
  have ok : Flow.Allowed B T w e i (m.req p) := ⟨he, m.fits _ h, m.legal _ i⟩
  let u := d.stream w p i (m.req p)
  have hu := hd.fulfills hs ok
  refine ⟨⟨hu.pos, fun z => u.Y (thread z), fun z t ht => ⟨u.nonneg _ ht, u.upper _ _⟩,
    ?_, ?_, ?_, ?_, ?_⟩,rfl⟩
  · intro z t hz ht
    simpa only [Spindle.target, solo_mean] using hu.value (thread_root hz) ht
  · intro z z' q t hz hz' ht hc hi
    obtain ⟨δ,hδ,hq,hv⟩ := contact_rate h ht hi
    exact hu.close (thread_root hz) (thread_root hz') ht
      (thread_close _ _ hδ hz hz' (hc.mono hq)) hv
  · intro k
    rw [solo_ramp]
    exact hu.good.ramp ..
  · intro k t ht
    rw [solo_ramp]
    obtain ⟨δ,hδ⟩ := exists_rat_gt (t / (m.req p).rate p)
    have hr : 0 < (m.req p).rate p :=
      mul_pos (mul_pos h.pos (Real.exp_pos _)) (logpos _)
    exact hu.hit (thread_root (good_base _ _).1) ht (thread_hits ..)
      ((div_lt_iff₀' hr).mp hδ).le
  · intro S U f t h hf ht r H hr hr' hH hb
    obtain ⟨a,ha⟩ := thick h hf ht hr hr' hH hb
    change u.play e hu.pos (Cue.mk (thread ∘ f) t) ∈ M p e S U _
    have g := d.visible ok hu.pos a h ha
    exact hm p e S U _ g

public theorem Flow.Good.deforms
    {d : Flow B s} (hd : d.Good T) (hs : s.Valid B.pal Set.univ 1)
    {M : Marking B} (hm : d.marking T ≤ M) : Deforms s M :=
  (hd.unified hs hm).deforms

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
