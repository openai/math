module
public import OAI.NumberTheory.Beal.Profile.ProductTransfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {T : Shape} {a d : ℝ} {f : ℝ → ℝ}

def re (d : ℝ) (f : ℝ → ℝ) (r : ℝ) := f (d * r)

lemma re_line (a b s d : ℝ) :
    re d (line a b s) = line a b (s / d) := by
  funext r
  unfold re line bend
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

variable (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i))
local notation "P" => L.raster I S
local notation "Q" => L.raster I T

/-- Rescale degree `d`. -/
structure Law (I : Sector) (d : ℝ) (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i)) : Prop where
  pos : 0 < d
  pull {a b s : ℝ} (hs : 0 < s) :
    (q L I T a b s).pull (up a) φ ≤ q L I S a b (s / d)
  homogeneous {k : ℝ} (hk : 0 < k) :
    ∃ c c', Score L c k ∧ Score L c' (k / d) ∧
      ∀ᶠ i in U B, ∀ x, φ i (sc L S c' i x) = sc L T c i (φ i x)

variable {φ}
variable [Bose]

namespace Law
variable (law : Law I d φ)
include law

lemma has_line {s b : ℝ} (hs : 0 < s) {W : World L.series} {x}
    (hx : W.Has (P a (line a b (s / d))) x) :
    W.Has (Q a (line a b s)) (fun i w => φ i (x i w)) := by
  rw [raster_line hs]
  rw [raster_line (div_pos hs law.pos)] at hx
  exact (World.has_pull.mp (hx.mono (law.pull hs))).2

lemma tent_le {s b h : ℝ} (hs : 0 < s) :
    (Q a (line a b s ⊓ line a h (-s))).pull (up a) φ ≤
      P a (re d (line a b s ⊓ line a h (-s))) := by
  change _ ≤ P a (re d (line a b s) ⊓ re d (line a h (-s)))
  rw [re_line, re_line]
  obtain ⟨k, hk⟩ := exists_gt s
  obtain ⟨c, c', hc, hc', scale⟩ := law.homogeneous (hs.trans hk)
  have hk : 0 < -s + k := by linarith
  obtain ⟨e, h₁, h₂⟩ :=
    ((eventual_transfer_lines (I := I) (S := T) (a := a) (h := b) (j := h) hc hs hk).and
     (eventual_transfer_lines (I := I) (S := S) (a := a) (h := b) (j := h) (t := -s / d)
       hc' (div_pos hs law.pos) (by rw [← add_div]; exact div_pos hk law.pos))).exists
  rw [← h₁, ← h₂, ← add_div, Probe.le_iff]
  intro W x
  rw [World.has_pull, World.has_sup, World.has_sup,
    World.has_transfer, World.has_transfer, World.has_tap, World.has_tap]
  rintro ⟨⟨y, hy, hx⟩, ht⟩
  refine ⟨ht, ⟨_, law.has_line hk hy, (law.has_line hs hx).congr ?_⟩,
    ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext w
  rw [map_sub, hi]

lemma lsc_le (hf : Radial a f) (hf' : LowerSemicontinuous f) :
    (Q a f).pull (up a) φ ≤ P a (re d f) := by
  rw [Probe.le_iff]
  intro W x hx
  have hf₂ : Radial a (re d f) := hf.dilate law.pos
  have ht := hx.mono (tap_le_raster hf₂)
  rw [World.has_pull]
  refine ⟨ht, World.has_of_approx (hx.typed.map _) fun ε hε => ?_⟩
  let μ := L.μShape I T 1
  let p j := W.Has (Q a j) (fun i w => φ i (x i w))
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [raster_defect hf hj, Asymptotic.const_le]
    exact hc
  refine approx_of_local μ hf p ?_ ?_ ?_ hε
  · unfold p; rw [raster_const, World.has_tap]
    exact ⟨hx.typed.map _, (World.has_tap.mp ht).2.map _⟩
  · intro _ _ hg hj pg pj
    unfold p; rw [← raster_sup hg hj, World.has_sup]
    exact ⟨pg, pj⟩
  · intro r hr t ha ht
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, hle, k⟩ := local_tent hf hf' hr ha ht
    exact ⟨_, radial_tent hs, (World.has_pull.mp (hx.mono
      ((law.tent_le hs).trans (raster_mono ((radial_tent hs).dilate law.pos) hf₂
         fun _ hr => hle _ (mul_pos law.pos hr))))).2, k⟩

lemma le (hf : Radial a f) :
    (Q a f).pull (up a) φ ≤ P a (re d f) := by
  rw [← Probe.defect_eq_zero]
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Probe.defect_nonneg ..)
  have hf' : Radial a (re d f) := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := exists_lsc (L.μShape I S 1) hf' hε
  apply le_trans (Probe.defect_mono (P' := P a g) ?_ le_rfl)
  · rw [raster_defect hg hf', zero_add, Asymptotic.const_le]
    exact hc
  have hd := inv_pos.mpr law.pos
  have he : re d (re d⁻¹ g) = g := funext fun _ => by unfold re; rw [inv_mul_cancel_left₀ law.pos.ne']
  rw [← he]
  have hg₂ : Radial a (re d⁻¹ g) := hg.dilate hd
  refine (Probe.pull_mono φ (raster_mono hf hg₂ ?_)).trans
    (law.lsc_le hg₂ (hg'.comp (continuous_const.mul continuous_id')))
  intro r hr
  simpa only [re, mul_inv_cancel_left₀ law.pos.ne'] using hle _ (mul_pos hd hr)

lemma piece {g h : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (ns : ∀ r, 0 < r → max (g r) (h r) = f r)
    (ni : ∀ r, 0 < r → min (g r) (h r) = a)
    (exact : P a (re d f) ≤ (Q a f).pull (up a) φ) :
    P a (re d g) ≤ (Q a g).pull (up a) φ := by
  have e : Q a f = Q a g ⊔ Q a h := by
    rw [raster_sup hg hh]
    exact (raster_congr (hg.sup hh) hf ns).symm
  rw [e, Probe.pull_sup] at exact
  have hg' : Radial a (re d g) := hg.dilate law.pos
  have hh' : Radial a (re d h) := hh.dilate law.pos
  have hl : P a (re d g) ≤ P a (re d f) :=
    raster_mono hg' (hf.dilate law.pos) (fun _ hr =>
      (le_max_left ..).trans_eq (ns _ (mul_pos law.pos hr)))
  have hu := (hl.trans exact).trans (sup_le_sup le_rfl (law.le hh))
  have hd : P a (re d g) ⊓ P a (re d h) = Probe.tap (up a) := by
    rw [raster_inf hg' hh', ← raster_const]
    exact raster_congr (hg'.inf hh') (.const _) (fun _ hr => ni _ (mul_pos law.pos hr))
  have he := Probe.modular (P a (re d h)) (law.le hg)
  rw [inf_comm, hd, sup_eq_left.mpr (Probe.tap_le_pull ..), inf_of_le_right hu] at he
  exact he.ge

omit law [Bose] in
lemma radial_piecewise {g : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    Radial a (s.piecewise f g) := by
  apply (hf.sup hg).of_le (hf.measurable.piecewise hs hg.measurable)
  · intro r hr
    exact iteInduction (fun _ => hf.le hr) (fun _ => hg.le hr)
  · intro r hr
    simp only [Set.piecewise]
    split <;> simp

lemma eq (hf : Radial a f)
    (ex : ∀ b, (q L I T a b 1).pull (up a) φ = q L I S a b (1 / d)) :
    (Q a f).pull (up a) φ = P a (re d f) := by
  classical
  let line' (b : ℚ) := line a b 1
  let s b := {r | line' b r ≤ f r}
  let g b := (s b).piecewise (line' b) (fun _ => a)
  apply le_antisymm (law.le hf)
  rw [← Probe.defect_le_zero]
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let p j := P a j ≤ (Q a f).pull (up a) φ
  have hf' : Radial a (re d f) := hf.dilate law.pos
  suffices ∃ j, Radial a j ∧ p j ∧ cost (L.μShape I S 1) (re d f) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    apply le_trans (Probe.defect_mono le_rfl hj')
    rwa [raster_defect hf' hj, zero_add, Asymptotic.const_le]
  refine approx_of_countable _ hf' p ?_ (fun b => re d (g b)) ?_ ?_ hε
  · intro _ _ hi hj pi pj
    unfold p; rw [← raster_sup hi hj]
    exact sup_le pi pj
  · intro b
    have hl : Radial a (line' b) := radial_line one_pos
    have hs : MeasurableSet (s b) := measurableSet_le hl.measurable hf.measurable
    have hg : Radial a (g b) := radial_piecewise hl (.const _) hs
    have le : Q a (g b) ≤ Q a f := by
      refine raster_mono hg hf fun r hr => ?_
      simp only [g, Set.piecewise]
      split
      · exact ‹r ∈ s b›
      · exact hf.le hr
    have he : P a (re d (line' b)) ≤ (Q a (line' b)).pull (up a) φ := by
      unfold line'
      rw [re_line, raster_line one_pos, raster_line (one_div_pos.mpr law.pos), ex]
    refine ⟨hg.dilate law.pos, (law.piece hl hg
      (radial_piecewise (.const _) hl hs) ?_ ?_ he).trans (Probe.pull_mono _ le)⟩
    all_goals
      intro r hr
      simp only [g, Set.piecewise]
      split <;> simp [hl.le hr]
  · intro r hr t _ ht
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (add_lt_add_left ht (1 / (d * r)))
    have hx : d * r ∈ s b :=
      max_le (hf.le (mul_pos law.pos hr)) (sub_le_iff_le_add.mpr hb'.le)
    refine ⟨b, ?_⟩
    unfold re g
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact (le_sub_iff_add_le.mpr hb.le).trans (le_max_right ..)

end Law

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)

omit [Bose] in
lemma score_pow {c : B} {k : ℝ} (hc : Score L c k) (n : ℕ) :
    Score L (c ^ n) (n * k) :=
  ⟨L.O.pow_mem hc.mem _, by rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]⟩

omit [Bose] in
private lemma rescale (m n s : ℝ) : s / (n / m) = m * (s / n) := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]

include hm hn in
lemma unary_law (g : Shape.Unary m n S T) :
    Law (L := L) I ((n : ℝ) / m) (fun _ => g.f) where
  pos := by positivity
  pull {a b s} hs := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
      L.bose.pull_query_unary_le (I := I) (a := up a) (c := up b) g (div_pos hs hn).le
  homogeneous {k} hk := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc⟩ := exists_score L (div_pos hk hn)
    rw [rescale]
    refine ⟨c ^ n, _, ?_, score_pow hc m, ?_⟩
    · simpa only [mul_div_cancel₀ _ hn.ne'] using score_pow hc n
    · filter_upwards [L.eventually_mem_S hc.mem] with i hi x
      rw [sc, sc, L.red_pow hi, L.red_pow hi, g.f_scale]

include hm hn in
lemma raster_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T) :
    (Q a f).pull (up a) (fun _ => g.f) ≤ P a (fun r => f ((n : ℝ) / m * r)) :=
  (unary_law hm hn g).le hf

include hm hn in
lemma raster_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T) (hg : g.Reflects) :
    (Q a f).pull (up a) (fun _ => g.f) = P a (fun r => f ((n : ℝ) / m * r)) := by
  refine (unary_law hm hn g).eq hf fun b => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
    L.bose.pull_query_unary (I := I) (a := up a) (c := up b) hg (one_div_pos.mpr hn).le

lemma raster_pull_bilin_le {V : Shape} (hf : Radial a f) (g : Shape.Bilin V S T)
    (c : ∀ i, V.X (L.R i)) :
    (Q a f).pull (up a) (fun i => g.f (c i)) ≤ P a f := by
  suffices Law I 1 (fun i => g.f (c i)) by
    simpa only [show re 1 f = f by funext r; simp [re]] using this.le hf
  refine ⟨one_pos, ?_, ?_⟩
  · intro a b s hs
    rw [div_one, Probe.le_iff]
    intro W x hx
    refine World.has_pull.mpr ⟨hx.mono (tap_le_q hs.le), ?_⟩
    simpa only [zero_add] using L.bose.has_query_bilin g le_rfl hs.le (W.has_const _ c) hx
  · intro k hk
    obtain ⟨_, h⟩ := exists_score L hk
    rw [div_one]
    exact ⟨_, _, h, h, Eventually.of_forall fun _ _ => g.scale_r ..⟩

end OAI.NumberTheory.Beal.LocalModel.H
