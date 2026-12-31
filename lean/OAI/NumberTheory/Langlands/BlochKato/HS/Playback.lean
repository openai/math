module

public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceAPI
import OAI.NumberTheory.Langlands.BlochKato.Flashes.WeakLimits

import OAI.NumberTheory.Langlands.BlochKato.HS.ReplayLimits
import OAI.NumberTheory.Langlands.BlochKato.HS.Replay.ReplayBox

/-!
# Replay preserves the trace

Replay hypotheses involve degrees only; the transverse field is recovered
weakly, modulo offsets. Stability implies independence of choices: lifts
of the same point give fields at distance tending to zero, by taking joint
proximal tests at times tending to zero. It also ensures that at joint prox
outputs of positive time we get the right field lifts through *any* nearby
input (no rate or slope assumptions). Thus we can pass the energy on boxes,
comparing with arbitrary interpolated vertices; see `Replay.ReplayBox`.

Provides `traceAPI`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS
namespace Replay
open Filter
open scoped Topology RealInnerProductSpace

variable {X H I : Type} {Y : I → Type}
  [MetricSpace X] [∀ i, MetricSpace (Y i)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : UFrame I} {D : DegreePair X} {F : ∀ i, DegreePair (Y i)}
  {R : Replay U D F} {c d a b : ℝ} {w : X → H} {W : ∀ i, Y i → H}

private def note (R : Replay U D F) (W : ∀ i, Y i → H) (p : ∀ i, Y i) (i) (z) :=
  (R.r i ^ 2)⁻¹ • (W i z - W i (p i))

variable (p : ∀ i, Y i)

private lemma note_sub (i u v) :
    R.note W p i u - R.note W p i v = (R.r i ^ 2)⁻¹ • (W i u - W i v) := by
  rw [note, note, ← smul_sub, sub_sub_sub_cancel_right]

private lemma dist_note (i u v) :
    dist (R.note W p i u) (R.note W p i v) = dist (W i u) (W i v) / R.r i ^ 2 := by
  rw [dist_eq_norm, note_sub, norm_smul, Real.norm_eq_abs, abs_of_pos
    (inv_pos.mpr (pow_pos (R.pos i) 2)), dist_eq_norm, div_eq_inv_mul]

variable [CompleteSpace X] [CAT0 X] [∀ i, CompleteSpace (Y i)] [∀ i, CAT0 (Y i)]

private lemma tail (h : R.Ready W c) (hd : d < c)
    {u x v y} (hu : R.Near x u) (hv : R.Imits y v)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ r, Tendsto r U.f (𝓝 (rad D d a b x y)) ∧ ∀ᶠ i in U.f,
      dist (R.note W p i (v i)) (R.note W p i (joint (F i) a b (u i))) ≤ r i := by
  refine ⟨_, hu.tendsto_rad hv ha hb d, ?_⟩
  filter_upwards [h d hd, hv.mem] with i hi hvi
  rw [dist_note]
  exact div_le_div_of_nonneg_right (hi.stable.dist_le ha hb _ hvi) (sq_nonneg _)

private lemma pair (h : R.Ready W c) (hd : d < c) (ha : 0 < a) (hb : 0 < b)
    (x : X) {u v y z} (hu : R.Imits y u) (hv : R.Imits z v) {e}
    (he : rad D d a b x y + rad D d a b x z < e) :
    ∀ᶠ i in U.f, dist (R.note W p i (u i)) (R.note W p i (v i)) < e := by
  obtain ⟨_,r,hr⟩ := tail p h hd (R.near_play x) hu ha hb
  obtain ⟨_,s,hs⟩ := tail p h hd (R.near_play x) hv ha hb
  filter_upwards [hr, hs, (r.add s).eventually (gt_mem_nhds he)] with i hr hs hi
  exact ((dist_triangle_right ..).trans (add_le_add hr hs)).trans_lt hi

variable {p}

private def Clear (R : Replay U D F) (W : ∀ i, Y i → H) (p : ∀ i, Y i)
    (w : X → H) : Prop :=
  ∀ x ∈ D.dom, Flashes U.f (fun i => R.note W p i (R.play i x)) (w x)

private lemma flash_joint (h : R.Ready W c) (hw : R.Clear W p w)
    {x u} (hu : R.Near x u) (ha : 0 < a) (hb : 0 < b) :
    Flashes U.f (fun i => R.note W p i (joint (F i) a b (u i))) (w (joint D a b x)) := by
  have hm := joint_mem D a b x
  obtain ⟨_,r,hr⟩ := tail p h (sub_one_lt _) hu (R.imits_play hm) ha hb
  rw [rad_joint] at r
  exact (hw _ hm).close (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hr.mono fun _ hi => (dist_comm ..).trans_le hi) r)

variable [CompleteSpace H]

private lemma exists_clear (h : R.Ready W c) {o} (hp : R.Imits o p) :
    ∃ w : X → H, R.Clear W p w := by
  classical
  have he (x) : ∃ y, x ∈ D.dom → Flashes U.f (fun i => R.note W p i (R.play i x)) y := by
    by_cases hx : x ∈ D.dom
    · simp only [hx, true_implies]
      have h' := pair p h (sub_one_lt _) zero_lt_one zero_lt_one x (R.imits_play hx) hp
        (lt_add_one _)
      exact Flashes.exists_of_bounded (h'.mono fun i hi => by
        rw [show R.note W p i (p i) = 0 by simp [note], dist_zero_right] at hi
        exact hi.le)
    · exact ⟨0,fun a => (hx a).elim⟩
  exact ⟨_,fun x => (he x).choose_spec⟩

variable [U.CI]

private lemma trace (h : R.Ready W c) (hw : R.Clear W p w) : Trace D w c := by
  refine Trace.of_forall fun d hd => ?_
  have reserve : D.HasReserve d := by
    intro a b ha hb x
    refine ge_of_tendsto ((R.near_play x).surplus ha hb) ?_
    filter_upwards [h d hd] with i hi
    apply (le_div_iff₀ (pow_pos (R.pos i) 2)).mpr
    exact le_trans (le_of_eq (by ring)) (hi.reserve ha hb _)
  refine ⟨reserve, ?_, ?_⟩
  · intro a b ha hb x y hy
    obtain ⟨_,r,hr⟩ := tail p h hd (R.near_play x) (R.imits_play hy) ha hb
    rw [← sq_rad reserve ha hb _ hy]
    apply pow_le_pow_left₀ dist_nonneg
    rw [dist_eq_norm]
    exact ((hw _ hy).sub (flash_joint h hw (R.near_play x) ha hb)).norm_le r
      (hr.mono fun _ hi => by rwa [← dist_eq_norm])
  · intro a b ha hb
    suffices hm : R.Carries (w ∘ joint D a b) (above D d a b)
        (fun i => W i ∘ joint (F i) a b) (fun i => above (F i) (R.r i ^ 2 * d) a b)
        (fun _ => Set.univ) by
      intro n
      exact hm.box
    refine ⟨fun _ => dense_univ, (h d hd).mono fun _ hi => hi.pays ha hb, ?_, ?_⟩
    · intro x u hu e he
      exact ((hu.tendsto_above ha hb d).eventually (gt_mem_nhds he)).mono
        fun i hi => (div_le_iff₀ (pow_pos (R.pos i) 2)).mp (le_of_lt hi)
    · intro x y u v hu hv L hL
      have hm := ((flash_joint h hw hu ha hb).sub (flash_joint h hw hv ha hb)).test
        (L.mkContinuous 1 (by simpa using hL))
      refine hm.congr fun i => ?_
      rw [note_sub, map_smul, smul_eq_mul, ← div_eq_inv_mul]
      rfl

private lemma plays (h : R.Ready W c) (hw : R.Clear W p w) : R.Playback w W c where
  trace := trace h hw
  near {x y} hx hy := by
    apply tendsto_order.mpr
    refine ⟨fun _ he => .of_forall fun _ =>
      he.trans_le (div_nonneg dist_nonneg (sq_nonneg _)), ?_⟩
    intro e he
    have ht := HS.tendsto_rad hx (c-1)
    obtain ⟨t, he', ht⟩ := (((ht.add ht).eventually
      (gt_mem_nhds (by simpa using he : (0 : ℝ)+0 < e))).and self_mem_nhdsWithin).exists
    exact (pair p h (sub_one_lt _) ht ht x hy (R.imits_play hx) he').mono
      fun _ hi => by rwa [dist_note] at hi
  weak hx hy z := by
    refine (((hw _ hx).sub (hw _ hy)) z).congr fun i => ?_
    dsimp only
    rw [note_sub, real_inner_smul_left, div_eq_inv_mul]

theorem playback (h : R.Ready W c) : ∃ w : X → H, R.Playback w W c := by
  obtain ⟨x,hx⟩ := D.nonempty
  obtain ⟨w,hw⟩ := exists_clear h (R.imits_play hx)
  exact ⟨w, plays h hw⟩

end Replay

theorem traceAPI : TraceAPI where
  of_dense := Trace.of_dense
  mono := Trace.mono
  post L h := h.post L
  replay _ := Replay.playback

end OAI.NumberTheory.Langlands.BlochKato.HS
