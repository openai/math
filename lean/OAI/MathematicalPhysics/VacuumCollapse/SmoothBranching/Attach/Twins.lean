module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Lyric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.TwinTest.TwinTransfer

/-!
# Adding a twin-channel excursion

From any single Lyric we obtain a jointly continuous family passing through
stations with the two-channel test. No sharpening of access continuation
is required: the excursions come with our anchor. We make the original
outward run a little quicker (away from its near end, leaving the secant
unchanged), then go from the anchor to a twin station and back.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

noncomputable section

open Setup Cyl Cal Filter
open scoped Topology

namespace Excursion

/-- Local requirements for a family of Lyrics (turned on everywhere, and
for the walk marks only to the right of zero). -/
structure Emits [Setup] (m : (unitInterval × ℝ) → Root) (v : unitInterval × ℝ) : Prop where
  floor : Floor z p (m v).g
  cont : TendsCOn θ.M (𝓝 v) (fun w => (m w).g) (m v).g X
  handle : 0 < v.2 → Handle z p (m v)
  voice : 0 < v.2 → Geometry.VoiceAt P (ge (m v).g) (fun s => (m (v.1, s)).y) v.2

lemma Emits.congr [Setup] {m n : (unitInterval × ℝ) → Root} {v : unitInterval × ℝ}
    (h : Emits m v) (e : m =ᶠ[𝓝 v] n) : Emits n v := by
  have e₀ := e.eq_of_nhds
  refine ⟨e₀ ▸ h.floor, fun x hx => ?_, e₀ ▸ h.handle, fun hv => ?_⟩
  · rw [← e₀]
    refine (h.cont x hx).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually e] with w hw
    rw [hw]
  · rw [← e₀]
    refine (h.voice hv).congr ?_
    exact (e.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)).fun_comp Root.y

/-- The first leg clock, preserving the right germ at zero. -/
def faster (s : ℝ) := max s (4 * s - 0.2)

lemma faster_low {s} (hs : s ≤ 0.05) : faster s = s :=
  max_eq_left (by linarith only [hs])

lemma faster_high {s} (hs : 0.4 < s) : 1 ≤ faster s :=
  le_trans (by linarith only [hs]) (le_max_right _ (4 * s - 0.2))

/-- Second leg: tent-shaped excursion to 1 and back. -/
def spur (s : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - 4 * |s - 0.75|)

lemma continuous_spur : Continuous spur :=
  continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul (continuous_id'.sub continuous_const).abs))

lemma spur_base {s} (hs : s ≤ 0.5 ∨ 1 ≤ s) : spur s = 0 := by
  have h : 0.25 ≤ |s - 0.75| :=
    hs.elim (fun he => le_trans (by linarith only [he]) (neg_le_abs _))
      (fun he => le_trans (by linarith only [he]) (le_abs_self _))
  exact Set.projIcc_of_le_left _ (by linarith only [h])

lemma spur_top : spur 0.75 = 1 :=
  Set.projIcc_of_right_le _ (by norm_num)

def route [Lyric] (f : unitInterval → unitInterval → Root) (v : unitInterval × ℝ) : Root :=
  if v.2 < 0.5 then Lyric.curve (faster v.2) else f v.1 (spur v.2)

lemma emits [Setup] [Lyric] [LyricOK] (hc : z.crease = true)
    {f : unitInterval → unitInterval → Root}
    (start : ∀ d, f d 0 = anchor)
    (hf : ∀ d t, Handle z p (f d t))
    (cont : ∀ v, TendsCOn θ.M (𝓝 v)
      (fun w : unitInterval × unitInterval => (f w.1 w.2).g) (f v.1 v.2).g X)
    (pilot : ∀ d, Continuous (fun t => (f d t).y))
    (v : unitInterval × ℝ) :
    Emits (route f) v := by
  rcases lt_or_ge v.2 0.5 with hv | hv
  · have cm : Continuous faster :=
      continuous_id'.max ((continuous_const.mul continuous_id').sub continuous_const)
    have mm : StrictMono faster := by
      intro a b h
      exact max_lt (h.trans_le (le_max_left ..))
        (lt_of_lt_of_le (by linarith only [h]) (le_max_right b (4 * b - 0.2)))
    have pos (h : 0 < v.2) : 0 < faster v.2 :=
      h.trans_le (le_max_left ..)
    have h : Emits (fun w => Lyric.curve (faster w.2)) v := {
      floor := LyricOK.floor _
      cont := fun x hx => (LyricOK.cont _ x hx).reindex ((cm.comp continuous_snd).tendsto v)
      handle := fun hp => LyricOK.handle (pos hp)
      voice := fun hp => (LyricOK.voice hc _ (pos hp)).comp mm cm.continuousAt
    }
    refine h.congr ?_
    filter_upwards [(continuous_snd.tendsto v).eventually (gt_mem_nhds hv)] with w hw
    rw [route, ite_eq_left hw]
  · have h : Emits (fun w => f w.1 (spur w.2)) v := {
      floor := (hf ..).floor
      cont := fun x hx => (cont _ x hx).reindex
        ((continuous_fst.prodMk (continuous_spur.comp continuous_snd)).tendsto v)
      handle := fun _ => hf ..
      voice := fun _ => Geometry.VoiceAt.of_cont ((hf ..).pilot hc)
        (((pilot _).comp continuous_spur).continuousAt)
    }
    refine h.congr ?_
    have hv' : 0.4 < v.2 := lt_of_lt_of_le (by norm_num) hv
    filter_upwards [(continuous_snd.tendsto v).eventually (lt_mem_nhds hv')] with w hw
    by_cases hl : w.2 < 0.5
    · rw [route, ite_eq_left hl, LyricOK.right (faster_high hw), spur_base (.inl hl.le), start]
    · rw [route, ite_eq_right hl]

/-- The onset condition uses only the germ at the beginning. -/
lemma onset [Setup] {n m : Lyric} {e d}
    (h : @Onset _ n e d)
    (same : @Lyric.curve n =ᶠ[𝓝 0] @Lyric.curve m) :
    @Onset _ m e d := by
  have metric : @Lyric.g n =ᶠ[𝓝[>] 0] @Lyric.g m :=
    (same.fun_comp Root.g).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨tangent, centered, ⟨a, ha, rate⟩, ⟨v, state⟩, near, start, voice⟩ := h
  refine {
    tangent, centered
    rate := ⟨a, ha, rate.congr' ?_⟩
    state := ⟨v, state.congr' ?_⟩
    near := ?_
    start := (congrArg Root.y same.eq_of_nhds.symm).trans start
    voice := fun hc => (voice hc).congr (metric.fun_comp ge)
      ((same.fun_comp Root.y).filter_mono nhdsWithin_le_nhds)
  }
  · filter_upwards [metric] with t ht
    rw [ht]
  · filter_upwards [metric] with t ht
    rw [ht]
  · filter_upwards [metric, near] with t ht hp
    rwa [← ht]

end Excursion

open Excursion

public theorem twins [Target] [Setup] [SetupOK] [Lyric] [LyricOK]
    (hc : z.crease = true) :
    ∃ L : unitInterval → Lyric,
      (∀ d, @LyricOK _ (L d)) ∧
      (∀ v, TendsCOn θ.M (𝓝 v) (fun w : unitInterval × ℝ => @Lyric.g (L w.1) w.2)
        (@Lyric.g (L v.1) v.2) X) ∧
      (∀ x y s, s ≤ 0.1 → @Lyric.g (L x) s = @Lyric.g (L y) s) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ d, TwinTest (ge (@Lyric.g (L d) 0.75)) d D := by
  obtain ⟨D, hD, f, start, hf, cont, pilot, tw⟩ := SetupOK.access.twin hc
  have e := emits hc start hf cont pilot
  let l (d : unitInterval) : Lyric := ⟨fun s => route f (d, s), Lyric.slope⟩
  have first (d) {s} (hs : s ≤ 0.1) : @Lyric.curve (l d) s = Lyric.curve (faster s) :=
    ite_eq_left (show s < 0.5 from hs.trans_lt (by norm_num))
  refine ⟨l, fun d => ?_, fun v => (e v).cont,
    fun x y _ hs => congrArg Root.g ((first x hs).trans (first y hs).symm),
    D, hD, ?_⟩
  · have same {s} (hs : s ≤ 0.05) : @Lyric.curve (l d) s = Lyric.curve s :=
      (first d (hs.trans (by norm_num))).trans (congrArg Lyric.curve (faster_low hs))
    have zero := same (s := 0) (by norm_num)
    have eq : Lyric.curve =ᶠ[𝓝 0] @Lyric.curve (l d) :=
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 0.05)).mono fun _ hs => (same hs).symm
    obtain ⟨b, dev, hb⟩ := LyricOK.onset
    refine @LyricOK.mk _ (l d)
      (fun s => (e (d, s)).floor)
      (fun {s} => (e (d, s)).handle)
      ((congrArg Root.g zero).trans LyricOK.zero)
      (fun hs => (same (hs.trans (by norm_num))).trans ((LyricOK.left hs).trans zero.symm))
      (fun {s} hs => ?_)
      (fun s x hx => ((e (d, s)).cont x hx).reindex (tendsto_const_nhds.prodMk_nhds tendsto_id))
      ?_ (fun _ s => (e (d, s)).voice) ⟨b, dev, onset hb eq⟩
    · have h : ¬ s < 0.5 := (le_trans (by norm_num) hs).not_gt
      change route f (d, s) = _
      rw [route, ite_eq_right h, spur_base (.inr hs), start]
    · intro x hx
      refine (LyricOK.secant x hx).congr ?_ .rfl
      have eqg : Lyric.g =ᶠ[𝓝[>] 0] @Lyric.g (l d) :=
        (eq.fun_comp Root.g).filter_mono nhdsWithin_le_nhds
      filter_upwards [tendsto_fst.eventually eqg] with u hu
      rw [hu]
  · intro d
    change TwinTest (ge (route f (d, 0.75)).g) d D
    rw [route, ite_eq_right (by norm_num), spur_top]
    exact tw d

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
