module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Calibrate
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RampLevels

/-!
# Exact solar comparisons on recognized tests

Compression recovers the specialization of a recognized score,
observed up to the local cap. A specialization alias of a
recognized test yields recognition if the alias has complementary
neutral levels.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace Compress.Local

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {D : Degree L} {E : Degree M} {C : Compress D E}
  {X Y : Type} [Lattice X] [Ranked X] [BT X] [MetricSpace X]
  [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [RankCC Y]
  {o : X} {p : Y} {P : Prism L o} {Q : Prism M p}
  (r : C.Local P Q) {T : ℝ} {f g : Score L}

lemma full (hT : 0 ≤ T) (hf : C.Rec f) (hb : f.InRange 0 T) :
    r.R T (P.send f) = Q.send (C.S f) := by
  have e := r.lower hT hb.bounded hb.1
  have z := Q.sends_bounded (C.inRange hb).bounded
  rw [inf_eq_left.mpr (z.mono (Q.sends_constant T) (C.inRange hb).2)] at e
  refine (eq_of_le_of_rk_ge e ?_).symm
  apply (sub_le_sub_iff_right (rk p)).mp
  rw [z.rk_sub, Score.mean, C.law hf]
  exact r.upper hT hb.bounded hb.1

include r in
lemma alias_rec [RankCC X] (hT : 0 ≤ T) (hf : C.Rec f) (hb : f.InRange 0 T)
    (hg : g.InRange 0 T) (he : P.send f = P.send g)
    (hlev : ∀ a, D (g.ge a) = 0 ∧ ∃ v, IsCompl (g.ge a) v) :
    C.Rec g := by
  have z := Q.sends_bounded (C.inRange hg).bounded
  have e := r.full hT hf hb
  rw [he, r.exact_neutral hT hg.bounded hg.1 (fun a => (hlev a).1),
    inf_eq_left.mpr (z.mono (Q.sends_constant T) (C.inRange hg).2)] at e
  apply C.rec_of_law hg.bounded (fun a => (hlev a).2)
  rw [← z.displacement, e, (Q.sends_bounded (C.inRange hb).bounded).displacement, C.law hf,
    ← (P.sends_bounded hb.bounded).displacement, he, (P.sends_bounded hg.bounded).displacement]

lemma color_bounds {t m : ℝ} (hb : f.InRange 0 1) (hf : C.Rec f)
    (hm : ∀ z ∈ Set.Icc (0:ℝ) 1, rk (f.gt z) = m * (1-z))
    (hT : 0 < T) (ht : 0 ≤ t) (hle : t ≤ T) :
    let v := Q.strip 0 t ((C.S f).gt 0)
    let x := r.R t (P.send (f.scale T))
    x ≤ v ∧ gap v x ≤ m*t*(t/T) := by
  have hT' : (f.scale T).InRange 0 T := by simpa using hb.scale hT.le
  have hb' : ((C.S f).scale T).InRange 0 T := by simpa using (C.inRange hb).scale hT.le
  rw [r.clip ht hle,r.full hT.le (C.rec_scale hf T) hT',C.scale hb.bounded]
  have z := Q.sends_bounded hb'.bounded
  have hi := z.clip_le ht
  have lo := z.strip_le 0 t
  rw [sup_eq_left.mpr (Q.sends_constant 0 |>.mono z hb'.1)] at hi lo
  rw [Score.gt_scale _ hT, zero_div] at hi
  rw [Score.ge_scale _ hT] at lo
  refine ⟨hi, ?_⟩
  rw [gap, inf_eq_right.mpr hi]
  have hp := (Q.strip_mono 0 t ((C.S f).gt_le_ge _)).trans (le_inf lo (Q.strip_le ht _))
  apply (sub_le_sub_left (rk_mono hp) _).trans
  rw [Q.rk_strip ht,Q.rk_strip ht,(Tag.gt hf _).rank,(Tag.gt hf _).rank,
    hm _ ⟨le_rfl,zero_le_one⟩,hm _ ⟨div_nonneg ht hT.le, (div_le_one hT).mpr hle⟩]
  exact le_of_eq (by ring)

end Compress.Local

namespace WeightMonodromy.Restr.Packet

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}

lemma Source.Good.dye [PitchAPI] {A : Source s Ω D} {l : Panel.Law Ω}
    (h : A.Good l) {x : StepProfile K.G} (hx : Admit r D x) (v)
    (hfit : (r.phase v).cost x ≤ D) : A.Dye x := by
  have hr := (PitchAPI.pitch h.law).ramp v hfit
  have hm : ∀ z ∈ Set.Icc (0:ℝ) 1, rk ((s.ink.cue D x).gt z) = x.mass * (1-z) := by
    intro z hz
    have ht : 1-z ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
    rw [← hr.rk_eq ht, ← hr.gt ht, sub_sub_cancel]
    rfl
  have hb (v) {t T} :=
    (A.resonance v).color_bounds (T:=T) (t:=t) (Score.ramp_range _) (h.calibrated hx) hm
  exact {
    le v _ _ a b c := (hb v a b c).1
    rank := (h.tagged hx).rank.trans (by
      rw [← h.law.gt_cue_zero h.width.le,hm _ ⟨le_rfl,zero_le_one⟩,sub_zero,mul_one])
    bound v _ _ a b c := (hb v a b c).2
  }

end WeightMonodromy.Restr.Packet
end OAI.NumberTheory.Langlands
