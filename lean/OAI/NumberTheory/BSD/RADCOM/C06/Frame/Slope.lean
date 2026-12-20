module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Flat
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# HN slopes from a probe

Cuts high and low, functoriality, and extremal subquotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology
variable {T : Tower} {C : Sheet} {F G : Frame T C} {Ω : Set Pos}
  {X : HMat ℕ → C.Cut} {u : HMat ℕ} {U V : C.Cut} {f : C.Arr}

section

variable [C.Length] (F : Frame T C) (Ω : Set Pos) (u : HMat ℕ)

/-- Signed degree of a probe on lifting cuts. -/
def degree (b : ℝ) : Deg C.Cut ℝ where
  Reg := F.Lifts Ω
  deg W := b * len (F.lifted Ω W u)

/-- Minimal maximizing cut at price t. -/
def high (t : ℝ) := (F.degree Ω u 1).lo t

/-- Maximal minimizing cut at price t. -/
def low (t : ℝ) := (F.degree Ω u (-1)).hi (-t)

/-- Slope law (tails measured by high cuts). -/
def slope : SLaw := (F.degree Ω u 1).slope

/-- Law from reflected negative degree. -/
def lowSlope : SLaw := (F.degree Ω u (-1)).slope.reflect

end

variable [T.Laws] [Pen.Laws] [C.Ab] [C.Linear KB] [C.Tensor]
  [C.Length] [C.Complete] [Laws T C]

lemma Flat.degree (hx : F.Flat Ω X) (hf : F.Ready Ω) (hu : Good Ω u) (b) :
    (F.degree Ω u b).deg (X 0) = b * len (X u) :=
  congrArg (fun V => b * len V) (hx.lifted_eq hf hu)

lemma Flat.score (hx : F.Flat Ω X) (hf : F.Ready Ω) (hu : Good Ω u) (b t) :
    (F.degree Ω u b).score t (X 0) = b * len (X u) - t * len (X 0) := by
  rw [Deg.score, hx.degree hf hu]

namespace Ready

variable (hf : F.Ready Ω) (hu : Good Ω u)
include hf hu

lemma score_full (b t) :
    (F.degree Ω u b).score t (F.full 0) = b * F.r u - t * F.r 0 :=
  hf.flat_full.score hf hu b t

lemma fullOn (b) : (F.degree Ω u b).FullOn (F.full 0) where
  top := hf.flat_full.lifts
  le := fun h => Lifts.le h
  bot := hf.flat_bot.lifts
  deg_bot := by
    have h := hf.flat_bot.degree hf hu b
    simpa using h
  sup := fun h₁ h₂ => Lifts.sup h₁ h₂ hf
  inf := fun h₁ h₂ => Lifts.inf h₁ h₂ hf
  host := ⟨F.full 0, fun _ h => Lifts.le h⟩
  bdd := by
    refine ⟨|b| * F.r u, ?_⟩
    rintro _ ⟨Z,hz,rfl⟩
    rw [hz.degree hf hu]
    exact mul_le_mul (le_abs_self _) (len_mono (hz.le hu)) (Cut.len_nonneg _) (abs_nonneg _)
  closed := by
    obtain ⟨_, hl⟩ := hf.lipschitz_lifted hu
    exact (hf.closed_lifts.preimage continuous_fst).isClosed_le continuous_snd.continuousOn
      (continuousOn_const.mul (continuous_len.comp_continuousOn
        (hl.continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx))))
  supermod := by
    rintro _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩
    rw [hx.degree hf hu, hy.degree hf hu]
    change _ ≤ (F.degree Ω u b).deg ((X ⊓ Y) 0) + (F.degree Ω u b).deg ((X ⊔ Y) 0)
    rw [(hx.inf hy hf).degree hf hu, (hx.sup hy hf).degree hf hu, ← mul_add, ← mul_add]
    exact (congrArg (b * ·) (len_val _ _).symm).le

lemma slope_mass : (F.slope Ω u).mass = F.r 0 :=
  (hf.fullOn hu _).mass

lemma slope_moment : (F.slope Ω u).moment = F.r u := by
  rw [slope, (hf.fullOn hu _).moment, hf.flat_full.degree hf hu, one_mul]
  rfl

lemma slope_tail (t) :
    (F.slope Ω u).μ.real (Set.Ioi t) = len (F.high Ω u t) :=
  (hf.fullOn hu _).Ioi _

lemma high_lifts (t) : F.Lifts Ω (F.high Ω u t) := (hf.fullOn hu 1).lo_reg _

lemma low_lifts (t) : F.Lifts Ω (F.low Ω u t) := (hf.fullOn hu (-1)).hi_reg _


lemma lowSlope_mass : (F.lowSlope Ω u).mass = F.r 0 := by
  rw [lowSlope, SLaw.mass_reflect, (hf.fullOn hu _).mass]
  rfl

lemma lowSlope_moment : (F.lowSlope Ω u).moment = F.r u := by
  rw [lowSlope, SLaw.moment_reflect, (hf.fullOn hu _).moment,
    hf.flat_full.degree hf hu, neg_one_mul, neg_neg]
  rfl

lemma lowSlope_tail (t) :
    (F.lowSlope Ω u).μ.real (Set.Ioi t) = F.r 0 - len (F.low Ω u t) := by
  rw [lowSlope, SLaw.Ioi_reflect, (hf.fullOn hu _).mass, (hf.fullOn hu _).Ici]
  rfl

variable {t : ℝ}

lemma high_anti : Antitone (F.high Ω u) := (hf.fullOn hu 1).antitone_lo

lemma high_right : Tendsto (F.high Ω u) (𝓝[>] t) (𝓝 (F.high Ω u t)) :=
  (hf.fullOn hu 1).lo_right _

lemma high_bot_le (h : F.high Ω u t = ⊥) : F.r u ≤ t * F.r 0 := by
  have hd := hf.fullOn hu 1
  have hh := hd.score_le_H t hd.top
  rw [hd.H_zero_iff.mpr h, hf.score_full hu, one_mul] at hh
  exact sub_nonpos.mp hh

lemma high_full_le (h : F.high Ω u t = F.full 0) : t * F.r 0 ≤ F.r u := by
  have hd := hf.fullOn hu 1
  have hh := hd.H_nonneg t
  unfold high at h
  rw [← (hd.lo_opt t).2, h, hf.score_full hu, one_mul] at hh
  exact sub_nonneg.mp hh

lemma low_full_le (h : F.low Ω u t = F.full 0) : F.r u ≤ t * F.r 0 := by
  have hd := hf.fullOn hu (-1)
  have hh := hd.H_nonneg (-t)
  unfold low at h
  rw [← (hd.hi_opt (-t)).2, h, hf.score_full hu, neg_one_mul, neg_mul, neg_sub_neg] at hh
  exact sub_nonneg.mp hh

end Ready

namespace Ent

variable (h : F.Ent Ω G f) (hf : F.Ready Ω) (hg : G.Ready Ω) (hu : Good Ω u)
include h hf hg

lemma map_lifts (hx : F.Lifts Ω U) : G.Lifts Ω (f.map U) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨X,hx,rfl⟩ := hx
  exact (ha.map hf hg hx).lifts

lemma comap_lifts (hy : G.Lifts Ω V) : F.Lifts Ω (f.comap V) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨Y,hy,rfl⟩ := hy
  exact (ha.comap hf hg hy).lifts

include hu

private lemma exchange (hx : F.Lifts Ω U) (hy : G.Lifts Ω V) (b t) :
    (F.degree Ω u b).score t U + (G.degree Ω u b).score t V =
      (F.degree Ω u b).score t (U ⊓ f.comap V) +
      (G.degree Ω u b).score t (f.map U ⊔ V) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨X,hx,rfl⟩ := hx
  obtain ⟨Y,hy,rfl⟩ := hy
  have len_id {w} (hw : Good Ω w) :=
    (a w).gap_map (show X w ≤ (a w).src.full by rw [(ha.on hw).src]; exact hx.le hw) (Y w)
  have hk := hx.inf (ha.comap hf hg hy) hf
  have hl := (ha.map hf hg hx).sup hy hg
  rw [hx.score hf hu, hy.score hg hu]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (hk.score hf hu b t) (hl.score hg hu b t)).symm
  have p := len_id hu
  have q := len_id .zero
  rw [gap_eq_sup, gap_eq] at p q
  simp only [Pi.inf_apply, Pi.sup_apply]
  linear_combination t * q - b * p

variable {b t : ℝ}

private lemma exchange_opt (hx : (F.degree Ω u b).Opt t U)
    (hy : (G.degree Ω u b).Opt t V) :
    (F.degree Ω u b).Opt t (U ⊓ f.comap V) ∧
      (G.degree Ω u b).Opt t (f.map U ⊔ V) := by
  have hk := Lifts.inf hx.1 (h.comap_lifts hf hg hy.1) hf
  have hl := (h.map_lifts hf hg hx.1).sup hy.1 hg
  have p := h.exchange hf hg hu hx.1 hy.1 b t
  rw [hx.2, hy.2] at p
  have h1 := (hf.fullOn hu b).score_le_H t hk
  have h2 := (hg.fullOn hu b).score_le_H t hl
  exact ⟨⟨hk,by linarith only [p,h1,h2]⟩, ⟨hl,by linarith only [p,h1,h2]⟩⟩

lemma map_high (s) : f.map (F.high Ω u s) ≤ G.high Ω u s := by
  rw [Arr.map_le_iff_le_comap (by rw [h.on.src]; exact (hf.high_lifts hu s).le)]
  have hd := hf.fullOn hu 1
  exact (hd.lo_le (h.exchange_opt hf hg hu (hd.lo_opt s)
    ((hg.fullOn hu 1).lo_opt s)).1).trans inf_le_right

lemma map_low (s) : f.map (F.low Ω u s) ≤ G.low Ω u s := by
  have hd := hg.fullOn hu (-1)
  exact le_sup_left.trans (hd.le_hi (h.exchange_opt hf hg hu
    ((hf.fullOn hu (-1)).hi_opt (-s)) (hd.hi_opt (-s))).2)

private lemma score_map (hm : f.Mono) (hx : F.Lifts Ω U) (c s) :
    (F.degree Ω u c).score s U = (G.degree Ω u c).score s (f.map U) := by
  have hd := hg.fullOn hu c
  have hh := h.exchange hf hg hu hx hd.bot c s
  rw [Arr.comap_bot, hm, inf_bot_eq, sup_bot_eq] at hh
  simpa [Deg.score, hd.deg_bot, (hf.fullOn hu c).deg_bot] using hh

private lemma opt_full (hm : f.Mono) (him : (G.degree Ω u b).Opt t f.im) :
    (F.degree Ω u b).Opt t (F.full 0) := by
  have hd := hf.fullOn hu b
  rw [hd.opt_iff]
  refine ⟨hd.top, fun W hw => ?_⟩
  rw [h.score_map hf hg hu hm hw, h.score_map hf hg hu hm hd.top,
    Arr.map_full h.on.src, him.2]
  exact (hg.fullOn hu b).score_le_H t (h.map_lifts hf hg hw)

lemma low_eq_full_of_im (hm : f.Mono) (him : f.im = G.low Ω u t) :
    F.low Ω u t = F.full 0 :=
  (hf.low_lifts hu t).le.antisymm ((hf.fullOn hu (-1)).le_hi
    (h.opt_full hf hg hu hm (him.symm ▸ (hg.fullOn hu (-1)).hi_opt (-t))))

lemma high_eq_full_of_im (hm : f.Mono) (him : f.im = G.high Ω u t) :
    F.high Ω u t = F.full 0 := by
  have hd := hf.fullOn hu 1
  have he := hg.fullOn hu 1
  have hi : (G.degree Ω u 1).Opt t f.im := him.symm ▸ he.lo_opt t
  have ho : (F.degree Ω u 1).Opt t (F.high Ω u t) := hd.lo_opt t
  have hp : (G.degree Ω u 1).Opt t (f.map (F.high Ω u t)) := by
    refine ⟨h.map_lifts hf hg ho.1, ?_⟩
    rw [← h.score_map hf hg hu hm ho.1, ho.2, ← (h.opt_full hf hg hu hm hi).2,
      h.score_map hf hg hu hm hd.top, Arr.map_full h.on.src, hi.2]
  have heq : f.map (F.high Ω u t) = f.im :=
    (f.map_le_im _).antisymm (him.trans_le (he.lo_le hp))
  have hh := hm.comap_map (show F.high Ω u t ≤ f.src.full by
    rw [h.on.src]; exact (hf.high_lifts hu t).le)
  rw [heq, Arr.comap_im, h.on.src] at hh
  exact hh.symm

lemma high_eq_bot_of_ker (he : f.Epi) (hk : f.ker = F.high Ω u t) :
    G.high Ω u t = ⊥ := by
  have hd := hf.fullOn hu 1
  have hj := hg.fullOn hu 1
  have hpre (W) (hw : G.Lifts Ω W) :
      (F.degree Ω u 1).score t (F.full 0) + (G.degree Ω u 1).score t W =
      (F.degree Ω u 1).score t (f.comap W) + (G.degree Ω u 1).score t (G.full 0) := by
    rw [h.exchange hf hg hu hd.top hw,
      inf_eq_right.mpr ((h.comap_lifts hf hg hw).le),
      Arr.map_full h.on.src, he.im, h.on.tgt,
      sup_eq_left.mpr hw.le]
  apply le_bot_iff.mp
  apply hj.lo_le
  rw [hj.opt_iff]
  refine ⟨hj.bot, fun W hw => ?_⟩
  have hp := hpre _ hj.bot
  rw [Arr.comap_bot, hk, high, (hd.lo_opt t).2] at hp
  linarith only [hp, hpre W hw, hd.score_le_H t (h.comap_lifts hf hg hw)]

end Ent

namespace Ready

variable (hf : F.Ready Ω) (hu : Good Ω u) {t : ℝ}
include hf hu

lemma high_of_neg (ht : t < 0) : F.high Ω u t = F.full 0 := by
  obtain ⟨X,hx,h0⟩ := hf.high_lifts hu t
  have hd := hf.fullOn hu 1
  have ho : (F.degree Ω u 1).Opt t (X 0) := h0.symm ▸ hd.lo_opt t
  have h := hd.score_le_H t hd.top
  rw [← ho.2, hf.score_full hu, hx.score hf hu] at h
  have hdle : len (X u) ≤ F.r u := len_mono (hx.le hu)
  rw [← h0]
  by_contra he
  have hlt : len (X 0) < F.r 0 := strictMono_len (lt_of_le_of_ne (hx.le .zero) he)
  linarith only [h,hdle,mul_lt_mul_of_neg_left hlt ht]

lemma low_of_neg (ht : t < 0) : F.low Ω u t = ⊥ := by
  obtain ⟨X,hx,h0⟩ := hf.low_lifts hu t
  have hd := hf.fullOn hu (-1)
  have ho : (F.degree Ω u (-1)).Opt (-t) (X 0) := h0.symm ▸ hd.hi_opt (-t)
  have h := hd.H_nonneg (-t)
  rw [← ho.2, hx.score hf hu] at h
  rw [← h0]
  by_contra he
  have hlt : 0 < len (X 0) := by simpa using strictMono_len (bot_lt_iff_ne_bot.mpr he)
  linarith only [h, Cut.len_nonneg (X u), mul_pos (neg_pos.mpr ht) hlt]

end Ready
end OAI.NumberTheory.BSD.RADCOM.SF.Frame
