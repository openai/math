module

public import OAI.NumberTheory.Langlands.Compress.Local.LocalCompress
public import OAI.NumberTheory.Langlands.Prism.Adjusts
public import OAI.NumberTheory.Langlands.Search.Trial
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.Prism.PrismLinksJ
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.PairSupport
import OAI.NumberTheory.Langlands.Degree.NeutralHN
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Plateau law via the local trial rule
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
open BT

namespace Prism

variable {L X : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
    {P : Prism L o} {x : X} {D D' : Degree L}
    {n t a : ℝ} {u : L}

section

variable (P : Prism L o)

lemma charge_top (ht : 0 ≤ t) (hx : x ∈ Set.Icc o (shift o t)) :
    P.J (.ind ⊤) x = rk x - rk o := by
  rw [P.charge_gap ht (by simpa using hx), P.strip_top ht, gap,
    inf_eq_right.mpr hx.2, rk_shift, P.mass]
  ring

lemma charge_le (ht : 0 ≤ t) (hx : x ∈ Set.Icc o (shift o t)) (u : L) :
    P.J (.ind u) x ≤ t * rk u := by
  rw [P.charge_gap ht (by simpa using hx)]
  exact sub_le_self _ (gap_nonneg ..)

end

lemma charge_upper (hd : D.Neutral) (hn : 0 ≤ n)
    (ht : 0 ≤ t) (hx : x ∈ Set.Icc o (shift o t)) (u : L) :
    D u + ↑(n * P.J (.ind u) x) ≤ ↑(n * t * rk u) := by
  rw [mul_assoc]
  simpa using add_le_add (hd.1 u)
    (EReal.coe_le_coe (mul_le_mul_of_nonneg_left (P.charge_le ht hx u) hn))

namespace Adjusts

lemma le_hn (h : P.Adjusts D n x D') (hd : D.Neutral) (hn : 0 ≤ n)
    (ht : 0 ≤ t) (hx : x ∈ Set.Icc o (shift o t))
    (ha : 0 ≤ a) (hu : D u = 0) (hle : P.strip 0 a u ≤ x) :
    u ≤ D'.hn.ge (n*a) := by
  set z := P.strip 0 a u
  have hz : shift o 0 ≤ z := P.le_strip ..
  apply Degree.le_hn_level
  intro v hv
  have he := P.increment_gap_bounded ht ⟨hz, hle.trans hx.2⟩ (by simpa using hx) hv
  rw [gap_eq_zero.mpr hle, add_zero, P.charge_gap ha ⟨hz,P.strip_le ha u⟩,
    P.charge_gap ha ⟨hz,P.strip_le ha u⟩, gap_eq_zero.mpr le_rfl,
    gap_eq_zero.mpr (P.strip_mono _ _ hv)] at he
  rw [Degree.net, Degree.net, h v, h u, hu]
  refine (EReal.sub_le_sub (add_le_add (hd.1 v) le_rfl) le_rfl).trans ?_
  rw [zero_add, zero_add, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith only [mul_le_mul_of_nonneg_left he hn]

lemma range (h : P.Adjusts D n x D') (hd : D.Neutral) (hn : 0 ≤ n)
    (ht : 0 ≤ t) (hx : x ∈ Set.Icc o (shift o t)) :
    D'.hn.InRange 0 (n*t) := by
  refine ⟨(Score.ge_eq_top _ _).mp (top_unique ?_), (D'.hn_le_constant_iff _).mpr ?_⟩
  · simpa using h.le_hn hd hn ht hx le_rfl hd.2 (by simpa using hx.1)
  · intro v
    rw [h]
    exact charge_upper hd hn ht hx v

end Adjusts

variable {f : Score L}

private lemma exists_bound (P : Prism L o) (hf : f.Bounded) (hf0 : 0 ≤ f) :
    ∃ t, 0 ≤ t ∧ P.send f ∈ Set.Icc o (shift o t) := by
  obtain ⟨t,ht,hr⟩ := hf.exists_inRange
  exact ⟨t,ht, by simpa [Set.mem_Icc] using
    (P.sends_bounded hf).bounds (show f.InRange 0 t from ⟨hf0, hr.2⟩)⟩

namespace Adjusts

variable (h : P.Adjusts D n (P.send f) D') (hd : D.Neutral) (hn : 0 < n)
    (hf : f.Bounded) (hf0 : 0 ≤ f)
include h hd hf hf0

lemma mean : D'.hn.mean = n * f.mean := by
  obtain ⟨_,ht,hx⟩ := exists_bound P hf hf0
  rw [Degree.mean_hn]
  apply EReal.coe_eq_coe_iff.mp
  rw [Degree.coe_total, h, hd.2, zero_add, P.charge_top ht hx, (P.sends_bounded hf).rk_sub]

include hn

lemma positive : ∃ b, D'.hn.InRange 0 b := by
  obtain ⟨_,ht,hx⟩ := exists_bound P hf hf0
  exact ⟨_, h.range hd hn.le ht hx⟩

lemma bounded : D'.hn.Bounded :=
  let ⟨_,hr⟩ := positive h hd hn hf hf0
  hr.bounded

lemma peak (hu : D u = 0) (hle : u ≤ f.ge a) : u ≤ D'.hn.ge (n*a) := by
  rcases le_total 0 a with ha | ha
  · obtain ⟨_,ht,hx⟩ := exists_bound P hf hf0
    refine h.le_hn hd hn.le ht hx ha hu ((P.strip_mono _ _ hle).trans ?_)
    simpa [sup_eq_left.mpr hx.1] using (P.sends_bounded hf).strip_le 0 a
  · obtain ⟨_,hr⟩ := positive h hd hn hf hf0
    apply le_trans le_top
    simpa [mul_nonpos_of_nonneg_of_nonpos hn.le ha] using hr.1 (n*a)

lemma hn_eq (hu : ∀ a, D (f.ge a) = 0) : D'.hn = f.scale n := by
  symm
  refine Score.eq_of_le_of_mean_ge (hf.scale _).l2.l1 (bounded h hd hn hf hf0).l2.l1 ?_ ?_
  · intro b
    rw [Score.ge_scale _ hn]
    simpa [mul_div_cancel₀ _ hn.ne'] using peak h hd hn hf hf0 (hu (b/n)) le_rfl
  · rw [mean h hd hf hf0, Score.mean_scale _ hn.le]

end Adjusts

end Prism

namespace Compress

variable {L M X Y : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M] {D : Degree L} {E : Degree M}
    {C : Compress D E} [Lattice X] [Ranked X] [BT X] [RankCC X]
    [Lattice Y] [Ranked Y] [BT Y] [RankCC Y]
    {o : X} {p : Y} {P : Prism L o} {Q : Prism M p}

/-- Test at one depth, including lower comparison and local trial. -/
structure TestDepth (C : Compress D E) (P : Prism L o) (Q : Prism M p)
    (n t : ℝ) (f : Score L) (y : Y) : Prop where
  source : D.Neutral
  target : E.Neutral
  pos : 0 < n
  depth : 0 ≤ t
  bd : f.Bounded
  nn : 0 ≤ f
  bounds : y ∈ Set.Icc p (shift p t)
  lower : Q.send (C.S f) ⊓ shift p t ≤ y
  trial : ∃ D' : Degree L, P.Adjusts D n (P.send f) D' ∧
    Search.Trial E (fun u => n * Q.J (.ind u) y) (C.S D'.hn)

namespace TestDepth

variable {f : Score L} {y : Y} {n t : ℝ} (h : C.TestDepth P Q n t f y)

include h

omit [RankCC X] in
lemma cap_bound : ∃ D' : Degree L, P.Adjusts D n (P.send f) D' ∧
    n * (rk y - rk p) ≤ (C.S D'.hn ⊓ .constant (n*t)).mean := by
  obtain ⟨D',hadj,htrial⟩ := h.trial
  refine ⟨_,hadj,?_⟩
  have hcap := htrial.high _ (Prism.charge_upper h.target h.pos.le h.depth h.bounds) ⊤
  rwa [h.target.2, zero_add, Q.charge_top h.depth h.bounds, Score.pair_ind_top,
    EReal.coe_le_coe_iff] at hcap

lemma clean {u : L} {g : Score L} {a : ℝ} (hu : D u = 0)
    (hg : C.Rec g) (hc : IsCompl u (g.gt 0)) (hle : u ≤ f.ge a) :
    rk y - rk p ≤ f.mean + rk u * (t-a) := by
  obtain ⟨_,ha,hb⟩ := h.cap_bound
  apply le_of_mul_le_mul_left _ h.pos
  refine hb.trans ((C.cap_plateau (ha.bounded h.source h.pos h.bd h.nn) hg hc
    (ha.peak h.source h.pos h.bd h.nn hu hle) _).trans ?_)
  rw [ha.mean h.source h.bd h.nn]
  exact le_of_eq (by ring)

lemma upper : rk y - rk p ≤ f.mean := by
  simpa using h.clean (u := ⊥) (a := 0) (by simp) (C.rec_constant 1) (by simp; exact isCompl_bot_top) bot_le

lemma exact_neutral (hu : ∀ a, D (f.ge a) = 0) :
    y = Q.send (C.S f) ⊓ shift p t := by
  obtain ⟨_,ha,hb⟩ := h.cap_bound
  have he : (C.S f).scale n ⊓ .constant (n*t) = (C.S f ⊓ .constant t).scale n := by
    ext
    simp only [Score.ge_inf, Score.ge_scale _ h.pos, Score.ge_constant, div_le_iff₀ h.pos,
      mul_comm t]
  rw [ha.hn_eq h.source h.pos h.bd h.nn hu, C.scale h.bd, he, Score.mean_scale _ h.pos.le,
    ← ((Q.sends_bounded (C.bounded h.bd)).inf_constant t).rk_sub,
    mul_le_mul_iff_right₀ h.pos, sub_le_sub_iff_right] at hb
  exact (eq_of_le_of_rk_ge h.lower hb).symm

end TestDepth
end Compress
end OAI.NumberTheory.Langlands
