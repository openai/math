module

public import OAI.NumberTheory.Langlands.BlochKato.TP.WingBounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Arcs.ArcsChassis
import OAI.NumberTheory.Langlands.BlochKato.TP.LegalGood

/-!
# Test conclusion to arithmetic bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open CMP BKF Filter
open scoped Topology

variable [BearingTheory] {p : ℕ} [Fact p.Prime]

private theorem boot {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {S : Finset VPlace} {t : Toy p}
    (chk : B.Checked b) (ht : t.Legal) (good : t.ink.Good S (pSpot p))
    (h : B.Throws S t.ink 0) :
    B.Boot p S := by
  intro ε hε
  have pp := (Fact.out : p.Prime)
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast pp.one_lt)
  obtain ⟨d,J,mem,hs,hJ,h0⟩ := h
  let v : ↥S := ⟨_,mem⟩
  have ty := (BearingTheory.converge chk hs v good hJ).1
  rw [h0] at ty
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and <|
    ty.eventually (gt_mem_nhds (div_pos hε hp))).exists
  refine ⟨n, hn, _, _, t.ink.a n, t.ink.l n, v, J, d, hs, hJ, good.a n, good.l n, ?_, ?_, ?_⟩
  · exact (t.wing.arcs (chassis p)).tate rfl (fun _ _ => rfl)
  · change _ ≤ Nat.card (Arcs.coeff p t.kit.Pos n)
    have : Nonempty t.kit.Pos := ⟨⟨(), by rw [ht.tate.wt]; omega⟩⟩
    rw [Arcs.card_coeff]
    exact Nat.le_self_pow Fintype.card_pos.ne' _
  · have fin := chk.exam_finite (v := v) hs (good.a n) (good.l n) hJ
    rw [← ENNReal.ofReal_toReal fin]
    apply ENNReal.ofReal_le_ofReal
    have h : B.avg S d v t.ink J n < ε / Real.log p := he
    rw [Album.avg, div_lt_iff₀ (by positivity), mul_comm (n : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ hp.ne'] at h
    exact h.le

variable [PeriodRings]

structure TateOK (p : ℕ) [Fact p.Prime] : Prop where
  flutters : Flutters (pRep (chassis p))
  plus : dPlus (pRep (chassis p)) = 0
  height : altitude (pRep (chassis p)) = 0

omit [PeriodRings] in
private lemma throws_nonneg {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {S : Finset VPlace} {t : Toy p} {x : ℝ}
    (chk : B.Checked b) (good : t.ink.Good S (pSpot p))
    (h : B.Throws S t.ink x) : 0 ≤ x := by
  obtain ⟨d,J,mem,hs,hJ,rfl⟩ := h
  exact (BearingTheory.converge chk hs ⟨_,mem⟩ good hJ).2

universe u

omit [BearingTheory] in
private lemma toy_exists (source : Source.{u}) (p : ℕ) [Fact p.Prime] :
    ∃ t : Toy p, t.Legal.{u} ∧ t.wing.Relevant := by
  obtain ⟨K,W,ht,hw,r⟩ := source.tate p Unit
  exact ⟨⟨K,W⟩, Toy.Good.legal ⟨ht,hw⟩, r⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {D I d : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] [Fintype d]

namespace Cargo

/-- A game with score ceiling k and split contribution r. Uniformly for
*any* correct album used in the trial. -/
structure Limit (c : Cargo K p D I d) (t : Toy 2) (u : Toy p) (r k : ℕ) : Prop where
  legal : c.Legal.{u}
  two : t.Legal.{u}
  other : u.Legal.{u}
  seed : c.ink.Seed archSpot r
  ceiling {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    (chk : B.Checked b) (b2 : B.Benchmark 2) (bp : B.Benchmark p) :
    ∀ᶠ S in atTop,
      (∃ x y, B.Throws S t.ink x ∧ B.Throws S u.ink y ∧ (x = 0 → y = 0)) →
      ∀ z, B.Throws S c.ink z → z ≤ (k : ℝ) + r

omit [BearingTheory] [PeriodRings] in
theorem Limit.rank_le {c : Cargo K p D I d} {t u r k} (h : c.Limit.{u} t u r k)
    (hw : c.Wins.{u}) :
    c.C.rank ≤ 2 * k := by
  obtain ⟨_,_,_,_,chk,b2,bp,f⟩ := hw t u r h.two h.other h.seed
  obtain ⟨S,g,gh⟩ := (f.and_eventually (h.ceiling chk b2 bp)).exists
  obtain ⟨z,hz,score⟩ := g.2
  have hz' := sub_le_iff_le_add.mpr (gh g.1 z hz)
  exact_mod_cast score.trans (mul_le_mul_of_nonneg_left hz' (by norm_num))

omit [BearingTheory] [PeriodRings] in
/-- If both bounds meet, the normalized score is exact at every
successful trial into the stable range. -/
theorem Limit.saturation {c : Cargo K p D I d} {t u r k} (h : c.Limit.{u} t u r k)
    (high : 2 * k ≤ c.C.rank)
    {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    (chk : B.Checked b) (b2 : B.Benchmark 2) (bp : B.Benchmark p) :
    ∀ᶠ S in atTop, Tricks B S c t u r →
      ∀ z, B.Throws S c.ink z → c.C.rank ≤ 2 * (z - (r : ℝ)) → z = (k : ℝ) + r := by
  filter_upwards [h.ceiling chk b2 bp] with S g
  intro f z hz rank
  have : 2 * (k : ℝ) ≤ c.C.rank := by exact_mod_cast high
  linarith [g f.1 z hz]

theorem limit_of_flutters {c : Cargo K p D I d}
    (source : Source.{u}) (tate : TateOK 2)
    (hc : c.Legal.{u}) (relevant : c.wing.Relevant)
    (flutters : Flutters (pRep hc.sound.globalRep)) :
    ∃ (t : Toy 2) (u : Toy p), t.wing.Relevant ∧
      c.Limit.{u} t u (dPlus (pRep hc.sound.globalRep)) (altitude (pRep hc.sound.globalRep)) := by
  obtain ⟨t,ht,rt⟩ := toy_exists source 2
  obtain ⟨u,hu,-⟩ := toy_exists source p
  let ρ := hc.sound.globalRep
  refine ⟨t,u,rt,hc,ht,hu,c.wing.seed ρ,?_⟩
  intro E W B b chk b2 bp
  have bt := t.wing.bound _ b2 (chassis_continuous _) tate.flutters rt ht.restriction
  have bc := c.wing.bound ρ bp hc.sound.P_continuous flutters relevant hc.restriction
  filter_upwards [ht.eventually_good, hu.eventually_good, hc.eventually_good, bt, bc] with
    S gt gu gc bt bc f
  obtain ⟨x,y,hx,hy,edge⟩ := f
  have hx0 : x = 0 := le_antisymm
    (by simpa [tate.plus, tate.height] using bt (.inl rfl) gt x hx)
    (throws_nonneg chk gt hx)
  rw [edge hx0] at hy
  exact bc (.inr (boot chk hu gu hy)) gc

end Cargo
end OAI.NumberTheory.Langlands.BlochKato.TP
