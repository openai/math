module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Peak
public import OAI.NumberTheory.Langlands.BlochKato.Spring.Book
public import OAI.NumberTheory.Langlands.BlochKato.Joint.Stage
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.S7.Shield
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Relax

/-!
# Sealing the relaxed polar price by one-sided recovery

Superlevel sets above free prices are closed under nonempty chain suprema.
The raw suffix budgets from `Peak` therefore apply to free prices. They give
the one-sided recovery criterion its input: good cuts approaching a finite
suffix-energy endpoint with bounded charges, bounded suffix energies
and approaching the relaxed price there.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

def StageOK (F : Fam D) :=
  ∀ {x y : F.Generic} (P : Page x y), ∃ W, P.Stages W

abbrev tablet (M : F.Model) (p : Weight) := Raw.polar M p.an p.bn

lemma bill (M : F.Model) (p : Weight) (x) :
    (tablet M p).bill x =
      p.a * (M.charge false x).toReal + p.b * (M.charge true x).toReal := rfl

variable [F.Sound] (p : Weight)

private lemma sign {x} (g : F.Good x) (i) : (F.free.charge i x).toReal ≤ 0 :=
  EReal.coe_le_coe_iff.mp (by rw [g.charge, EReal.coe_zero]; exact Model.charge_free_le ..)

lemma free_le {x} (g : F.Good x) : (tablet F.free p).bill x ≤ 0 := by
  rw [bill]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos p.ha.le (sign g _))
    (mul_nonpos_of_nonneg_of_nonpos p.hb.le (sign g _))

lemma free_bill_top (p) : (tablet F.free p).bill ⊤ = 0 := by
  simp [bill, ← Model.charge_top, Model.charges_free]

omit [F.Sound] in
lemma bill_bot (M : F.Model) (p) : (tablet M p).bill ⊥ = 0 := by
  simp [bill, Model.charge_bot]

private lemma caps (F : Fam D) [F.Sound] (c : ℝ) :
    ∃ C, ∀ x, F.Good x → c ≤ (tablet F.free p).bill x →
      ∀ i, |(F.free.charge i x).toReal| ≤ C := by
  refine ⟨max (-(c / p.a)) (-(c / p.b)), fun x g h i => ?_⟩
  rw [bill] at h
  rw [abs_of_nonpos (sign g _)]
  cases i
  · refine le_max_of_le_left (neg_le_neg ((div_le_iff₀' p.ha).mpr ?_))
    exact h.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos p.hb.le (sign g _)))
  · refine le_max_of_le_right (neg_le_neg ((div_le_iff₀' p.hb).mpr ?_))
    exact h.trans (add_le_of_nonpos_left
      (mul_nonpos_of_nonneg_of_nonpos p.ha.le (sign g _)))

private lemma keep {I : Type} {l : Filter I} [l.NeBot] {u : I → F.Generic}
    (g : ∀ n, F.Good (u n)) {x} (hx : F.Actual x)
    (pass : ∀ i, limsup (fun n => F.free.charge i (u n)) l ≤ F.free.charge i x)
    {c : ℝ} (earn : ∀ r : ℝ, r < c → ∀ᶠ n in l, r ≤ (tablet F.free p).bill (u n)) :
    F.Good x ∧ c ≤ (tablet F.free p).bill x := by
  obtain ⟨C,h⟩ := caps p F (c - 1)
  have gx : F.Good x := by
    refine ⟨hx, fun i => ?_⟩
    refine ((EReal.bot_lt_coe (-C)).trans_le (le_trans ?_ (pass i))).ne'
    refine le_limsup_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [earn (c-1) (by linarith)] with n hn
    rw [← (g n).charge, EReal.coe_le_coe_iff]
    exact (abs_le.mp (h _ (g n) hn i)).1
  refine ⟨gx, le_of_forall_pos_le_add fun ε e => ?_⟩
  have up (i) {a : ℝ} (ha : 0 < a) :
      ∀ᶠ n in l, a * (F.free.charge i (u n)).toReal ≤
        a * (F.free.charge i x).toReal + ε / 3 := by
    have bound : F.free.charge i x < ↑((F.free.charge i x).toReal + ε / 3 / a) := by
      nth_rw 1 [← gx.charge]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (by positivity))
    filter_upwards [eventually_lt_of_limsup_lt ((pass i).trans_lt bound)] with n hn
    rw [← (g n).charge, EReal.coe_lt_coe_iff, ← sub_lt_iff_lt_add', lt_div_iff₀' ha] at hn
    linarith
  obtain ⟨n,hn,h₁,h₂⟩ := ((earn (c - ε/3) (by linarith)).and
    ((up false p.ha).and (up true p.hb))).exists
  rw [bill] at hn ⊢
  linarith

open scoped RankMetric in
lemma chainOK : ChainOK (tablet F.free p) := by
  intro n c s chain ne h
  have : Nonempty s := ne.coe_sort
  have := directedOn_iff_isDirectedOrder.mp chain.directedOn
  rw [sSup_eq_iSup']
  let x := ⨆ y : s, y.val
  have g (y : s) : F.Good y := (h y y.property).1
  have act : F.Actual x := actual_iSup fun y => (g y).1
  have tend : Tendsto (fun y : s => rk y.val) atTop (𝓝 (rk x)) :=
    (continuous_rk.tendsto _).comp (tendsto_atTop_iSup (fun _ _ h => h))
  rw [le_sub_iff_add_le]
  apply keep p (l := atTop) g act
  · intro i
    rw [Model.charge_def _ _ x]
    refine le_iInf fun t => ?_
    have lim : Tendsto (fun y : s => (↑(F.free.ribbon i x t - rk y.val * t) : EReal))
        atTop (𝓝 ↑(F.free.ribbon i x t - rk x * t)) :=
      EReal.tendsto_coe.mpr ((tend.mul_const t).const_sub _)
    refine le_trans ?_ lim.limsup_eq.le
    refine limsup_le_limsup (Eventually.of_forall (fun y => (F.free.charge_le i y t).trans ?_))
    exact EReal.coe_le_coe_iff.mpr
      (sub_le_sub_right (F.free.ribbon_mono i t (le_iSup _ y)) _)
  · intro r hr
    filter_upwards [((tend.const_mul n).const_add c).eventually_const_lt hr] with y hy
    exact hy.le.trans (le_sub_iff_add_le.mp (h y y.property).2)

lemma Weight.pa (p : Weight) : 0 < p.an := p.ha
lemma Weight.pb (p : Weight) : 0 < p.bn := p.hb

theorem free_seal [Degree.EnergyAPI.{0}] [AxisAPI] (stage : StageOK F)
    {d : Degree F.Generic} (fits : (tablet F.free p).Fits d)
    {x} (hx : d x ≠ ⊥) (fin : (d.slice' (le_top (a := x))).energy < ∞) :
    (tablet F.free p).Seal d x := by
  obtain ⟨u,l,g,base,pay,C,bd⟩ := peaks (fun _ t =>
    (free_le p t).trans (free_bill_top p).ge) (chainOK p) fits hx fin
  obtain ⟨B,hB⟩ := caps p F ((d x).toReal - 1)
  have en (n) : S7.suffixEnergy F.free p.an p.bn (u n) ≤ C := by
    obtain ⟨W,w⟩ := stage ⟨F.free,le_top,g n,F.good_top⟩
    exact (S7.radial w p.pa p.pb).1.le.trans (bd n)
  have f : F.free.FiniteChi := (AxisAPI.ax F).finiteChi_line 0
  obtain ⟨good,pass⟩ := S7.recovery_of_stage stage f p.pa p.pb l g
    ⟨B,fun i n => hB _ (g n) (base n) i⟩ ⟨C,en⟩
  obtain ⟨_, le⟩ := keep p g good.1 pass (fun r h => (pay r h).mono fun _ hj => hj.le)
  refine ⟨good, le_antisymm ?_ (fits.le good)⟩
  exact (EReal.coe_toReal (d.ne_top _) hx).ge.trans (EReal.coe_le_coe_iff.mpr le)

end OAI.NumberTheory.Langlands.BlochKato.Spring
