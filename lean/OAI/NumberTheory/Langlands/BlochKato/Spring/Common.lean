module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Paired
import OAI.NumberTheory.Langlands.BlochKato.Joint.Ray
import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet.Recovery
import OAI.NumberTheory.Langlands.BlochKato.S7.Shield
import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet.Snug

/-!
# All positive polar prices give the same regular cuts

In the case of finite Euler characteristic, start with any price and any
regular cut for it. Split the full page there; in the two cells the raw
polar energies are finite. Look along the ray for this price. By the raw
estimates, both residuals converge with limits bounded above. Their sum
dominates the full Euler characteristic, so neither limit can be minus
infinity. Consequently we are in the case of recovery of both axis
energies, hence also the other polar energies.

This gives finite axis energies and finite energies for all prices on
**both** cells, so our cut is attained and regular for both axes and all
prices (use the raw-to-relaxed dictionary).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

lemma pass_sum {x y z : F.Generic} {M : F.Model} (xy : x ≤ y) (yz : y ≤ z)
    {a b c : EReal} {w : ℝ → Width}
    (lim : Tendsto (M.resid x z ∘ w) atTop (𝓝 a))
    (lim' : Tendsto (M.resid x y ∘ w) atTop (𝓝 b))
    (lim'' : Tendsto (M.resid y z ∘ w) atTop (𝓝 c)) (fb : b ≠ ⊤) (fc : c ≠ ⊤) :
    a ≤ b + c := by
  have h := (EReal.continuousAt_add (p := (b,c)) (.inl fb) (.inr fc)).tendsto.comp
    (lim'.prodMk_nhds lim'')
  exact le_of_tendsto_of_tendsto' lim h (fun t => S7.resid_subadd M xy yz (w t))

namespace Price

variable {x y : F.Generic}

private lemma both [Degree.EnergyAPI.{0}] {T : Raw.Tablet F.Generic} {d : Degree F.Generic}
    (h : T.Fits d) (b : T.good ⊥) (t : T.good ⊤) (g : T.good x)
    (lo : T.energy ⊥ x < ∞) (hi : T.energy x ⊤ < ∞) :
    d.Regular x ∧ T.Seal d x := by
  have grid : T.Grid (.two x) :=
    ⟨fun k => by fin_cases k; exact b; exact g; exact t,
     fun i => by fin_cases i; exact lo; exact hi⟩
  exact ⟨h.grid grid 1,h.seals grid 1⟩

private def paid (M : F.Model) (x y) :=
  (∀ i, (Raw.axis M i).energy x y < ∞) ∧
    (∀ q, (tablet M q).energy x y < ∞)

private def ray (p : Weight) (t : ℝ) :=
  wp false t ((p.an / p.bn : ℝ≥0) * t)

private lemma tends (p : Weight) : Tendsto (ray p) atTop atTop := by
  refine tendsto_atTop.2 fun w => ?_
  filter_upwards [eventually_ge_atTop (w false),
    eventually_ge_atTop (w true / (p.an / p.bn : ℝ≥0))] with t a b
  rintro (_|_)
  · exact a
  · exact (div_le_iff₀' (NNReal.coe_pos.mpr (div_pos p.pa p.pb))).mp b

private lemma along (stage : StageOK F) (P : Page x y)
    (p : Weight) (fin : (tablet P.M p).energy x y < ∞) :
    ∃ c : EReal, c ≠ ⊤ ∧ Tendsto (P.resid ∘ ray p) atTop (𝓝 c) ∧
      (c ≠ ⊥ → paid P.M x y) := by
  obtain ⟨W,w⟩ := stage P
  obtain ⟨c,le,l,h⟩ := w.converges (div_pos p.pa p.pb)
    (S7.normalized w p.pa p.pb fin.ne).1.lt_top
  refine ⟨_, (le.trans_lt (EReal.coe_lt_top _)).ne, l, fun f => ?_⟩
  have s := w.sunny (h f).1 ((h f).2 ▸ f)
  refine ⟨fun i => ?_, fun q => ?_⟩
  · exact (w.energy i).symm.trans_lt (s.axis i).lt_top
  · refine (S7.radial w q.pa q.pb).2.trans_lt (ENNReal.mul_lt_top (by finiteness) ?_)
    rw [← w.square (div_pos q.pa q.pb)]
    exact (s.mix _).lt_top

variable [F.Sound] [Degree.EnergyAPI.{0}] [AxisAPI] {M : F.Model}

private lemma splits {p : Weight} {d : Degree F.Generic} (h : Price M p d)
    (stage : StageOK F) (fin : M.FiniteChi) (hx : d.Regular x) :
    paid M ⊥ x ∧ paid M x ⊤ := by
  have gx := (h.stamp hx).good
  obtain ⟨a,fa,l,lo⟩ := along stage
    ⟨M,bot_le,F.ax.good_bot,gx⟩ p (h.finite h.bot hx bot_le)
  obtain ⟨b,fb,m,hi⟩ := along stage
    ⟨M,le_top,gx,F.ax.good_top⟩ p (h.finite hx h.top le_top)
  have bound := pass_sum bot_le le_top ((F.ax.chi_limit M).comp (tends p)) l m fa fb
  have gt := ne_bot_of_le_ne_bot fin bound
  simp at gt
  exact ⟨lo gt.1, hi gt.2⟩

lemma paired {B : Weight → Degree F.Generic} (h : ∀ p, Price M p (B p))
    (stage : StageOK F) (fin : M.FiniteChi) :
    Paired M (B 1).Regular B := by
  have axis {x} (hx : (B 1).Regular x) (i) := by
    obtain ⟨lo,hi⟩ := (h 1).splits stage fin hx
    exact both (fits_axis M i) F.ax.good_bot F.ax.good_top ((h 1).stamp hx).good (lo.1 i) (hi.1 i)
  have pass p q x (hx : (B p).Regular x) : (B q).Regular x := by
    obtain ⟨lo,hi⟩ := (h p).splits stage fin hx
    exact (both (h q).fits F.ax.good_bot F.ax.good_top ((h p).stamp hx).good
      (lo.2 q) (hi.2 q)).1
  exact ⟨stage, h, fun _ _ => ⟨pass _ _ _,pass _ _ _⟩,
    fun i _ hx => (axis hx i).1, fun i _ hx => (axis hx i).2⟩

lemma free (stage : StageOK F) :
    ∃ B : Weight → Degree F.Generic, Paired F.free (B 1).Regular B := by
  choose B fit l2 using free_polar F
  exact ⟨_, paired (fun p => ⟨fit p,l2 p,fun hx =>
    free_seal p stage (fit p) hx.finite ((Degree.energy_lt_top _).mpr hx.high)⟩)
    stage (F.ax.finiteChi_line 0)⟩

end Price

end OAI.NumberTheory.Langlands.BlochKato.Spring
