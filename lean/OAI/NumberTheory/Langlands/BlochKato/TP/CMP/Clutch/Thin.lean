module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Green
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Run
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Amp
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamLip
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch

/-!
# Thin seam allowance

Turns amp seams into windows. At box radius T+1 we can
afford Lipschitz loss exp(T+1) and allowance O(exp(-15T/4)),
so `Thin`'s smallness parameter is indeed tunable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


open Filter Multiplicative
open Real (exp)
open scoped Topology

private lemma small (C B δ : ℝ) (c : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ T in atTop, 0 ≤ T ∧ B ≤ exp (T+1) ∧
      ∃ a, 0 < a ∧ a ≤ 1 ∧ C * exp (-15/4*T) ≤ a ∧
        (T+1) * (exp (T+1) + exp (T+1)) * a ≤ δ := by
  have lim : Tendsto (fun T => (C+1)*2*exp (1-7/4*T)) atTop (𝓝 0) := by
    have lim' : Tendsto (fun T : ℝ => 1-7/4*T) atTop atBot := by
      refine tendsto_atBot.2 fun y => ?_
      filter_upwards [eventually_ge_atTop (4/7*(1-y))] with T ht
      linarith
    simpa using (Real.tendsto_exp_atBot.comp lim').const_mul ((C+1)*2)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop B,
    lim.eventually (ge_mem_nhds (lt_min hδ zero_lt_one))] with T ht bt e
  let a := (C+1) * exp (-15/4*T)
  have ha : 0 < a := by unfold a; positivity
  have h : (T+1) * (exp (T+1) + exp (T+1)) * a ≤ min δ 1 := calc
    _ ≤ exp T * (exp (T+1) + exp (T+1)) * a := by
      gcongr
      exact Real.add_one_le_exp T
    _ = (C+1)*2*exp (1-7/4*T) := by
      rw [show 1-7/4*T = T+(T+1)+(-15/4*T) by ring, Real.exp_add, Real.exp_add]
      unfold a
      simp only [Real.exp_add]
      ring
    _ ≤ _ := e
  obtain ⟨h1,h2⟩ := le_min_iff.mp h
  have ht' := Real.add_one_le_exp (T+1)
  exact ⟨ht, by linarith, a, ha,
    (le_mul_of_one_le_left ha.le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))).trans h2,
    mul_le_mul_of_nonneg_right (by linarith) (by positivity), h1⟩

lemma thin (P : Packets K) : Thin (fun w a => P.Allows (-(w.run K)) a a) := by
  intro δ hδ
  obtain ⟨C,B,c,e⟩ := P.amp
  obtain ⟨T,⟨p,l,hp,m,box,j,bill⟩,ht,hb,a,ha,le,b,h⟩ :=
    (e.and (small C (2*B 1) δ c hδ)).exists
  let w : Win :=
    ⟨fun x => p (ofAdd x,1), fun _ => hp _, p.smooth 1,
      .of_support_subset_isCompact isCompact_Icc (fun x hx =>
        abs_le.mp (box (ofAdd x,1) hx))⟩
  have rw : w.run K = p := by
    ext ⟨s,g⟩
    change p (s,1) = _
    simpa using (l s 1 g trivial).symm
  refine ⟨w,T+1,exp (T+1),a,by rw [←Win.run_mass K,rw,m],by linarith,
    fun x hx => box (ofAdd x,1) hx.ne',by positivity,?_,ha,le,?_,h⟩
  · exact fun x y => (p.lip 1 x y).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (j 1) (by norm_num)).trans hb) (abs_nonneg _))
  · simpa only [rw] using bill.neg.mono b b

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
