module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack.Outward
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.StripAxis

/-!
# Inferring a charge and the intercept from one-sided width expansions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section Fam Filter Topology ArithmeticIntersections.Packet

abbrev PairProbe := Pack × Pack

namespace PairProbe

/-- Outer horizontal limit `q.1`, inner vertical `q.2`. -/
def net : Filter PairProbe := Pack.outward.curry Pack.outward

def both (i : Bool) (q : PairProbe) := wp i q.2.size q.1.size

def see {D : DivSys} {F : Fam D} (i : Bool) (M : F.Model) (q) :=
  F.coSlot (both i q) M.val

theorem test {p : PairProbe → Prop} :
    (∀ᶠ q in net, p q) ↔ ∀ᶠ Q in Pack.outward, ∀ᶠ P in Pack.outward, p (Q,P) :=
  eventually_curry_iff

instance : net.NeBot := by
  refine ⟨fun e => ?_⟩
  have g : ∀ᶠ _ in net, False := by simp [e]
  exact (test.mp g).exists.choose_spec.exists.choose_spec

theorem tendsto_both (i : Bool) : Tendsto (both i) net atTop := by
  refine tendsto_atTop.2 fun w => test.mpr ?_
  filter_upwards [Pack.size_outward.eventually (eventually_ge_atTop (w (!i)))] with Q q
  filter_upwards [Pack.size_outward.eventually (eventually_ge_atTop (w i))] with P p
  intro j
  cases i <;> cases j <;> assumption

/-- Net-asymptotic slopes and intercept. -/
def Measures (f : PairProbe → ℝ) (a b c : ℝ) : Prop :=
  Tendsto (fun q => f q - q.1.size * a - q.2.size * b) net (𝓝 c)

theorem Measures.of_inner {f : PairProbe → ℝ} {a b c : ℝ}
    (h : ∀ᶠ Q in Pack.outward, Tendsto (fun P => f (Q,P) - P.size * b)
      Pack.outward (𝓝 (c + Q.size * a))) : Measures f a b c := by
  refine tendsto_def.mpr fun _ s => test.mpr ?_
  filter_upwards [h] with Q t
  have u := t.sub_const (Q.size * a)
  simp only [add_sub_cancel_right] at u
  filter_upwards [u.eventually s] with P r
  rwa [sub_right_comm]

theorem Measures.unique {f : PairProbe → ℝ} {a b b' c c' : ℝ}
    (h : Measures f a b c) (g : Measures f a b' c') : b = b' ∧ c = c' := by
  have u : Tendsto (fun q : PairProbe => q.2.size) net atTop :=
    tendsto_def.mpr fun _ s => test.mpr (Eventually.of_forall fun _ => Pack.size_outward.eventually s)
  have j := (Tendsto.sub g h).div_atTop u
  have d : b - b' = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (j.congr' ?_)
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with q e
    rw [div_eq_iff e.ne']
    ring
  obtain rfl := sub_eq_zero.mp d
  exact ⟨rfl, tendsto_nhds_unique h g⟩

theorem from_chi {D : DivSys} {F : Fam D} [F.Sound] [AxisAPI]
    (i : Bool) {M} (m : M.FiniteChi) {w} (h : M.charges = -w) :
    Measures (see (F := F) i M) (w i) (w (!i)) (-M.chi.toReal) := by
  refine (((EReal.tendsto_toReal (F.ax.chi_ne_top _) m).comp
    (F.ax.chi_limit M)).comp (tendsto_both i)).neg.congr' ?_
  filter_upwards [(tendsto_both i).eventually (eventually_ge_atTop 0)] with q n
  change ∀ j, (0 : ℝ) ≤ _ at n
  have v : vol (both i q) = quad (both i q) := by
    rw [vol, max_eq_left (n false),max_eq_left (n true)]; rfl
  simp only [Function.comp_apply, F.ax.resid_all, h, EReal.toReal_coe, see, coSlot, v]
  cases i <;> simp [polar,both,wp] <;> ring

end PairProbe
end Descent
end OAI.NumberTheory.Langlands.BlochKato
