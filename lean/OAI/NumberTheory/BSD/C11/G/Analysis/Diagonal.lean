module

public import OAI.NumberTheory.BSD.C11.G.Analysis.Spec
import OAI.NumberTheory.BSD.C11.G.Analysis.Charges
import OAI.NumberTheory.BSD.C05.Energy.Limit.EnergyTransfer

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints MeasureTheory Filter Plane
open scoped RealInnerProductSpace Topology

namespace Diagonal
open MatrixDegree

variable {U : Ultrafilter ℕ}

section
variable {P : Paint} {L : ℕ → Type 1} {W : Type 1}
    [∀ n, RankLat (L n)] [RankLat W] {R : RLim U 1 L W}
    {D : ∀ n, MatrixDegree P (L n)} {E : MatrixDegree P W} {e : P.Euler}

/-- Decoupled EI with loss allowed at either summand. -/
lemma summand_bound (h : IsLimit R D E) (g : Fit U D e)
    {X Y Z : P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : X + Y = Z)
    (hk : Keeps U D E Z) {C : ℝ} (hc : -e X Y ≤ C) :
    (E.view X).Bound ((E.view Z).energy + C) := by
  obtain ⟨cost, cv, ei⟩ := g.ei
  have tt : Tendsto (fun n => ((D n).view Z).energy + -(cost n X Y))
      U (𝓝 ((E.view Z).energy + -(e X Y))) :=
    Tendsto.add hk (Biform.tendsto cv tendsto_const_nhds tendsto_const_nhds).neg
  apply Degree.bound_iff.mpr
  refine ⟨h.finite_view hX, le_trans ?_ (add_le_add_right hc _)⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  apply ge_of_tendsto tt
  filter_upwards [ei, h.energy_lsc hX hr] with n hn hn'
  apply hn'.le.trans
  rw [← sub_eq_add_neg, le_sub_iff_add_le, ← hZ, ← energy_bare, ← energy_bare]
  exact hn.dec_bare hX hY

end

variable {β : Set.Ioc (0 : ℝ) 1} {f : Bool} {e : (twoInk β).Euler}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {s : Ω → Plane}

def offset (f : Bool) (e : (twoInk β).Euler) : ℝ :=
  max (-e (sw β (basis (i f))) (sw β (second f)))
    (-e (sw β (second f)) (sw β (basis (i f))))

open Classical in
def budget (f : Bool) (e : (twoInk β).Euler) (ν : Measure Ω) (s : Ω → Plane) : ℝ :=
  if Settled f ν s then sharp f ν s else (10 * rough f ν s + offset f e)/9

lemma limit_le {L : ℕ → Type 1} {X Y : Type 1}
    [∀ n, RankLat (L n)] [RankLat X] [RankLat Y] {R : RLim U 1 L X}
    {D : ∀ n, PlaneDegree β (L n)} {E : PlaneDegree β X} {F : PlaneDegree β Y}
    (h : IsLimit R D E) (g : Fit U D e) (hk : Keeps U D E (sw β (A f)))
    {K : ℝ} (hK : 0 ≤ K) (hs : Sized f ν s)
    (c : Comparison f K E F) (p : Depicts F ν s) :
    (E.pp (A f)).energy ≤ budget f e ν s + 2*(E.pp (A f)).tailEnergy K := by
  have fin := h.finite_view (sw_nonneg β (A_pd f).nonneg)
  unfold budget
  split
  · exact c.energy_sharp hK p hs fin ‹_›
  apply c.energy_rough hK p hs fin
  · exact summand_bound h g (sw_nonneg β (basis_nonneg (i f)))
      (sw_nonneg β (second_nonneg f)) rfl hk (le_max_left ..)
  · exact summand_bound h g (sw_nonneg β (second_nonneg f))
      (sw_nonneg β (basis_nonneg (i f))) (add_comm ..) hk (le_max_right ..)

variable {I : ℕ → Type 1} [∀ n, RankLat (I n)] {d₀ : (n : ℕ) → Degree (I n)}
    {L : ℕ → ℕ → Type 1} [∀ n k, RankLat (L n k)]
    {D : ∀ n k, PlaneDegree β (L n k)}
    (hm : Modifies U f e ν s d₀ D) (hs : Sized f ν s)
include hm hs

/-- Take the limit at fixed penalty and apply comparison. -/
lemma fixed (m : ℕ) {C ε : ℝ} (hc : budget f e ν s + 2*ε < C)
    (tail : ∀ᶠ n in U, (d₀ n).tailEnergy (penaltyK m) ≤ ε) :
    ∀ᶠ n in U, ((D n m).pp (A f)).Bound C := by
  have dom := hm.tail (fun _ => m)
  have safe : Degree.Safe U (fun n => (D n m).pp (A f)) :=
    hm.safe.of_tailDominated dom
  obtain ⟨_, mass⟩ := hm.mass (fun _ => m)
  obtain ⟨g,X,_,R,E,h,co,_⟩ := hm.limit (fun _ => m) (safe.exists_bound mass)
  obtain ⟨Y,_,F,c,p⟩ := co m (fun _ => rfl)
  have hA := sw_nonneg β (A_pd f).nonneg
  have hk := (h.keeps_iff_safe hA).mpr safe
  have tail' : (E.pp (A f)).tailEnergy (penaltyK m) ≤ ε := by
    apply le_of_tendsto ((h.tailLimit hA).tendsto_tail safe (penaltyK m))
    filter_upwards [dom, tail, hm.safe.eventually_finite] with n d t h0
    exact (h0.tailEnergy_le d).2.trans t
  have lt : (E.pp (A f)).energy < C := by
    have hm' : 0 ≤ penaltyK m := by unfold penaltyK; positivity
    exact lt_of_le_of_lt (limit_le h g hk hm' hs c p)
      (lt_of_le_of_lt (add_le_add_right (by gcongr) _) hc)
  filter_upwards [h.eventually_finite_view, Tendsto.eventually hk (ge_mem_nhds lt)] with n fn bn
  exact Degree.bound_iff.mpr ⟨fn _ hA, bn⟩

/-- Asymptotic uniform bound (penalty limit outside). -/
lemma iterated (C : ℝ) (hc : budget f e ν s < C) :
    ∀ᶠ m in atTop, ∀ᶠ n in U, ((D n m).pp (A f)).Bound C := by
  obtain ⟨ε, hε, hε'⟩ := exists_between (half_pos (sub_pos.mpr hc))
  have tp : Tendsto penaltyK atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc' : budget f e ν s + 2*ε < C := by linarith only [hε']
  filter_upwards [tp.eventually (hm.safe.tail_eventually ε hε)] with m t using fixed hm hs m hc' t

/-- Let the penalty tend to infinity slowly to see no energy loss,
then use the mixed inequality in the limit. -/
theorem balance [UFree U] [LimitAPI] :
    Balanced f β (e (sw β (basis 0)) (sw β (basis 1))) ν s := by
  obtain ⟨C, -, hc, ht⟩ := exists_seq_strictAnti_tendsto (budget f e ν s)
  obtain ⟨k, tk, bounds⟩ := UFree.diag (fun a => iterated hm hs (C a) (hc a))
  obtain ⟨g,X,_,R,E,h,_,dep⟩ := hm.limit k ⟨_, bounds 0⟩
  obtain ⟨z,p⟩ := dep tk
  have hA := sw_nonneg β (A_pd f).nonneg
  have good := (p.settled_iff hs.integrable).mpr ⟨z, h.finite_view hA⟩
  apply p.balanced hs.integrable good
  apply h.mixed g
  change Keeps _ _ _ (Charge.diag β f 0 + Charge.diag β f 1)
  rw [Charge.diag_add]
  apply tendsto_order.mpr
  refine ⟨fun _ => h.energy_lsc hA, ?_⟩
  intro r hr
  have below : budget f e ν s < r := by
    rw [budget, ite_eq_left good, ← p.energy]
    exact hr
  obtain ⟨a, ha⟩ := ((tendsto_order.mp ht).2 r below).exists
  filter_upwards [bounds a] with n hn using hn.energy_le.trans_lt ha

end Diagonal

public theorem midEnergy [LimitAPI] : MidEnergy where
  balanced hfree hs hm :=
    letI := hfree
    Diagonal.balance hm hs

end OAI.NumberTheory.BSD.C11.G
