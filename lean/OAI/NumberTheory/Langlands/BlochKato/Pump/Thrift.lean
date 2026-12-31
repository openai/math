module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Charge
import OAI.NumberTheory.Langlands.RankedSamples
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Surplus

/-!
# Two-cell budgets from slope bounds

Modifications and measurements in the pressure argument can be
tested using only *one* cut at a time on each score. The cut inherits
our slope bounds; applying the reserve law on each of its two cells
gives upper bounds on interval areas. Combined with a lower bound on
total χ this will control defects on the two cells; we'll also use the
stronger form including spectral energy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

section
variable {X : Type*} [PseudoMetricSpace X]

lemma slope_scale (f : Concave X) {u : ℝ} (hu : 0 < u) (x k) :
    (f.scale _ hu).SlopeLe x k ↔ f.SlopeLe x (k / u) := by
  constructor
  · intro h
    refine ⟨h.mem, div_nonneg h.nonneg hu.le, fun y hy => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀' hu, mul_sub]
    exact h.le hy
  · intro h
    have := h.nonneg
    rw [le_div_iff₀ hu, zero_mul] at this
    refine ⟨h.mem, this, fun y hy => ?_⟩
    have l := h.le hy
    rw [div_mul_eq_mul_div, le_div_iff₀' hu, mul_sub] at l
    exact l

lemma scale_reserve {D E : DegreePair X} {r u : ℝ} (hu : 0 < u)
    (h : D.HasReserve r)
    (hh : E.h = D.h.scale _ hu) (hv : E.v = D.v.scale _ hu) :
    E.HasReserve (u^2 * r) := by
  intro a b ha hb x
  have hdom : E.dom = D.dom := by rw [DegreePair.dom, hh, hv]; rfl
  have ha' := mul_pos hu ha
  have hb' := mul_pos hu hb
  have hm : (E.mix a b).Same (D.mix (u*a) (u*b)) := by
    refine ⟨hdom, ?_⟩
    intro y _
    rw [E.mix_apply ha hb, D.mix_apply ha' hb', hh, hv, Concave.scale_apply, Concave.scale_apply]
    ring
  calc
    _ = (u*a) * (u*b) * r := by ring
    _ ≤ D.surplus (u*a) (u*b) x := h ha' hb' x
    _ = _ := by
      unfold DegreePair.surplus
      rw [hm.M, hh, hv, Concave.M_scale, Concave.M_scale]
      ring

lemma reserve_le [CAT0 X] [CompleteSpace X] {D : DegreePair X} {r s t x}
    (h : D.HasReserve r) (hs : D.h.SlopeLe x s) (ht : D.v.SlopeLe x t) :
    r ≤ s * t := by
  obtain ⟨m, l⟩ := h.h_gain zero_lt_one hs.mem
  refine le_trans ?_ ((hs.le m).trans <| mul_le_mul_of_nonneg_left ?_ hs.nonneg)
  · rwa [le_sub_iff_add_le', ← one_mul r]
  · simpa using ht.speed_le zero_lt_one

end

section
open scoped ENNReal
variable {L : Type} [CompleteLattice L]

private lemma ind_level (x : L) : x ∈ (Score.ind x).levelSet :=
  .inr (.inr (.inl ⟨1, by simp⟩))

private lemma sub_ind (X : Score L) {x} (h : x ∈ X.levelSet) :
    (Score.ind x).levelSet ⊆ X.levelSet := by
  have := X.bot_mem_levelSet
  have := X.top_mem_levelSet
  rintro _ (rfl|rfl|⟨t, rfl⟩|⟨t, rfl⟩)
  · exact X.bot_mem_levelSet
  · assumption
  · rw [Score.ge_ind]; split_ifs <;> assumption
  · rw [Score.gt_ind]; split_ifs <;> assumption

variable [Ranked L] [CutOK L] [Degree.GridAPI.{0}]

private lemma zero_slope (A : Degree L) {k} (hk : 0 ≤ k)
    (he : A.energy ≤ ENNReal.ofReal (k ^ 2)) :
    A.potential.SlopeLe 0 k := by
  have p := A.energy_lt_top.mp (he.trans_lt ENNReal.ofReal_lt_top)
  have m : dist A.hn2 0 ≤ k := by
    apply le_of_sq_le_sq _ hk
    rw [← pairing_self, Score2.pairing_eq, A.hn2_eq p, Score.pair_self_eq_integral,
      ← A.energy_real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  refine ⟨A.zero_mem_dom, hk, fun X hx => ?_⟩
  rw [A.potential_zero, sub_zero, dist_comm]
  refine ((A.pf p).major hx).trans ?_
  rw [← Score2.pairing_eq]
  exact (le_abs_self _).trans ((abs_pairing_le ..).trans
    (mul_le_mul_of_nonneg_right m dist_nonneg))

private lemma slice_slope (A : Degree L) (p : A.hn.L2) {x k}
    (h : A.potential.SlopeLe (.ind x) k) (i : Fin 2) :
    (A.slice' ((FlagChain.two x).le i)).potential.SlopeLe 0 k := by
  have b := ((A.sf p).grid_iff _ h.nonneg).mp h _ (FlagChain.samples_two (ind_level x))
  obtain ⟨m, _⟩ := (A.gridEnergy_lt_top _).mp (b.trans_lt ENNReal.ofReal_lt_top)
  rw [A.gridEnergy_eq _ m] at b
  exact zero_slope _ h.nonneg ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans b)

end

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

variable {M : F.Model} {x : F.Generic} {k : Bool → ℝ} {X : Score2 F.Generic}

lemma slope (M i X k) :
    (D.g M i).SlopeLe X k ↔ (M.pot i).SlopeLe X (k / D.u) :=
  slope_scale _ D.pos _ _

variable [F.Sound] [ChargeAPI]

lemma reserve (hm : M.FiniteChi) : (D.pair M).HasReserve (D.pay M) :=
  scale_reserve D.pos (Model.hasReserve_chi hm) rfl rfl

variable {D}

lemma cell_bound (hx : F.Regular x) (m : D.Mild M x k)
    {c} (r : M.Reserve c) :
    D.u^2 * c ⊥ x ≤ k false * k true ∧ D.u^2 * c x ⊤ ≤ k false * k true := by
  have sl i := slice_slope _ (M.axis_l2 i) ((D.slope ..).mp (m i))
  have cn (w) (h : w ≤ k false / D.u * (k true / D.u)) : D.u^2 * w ≤ k false * k true := by
    rw [div_mul_div_comm, ← sq, le_div_iff₀' (pow_pos D.pos 2)] at h
    exact h
  constructor
  · exact cn _ (reserve_le (ReserveAPI.cell r (F.rr.regular_bot.cell hx bot_le))
      (sl false 0) (sl true 0))
  · exact cn _ (reserve_le (ReserveAPI.cell r (hx.cell F.rr.regular_top le_top))
      (sl false 1) (sl true 1))

lemma split_le (hm : M.FiniteChi) (hx : F.Regular x) (m : D.Mild M x k) :
    D.split M x ≤ 2 * (k false * k true) - D.pay M := by
  obtain ⟨l, r⟩ := cell_bound hx m (Model.reserve_chi hm)
  rw [split, two_mul]
  exact sub_le_sub (add_le_add l r) le_rfl

lemma Fit.cut {s} (h : D.Fit X s) (t) : D.Safe (X.ge t) s := by
  intro i
  apply (D.slope ..).mpr
  exact ((F.free.axis i).sf (F.free.axis_l2 i)).sublevel
    (sub_ind _ (X.ge_mem_levelSet t)) ((D.slope ..).mp (h i))

lemma Safe.regular {s} (h : D.Safe x s) : F.Regular x := by
  intro i
  exact ((F.free.axis i).sf (F.free.axis_l2 i)).regular_level
    ⟨_, (D.slope ..).mp (h i)⟩ (ind_level x)

lemma Fit.regular {s} (h : D.Fit X s) (t) : F.Regular (X.ge t) :=
  (h.cut t).regular

lemma Fit.map {s} (h : D.Fit X s) {f : ℝ → ℝ} (hf : Monotone f)
    {Y : Score2 F.Generic} (hy : Y.toScore = X.map f hf) : D.Fit Y s := by
  intro i
  rw [D.slope]
  exact ((F.free.axis i).sf (F.free.axis_l2 i)).map ((D.slope ..).mp (h i)) hf hy

lemma Fit.shift {s} (h : D.Fit X s) (c) : D.Fit (X.addConst c) s :=
  h.map (f := (· + c)) (fun _ _ le => add_le_add le le_rfl) rfl

lemma norm_ind (x : F.Generic) : dist (Score2.ind x) 0 ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← pairing_self, Score2.pairing_eq, one_pow]
  change (Score.ind x).pair (.ind x) ≤ 1
  rw [Score.ind_pair_ind, ← F.basic.rk_top]
  exact rk_mono le_top

lemma Safe.charge {s} (h : D.Safe x s) (i) :
    |D.charge F.free i x| ≤ s := by
  have a := (h i).le (D.g_zero_dom F.free i)
  rw [D.g_zero, D.g_ind _ _ h.regular, zero_sub] at a
  rw [abs_of_nonpos (D.charge_nonpos _ h.regular)]
  exact a.trans (mul_le_of_le_one_right (h i).nonneg (norm_ind x))

lemma Safe.split {s} (h : D.Safe x s) :
    D.split F.free x ≤ 2 * s^2 := by
  have m : F.free.FiniteChi := F.ax.finiteChi_line 0
  simpa only [sq, D.pay_free, sub_zero] using split_le m h.regular h

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
