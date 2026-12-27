module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-!
Sectors meeting through a compact seam: a quantitative guard.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open SharedCat P2 TopologicalSpace
open scoped NNReal

variable {p : Nat.Primes}

lemma guards_wsector (U V : Clopens (PhasePlace p)) (s t : ℝ≥0)
    (E : Cut Seam) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hEL : ∀ x, 0 < E.val x → x.R ≤ L) (hEC : ∀ x, E.val x ≤ C)
    (hmatch : ∀ x, 0 < E.val x → ∀ u v : PhasePlace p,
      x.g • v.val = u.val → u ∈ U → v ∈ V)
    (hst : L * (s + 2*C) ≤ t) :
    Guards (.ofSeam E.val) (.ofX (Pole.wsector U s)) (Pole.wsector V t) := by
  classical
  let P := Rx.ofSeam E.val
  let Q := Rx.ofX (Pole.wsector U s)
  obtain ⟨F, hP, hQ, hg⟩ := (P.eventually_atLevel.and (Q.eventually_atLevel.and
    (Pole.wsector V t).eventually_atLevel)).exists
  refine ⟨F, ?_, fun x => Pole.wsector_inr .., hP, hQ, hg, ?_⟩
  · simpa using OrderHomClass.monotone (Pole.wsector V) t.coe_nonneg
  intro w
  by_cases h : ∃ x : F.Time, 0 < E.val.down F x ∧
      0 < (Pole.wsector U s).down F (x.g • w)
  swap
  · push Not at h
    rw [cost_zero_pin (fun x hx => (h x hx).not_gt)]
    exact bot_le
  obtain ⟨x, hx, hu⟩ := h
  obtain ⟨x, rfl⟩ := F.surjective_resTime x
  have hE : E.val.toProfile.AtLevel F := hP.seam
  rw [hE.down_resTime] at hx
  have hQ' : (Pole.wsector U s).AtLevel F := hQ.x
  let v := F.above w
  have hv : v.res F = w := by simp [v]
  rw [← hv, Level.resTime_g, ← AbsPlace.res_smul, hQ'.down_res,
    Pole.wsector_inl] at hu
  split at hu
  swap; · exact False.elim ((lt_irrefl _) hu)
  rename_i hb
  have hb' : v.base = .finite (ratPlace p) := by simpa using hb
  split at hu
  swap; · exact False.elim ((lt_irrefl _) hu)
  rename_i hu'
  have hv' : (⟨v,hb'⟩ : PhasePlace p) ∈ V :=
    hmatch x hx ⟨_,hb⟩ _ rfl hu'
  conv_rhs => rw [← hv, hg.down_res, Pole.wsector_inl, _root_.dite_eq_left hb', _root_.ite_eq_left hv']
  have hw : w.below ℚ = .finite (ratPlace p) := by simpa [v] using hb'
  clear hv' hu' hb' hb hu hv v
  cases w with
  | infinite => simp [Place.below_infinite] at hw
  | finite w =>
    have hw : w.p = p := by
      rw [Place.below_finite, FPlace.below_rat] at hw
      exact Place.finite.inj hw
    have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    have hs : 0 ≤ (s : ℝ) * Real.log p.val := mul_nonneg s.coe_nonneg hp
    refine (cost_fin_pin hL hs hC ?_ hEL hEC).trans ?_
    · intro g
      obtain ⟨a, ha⟩ := AbsPlace.surjective_res F (g • Place.finite w)
      change a.res F = _ at ha
      rw [← ha, hQ'.down_res, Pole.wsector_inl]
      split_ifs; exacts [le_rfl, hs, hs]
    · apply ENNReal.ofReal_le_ofReal
      rw [Guard.period, hw, ← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hst hp
variable {I P : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

lemma rule_wsector (U V : Clopens (PhasePlace p)) (s t : ℝ≥0)
    (E : Cut Seam) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hEL : ∀ x, 0 < E.val x → x.R ≤ L) (hEC : ∀ x, E.val x ≤ C)
    (hmatch : ∀ x, 0 < E.val x → ∀ u v : PhasePlace p,
      x.g • v.val = u.val → u ∈ U → v ∈ V)
    (hst : L * (s + 2*C) ≤ t) {i j : I} (hij : i ≠ j) :
    FrameRule (seamCut i j E : Cut T) (wsector U i s) (wsector V j t) := by
  have hs : 0 ≤ Pole.wsector U s := by
    simpa using OrderHomClass.monotone (Pole.wsector U) s.coe_nonneg
  have ht : 0 ≤ Pole.wsector V t := by
    simpa using OrderHomClass.monotone (Pole.wsector V) t.coe_nonneg
  let a : Cut P := ⟨ordinary P (Pole.wsector U s),
    by simpa using OrderHomClass.monotone (ordinary P) hs⟩
  let b : Cut P := ⟨ordinary P (Pole.wsector V t),
    by simpa using OrderHomClass.monotone (ordinary P) ht⟩
  refine .costPin hij (p := a) (q := b) ⟨_, _, rfl, rfl, hs, fun x => Pole.wsector_inr .., ?_⟩
  exact guards_wsector U V s t E hL hC hEL hEC hmatch hst
lemma rule_window (p : Nat.Primes) (s t : ℝ≥0)
    (E : Cut Seam) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hEL : ∀ x, 0 < E.val x → x.R ≤ L) (hEC : ∀ x, E.val x ≤ C)
    (hst : L * (s + 2*C) ≤ t) {i j : I} (hij : i ≠ j) :
    FrameRule (seamCut i j E : Cut T) (window p i s) (window p j t) :=
  rule_wsector (p := p) ⊤ ⊤ s t E hL hC hEL hEC (fun _ _ _ _ _ _ => trivial) hst hij

lemma exists_rule_wsector (U V : Clopens (PhasePlace p)) (s : ℝ≥0)
    {E : Cut Seam} (hE : E.val.Compact)
    (hmatch : ∀ x, 0 < E.val x → ∀ u v : PhasePlace p,
      x.g • v.val = u.val → u ∈ U → v ∈ V)
    {i j : I} (hij : i ≠ j) : ∃ t,
    FrameRule (seamCut i j E : Cut T) (wsector U i s) (wsector V j t) := by
  obtain ⟨L, hL⟩ := hE
  obtain ⟨C, hC⟩ := E.val.toProfile.bounded
  exact ⟨_, rule_wsector _ _ s _ E (Real.exp_pos L).le
    ((abs_nonneg _).trans (hC 1))
    (fun x hx => Real.exp_le_exp.mpr ((le_abs_self _).trans (hL x hx.ne')))
    (fun x => (le_abs_self _).trans (hC x))
    hmatch (Real.le_coe_toNNReal _) hij⟩

lemma exists_rule_window (p : Nat.Primes) (s : ℝ≥0)
    {E : Cut Seam} (hE : E.val.Compact)
    {i j : I} (hij : i ≠ j) : ∃ t,
    FrameRule (seamCut i j E : Cut T) (window p i s) (window p j t) :=
  exists_rule_wsector (p := p) ⊤ ⊤ s hE (fun _ _ _ _ _ _ => trivial) hij

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
