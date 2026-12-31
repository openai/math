module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rank.Lattice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Hilt
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Asymptotic length in a compact tower
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower

open Function Filter Topology
open scoped ENNReal

variable {E : Point} {S T : Tower E.R} {p : ℕ}

def line (T : Tower E.R) (n : ℕ) : Submodule E.R (T.X 1) :=
  (T.down (Nat.succ_pos n)).range

def slope (T : Tower E.R) (p : ℕ) : ℝ := Rank.rank E p T.lim

namespace Thin

lemma prod (hs : S.Thin p) (ht : T.Thin p) : (S.prod T).Thin p := by
  refine ⟨hs.budget.prod ht.budget, hs.stone.prod ht.stone, ?_⟩
  exact E.length_prod.trans_ne (ENNReal.add_ne_top.mpr ⟨hs.finite,ht.finite⟩)

lemma ker (hs : S.Thin p) (ht : T.Stone) (f : S ⟶t T) (hb : f.ker.obj.Budget p) :
    f.ker.obj.Thin p :=
  ⟨hb, hs.stone.ker ht f, ne_top_of_le_ne_top hs.finite (E.length_submodule_le _)⟩

variable (h : T.Thin p)
include h

lemma zero : E.length (T.X 0) = 0 := by
  have := h.budget.step.subsingleton_zero
  exact E.length_subsingleton _

lemma line_finite (n) : E.length (T.line n) ≠ ⊤ :=
  ne_top_of_le_ne_top h.finite (E.length_submodule_le _)

lemma succ (n) : E.length (T.X (n+1)) = E.length (T.X n) + E.length (T.line n) := by
  let s := h.budget.step
  rw [← E.length_range_add_length_ker (T.down (Nat.succ_pos n)), (s.exact n).linearMap_ker_eq,
    E.length_range_of_injective _ (s.inj n)]
  exact add_comm _ _

lemma finite_all (n) : E.length (T.X n) ≠ ⊤ := by
  induction n with
  | zero => rw [h.zero]; exact ENNReal.zero_ne_top
  | succ n ih => rw [h.succ]; exact ENNReal.add_ne_top.mpr ⟨ih, h.line_finite n⟩

lemma q : Rank.q E p T.lim = E.length (T.π 1).range := by
  have hk : (T.π 1).ker = Rank.ideal E p T.lim := by
    ext x
    rw [LinearMap.mem_ker, h.budget.π_eq_zero_iff, pow_one]
    rfl
  rw [E.length_range, hk]
  exact E.length_quotient _

lemma lat : Rank.Lat E p T.lim :=
  ⟨h.stone.lim, ⟨T,h.stone,h.finite_all,.id, injective_id⟩,
    h.budget.lim_mul_injective, h.q.trans_ne (ne_top_of_le_ne_top h.finite (E.length_submodule_le _))⟩

lemma rank : Rank.Has E p (T.L p) (T.slope p) :=
  h.lat.has (T.lim.localizes p)

lemma slope_of_epi (he : T.Epi) :
    T.slope p = (E.length (T.X 1)).toReal / Real.log p := by
  rw [slope, Rank.rank, h.q, LinearMap.range_eq_top.mpr (he.π_surjective _), E.length_top]

lemma tendsto_line :
    Tendsto (fun n => E.length (T.line n)) atTop (𝓝 (Rank.q E p T.lim)) := by
  have hm : Antitone T.line := by
    rintro m n le _ ⟨x,rfl⟩
    exact ⟨_, T.down_down _ (Nat.succ_le_succ le) x⟩
  have hi : (T.π 1).range = ⨅ n, T.line n := by
    ext x
    rw [h.stone.mem_range_π, Submodule.mem_iInf]
    constructor
    · exact fun a n => a _ _
    · rintro a (_ | n) le
      · omega
      exact a n
  have hc := fun n => (h.stone (n+1)).linear_range (T.down (Nat.succ_pos n))
  rw [h.q, hi, (h.stone 1).length_iInf _ hm.directed_ge hc (fun _ => le_top)
    (E.length_top.trans_ne h.finite)]
  exact tendsto_atTop_iInf fun _ _ le => E.length_mono (hm le)

lemma tendsto_slope :
    Tendsto (fun n => (E.length (T.X n)).toReal / (n * Real.log p))
      atTop (𝓝 (T.slope p)) := by
  have e n : (E.length (T.X n)).toReal = ∑ i ∈ Finset.range n, (E.length (T.line i)).toReal := by
    induction n with
    | zero => simp [h.zero]
    | succ n ih =>
      rw [h.succ, ENNReal.toReal_add (h.finite_all n) (h.line_finite n), Finset.sum_range_succ, ih]
  refine (((ENNReal.tendsto_toReal h.lat.fin).comp h.tendsto_line).cesaro.div_const (Real.log p)).congr
    (fun n => ?_)
  dsimp
  rw [e, div_mul_eq_div_mul_one_div]
  ring

lemma range [Fact p.Prime] (hs : S.Thin p) (f : T ⟶t S)
    (hb : f.ker.obj.Budget p) :
    ∃ r, Rank.Has E p (f.L p).range r ∧
      Tendsto (fun n => (E.length (f.f n).range).toReal / (n * Real.log p))
        atTop (𝓝 r) := by
  obtain ⟨a,b,ha,hb',e⟩ := h.rank.rank_nullity hs.rank (f.L p)
  have k := h.ker hs.stone f hb
  rw [(f.L_ker_exact p).linearMap_ker_eq] at ha
  have ea := k.rank.eq ha (.ofInjective _ (f.ker.L_injective p))
  refine ⟨b,hb',?_⟩
  rw [show b = T.slope p - f.ker.obj.slope p from by rw [e, ea, add_sub_cancel_left]]
  refine (h.tendsto_slope.sub k.tendsto_slope).congr (fun n => ?_)
  have hr := ne_top_of_le_ne_top (hs.finite_all n) (E.length_submodule_le (f.f n).range)
  erw [← sub_div, ← E.length_range_add_length_ker (f.f n),
    ENNReal.toReal_add hr (k.finite_all n), add_sub_cancel_right]

end Thin

lemma slope_rescale [Fact p.Prime]
    {x : ℕ → ℝ≥0∞} (fin : ∀ n, x n ≠ ⊤) {r : ℝ}
    (hr : Tendsto (fun n => (x n).toReal / (n * Real.log p)) atTop (𝓝 r))
    {ι : Type} {u : Filter ι} {s : ι → ℝ≥0∞} {k : ι → ℕ} (hk : Tendsto k u atTop)
    (hs : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1)) (s' : ι → ℝ≥0∞)
    (eq : ∀ i, s' i = s i * x (k i)) :
    Tendsto s' u (𝓝 (ENNReal.ofReal r)) := by
  rw [← one_mul (ENNReal.ofReal r)]
  refine (ENNReal.Tendsto.mul hs (.inl one_ne_zero)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hr.comp hk)) (.inr ENNReal.one_ne_top)).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  have hpos : 0 < (k i : ℝ) * Real.log p := mul_pos (by exact_mod_cast hi) (Rank.log_pos p)
  dsimp
  rw [eq, mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne',
    ENNReal.ofReal_toReal (fin _)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Blades

open Tower Function Filter Topology
open scoped ENNReal

variable {E : Point} (D : Blades E.R)

def relation : D.A.prod D.F ⟶t D.B :=
  D.d.comp (fst ..) - D.f.comp (snd ..)

def result : D.relation.ker.obj ⟶t D.T :=
  (D.o.comp (fst ..)).comp D.relation.ker.incl

lemma range_result (n) : (D.result.f n).range = (D.stage n).K := by
  let d := D.d.f n
  let f := D.f.f n
  ext k
  constructor
  · rintro ⟨⟨⟨v,x⟩,h⟩,rfl⟩
    change d v - f x = 0 at h
    exact ⟨v, ⟨x,(sub_eq_zero.mp h).symm⟩, rfl⟩
  · rintro ⟨v,⟨x,h⟩,rfl⟩
    exact ⟨⟨(v,x), show d v - f x = 0 from sub_eq_zero.mpr h.symm⟩, rfl⟩

lemma range_result_L (p) : (D.result.L p).range = (D.L p).K := by
  have he (z) := D.relation.L_ker_exact p z
  have ht : ∀ z, D.d.L p ((fst D.A D.F).L p z) = D.f.L p ((snd D.A D.F).L p z) ↔
      z ∈ Set.range (D.relation.ker.incl.L p) :=
    fun z => by
      rw [← he]
      simp only [relation, Hom.sub_L, Hom.comp_L, LinearMap.sub_apply, LinearMap.comp_apply,
        sub_eq_zero]
  rw [result, Hom.comp_L, Hom.comp_L]
  ext k
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨_, ((ht _).mpr ⟨w,rfl⟩).symm⟩,rfl⟩
  · rintro ⟨v,⟨x,h⟩,rfl⟩
    obtain ⟨z,e⟩ := (D.A.prodL D.F p).surjective (v,x)
    rw [prodL_apply] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨w,rfl⟩ := (ht z).mp h.symm
    exact ⟨w,rfl⟩

variable {D} {p : ℕ}

lemma Valid.slope [Fact p.Prime] (h : D.Valid p) :
    ∃ r, Rank.Has E p (D.L p).K r ∧
      Tendsto (fun n => (E.length (D.stage n).K).toReal / (n * Real.log p))
        atTop (𝓝 r) := by
  suffices ∃ r, Rank.Has E p (D.result.L p).range r ∧
      Tendsto (fun n => (E.length (D.result.f n).range).toReal / (n * Real.log p))
        atTop (𝓝 r) by
    obtain ⟨r,h₁,h₂⟩ := this
    erw [D.range_result_L p] at h₁
    exact ⟨r,h₁,h₂.congr (fun n => by erw [D.range_result n])⟩
  have af := h.A.prod h.F
  have epi := h.A_epi.prod h.F_epi
  apply Thin.range (af.ker h.B_stone _ (D.relation.ker_budget ⟨af.budget, epi⟩ h.B_budget)) h.T
  let s := af.budget.step
  have g := D.relation.respects_of_epi epi s h.B_budget.step
  have r : D.result.Respects g.kerStep h.T.budget.step :=
    fun n x => (D.o.comp (fst ..)).respects_of_epi epi s h.T.budget.step n x.1
  exact r.kerStep.budget

lemma Valid.sync [Fact p.Prime] (h : D.Valid p)
    {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {μ : ι → Cardinal.{0}}
    {k : ι → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
    (hk : Tendsto k u atTop)
    (hs : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1)) :
    ∃ r, Rank.Has E p (D.L p).K r ∧
      P.target.length (P.grindstone D k).K = ENNReal.ofReal r := by
  obtain ⟨r,h₁,h₂⟩ := h.slope
  have fin (n) : E.length (D.stage n).K ≠ ⊤ :=
    ne_top_of_le_ne_top (h.T.finite_all n) (E.length_submodule_le _)
  exact ⟨r,h₁,tendsto_nhds_unique (P.tendsto_length_K (fun i => D.stage (k i)))
    (slope_rescale fin h₂ hk hs _ (fun _ => rfl))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Blades
