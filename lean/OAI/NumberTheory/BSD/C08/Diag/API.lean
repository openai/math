module

public import OAI.NumberTheory.BSD.C08.Diag.Approx
public import OAI.NumberTheory.BSD.C08.Diag.Def
public import OAI.NumberTheory.BSD.C08.Sections.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C07.Profile.Approx
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR AC

class DiagTheory : Prop where
  clear_diag {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T S : Kernel A G}
      (hT : T.Good R) (hS : S.Good R) (w v : ℝ) (P : Profile G) :
      (T.tape w ⊗ᵦ S.tape v).Clear (T.diag w S v P)
  diag_inc {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T S : Kernel A G}
      (hT : T.Good R) (hS : S.Good R) (w v : ℝ) (M N : Profile G)
      {P F H : Profile G} (h : P.Rect F H) :
      T.diag w S v P ⊓ (T.K w M ⊗ₛ S.K v N) ≤
        (T.K w (M+F)).cross (S.K v (N+H))
  diag_eq_Γ {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T S : Kernel A G}
      (hT : T.Good R) (hS : S.Good R) (w v : ℝ) {P : Profile G} (hl : P.Lsc) :
      T.diag w S v P = T.Γ R w (S.tape v) (S.K v P)
  len_diag {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T S : Kernel A G}
      (hT : T.Good R) (hS : S.Good R) (w v : ℝ) {P : Profile G} (hl : P.Lsc) :
      len (T.diag w S v P) = T.rho * (S.tape v).D.callOn (S.K v P) (-w)
  callBetween_diag {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T S : Kernel A G}
      (hT : T.Good R) (hS : S.Good R)
      (w v : ℝ) {P Q F : Profile G} (i : Q.Inside P)
      (p : S.cost.Regular P) (f : T.cost.Regular F)
      {z : Z G} (thin : F.Thin z i.threshold) :
      let U := (T.K w F).cross (S.K v (P.tr z))
      (T.tape w ⊗ᵦ S.tape v).D.callBetween (U ⊓ T.diag w S v Q) U (-F.comass) = 0
  cost_eq {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T S : Kernel A G}
      (hT : T.Good R) (hS : S.Good R) : T.cost = S.cost
  cost_good {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G}
      (hT : T.Good R) : T.cost.Good
  loss_eq {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G}
      (hT : T.Good R) {P : Profile G} (hl : P.Lsc) (w v : ℝ) :
      T.cost.loss P w v = max (w-P.mass) 0 * max (v-P.comass) 0 -
        (T.tape w).D.callOn (T.K w P) (-v) / T.rho
  regular_price_le_of_eventually {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G}
      (hT : T.Good R)
      {P : Profile G} (hl : P.Lsc) {b : ℝ}
      (h : ∀ᶠ w in atTop, ↑(-(T.rho * (b + w*P.comass))) ≤ (T.tape w).deg (T.K w P)) :
      T.cost.Regular P ∧ T.cost.price P ≤ b
  deg_K {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G}
      (hT : T.Good R) (w : ℝ) {P : Profile G} (p : T.cost.Regular P) :
      (T.tape w).deg (T.K w P) = ↑(-(T.rho * T.cost.h P w))

namespace Kernel.Good

export DiagTheory (
  clear_diag
  diag_inc
  diag_eq_Γ
  len_diag
  callBetween_diag
  cost_eq
  cost_good
  loss_eq
  regular_price_le_of_eventually
  deg_K)

variable [DiagTheory]
variable {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G}
variable (hT : T.Good R)
include hT

theorem good_K (w : ℝ) {P : Profile G} (p : T.cost.Regular P) :
    (T.tape w).Good (T.K w P) := by
  rw [← Bundle.deg_ne_bot, hT.deg_K w p]
  exact WithBot.coe_ne_bot

theorem price_K (w : ℝ) {P : Profile G} (p : T.cost.Regular P) :
    (T.tape w).price (T.K w P) = -(T.rho * T.cost.h P w) := by
  apply WithBot.coe_injective
  rw [← Bundle.deg_eq _ (hT.good_K w p), hT.deg_K w p]

theorem focus_regular {F : Profile G} {z : Z G} {ε : ℝ} (h : T.Focus F z ε) :
    T.cost.Regular F := by
  apply (hT.regular_price_le_of_eventually h.lsc (b := ε * F.mass) ?_).1
  filter_upwards [eventually_ge_atTop ε] with w hw
  rw [add_comm]
  exact h.cost hw

end Kernel.Good
end OAI.NumberTheory.BSD

/-! ## Further results from base kernel laws -/
namespace OAI.NumberTheory.BSD.Kernel.Base
open Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR AC

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T S : Kernel A G}
variable (hT : T.Base) (hS : S.Base) (w v : ℝ)
variable {P : Profile G}
include hT hS

theorem diag_zero : T.diag w S v 0 = ⊤ := by
  apply top_unique
  refine le_diag_iff.mpr fun F H r => ?_
  by_cases h : ∃ x, 0 < F x
  · obtain ⟨x,hx⟩ := h
    have z : H = 0 := by
      ext y
      simp only [Profile.zero_apply]
      by_contra ne
      have hy : 0 < H y := lt_of_le_of_ne (H.nonneg y) (Ne.symm ne)
      have e := r _ _ hx hy
      rw [Profile.zero_apply] at e
      cash only [e,x.freq_pos,y.freq_pos,hx,hy]
    rw [z,hS.K_zero,Cut.cross_top]
  · have z : F = 0 := by
      ext x
      exact le_antisymm (not_lt.mp (fun hx => h ⟨x,hx⟩)) (F.nonneg x)
    rw [z,hT.K_zero,Cut.top_cross]

omit hT hS in
private theorem closure_le {A X : Type*} [RankLat A] [TopologicalSpace X]
    {B : X → A} (cb : Continuous B) {s : Set X} {p : X} (hp : p ∈ closure s)
    {a : A} (le : ∀ q ∈ s, a ≤ B q) : a ≤ B p :=
  closure_minimal (fun q h => le q h) (isClosed_le (continuous_const (y := a)) cb) hp

theorem tendsto_diag {Q : ℕ → Profile G} (hl : ∀ i, (Q i).Lsc) (hm : Monotone Q)
    (ht : ∀ x, Tendsto (fun i => Q i x) atTop (𝓝 (P x))) :
    Tendsto (fun i => T.diag w S v (Q i)) atTop (𝓝 (T.diag w S v P)) := by
  have le (i) : Q i ≤ P := fun x =>
    ge_of_tendsto (ht x) ((eventually_ge_atTop i).mono fun _ h => hm h x)
  have e : T.diag w S v P = ⨅ i, T.diag w S v (Q i) := by
    refine (le_iInf fun i => diag_anti (le i)).antisymm ?_
    refine le_diag_iff.mpr fun F H r => ?_
    let B (p : Profile G × Profile G) : (T.tape w ⊗ᵦ S.tape v).Cut :=
      (T.K w p.1).cross (S.K v p.2)
    have cb : Continuous B :=
      ((T.tape w).fiber.rect (S.tape v).fiber).continuous_cross_comp
        ((hT.continuous_K _).comp continuous_fst) ((hS.continuous_K _).comp continuous_snd)
    refine closure_le cb (r.approx hl hm ht) ?_
    rintro p ⟨i,h⟩
    change _ ≤ Cut.cross _ _
    exact iInf_le_of_le i (diag_le h)
  rw [e]
  exact tendsto_atTop_iInf (fun _ _ h => diag_anti (hm h))

/-- Small leakage. -/
theorem diag_leak (hl : P.Lsc) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {z} {F : Profile G}, F.Thin z δ →
      gap (T.diag w S v P) ((T.K w F).cross (S.K v (P.tr z))) ≤ T.rho * F.mass * ε := by
  obtain ⟨Q,_,_,d,i⟩ := P.exists_continuous_inside hl le_rfl (div_pos hε hS.rho_pos)
  have ins : Q.Inside P := by simpa only [Profile.Inside, dist_comm] using i
  refine ⟨_, ins.threshold_pos, fun {z F} t => ?_⟩
  apply le_trans (gap_mono_left (diag_le_of_thin ins t) _)
  apply le_trans (((T.tape w).fiber.rect (S.tape v).fiber).gap_cross_right ..).le
  have hr : 0 ≤ T.rho * F.mass := mul_nonneg hT.rho_nonneg F.mass_nonneg
  refine mul_le_mul ?_ ?_ (gap_nonneg ..) hr
  · change (T.tape w).rank - _ ≤ _
    rw [hT.rank, hT.rank_K]
    cash only [hT.rho_pos, F.mass_nonneg]
  · apply le_trans (gap_le_d1 ..)
    rw [← dist_eq_d1]
    apply le_trans (hS.dist_K_le ..)
    rw [Profile.dist_tr, dist_comm]
    exact ((lt_div_iff₀' hS.rho_pos).mp d).le

end OAI.NumberTheory.BSD.Kernel.Base
