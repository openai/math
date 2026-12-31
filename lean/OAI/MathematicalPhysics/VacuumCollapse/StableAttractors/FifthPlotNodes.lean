module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatTactic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Plot domains, interpolation and coefficient extraction

* `interpolation`: fixed finite rule via Vandermonde
* `PlotDom.mono_lip`: monomials are 1-Lipschitz (in powers)
* `dual_good`: single internal quadrature rule with subpower cardinality and weights,
  extracting coefficients through all standard degrees
* `pcoeff_*`: linearity and evaluation on polynomials
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

namespace PlotKind

variable {m : PlotKind} {j k : ℤ} {n : ℕ}

theorem adm.nonneg (hj : arc.adm j) : 0 ≤ j :=
  hj.resolve_left (by decide)

theorem adm_natCast (m : PlotKind) (n : ℕ) : m.adm n := by
  right; omega

theorem adm_zero (m : PlotKind) : m.adm 0 := by
  right; omega

theorem adm.add (hj : m.adm j) (hk : m.adm k) : m.adm (j + k) := by
  rcases hj with hj | hj; exact .inl hj
  rcases hk with hk | hk; exact .inl hk
  exact .inr (by omega)

theorem mono_zero (m : PlotKind) (t : ℝ) : m.mono 0 t = 1 := by
  cases m <;> exact zpow_zero _

theorem arc_mono (n : ℕ) (t : ℝ) : arc.mono n t = t ^ n := by
  exact zpow_natCast _ _

theorem mem_range : j ∈ m.range n ↔ m.adm j ∧ j.natAbs ≤ n := by
  cases m <;> simp [range, adm] <;> omega

theorem range_mono (m : PlotKind) : Monotone m.range := by
  intro a b hab j hj
  rw [mem_range] at *
  exact ⟨hj.1, hj.2.trans hab⟩

theorem card_range (m : PlotKind) (n : ℕ) :
    (m.range n).card = (if m = .arc then n else 2 * n) + 1 := by
  cases m <;> simp [range]
  omega

private theorem interp_plain {ι : Type*} [Fintype ι] {N : ℕ}
    (hn : Fintype.card ι = N) (v : ι → ℝ) (hv : Function.Injective v)
    (r : Fin N → ℝ) :
    ∃ w : ι → ℝ, ∀ k : Fin N, ∑ i, w i * v i ^ (k : ℕ) = r k := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let M := Matrix.vandermonde (v ∘ e)
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (hv.comp e.injective))
  refine ⟨fun i => M⁻¹.vecMul r (e.symm i), fun k => ?_⟩
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  change M.vecMul (M⁻¹.vecMul r) k = _
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]

/-- Interpolation matrix: extract coefficients from evaluations at fixed nodes. -/
theorem interpolation {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz : Function.Injective z) (hpos : m = .laur → ∀ i, 0 < z i)
    (hn : Fintype.card ι = (m.range n).card) :
    ∃ w : ℤ → ι → ℝ, ∀ k ∈ m.range n, ∀ j : ℤ,
      ∑ i, w j i * m.mono k (z i) = if k = j then 1 else 0 := by
  rw [card_range] at hn
  cases m with
  | arc =>
    change _ = n + 1 at hn
    choose w hw using fun j : ℤ => interp_plain hn z hz
      (fun k => if (k.val : ℤ) = j then 1 else 0)
    refine ⟨w, fun k hk j => ?_⟩
    have hk : 0 ≤ k ∧ k ≤ n := Finset.mem_Icc.mp hk
    lift k to ℕ using hk.1
    simp only [arc_mono]
    exact hw j ⟨k, by omega⟩
  | laur =>
    change _ = 2 * n + 1 at hn
    let v i := Real.sqrt (z i)
    have hv i : 0 < v i := Real.sqrt_pos.mpr (hpos rfl i)
    have hv' : Function.Injective v := fun i i' h =>
      hz ((Real.sqrt_inj (hpos rfl i).le (hpos rfl i').le).mp h)
    choose w hw using fun j : ℤ => interp_plain hn v hv'
      (fun k => if (k.val : ℤ) - n = j then 1 else 0)
    refine ⟨fun j i => w j i * v i ^ (n : ℤ), fun k hk j => ?_⟩
    have hk : -(n : ℤ) ≤ k ∧ k ≤ n := Finset.mem_Icc.mp hk
    let p : Fin (2 * n + 1) := ⟨(n + k).toNat, by omega⟩
    have hp : (p.val : ℤ) = n + k := by dsimp only [p]; omega
    have h := hw j p
    rw [hp, add_sub_cancel_left] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * v i ^ k = _
    rw [mul_assoc, ← zpow_add₀ (hv i).ne', ← hp, zpow_natCast]

/-- Evaluation of the partial sum through degree `n`. -/
@[expose] def part (m : PlotKind) {A : Type*} [AddCommMonoid A] [SMul ℝ A]
    (n : ℕ) (c : ℤ → A) (t : ℝ) : A :=
  ∑ j ∈ m.range n, m.mono j t • c j

end PlotKind

namespace Scale
open scoped Sat.Tactic

variable {K : Scale} {m : PlotKind} {s t : ℋ ℝ} {j k : ℤ}

theorem plotDom_arc : K.PlotDom .arc t ↔ K.Bd 0 t := Iff.rfl

theorem plotDom_laur : K.PlotDom .laur t ↔ Ev (t ∈ Set.Icc (0.8 : ℝ) 1.2) := Iff.rfl

@[sat_rule] theorem sat_plotDom : Sat (K.PlotDom m) := by
  cases m <;> unfold PlotDom <;> sati

namespace PlotDom
open scoped Dominance

theorem congr (ht : K.PlotDom m t) (he : Ev (t = s)) : K.PlotDom m s := by
  cases m with
  | arc => exact Bd.congr ht he
  | laur => evt [ht, he]; exact he ▸ ht

theorem arc (x : ℝ) : K.PlotDom .arc x := by
  exact K.const_bd x

theorem of_mem (ht : Ev (t ∈ Set.Icc (0.8 : ℝ) 1.2)) : K.PlotDom m t := by
  cases m
  · exact (K.const_bd (1.2 : ℝ)).mono_left (by
      evt [ht]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1.2 by norm_num)]
      exact abs_le.mpr ⟨(show (-1.2 : ℝ) ≤ 0.8 by norm_num).trans ht.1, ht.2⟩)
  · exact ht

theorem one : K.PlotDom m 1 := by
  exact of_mem (by evt []; constructor <;> norm_num)

theorem zero : K.PlotDom .arc 0 := by
  exact arc 0

theorem bd (ht : K.PlotDom m t) : K.Bd 0 t := by
  cases m
  · exact ht
  · exact of_mem (m := .arc) ht

theorem pos (ht : K.PlotDom .laur t) : Ev (0 < t) := by
  evt [ht]
  exact (show (0 : ℝ) < 0.8 by norm_num).trans_le ht.1

theorem mag (ht : K.PlotDom .laur t) : K.Mag 0 t := by
  have h : Ev (0.8 ≤ t) := by evt [ht]; exact ht.1
  dominance only [h, ht.bd, show (0 : ℝ) < 0.8 by norm_num]

theorem mono (ht : K.PlotDom m t) (hj : m.adm j) : K.Bd 0 (m.mono j t) := by
  cases m
  · lift j to ℕ using hj.nonneg
    simp only [PlotKind.arc_mono]
    simpa using ht.bd.pow j
  · change K.Bd 0 (Real.sqrt t ^ j)
    dominance only [ht.mag, ht.pos]

theorem mono_add (ht : K.PlotDom m t) (hj : m.adm j) (hk : m.adm k) :
    Ev (m.mono (j + k) t = m.mono j t * m.mono k t) := by
  cases m
  · evt []
    exact zpow_add' (.inr (by have := hj.nonneg; have := hk.nonneg; omega))
  · evt [ht.pos] with hp
    exact zpow_add₀ (Real.sqrt_pos.mpr hp).ne' _ _

private theorem lip_pow {a : ℝ} (hs : K.Bd 0 s) (ht : K.Bd 0 t) (h : K.Bd a (s - t))
    (n : ℕ) : K.Bd a (s ^ n - t ^ n) := by
  induction n with
  | zero => simpa using (Bd.zero (K := K) (b := a) (E := ℝ))
  | succ n ih =>
    have q : K.Bd a ((s ^ n - t ^ n) * t + s ^ n * (s - t)) :=
      (by simpa using (ih.mul ht) : K.Bd a _).add (by simpa using (hs.pow n).mul h)
    exact q.congr (by evt []; simp only [pow_succ]; ring)

theorem mono_lip {a : ℝ} (hs : K.PlotDom m s) (ht : K.PlotDom m t) (hj : m.adm j)
    (h : K.Bd a (s - t)) : K.Bd a (m.mono j s - m.mono j t) := by
  cases m
  · lift j to ℕ using hj.nonneg
    simp only [PlotKind.arc_mono]
    exact lip_pow hs.bd ht.bd h j
  · let u : ℋ ℝ := Real.sqrt s
    let v : ℋ ℝ := Real.sqrt t
    have hu : K.Mag 0 u := by dominance +zeta only [hs.mag, hs.pos]
    have hv : K.Mag 0 v := by dominance +zeta only [ht.mag, ht.pos]
    have hd : K.Bd a (u - v) := by
      have he : Ev ((u - v) * (u + v) = s - t) := by
        evt [hs.pos, ht.pos] with ps pt
        dsimp only [u, v]
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt ps.le, Real.sq_sqrt pt.le]
      dominance +zeta only [hu, hv, he, h]
    change K.Bd a (u ^ j - v ^ j)
    cases j with
    | ofNat n => simpa using lip_pow hu.bd hv.bd hd n
    | negSucc n =>
      simp only [zpow_negSucc]
      have hi : Ev ((u ^ (n + 1))⁻¹ - (v ^ (n + 1))⁻¹ =
          -(u ^ (n + 1) - v ^ (n + 1)) / (u ^ (n + 1) * v ^ (n + 1))) := by
        evt [hu.lo.ne_zero, hv.lo.ne_zero] with pu pv
        rw [neg_sub, inv_sub_inv (pow_ne_zero _ pu) (pow_ne_zero _ pv)]
      dominance only [hu, hv, hi, lip_pow hu.bd hv.bd hd (n + 1)]

end PlotDom

theorem plot_interval_infinite : (Set.Icc (0.8 : ℝ) 1.2).Infinite :=
  Set.Icc_infinite (by norm_num)

/-! ### The slow Vandermonde -/

private theorem finite_rule (n : ℕ) (m : PlotKind) (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x)
    (hn : s.card = 2 * n + 1) :
    ∃ (w : ℤ → ℝ → ℝ) (C : ℝ), (∀ j t, |w j t| ≤ C) ∧
      (∀ j, ¬ m.adm j → ∀ t, w j t = 0) ∧
      ∀ k ∈ m.range n, ∀ j,
        ∑ t ∈ s, w j t * m.mono k t = if k = j then 1 else 0 := by
  let N := if m = .arc then 2 * n else n
  have hn' : Fintype.card s = (m.range N).card := by
    rw [PlotKind.card_range, Fintype.card_coe, hn]
    simp only [N]; split <;> rfl
  obtain ⟨w, hw⟩ := PlotKind.interpolation Subtype.val Subtype.val_injective
    (fun _ i => hs _ i.property) hn'
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : (m.range n) × s => |w p.1 p.2|).bddAbove
  refine ⟨fun j t => if h : t ∈ s ∧ j ∈ m.range n then w j ⟨t, h.1⟩ else 0, max 0 C,
    fun j t => ?_, fun j hj t => ?_, fun k hk j => ?_⟩
  · dsimp only
    split
    · rename_i h
      exact le_max_of_le_right (hC ⟨(⟨j, h.2⟩, ⟨t, h.1⟩), rfl⟩)
    · simp
  · exact dite_eq_right fun h => hj (PlotKind.mem_range.mp h.2).1
  · by_cases hj : j ∈ m.range n
    · have hnN : n ≤ N := by unfold N; split <;> omega
      rw [← hw _ (m.range_mono hnN hk) j, ← s.sum_attach]
      exact Finset.sum_congr (by ext; simp) (by
        intro i _
        dsimp only
        rw [dite_eq_left (And.intro i.property hj)])
    · rw [ite_eq_right (ne_of_mem_of_not_mem hk hj)]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [hj]

-- Take nonstandard degree growing arbitrarily slowly (saturation, with bounds).

private theorem dual_good (K : Scale) : IsDual K (dual K) := by
  choose s hloc hcard using fun n => plot_interval_infinite.exists_subset_card_eq (2 * (n + 2) + 1)
  choose w C hC hzero hw using fun (n : ℕ) m =>
    finite_rule (n + 2) m (s n) (fun x hx =>
      (show (0 : ℝ) < 0.8 by norm_num).trans_le (hloc n hx).1) (hcard n)
  obtain ⟨n, hn⟩ := Sat.compact_nat (P := fun i (n : ℋ ℕ) =>
    Ev (i ≤ n) ∧ K.Bd 0 (Nat.cast (R := ℝ) (s n).card) ∧ K.Bd 0 (C n .arc) ∧ K.Bd 0 (C n .laur))
    (by intro; sati) (fun n => ⟨n, fun i hi => ⟨by evt []; exact hi,
      K.const_bd ((s n).card : ℝ), K.const_bd (C n .arc), K.const_bd (C n .laur)⟩⟩)
  refine Classical.epsilon_spec (p := IsDual K) ?_
  refine ⟨(s n, w n), ⟨?_, (hn 0).2.1, ?_, ?_, ?_, ?_⟩⟩
  · intro _ x hx; exact hloc n hx
  · intro m j t
    have hc : K.Bd 0 (C n m) := by
      cases m
      · exact (hn 0).2.2.1
      · exact (hn 0).2.2.2
    refine hc.mono_left ?_
    evt []
    exact (hC n m j t).trans (le_abs_self _)
  · intro _ m k hk
    exact hw n m k (m.range_mono (Nat.le_add_left ..) hk)
  · intro m k hk
    evt [(hn k.natAbs).1] with h
    exact hw n m k (PlotKind.mem_range.mpr ⟨hk, h.trans (Nat.le_add_right ..)⟩)
  · intro _ m k; exact hzero n m k

theorem plotNodes_mem (K : Scale) [Cur] :
    ∀ x ∈ K.plotNodes, x ∈ Set.Icc (0.8 : ℝ) 1.2 := by
  exact (dual_good K).loc

theorem plotNodes_dom (ht : Ev (t ∈ K.plotNodes)) : K.PlotDom m t := by
  exact .of_mem (by evt [ht]; exact K.plotNodes_mem _ ht)

theorem plotNodes_all {p : ℋ (ℝ → Prop)} (h : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (p t)) :
    Ev (∀ t ∈ K.plotNodes, p t) :=
  Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => h t (plotNodes_dom ht)

theorem plotNodes_card (K : Scale) : K.Bd 0 (Nat.cast (R := ℝ) K.plotNodes.card) := by
  exact (dual_good K).card

theorem plotWeight_bd (K : Scale) (m : PlotKind) (j : ℋ ℤ) (t : ℋ ℝ) :
    K.Bd 0 (K.plotWeight m j t) := by
  exact (dual_good K).bd m j t

theorem plotWeight_low (K : Scale) [Cur] (hk : k ∈ m.range 2) (j : ℤ) :
    ∑ x ∈ K.plotNodes, K.plotWeight m j x * m.mono k x = if k = j then 1 else 0 := by
  exact (dual_good K).low m k hk j

theorem plotWeight_high (K : Scale) (hk : m.adm k) :
    Ev (∀ j, ∑ x ∈ K.plotNodes, K.plotWeight m j x * m.mono k x = if k = j then 1 else 0) := by
  exact (dual_good K).high m k hk

section Internal

variable (K) [Cur] {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
variable (m j) (f g : ℝ → A)

theorem pcoeff_zero : K.pcoeff m (fun _ => (0 : A)) j = 0 := by
  simp [pcoeff]

theorem pcoeff_add :
    K.pcoeff m (fun t => f t + g t) j = K.pcoeff m f j + K.pcoeff m g j := by
  simp [pcoeff, smul_add, Finset.sum_add_distrib]

theorem pcoeff_neg : K.pcoeff m (fun t => - f t) j = - K.pcoeff m f j := by
  simp [pcoeff]

theorem pcoeff_sub :
    K.pcoeff m (fun t => f t - g t) j = K.pcoeff m f j - K.pcoeff m g j := by
  simp [pcoeff, smul_sub, Finset.sum_sub_distrib]

theorem pcoeff_smul {S : Type*} [DistribSMul S A] [SMulCommClass ℝ S A] (c : S) :
    K.pcoeff m (fun t => c • f t) j = c • K.pcoeff m f j := by
  rw [pcoeff, pcoeff, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem pcoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → A) :
    K.pcoeff m (fun t => ∑ i ∈ s, f i t) j = ∑ i ∈ s, K.pcoeff m (f i) j := by
  simp only [pcoeff, Finset.smul_sum]
  exact Finset.sum_comm

theorem pcoeff_map {F : Type*} [FunLike F A B] [LinearMapClass F ℝ A B] (L : F) :
    K.pcoeff m (fun t => L (f t)) j = L (K.pcoeff m f j) := by
  simp only [pcoeff, map_sum, map_smul]

theorem pcoeff_fst (f : ℝ → A × B) :
    (K.pcoeff m f j).1 = K.pcoeff m (fun t => (f t).1) j := by
  exact (K.pcoeff_map m j f (LinearMap.fst ℝ A B)).symm

theorem pcoeff_snd (f : ℝ → A × B) :
    (K.pcoeff m f j).2 = K.pcoeff m (fun t => (f t).2) j := by
  exact (K.pcoeff_map m j f (LinearMap.snd ℝ A B)).symm

theorem pcoeff_apply {ι : Type*} {C : ι → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module ℝ (C i)]
    (f : ℝ → ∀ i, C i) (i : ι) :
    K.pcoeff m f j i = K.pcoeff m (fun t => f t i) j := by
  simp [pcoeff]

theorem pcoeff_comm (m' : PlotKind) (j' : ℤ) (f : ℝ → ℝ → A) :
    K.pcoeff m (fun t => K.pcoeff m' (f t) j') j =
      K.pcoeff m' (fun s => K.pcoeff m (fun t => f t s) j) j' := by
  simp only [pcoeff, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem pcoeff_inadm (hj : ¬ m.adm j) : K.pcoeff m f j = 0 := by
  have h : ∀ t, K.plotWeight m j t = 0 := (dual_good K).inadmiss m j hj
  simp [pcoeff, h]

theorem pcoeff_mono_low (hk : k ∈ m.range 2) (x : A) :
    K.pcoeff m (fun t => m.mono k t • x) j = if k = j then x else 0 := by
  simp only [pcoeff, smul_smul, ← Finset.sum_smul, K.plotWeight_low hk]
  split <;> simp

theorem pcoeff_const (x : A) : K.pcoeff m (fun _ => x) j = if j = 0 then x else 0 := by
  simpa [PlotKind.mono_zero, eq_comm] using K.pcoeff_mono_low m j
    (k := 0) (PlotKind.mem_range.mpr ⟨m.adm_zero, by decide⟩) x

theorem pcoeff_arc_smul (x : A) :
    K.pcoeff .arc (fun t => t • x) j = if j = 1 then x else 0 := by
  simpa [PlotKind.mono, eq_comm] using K.pcoeff_mono_low .arc j
    (k := 1) (PlotKind.mem_range.mpr ⟨.inr (by decide), by decide⟩) x

end Internal

variable {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]

theorem pcoeff_mono (K : Scale) (hk : m.adm k) (x : ℋ A) :
    Ev (∀ j, K.pcoeff m (fun t => m.mono k t • x) j = if k = j then x else 0) := by
  evt [K.plotWeight_high hk] with h
  intro j
  simp only [pcoeff, smul_smul, ← Finset.sum_smul, h]
  split <;> simp

theorem pcoeff_polynomial (K : Scale) {ι : Type*} (s : Finset ι) (p : ι → ℤ)
    (hp : ∀ i ∈ s, m.adm (p i)) (c : ℋ (ι → A)) :
    Ev (∀ j, K.pcoeff m (fun t => ∑ i ∈ s, m.mono (p i) t • c i) j =
      ∑ i ∈ s, if p i = j then c i else 0) := by
  have h : Ev (∀ i ∈ s, ∀ j, K.pcoeff m (fun t => m.mono (p i) t • c i) j =
      if p i = j then c i else 0) := by
    rw [Ev, Filter.eventually_all_finset]
    exact fun i hi => K.pcoeff_mono (hp i hi) (c i)
  evt [h]
  intro j
  rw [K.pcoeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi j

theorem pcoeff_polynomial' (K : Scale) {s : Finset ℤ}
    (hs : ∀ i ∈ s, m.adm i) (c : ℋ (ℤ → A)) :
    Ev (∀ j, K.pcoeff m (fun t => ∑ i ∈ s, m.mono i t • c i) j =
      if j ∈ s then c j else 0) := by
  evt [K.pcoeff_polynomial s id hs c] with h
  intro j
  simp only [id_eq] at h
  rw [h j]
  exact Finset.sum_ite_eq' ..

theorem pcoeff_part (K : Scale) (m : PlotKind) (n : ℕ) (c : ℋ (ℤ → A)) :
    Ev (∀ j, K.pcoeff m (m.part n c) j = if j ∈ m.range n then c j else 0) := by
  exact K.pcoeff_polynomial' (fun _ hk => (PlotKind.mem_range.mp hk).1) c

theorem pcoeff_congr {f g : ℋ (ℝ → A)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (f t = g t)) :
    Ev (K.pcoeff m f = K.pcoeff m g) := by
  evt [plotNodes_all (p := fun t => f t = g t) h] with he
  funext j
  unfold pcoeff
  exact Finset.sum_congr rfl fun t ht => by rw [he _ ht]

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
