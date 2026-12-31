module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Green
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Estimate

/-!
# Choosing parameters and concluding amplification
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

open Real Filter

variable {d : ℕ} {b : ℕ → ℝ}

private theorem trial (C : Peak d) (stock : Stock b) {δ : ℝ} (p : 0 < δ) :
    ∃ W : Trial C b, W.γ < δ ∧ W.γ ≤ C.factor * W.e := by
  obtain ⟨e,ep,h⟩ := exists_rat_btwn (lt_min (show (0:ℝ) < 1 by norm_num)
    (div_pos (lt_min (show (0:ℝ) < 1 by norm_num) p) C.factor_pos))
  obtain ⟨sm,g⟩ := lt_min_iff.mp h
  obtain ⟨γ,gap,q⟩ := exists_rat_btwn (half_lt_self (mul_pos C.factor_pos ep))
  have gp := (half_pos (mul_pos C.factor_pos ep)).trans gap
  obtain ⟨u,v⟩ := lt_min_iff.mp (q.trans ((lt_div_iff₀' C.factor_pos).mp g))
  have root := stock (e^2) (pow_pos (by exact_mod_cast ep) 2) (by
    have : (e:ℝ)^2 ≤ 1 := by nlinarith
    exact_mod_cast this)
  obtain ⟨r,hr⟩ := root.nonempty
  have leaves := stock (1-γ) (sub_pos.mpr (by exact_mod_cast u))
    (sub_le_self _ (by exact_mod_cast gp.le))
  obtain ⟨J,hJ,size⟩ := (leaves.sdiff (Set.finite_singleton r)).exists_subset_card_eq d
  have ne : r ∉ J := fun k ↦ (hJ k).2 rfl
  change b r = _ at hr
  push_cast at hr
  have leaf i (hi : i ∈ J) : b i = 1 - γ := by
    have g : b i = _ := (hJ hi).1
    simpa using g
  exact ⟨⟨e,γ,ep,sm,gap,r,J,ne,size,hr,leaf⟩,v,q.le⟩

private theorem numeric (hd : 3 ≤ d) (e γ a c m D ε : ℝ)
    (ep : 0 < e) (gp : 0 < γ) (sm : γ < 1/2) (le : γ ≤ c*e) (ok : 0 < ε)
    (h : |m| * (c*a)^2 ≤ ε * (1/2)^d / 2)
    (k : |D| * c^2 * γ ≤ ε * (1/2)^d / 2) :
    (D * γ^d + m * a^2 * γ^(d-1)) / (e^2 * (1-γ)^d) ≤ ε := by
  have low : 1/2 ≤ 1-γ := by linarith
  apply (div_le_iff₀ (by positivity : 0 < e^2 * (1-γ)^d)).mpr
  have g₂ : γ^(d-1) ≤ (c*e)^2 :=
    (pow_le_pow_of_le_one gp.le (by linarith) (show 2 ≤ d-1 by omega)).trans
      (pow_le_pow_left₀ gp.le le _)
  have g₃ : γ^d ≤ (c*e)^2 * γ := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
    gcongr
  calc
    _ ≤ |D| * ((c*e)^2 * γ) + |m| * a^2 * (c*e)^2 := by
      gcongr <;> apply le_abs_self
    _ = (|D| * c^2 * γ + |m| * (c*a)^2) * e^2 := by ring
    _ ≤ (ε * (1/2)^d) * e^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [h,k]) (sq_nonneg _)
    _ = ε * (e^2 * (1/2)^d) := by ring
    _ ≤ _ := by gcongr

open scoped Topology in
private theorem peak {A} (thin : Thin A) (d : ℕ) (m g : ℝ) (gp : 0 < g) :
    ∃ (C : Peak d) (a : ℝ), 0 < a ∧ a ≤ 1 ∧ A C.w a ∧ |m| * (C.factor * a)^2 ≤ g := by
  have small : ∀ᶠ t : ℝ in 𝓝 0, |m| * (8 * exp 1 * t)^2 ≤ g :=
    (show ContinuousAt (fun t ↦ |m| * (8 * exp 1 * t)^2) 0 by fun_prop).eventually
      (ge_mem_nhds (by simpa))
  obtain ⟨t,k,p⟩ := ((small.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨w,U,L,a,mass,u,r,l,lip,v,h,q,bound⟩ := thin t p
  obtain ⟨T,big,ht⟩ := ((eventually_ge_atTop 1).and w.eventually_bounds).exists
  let C : Peak d := ⟨w,mass,U,L,T,u,big,l,⟨r,ht.high⟩,lip⟩
  have le : C.factor * a ≤ 8 * exp 1 * t := by
    calc
      _ = 8 * exp 1 * (U * (L + exp U) * a) := by
        simp only [Peak.factor, Peak.cost,C]; ring
      _ ≤ _ := by gcongr

  have pos := C.factor_pos
  refine ⟨C,a,v,h,q,le_trans ?_ k⟩
  gcongr

theorem amp {A} (thin : Thin A) (m : ℕ → ℝ)
    (d : ℕ) (hd : 3 ≤ d) (ε : ℝ) (ep : 0 < ε) :
    ∃ H : ℝ, ∀ {E : Point} {h}, H ≤ h →
      ∀ {ι : Type} [Fintype ι] (N : Net E.R h ι)
      {P : Sys E.R Area} {L : ι → Sys E.R Area} {pay}, N.Model P L pay →
      ∀ {b}, Stock b → P.Palm b h → (∀ v, (L v).Palm b h) →
        N.Green b → N.Pressure b m A → ∀ q : ι,
        E.length (P.formal.H d ⧸ ((pay q).formal.H d).range) ≤ ENNReal.ofReal ε := by
  let g := ε * (1/2)^d / 2
  have gp : 0 < g := by positivity
  obtain ⟨C,a,p,s,q,k⟩ := peak thin d (m d) g gp
  refine ⟨2*C.cap+1,?_⟩
  intro E h high ι inst N P L pay model b stock pp lp green pressure i
  obtain ⟨δ,D,pos,r⟩ := estimate C (show 2*C.cap < h by linarith)
    model pp lp green pressure i hd a p s q
  have denom : 0 < |D| * C.factor^2 + 1 := by positivity
  obtain ⟨W,lt,le⟩ := trial C stock (lt_min pos (lt_min (show (0:ℝ)<1/2 by norm_num)
    (div_pos gp denom)))
  obtain ⟨dlt,w⟩ := lt_min_iff.mp lt
  obtain ⟨sm,v⟩ := lt_min_iff.mp w
  apply (r W dlt).trans
  apply ENNReal.ofReal_le_ofReal
  exact numeric hd _ _ _ _ _ _ _ W.pos W.gamma_pos sm le ep k
    (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      W.gamma_pos.le) ((lt_div_iff₀' denom).mp v).le)

end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
