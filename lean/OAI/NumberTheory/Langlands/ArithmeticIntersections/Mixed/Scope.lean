module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowContact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic

/-!
# Growing scopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter

variable {p : ℕ} [Fact p.Prime] {F : GField} {r : Request F}
  {ι : F →+* Cp p} {a b : Scope}

namespace Scope

def horizon (n : ℕ) : Scope where
  δ := 1 / (n + 1 : ℚ)
  pos := by positivity
  H := n + 1
  high := by positivity
  ks := Finset.Icc (-(n:ℤ)) n

theorem eventually_horizon (a : Scope) : ∀ᶠ n in atTop, a ≤ horizon n := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt a.pos
  obtain ⟨k,hk⟩ := exists_nat_gt a.H
  have ks : ∀ᶠ n : ℕ in atTop, ∀ i ∈ a.ks, i ∈ (horizon n).ks := by
    rw [eventually_all_finset]
    intro i _
    filter_upwards [eventually_ge_atTop i.natAbs] with n hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  filter_upwards [ks, eventually_ge_atTop m, eventually_ge_atTop k] with n hn hm' hk'
  exact ⟨(one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hm') _)).trans hm.le,
    hk.le.trans (le_add_of_le_of_nonneg (by exact_mod_cast hk') zero_le_one), hn⟩

instance : Nonempty Scope := ⟨horizon 0⟩

instance : IsDirectedOrder Scope := by
  constructor
  intro a b
  obtain ⟨_,ha,hb⟩ := ((eventually_horizon a).and (eventually_horizon b)).exists
  exact ⟨_,ha,hb⟩

theorem thick {y : AinfC p} (hy : IsRoot y) : ∀ᶠ a : Scope in atTop, Thick a.δ y := by
  obtain ⟨δ,hδ,hy⟩ := hy
  filter_upwards [eventually_ge_atTop (⟨δ,hδ,1,zero_lt_one,∅⟩ : Scope)] with _ h
  exact hy.mono h.1

theorem mem_J {t : ℝ} (ht : 0 ≤ t) : ∀ᶠ a : Scope in atTop, t ∈ a.J := by
  filter_upwards [eventually_ge_atTop (⟨1,zero_lt_one,t+1,by positivity,∅⟩ : Scope)] with _ h
  exact sub h ⟨ht,le_add_of_nonneg_right zero_le_one⟩

theorem mem_ks (k : ℤ) : ∀ᶠ a : Scope in atTop, k ∈ a.ks := by
  filter_upwards [eventually_ge_atTop (⟨1,zero_lt_one,1,zero_lt_one,{k}⟩ : Scope)] with _ h
  exact h.2.2 (Finset.mem_singleton_self k)

/-- Actual contact in a scope. -/
structure Touch (a : Scope) (r : Request F) (ι : F →+* Cp p)
    (k : ℤ) (h : F.G) (y : AinfC p) (t : ℝ) : Prop where
  thick : Thick a.δ y
  k_mem : k ∈ a.ks
  mem : t ∈ a.J
  hit : ∃ d, r.Hits ι k h y d ∧ t ≤ r.rate p * d

theorem Touch.mono {k h y t} (ha : a.Touch r ι k h y t) (hab : a ≤ b) :
    b.Touch r ι k h y t :=
  ⟨ha.thick.mono hab.1, hab.2.2 ha.k_mem, sub hab ha.mem, ha.hit⟩

end Scope

namespace Contact

variable {X : Type*} [Lattice X] [Ranked X] {c : Schedule F X}
  {Y : AinfC p → ℝ → X} {y : AinfC p} {t : ℝ} {k : ℤ} {h : F.G}

theorem weaken {ε ε'} (hc : Contact r ι b ε c Y) (hab : a ≤ b) (hle : ε ≤ ε') :
    Contact r ι a ε' c Y where
  close hy hy' he ht := hc.close (hy.mono hab.1) (hy'.mono hab.1) he (Scope.sub hab ht)
  rank_err hy ht :=
    (hc.rank_err (hy.mono hab.1) (Scope.sub hab ht)).trans
      (mul_le_mul_of_nonneg_left hle ht.1)
  gap_le hy hk hi ht he s hs :=
    (hc.gap_le (hy.mono hab.1) (hab.2.2 hk) hi (Scope.sub hab ht) he s hs).trans
      (mul_le_mul_of_nonneg_left hle ht.1)

theorem touch (hc : Contact r ι a 0 c Y) (ht : a.Touch r ι k h y t)
    {s} (hs : s ∈ Set.Ioc (0:ℝ) 1) : c.strip k h s (s*t) ≤ Y y t := by
  obtain ⟨d,h₁,h₂⟩ := ht.hit
  exact hc.strip_le ht.thick ht.k_mem h₁ ht.mem h₂ hs

theorem of_exact
    (hc : ∀ {y y' d t}, Thick a.δ y → Thick a.δ y' → r.Close ι y y' d →
      t ∈ a.J → t ≤ r.rate p * d → Y y t = Y y' t)
    (hr : ∀ {y t}, Thick a.δ y → t ∈ a.J → rk (Y y t) = t * c.mass)
    (hs : ∀ {k h y t s}, a.Touch r ι k h y t →
      s ∈ Set.Ioc (0:ℝ) 1 → c.strip k h s (s*t) ≤ Y y t) :
    Contact r ι a 0 c Y where
  close := hc
  rank_err hy ht := by rw [hr hy ht, sub_self, abs_zero, mul_zero]
  gap_le hy hk hi ht hv _ hsc := by
    rw [gap_eq_zero.mpr (hs ⟨hy,hk,ht,_,hi,hv⟩ hsc), mul_zero]

theorem all_touch (hc : ∀ a, Contact r ι a 0 c Y) {d}
    (hy : IsRoot y) (ht : 0 ≤ t) (hi : r.Hits ι k h y d) (hv : t ≤ r.rate p * d)
    {s} (hs : s ∈ Set.Ioc (0:ℝ) 1) : c.strip k h s (s*t) ≤ Y y t := by
  obtain ⟨a,ha,hat,hak⟩ := ((Scope.thick hy).and ((Scope.mem_J ht).and (Scope.mem_ks k))).exists
  exact (hc a).strip_le ha hak hi hat hv hs

theorem all_rank (hc : ∀ a, Contact r ι a 0 c Y) (hy : IsRoot y) (ht : 0 ≤ t) :
    rk (Y y t) = t * c.mass := by
  obtain ⟨a,ha,hat⟩ := ((Scope.thick hy).and (Scope.mem_J ht)).exists
  exact (hc a).rk_eq ha hat

theorem all_close {ε} (hc : ∀ a, Contact r ι a ε c Y) {d y'}
    (hy : IsRoot y) (hy' : IsRoot y') (ht : 0 ≤ t)
    (he : r.Close ι y y' d) (hv : t ≤ r.rate p * d) : Y y t = Y y' t := by
  obtain ⟨a,ha,ha',hat⟩ := ((Scope.thick hy).and ((Scope.thick hy').and (Scope.mem_J ht))).exists
  exact (hc a).close ha ha' he hat hv

end Contact

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
