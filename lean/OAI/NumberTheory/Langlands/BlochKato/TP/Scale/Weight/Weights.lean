module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Growth

/-!
# Simultaneous weights for horizontal comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

namespace Weight
variable {ι : Type} [Fintype ι]

/-- Pigeonhole in the fractional cube. -/
lemma simultaneous (r : ι → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ b : ℤ, ∃ c : ι → ℤ, 1 ≤ b ∧ b ≤ (n:ℤ)^(Fintype.card ι) ∧
      ∀ i, |b*r i - c i| ≤ 1/(n:ℝ) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have pos (x : ℝ) : 0 ≤ (n:ℝ)*Int.fract x := mul_nonneg hn'.le (Int.fract_nonneg _)
  let cell (x : ℝ) : Fin n :=
    ⟨⌊n * Int.fract x⌋₊, (Nat.floor_lt (pos _)).mpr (by
      simpa using (mul_lt_mul_of_pos_left (Int.fract_lt_one x) hn'))⟩
  have close (x y : ℝ) (h : cell x = cell y) : Int.fract x - Int.fract y ≤ 1/n := by
    have hx : n * Int.fract x < ((cell x).val:ℝ)+1 := Nat.lt_floor_add_one _
    rw [h] at hx
    have hy : ((cell y).val:ℝ) ≤ n * Int.fract y := Nat.floor_le (pos _)
    rw [le_div_iff₀' hn']
    linarith
  let g (k : Fin (n^(Fintype.card ι)+1)) (i : ι) := cell (k.val * r i)
  obtain ⟨u,v,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  obtain ⟨u,v,h,e⟩ : ∃ u v, u < v ∧ g u = g v :=
    h.lt_or_gt.elim (fun l => ⟨u,v,l,e⟩) (fun l => ⟨v,u,l,e.symm⟩)
  refine ⟨(v.val:ℤ)-u.val, fun i => ⌊v.val*r i⌋-⌊u.val*r i⌋, by omega,?_,?_⟩
  · exact (sub_le_self _ (Int.natCast_nonneg _)).trans (by
      exact_mod_cast Nat.le_of_lt_succ v.isLt)
  intro i
  push_cast
  rw [sub_mul,sub_sub_sub_comm]
  exact abs_sub_le_iff.mpr ⟨close _ _ (congrFun e.symm i),close _ _ (congrFun e i)⟩


/-- Integer trial approximating a row on a piece at normalization D. -/
structure Good (S : Set (ι → ℝ)) (Q D : ℝ) (b f : ℤ) (c : ι → ℤ) : Prop where
  f_bound : |(f:ℝ)| ≤ Q^2 * D
  b_bound : |((f*b:ℤ):ℝ)| ≤ Q^2 * D
  c_bound (i) : |((f*c i:ℤ):ℝ)| ≤ Q^2 * D
  root : |((f*b:ℤ):ℝ)/D - 1| ≤ 1/Q^10
  leaf (r) (h : r ∈ S) (i) : |((f*c i:ℤ):ℝ)/D - r i| ≤ 1/Q^10
  error (r) (h : r ∈ S) (i) : |b*r i - c i| ≤ 1/Q^12

omit [Fintype ι] in
private lemma final_estimates (S : Set (ι → ℝ)) (Q D : ℝ) (b f : ℤ) (c : ι → ℤ)
    (hq : 2 ≤ Q) (hf0 : 0 ≤ (f:ℝ)) (hb : 1 ≤ (b:ℝ))
    (hc : ∀ i, |(c i:ℝ)| ≤ b*Q^2)
    (f1 : (f:ℝ)*b ≤ D)
    (f2 : |((f:ℝ)*b)/D - 1| ≤ 1/Q^12)
    (small : ∀ r ∈ S, ∀ i, |r i| ≤ Q)
    (err : ∀ r ∈ S, ∀ i, |b*r i - c i| ≤ 1/Q^12) :
    Good S Q D b f c := by
  refine ⟨?_,?_,fun i => ?_,?_,fun r hr i => ?_,err⟩
  · growth [hf0,hb,f1,hq]
  · growth [hf0,hb,f1,hq]
  · growth [hf0,hb,f1,hq,hc i]
  · growth [f2,hq]
  · push_cast
    rw [show (f:ℝ)*c i/D-r i = ((f:ℝ)*b/D-1)*r i - f/D*((b:ℝ)*r i-c i) from by ring]
    growth [small r hr i, err r hr i, f1,f2,hq,hf0,hb]


theorem exists_good (S : Set (ι → ℝ)) (Q : ℕ) (D : ℝ)
    (hq : (2:ℝ) ≤ Q)
    (hd : (Q:ℝ) ^ (16 * Fintype.card ι + 16) ≤ D)
    (small : ∀ r ∈ S, ∀ i, |r i| ≤ Q)
    (near : ∀ r ∈ S, ∀ r' ∈ S, ∀ i, |r i-r' i| ≤ 1/D) :
    ∃ b f c, Good S Q D b f c := by
  have : 0 < Q := by exact_mod_cast (show (0:ℝ) < Q from by linarith)
  obtain ⟨p,hp,hnear⟩ : ∃ p : ι → ℝ, (∀ i, |p i| ≤ Q) ∧ ∀ r∈S, ∀ i, |r i-p i| ≤ 1/D := by
    by_cases e : S.Nonempty
    · obtain ⟨p,hp⟩ := e
      exact ⟨p,small p hp, fun r hr => near r hr p hp⟩
    · exact ⟨fun _ => 0,by simp,fun r hr => (e ⟨r,hr⟩).elim⟩
  obtain ⟨b,c,h,h',err⟩ := simultaneous p (Q^16) (by positivity)
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast h
  have hb' : (b:ℝ) * (Q:ℝ)^16 ≤ D := by
    refine le_trans ?_ hd
    rw [pow_add,pow_mul]
    gcongr
    exact_mod_cast h'
  have Dpos : 0 < D := lt_of_lt_of_le (by positivity) hd
  let f := ⌊D / b⌋
  refine ⟨b,f,c,final_estimates _ _ _ _ _ _ hq ?_ hb ?_ ?_ ?_ small ?_⟩
  · growth [Dpos,hb]
  · intro i
    growth [hp i, hb, hq, err i]
  · growth [Dpos,hb]
  · have hb0 : (0:ℝ) < b := by linarith
    rw [show (f:ℝ)*b/D - 1 = (f - D/b) * b / D from by field_simp]
    growth [hb,hb',hq,Dpos]
  · intro r hr i
    rw [show (b:ℝ)*r i-c i = b*(r i-p i)+(b*p i-c i) from by ring]
    growth [hb,hb',hq,Dpos,hnear r hr i,err i]

end Weight
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
