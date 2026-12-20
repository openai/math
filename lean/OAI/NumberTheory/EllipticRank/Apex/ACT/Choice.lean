module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Grid

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

namespace Grid

/-- Knot counts with right-label/left-label ratio at most about `1+t`. -/
lemma sizes {q P t : ℝ} (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hP : 1/q ≤ P) (ht : 0 < t) (ht' : t ≤ P) :
    ∃ U V H : ℕ, P ≤ V ∧ (1+t)*V ≤ U ∧ (0:ℝ) < H ∧
      H * (V : ℝ) ≤ P^8 ∧
      (1 - 3*q) * ((H+(U:ℝ))*U) ≤ (1+t) * (H*(V:ℝ)) := by
  let V := ⌈P⌉₊
  let U := ⌈(1+t)*V⌉₊
  have hv : P ≤ V ∧ (V:ℝ) ≤ P+1 := ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by cash)).le⟩
  have hu : (1+t)*V ≤ U ∧ (U:ℝ) ≤ (1+t)*V + 1 := ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le⟩
  refine ⟨U,V,U*V,hv.1,hu.1,?_,?_,?_⟩
  · cash
  · have p : 1 ≤ P := by cash
    rw [Nat.cast_mul]
    rw [show P^8 = P^4*P^2*P^2 by ring]
    have vv : V ≤ P^2 := by cash
    have uu : U ≤ P^4 := by
      rw [show P^4 = (P^2)^2 by ring]
      cash
    gcongr
  · have u : (1-q)*U ≤ (1+t)*V := by cash
    have w : (1-q)*(U*V+(U:ℝ)) ≤ U*V := by cash
    rw [Nat.cast_mul,mul_left_comm (1+t)]
    have q1 : 0 ≤ 1-q := by cash
    refine le_trans ?_ (mul_le_mul w u (by positivity) (by positivity))
    rw [mul_mul_mul_comm (1-q)]
    exact mul_le_mul_of_nonneg_right (by cash) (by positivity)

open Filter Topology

lemma trim {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - q ≤ r^n := by
  refine Eventually.exists (f := 𝓝[<] 1) ?_
  have e : ∀ᶠ r in 𝓝 (1:ℝ), 1-q < r^n :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp [hq])
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,eventually_nhdsWithin_of_eventually_nhds e]
    with r hr w using ⟨hr.1,hr.2,w.le⟩

omit [Fintype ι] in
lemma assign {m n k : ℕ} {T : Type} [Finite T]
    (h : (m * (n:ℝ))^s.axes.card * k ≤ Nat.card T) :
    Nonempty (Square s m n × Fin k ↪ T) := by
  let := Fintype.ofFinite T
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_prod,Nat.card_fin,card_square]
  exact_mod_cast h

/-- The block hypotheses pay for disjoint labeled batches, including
the `(1+t)^d` factor for row supply. -/
lemma exists_good (g : s.Valid) (e : B.Valid s 1) :
    ∃ L : Grid s B, L.Good := by
  obtain ⟨U,V,H,v,u,h,d,p⟩ :=
    sizes g.q_pos g.q_le g.P_ge e.t_pos e.t_le
  have v' := g.P_pos.trans_le v
  have u' : (0:ℝ) < U := lt_of_lt_of_le (by have := e.t_pos; positivity) u
  let D := (H * (V:ℝ))^s.axes.card
  let F := ((H + (U:ℝ))*U)^s.axes.card
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have hb : 0 ≤ B.load := by
    have := e.Rx_pos
    have := e.Ry_pos
    have := e.t_pos
    unfold Block.load
    positivity
  have p1 : 1 ≤ s.P := le_trans (by norm_num) g.P_big
  have dx : D ≤ s.P^100 := by
    refine (pow_le_pow_left₀ (by positivity) d _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ p1 (by have := g.axes_card; omega)
  have hx := columns g.q_pos p1 g.P_ge dx (by positivity) e.cols
  have fr := fraction g.q_pos g.q_le (by positivity) g.axes_card p
  obtain ⟨l,m,vx,vy,earn,sz,rr⟩ :=
    round g.q_pos g.q_le hD hF (by positivity) (by positivity) hb hx
      fun n => rows hD hF (by positivity) hb fr (e.rows (Nat.card_pos_iff.mp n).1)
  obtain ⟨r,r0,r1,rt⟩ := trim g.q_pos (dim ι)
  obtain ⟨col⟩ := assign vx
  unfold F at vy
  rw [← Nat.cast_add] at vy
  obtain ⟨row⟩ := assign vy
  exact ⟨⟨U,V,H,l,m,r,col,row⟩,g,e,v,u,r0,r1,rt,earn,sz,rr⟩

end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
