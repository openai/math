module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Sweep

/-!
# Tangency

At price Q and depth r, observe
the rank missed by Q-cone tests of a triangle at a final price T.
Here Q is adjusted with r so that T = Q with bump r.

Sweep bounds the increments of missed rank. Strip bounds the
increments of triangle rank with a slab cap r imposed (strip rank).
Consequently

    missed rank + r * rate(Q) - strip rank

is nonincreasing (its increments bounded above quadratically),
so nonpositive, but also nonnegative by the upper bound on slab
touch. This forces tangency.

A separate vertical integration in a larger range gives the touch
formula once discount is known.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

open Filter Topology

variable {d : ℝ}

private lemma descend (hd : 0 ≤ d) (f : ℝ → ℝ) (C : ℝ)
    (step : ∀ u v, 0 ≤ u → u ≤ v → v ≤ d → f v - f u ≤ (v-u)^2 * C) :
    f d ≤ f 0 := by
  have better (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (uv : u ≤ v) (vd : v ≤ d) :
      f v - f u ≤ (v-u)^2 * C * (1/2)^n := by
    induction n generalizing u v with
    | zero => simpa using step u v hu uv vd
    | succ n ih =>
      have um : u ≤ (u+v)/2 := by linarith
      have mv : (u+v)/2 ≤ v := by linarith
      rw [pow_succ _ n]
      linarith only [ih _ _ hu um (mv.trans vd), ih _ _ (hu.trans um) mv vd]
  have t : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto' (t.const_mul ((d-0)^2*C)) (fun n => better n 0 d le_rfl hd le_rfl)

variable {P : Price} {D : Cell} {s : Side} {m a c : ℝ}

/-- Lipschitz coefficient for the rate as a function of bump. -/
private def speed (s : Side) (D : Cell) (m a c : ℝ) :=
  m * D.integral (fun x => (s.scale x.1)^2 / (Real.exp x.1 * a * c))

private lemma rate_lip (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m)
    (hp : P.Valid D.band) (hd : 0 ≤ d) :
    rate (bump P s d) s D m a c - rate P s D m a c ≤ d * speed s D m a c := by
  have cp := continuous_touchDensity (s := s) (d := 1) hp ha hc
  have cq := continuous_touchDensity (s := s) (d := 1) (bump_valid hp s d) ha hc
  rw [rate,rate, ← mul_sub, speed, mul_left_comm d m,
    ← Cell.integral_sub cq.continuousOn cp.continuousOn, ← D.integral_const_mul d]
  refine mul_le_mul_of_nonneg_left (Cell.integral_mono (cq.sub cp).continuousOn ?_ ?_) hm
  · apply Continuous.continuousOn
    have := s.continuous_scale
    fun_prop (disch := intro; dsimp; positivity)
  · intro x _
    simp only [touchDensity,mul_one]
    rw [← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (q_bump (s := s) (P := P) x hd)
      (s.scale_pos x.1).le]

lemma TangentSmall.depth (small : TangentSmall P s d D a c)
    (ha : 0 < a) (hc : 0 < c) :
    d < s.width a c / 2 := by
  have le := (le_add_of_nonneg_left Price.q_nonneg).trans
    (small (D.lo,D.h) ⟨Band.lo_mem_cc,D.u_le,le_rfl⟩)
  apply (mul_lt_mul_iff_right₀ (s.scale_pos D.lo)).mp
  apply le.trans_lt
  rw [← mul_div_assoc]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  cases s
  · exact cap_lt_vert ha hc _
  · rw [Side.scale,one_mul]
    exact cap_lt_horiz ha hc _

lemma TangentSmall.final_balance (small : TangentSmall P s d D a c) (hd : 0 ≤ d) :
    Balance (bump P s d) D a c :=
  fun x hx => (q_bump x hd).trans (small x hx)

lemma Balance.back (h : Balance (bump P s d) D a c) (hd : 0 ≤ d) :
    Balance P D a c :=
  fun x hx => (max_le_max (surplus_bump x hd) le_rfl).trans (h x hx)

namespace Frame.Steady

variable {Λ L : Type*} [Lattice L] [IsModularLattice L] [SupSet L] [InfSet L]
  [Infinite Λ] {F : Frame Λ L} {B : Box} {r : L → ℝ}
  (h : F.Steady B r m a c) (hD : D.box ≤ B) (hp : P.Valid D.band)
include h hD hp

private lemma missed_strip (g) (hd : 0 ≤ d) (small : TangentSmall P s d D a c) :
    F.miss r (F.cone P) (F.triangle (bump P s d) g) D + d * rate P s D m a c ≤
      F.amount r (F.strip (bump P s d) s g d) D := by
  let T := bump P s d
  let Q u := bump P s (d-u)
  have final u : bump (Q u) s u = T := by
    unfold Q; rw [bump_twice,sub_add_cancel]
  have qval u : (Q u).Valid D.band := bump_valid hp ..
  have bal {u} (hu : 0 ≤ u) : Balance (Q u) D a c :=
    Balance.back (by rw [final]; exact small.final_balance hd) hu
  let value u := F.miss r (F.cone (Q u)) (F.triangle T g) D + u * rate (Q u) s D m a c -
    F.amount r (F.strip T s g u) D
  have start : value 0 ≤ 0 := by
    have le : F.onCell (F.cone T) D ≤ F.onCell (F.triangle T g) D :=
      Grid.onCell_mono (h.cone_le_span hD)
    unfold value
    rw [show Q 0 = T by unfold Q; rw [sub_zero],
      miss, rankGap_of_le r le, zero_mul, add_zero, sub_nonpos]
    exact Grid.amount_nonneg h.grid h.val h.nested_strip hD
  suffices value d ≤ value 0 by
    have e := sub_nonpos.mp (this.trans start)
    rw [show Q d = P by unfold Q; rw [sub_self,bump_zero]] at e
    exact e
  apply descend hd _ (speed s D m a c)
  intro u v hu uv vd
  have hv := hu.trans uv
  have width : v ≤ s.width a c :=
    vd.trans ((small.depth h.a_pos h.c_pos).le.trans
      (half_le_self (h.fan s).pos.le))
  have amount := h.amount_increment hD (qval v) (bal hv) g hu uv width (final v)
  have nonneg := sub_nonneg.mpr uv
  have q : bump (Q v) s (v-u) = Q u := by
    unfold Q; rw [bump_twice, show d-v+(v-u)=d-u by ring]
  have pq : ∀ x, (Q v).surplus x ≤ (Q u).surplus x := fun x => by
    rw [← q]; exact surplus_bump _ nonneg
  have room t (ht : t ∈ D.cc) : s.scale t * v < c/2 :=
    (mul_le_mul_of_nonneg_left vd (s.scale_pos t).le).trans_lt
      ((le_add_of_nonneg_left Price.q_nonneg).trans_lt
        ((small (t,D.h) ⟨ht,D.u_le,le_rfl⟩).trans_lt
          (div_lt_div_of_pos_right (cap_lt_horiz h.a_pos h.c_pos _) (by norm_num))))
  have miss := h.sweep (g := g) hD (qval v) (qval u) (bal hv) (bal hu) pq hv room
  rw [final] at miss
  have lip := rate_lip (s := s) h.a_pos h.c_pos h.mass.nonneg (qval v) nonneg
  rw [q] at lip
  unfold value
  linarith only [miss, amount, mul_le_mul_of_nonneg_left lip nonneg]

omit h hD hp [IsModularLattice L] [SupSet L] [InfSet L] in
private lemma squeeze {lo hi k w x y : L} (v : IsStrictOn lo hi r)
    (mk : k ∈ Icc lo hi) (mw : w ∈ Icc lo hi)
    (mx : x ∈ Icc lo hi) (my : y ∈ Icc lo hi)
    (wx : w ≤ x) (yx : y ≤ x) (total target : ℝ)
    (miss : rankGap r k y + target ≤ total - r x)
    (earn : total - r (k ⊔ w) ≤ target) :
    total - r (k ⊔ w) = target ∧ x ≤ k ⊔ w ∧ k ⊓ w ≤ y := by
  unfold rankGap at miss
  have le := sup_le_sup (le_refl k) wx
  have le' := inf_le_inf (le_refl k) yx
  have a := v.mono (sup_mem_Icc mk mw) (sup_mem_Icc mk mx) le
  have b := v.mono (inf_mem_Icc mk my) (inf_mem_Icc mk mx) le'
  have c := v.val mk mx
  have supEq := v.eq_of_le (sup_mem_Icc mk mw) (sup_mem_Icc mk mx) le
    (by linarith only [b,c,earn,miss])
  have infEq := v.eq_of_le (inf_mem_Icc mk my) (inf_mem_Icc mk mx) le'
    (by linarith only [a,c,earn,miss])
  exact ⟨by linarith only [a,b,c,earn,miss], le_sup_right.trans supEq.ge,
    (inf_le_inf le_rfl wx).trans (infEq.ge.trans inf_le_right)⟩

theorem tangent (g) (hd : 0 ≤ d) (small : TangentSmall P s d D a c) :
    F.TouchRank r m a c D P s g d ∧
    F.onCell (F.strip (bump P s d) s g d) D ≤ F.touch P s g d D ∧
    F.Discount D P s g d := by
  rw [touch_iff]
  exact squeeze h.isRank.toIsStrictOn
    (h.nested_cone.onCell_mem h.grid hD)
    (h.nested_slab.onCell_mem h.grid hD)
    (h.nested_strip.onCell_mem h.grid hD)
    (h.nested_triangle.onCell_mem h.grid hD)
    (Grid.onCell_mono (h.slab_le_strip hD))
    (Grid.onCell_mono (h.triangle_le_strip hD))
    _ _ (h.missed_strip hD hp g hd small)
    (h.upper hD hp ((small.final_balance hd).back hd) g hd
      (small.depth h.a_pos h.c_pos))

theorem touchRank_of_discount (g) (hd : 0 ≤ d) (bal : Balance P D a c)
    (hd' : d < s.width a c / 2)
    (discount : ∀ u ∈ Icc 0 d, F.Discount D P s g u) :
    F.TouchRank r m a c D P s g d := by
  rw [touch_iff]
  refine (h.upper hD hp bal g hd hd').antisymm ?_
  let deficit u := u * rate P s D m a c - F.earn r P s g u D
  have start : deficit 0 ≤ 0 := by
    unfold deficit
    rw [zero_mul, sub_nonpos, earn, sub_nonneg]
    exact h.val.mono (h.touch_mem hD) (h.grid.bound (D.floor_le.trans hD))
      (sup_le Grid.onCell_le Grid.onCell_le)
  apply sub_nonpos.mp
  refine (descend hd deficit (speed s D m a c) ?_).trans start
  intro u v hu uv vd
  have width : v ≤ s.width a c :=
    vd.trans (hd'.le.trans (half_le_self (h.fan s).pos.le))
  let Q := bump P s (u-v)
  have qval : Q.Valid D.band := bump_valid hp ..
  have q : bump Q s (v-u) = P := by
    unfold Q; rw [bump_twice,show u-v+(v-u)=0 by ring,bump_zero]
  have nonneg := sub_nonneg.mpr uv
  have qb : Balance Q D a c := Balance.back (by rw [q]; exact bal) nonneg
  have eq : bump Q s v = bump P s u := by unfold Q; rw [bump_twice,sub_add_cancel]
  have inc := h.earn_increment hD qval qb g hu uv width eq
    (discount u ⟨hu,uv.trans vd⟩)
  have lip := rate_lip (s := s) h.a_pos h.c_pos h.mass.nonneg qval nonneg
  rw [q] at lip
  unfold deficit
  linarith only [inc,mul_le_mul_of_nonneg_left lip nonneg]

end Frame.Steady
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
