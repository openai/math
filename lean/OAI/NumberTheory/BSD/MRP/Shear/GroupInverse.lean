module
public import OAI.NumberTheory.BSD.MRP.Shear.Gauge
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Cheap group inverses

The key upper triangular estimate in the proof of inner inversion. We
iterate a binary construction instead of writing the Toeplitz matrix of
powers explicitly. At each step we seek to control some `x` in gauge, while
we can already control `x*t` for a cheap shift `t`. We pass to `t^2` and a block
matrix with `x` on both diagonals, `x*t` below, `x/t` above. This halves relative
rank. After n steps apply low-rank control. On the way back erase the lower
entry at low cost and extract the diagonal by contraction.

Apply this to cheaply control an inverse on the range when an endomorphism
maps its range isomorphically to itself.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP.Toll
open ShaFiniteness

section Algebra

variable {R : Type*} [Ring R]

private structure Ready (x t s : R) : Prop where
  commute : Commute t s
  commutex : Commute t x
  inverse : x*s*t = x

private def block (b : BitPair R) (x t s : R) :=
  x + b.e*(x*s) + b.f*(x*t)

variable {x t s : R} {b : BitPair R}

private theorem Ready.map (h : Ready x t s) {S : Type*} [Ring S] (f : R →+* S) :
    Ready (f x) (f t) (f s) :=
  ⟨h.commute.map f, h.commutex.map f, by rw [← map_mul, ← map_mul, h.inverse]⟩

private theorem Ready.oneMore (h : Ready x t s) (ht : b.Central t) :
    Ready (block b x t s) (t*t) (s*s) := by
  have hc := h.commute.mul_right h.commute
  have hx : Commute t (block b x t s) :=
    (h.commutex.add_right (ht.e.mul_right (h.commutex.mul_right h.commute))).add_right
      (ht.f.mul_right (h.commutex.mul_right (Commute.refl t)))
  refine ⟨hc.mul_left hc, hx.mul_left hx, ?_⟩
  have hp {y : R} (hy : y*s*t=y) : y*s*s*t = y*s := by
    rw [mul_assoc (y*s), h.commute.symm.eq, ← mul_assoc, hy]
  have hi : block b x t s * s * t = block b x t s := by
    have h' : x*t*s*t = x*t := by rw [mul_assoc x, h.commute.eq, ← mul_assoc, h.inverse]
    unfold block
    simp only [add_mul]
    rw [mul_assoc b.e, mul_assoc b.f, mul_assoc b.e, mul_assoc b.f,
        h.inverse, hp h.inverse, h']
  rw [← mul_assoc, ← mul_assoc, hp hi, hi]

private theorem Ready.expand (h : Ready x t s) (b : BitPair R) :
    block b x t s * (t*t) =
      (x*t)*t + b.e*(x*t) + b.f*((x*t)*(t*t)) := by
  unfold block
  rw [add_mul, add_mul, mul_assoc b.f, mul_assoc b.e, ← mul_assoc,
      ← mul_assoc (x*s), h.inverse]

private theorem Ready.factor (h : Ready x t s)
    (hx : b.Central x) (ht : b.Central t) :
    block b x t s = ((1 + b.f*t) * (b.p*x)) * (1 + b.e*s) := by
  have hv : t * (x*s) = x := by
    rw [h.commutex.left_comm, h.commute.eq, ← mul_assoc, h.inverse]
  unfold block
  simp [add_mul, mul_add, mul_assoc, hx.push, ht.push, hv]
  rw [h.commutex.eq]
  calc
    _ = (b.p*x + b.q*x) + b.e*(x*s) + b.f*(x*t) := by rw [b.p_add_q_mul]
    _ = _ := by abel

end Algebra

section
open DoublingRules

variable {C : Stage} [C.Tensor] {ι : Type} {B : Bank C ι}

private theorem half_rank {x : B.End} {b : BitPair B.End} (hx : b.Central x) {r : ℝ}
    (hr : x.RankLE r) : (b.p*x).RankLE (r/2) := by
  intro i j
  have h := BitPair.half_range _ (hx.map (B.eval i j))
  rw [BitPair.map_p, ← map_mul, Bank.eval_apply, Bank.eval_apply] at h
  cash only [h, hr i j]

variable [C.TensorVol] [C.Strict] [C.TensorFlat] [DoublingRules] (T : Toll C ι)

private theorem block_dynamics {x t s : B.double.End} (h : Ready x t s) :
    T.gauge (t*t) + T.gauge (block B.digit x t s * (t*t))
      ≤ 5000 * (T.gauge t + T.gauge (x*t)) := by
  rw [h.expand]
  cash only [
    T.gauge_nonneg t, T.gauge_nonneg (x*t),
    T.gauge_mul t t, T.gauge_mul (x*t) t, T.gauge_mul (x*t) (t*t),
    T.gauge_e_mul (x*t), T.gauge_f_mul ((x*t)*(t*t)),
    T.gauge_add ((x*t)*t) (B.digit.e*(x*t)),
    T.gauge_add ((x*t)*t + B.digit.e*(x*t)) (B.digit.f*((x*t)*(t*t)))]

private theorem block_back {x t s : B.double.End}
    (hx : B.digit.Central x) (hs : B.digit.Central s) :
    T.gauge x ≤ T.gauge (block B.digit x t s) + 2 * T.gauge (x*t) := by
  have h : T.gauge x ≤ T.gauge (x + B.digit.e*(x*s)) := by
    apply T.gauge_ut B.digitL.pp <;> rw [Bank.inL_p]
    · exact hx.p
    · simp [add_mul, mul_assoc, hx.push, hs.push]
    · simp [mul_add]
  rw [show x + B.digit.e*(x*s) =
    block B.digit x t s - B.digit.f*(x*t) from (add_sub_cancel_right ..).symm] at h
  cash only [h, T.gauge_sub (block B.digit x t s) (B.digit.f*(x*t)), T.gauge_f_mul (x*t)]

private theorem ready_estimate (n : ℕ) {x t s : B.End}
    (h : Ready x t s) {r : ℝ} (hr : 0 ≤ r) (hx : x.RankLE r) :
    T.gauge x ≤ 4 * √(r/2^n) + 5002^n * (T.gauge t + T.gauge (x*t)) := by
  induction n generalizing B r with
  | zero =>
    simp only [pow_zero, div_one, one_mul]
    cash only [T.gauge_rank hr hx, T.gauge_nonneg t, T.gauge_nonneg (x*t)]
  | succ n ih =>
    let x' := B.boost.push x
    let t' := B.boost.push t
    let s' := B.boost.push s
    have h' : Ready x' t' s' := h.map B.boost.push
    have hr' : (block B.digit x' t' s').RankLE (r/2) := by
      rw [h'.factor (rules.central x) (rules.central t)]
      exact ((half_rank (rules.central x) (rules.rankLE hx)).mul_left _).mul_right _
    rw [← T.gauge_push B.boost x, ← T.gauge_push B.boost t, ← T.gauge_push B.boost (x*t),
        map_mul, pow_succ' 2, ← div_div, pow_succ]
    refine (T.block_back (t := t') (rules.central x) (rules.central s)).trans ?_
    have h1 := ih (h'.oneMore (rules.central t)) (by positivity) hr'
    have h2 := T.block_dynamics h'
    have hn : (1:ℝ) ≤ 5002^n := one_le_pow₀ (by norm_num)
    cash only [h1, h2, hn, T.gauge_nonneg t', T.gauge_nonneg (x'*t')]

theorem gauge_group_inverse (n : ℕ) {x y : B.End} (hc : Commute x y)
    (hx : x*y*x = x) (hy : y*x*y = y) :
    T.gauge y ≤ 4 * √(1/2^n) + 5002^n * 65 * T.gauge x := by
  have h : Ready y (x*x) (y*y) := by
    have h' := hc.mul_left hc
    refine ⟨h'.mul_right h', h', ?_⟩
    have e : y*y*x = y := by rw [mul_assoc, ← hc.eq, ← mul_assoc, hy]
    rw [← mul_assoc, mul_assoc y (y*y), e, e]
  have he := T.ready_estimate n h zero_le_one (.one y)
  rw [hc.symm.left_comm, ← mul_assoc x y, hx] at he
  cash only [he, T.gauge_mul x x, show 0 ≤ (5002:ℝ)^n by positivity]

end

section
open Stage Obj

variable {C : Stage} [C.Strict]

private theorem factor_one {A : C.Obj} (x t : A ⟶ₒ A)
    (h : (x*t*x).rk = x.rk) :
    ∃ y, Commute (t*x) y ∧ x*y*(t*x) = x ∧ y*(t*x)*y = y := by
  let R := x.range.sub
  let a : R ⟶ₒ A := x.range.incl
  let b : A ⟶ₒ R := x.restrict x.range le_rfl
  let c : R ⟶ₒ A := t ∘ₒ a
  let f : R ⟶ₒ R := b ∘ₒ c
  have hf : f.rk = R.vol := by
    apply le_antisymm f.rk_le_src
    calc
      _ = x.rk := x.range.vol_sub
      _ = (x*t*x).rk := h.symm
      _ ≤ (f ∘ₒ b).rk := a.rk_comp_le_right (f ∘ₒ b)
      _ ≤ _ := f.rk_comp_le_left b
  let e : R ≅ₒ R := ⟨f, Hom.rk_eq_src.mp hf, Hom.rk_eq_tgt.mp hf⟩
  let g := e.symm.hom
  have hfg (r) : f (g r) = r := e.apply_symm_apply _
  have hgf (r) : g (f r) = r := e.symm_apply_apply _
  refine ⟨c ∘ₒ g ∘ₒ g ∘ₒ b, Hom.ext fun v => ?_, Hom.ext fun v => ?_, Hom.ext fun v => ?_⟩
  · change c (f (g (g (b v)))) = c (g (g (f (b v))))
    rw [hfg, hgf]
  · change a (f (g (g (f (b v))))) = a (b v)
    rw [hfg, hgf]
  · change c (g (g (f (f (g (g (b v))))))) = c (g (g (b v)))
    rw [hfg, hfg]

section
variable [C.Tensor] {ι : Type} {B : Bank C ι}

private theorem factor_many (x t : B.End)
    (h : ∀ i j, (x i j * t i j * x i j).rk = (x i j).rk) :
    ∃ y, Commute (t*x) y ∧ x*y*(t*x) = x ∧ y*(t*x)*y = y := by
  choose y h₁ h₂ h₃ using fun i j => factor_one _ _ (h i j)
  exact ⟨y,
    funext fun i => funext fun j => h₁ i j,
    funext fun i => funext fun j => h₂ i j,
    funext fun i => funext fun j => h₃ i j⟩

end

end

/-- Uniform passage from a cheap full-rank separator `t` for `x`
to a cheap inner inverse of `x`. The separator condition is full
relative rank from range to cokernel of kernel. -/
theorem inner_of_separator [DoublingRules] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict] [C.TensorFlat]
        {ι : Type} {B : Bank C ι} (T : Toll C ι) (x t : B.End),
        (∀ i j, (x i j * t i j * x i j).rk = (x i j).rk) →
        T.gauge x ≤ δ → T.gauge t ≤ δ →
        ∃ w, x*w*x = x ∧ T.gauge w ≤ ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/(ε/256)^2) (by norm_num : (1:ℝ) < 2)
  have hn' : √(1/(2:ℝ)^n) ≤ ε/256 := by
    apply (Real.sqrt_le_sqrt _).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    cash
  have hK : (1:ℝ) ≤ 5002^n := one_le_pow₀ (by norm_num)
  refine ⟨ε / (500000 * 5002^n), by positivity, ?_⟩
  intro C _ _ _ _ ι B T x t h hx ht
  obtain ⟨y, hc, hxy, hy⟩ := factor_many x t h
  have hty : (t*x)*y*(t*x) = t*x := by rw [mul_assoc t x, mul_assoc, hxy]
  refine ⟨y*t, by rw [← mul_assoc, mul_assoc (x*y), hxy], ?_⟩
  cash only [hn', hK, hε, hx, ht, T.gauge_mul t x,
    T.gauge_group_inverse n hc hty hy, T.gauge_mul y t]

end OAI.NumberTheory.BSD.MRP.Toll
