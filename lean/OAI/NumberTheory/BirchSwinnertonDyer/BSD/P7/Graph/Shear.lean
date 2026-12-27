module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Edges


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

variable {p : Plan} {c C : ℝ} {n : ℕ}

structure Jet (p : Plan) (C : ℝ) where
  A : Matrix (Fin p.u) (Fin p.u) (Arch p.E)
  D : Matrix (Fin p.u) (Fin p.u) (Arch p.E)
  inv : D * A = 1
  norm_A : ∀ i j, ‖A i j‖ ≤ C
  norm_D : ∀ i j, ‖D i j‖ ≤ C

local notation "ofR" => algebraMap ℝ (Arch p.E)

def Jet.eval (m : Jet p C) (t : ℝ) :=
  m.A.mulVec (fun i => ofR (t ^ i.val))

lemma Jet.eval_le (m : Jet p C) {t : ℝ} (ht : |t| ≤ 1) (i) :
    ‖m.eval t i‖ ≤ p.u * C := by
  rw [show (p.u : ℝ) * C = ∑ _ : Fin p.u, C by simp]
  unfold eval Matrix.mulVec dotProduct
  refine norm_sum_le_of_le _ fun j _ =>
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (m.norm_A i j))
  rw [norm_algebraMap', norm_pow]
  exact pow_le_one₀ (abs_nonneg t) ht

variable {pal : Palette p n c} (P : Layout pal C)
variable (m : Jet p C)

/-- Source data for both graphs. -/
def source (hb : p.u * C ≤ p.B n) : Source p n P.Y where
  col y := pal.col (P.s.cell y).g
  pick y := pal.pick (P.s.cell y).g
  pick_dot _ := pal.pick_dot _
  wt y := m.eval (P.coord y)
  wt_le y i := (m.eval_le (P.coord_le y) i).trans hb

section Affine

variable {k : ℕ} {R : Type} [CommRing R]

/-- Matrix substituting an affine function on the vector of powers. -/
def affine (k : ℕ) (a b : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => a^j.val * b^(i.val-j.val) * i.val.choose j.val

lemma affine_eval (a b x : R) (i : Fin k) :
    affine k a b i ⬝ᵥ (fun j => x ^ j.val) = (a*x+b) ^ i.val := by
  rw [add_pow]
  calc
    _ = ∑ j : Fin k, (a*x)^j.val * b^(i.val-j.val) * i.val.choose j.val := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [affine, Matrix.of_apply, mul_pow]
      ring
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (a*x)^j * b^(i.val-j) * i.val.choose j)]
      symm
      refine Finset.sum_subset (Finset.range_mono i.isLt) fun j _ hj => ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero]

end Affine

namespace Jet

def shear (a b : ℝ) := (affine p.u a b).map ofR * m.D

lemma shear_eval (a b t : ℝ) (i) :
    m.shear a b i ⬝ᵥ m.eval t = ofR ((a*t+b)^i.val) := by
  change (m.shear a b).mulVec (m.eval t) i = _
  rw [shear, eval, Matrix.mulVec_mulVec, mul_assoc, m.inv, mul_one, ← affine_eval]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

lemma shear_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j) :
    ‖m.shear a b i j‖ ≤ (a+b)^i.val * C := by
  have he := affine_eval a b 1 i
  simp only [dotProduct, one_pow, mul_one] at he
  rw [shear, Matrix.mul_apply, ← he, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun t _ => (norm_mul_le ..).trans ?_
  have ht : 0 ≤ affine p.u a b i t := by rw [affine, Matrix.of_apply]; positivity
  rw [Matrix.map_apply, norm_algebraMap', Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (m.norm_D t j) ht

end Jet

private lemma pow_err {x y B d : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hd : |x-y| ≤ d) (i : ℕ) : |x^i - y^i| ≤ d*(B+1)^i := by
  have hB := (abs_nonneg _).trans hx
  have hd' := (abs_nonneg _).trans hd
  induction i with
  | zero => simpa
  | succ i ih =>
    have hy' : |y^i| ≤ (B+1)^i := by
      rw [abs_pow]; gcongr; linarith only [hy]
    calc
      _ = |(x^i-y^i)*x + (x-y)*y^i| := by congr 1; ring
      _ ≤ d*(B+1)^i*B + d*(B+1)^i := by
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
      _ = _ := by ring

/-- Numerical gains available on the near graph. -/
structure Gains (p : Plan) (n : ℕ) (C : ℝ) : Prop where
  fact : C ≤ p.B n
  slope : C*p.B n^10 + 1 ≤ p.B n^11
  err : C*p.X n * (1/p.X n^6 + 1/p.X n^6) * (p.B n^11+1+1)^p.u *
    (p.slack * p.X n) ≤ 1
  size : ∀ j, C * (C * nearL p n)^(p.α j) * (p.slack * p.X n ^ (-p.κ j)) ≤ 1

private lemma size_eventually (p : Plan) (hc : 0 < C) (j) :
    ∀ᶠ n in atTop, C * (C * nearL p n)^(p.α j) * (p.slack * p.X n ^ (-p.κ j)) ≤ 1 := by
  obtain ⟨d,hd,h⟩ := p.R_bound
  have hs := zero_lt_one.trans_le p.slack_ge
  have h' : ∀ᶠ n in atTop, C * (C * (d*p.X n ^ p.a * p.B n^10))^(p.α j) *
      (p.slack * p.X n ^ (-p.κ j)) ≤ 1 := by
    unfold Plan.κ
    monomial_speed p.scale [p.θ_pos]
  filter_upwards [h'] with n hn
  have := p.R_pos n
  have := p.B_pos n
  have := p.X_pos n
  have := p.α_nonneg j
  refine le_trans ?_ hn
  unfold nearL
  gcongr
  exact h n

lemma Gains.eventually (p : Plan) (hc : 0 < C) : ∀ᶠ n in atTop, Gains p n C := by
  have h : ∀ᶠ n in atTop, C*p.B n^10 + 1 ≤ p.B n^11 := by
    monomial_speed p.scale []
  have h' : ∀ᶠ n in atTop, C*p.X n * (1/p.X n^6 + 1/p.X n^6) * (p.B n^11+1+1)^p.u *
      (p.slack * p.X n) ≤ 1 := by
    have := zero_lt_one.trans_le p.slack_ge
    monomial_speed p.scale []
  filter_upwards [p.B_tendsto.eventually (eventually_ge_atTop C), h, h',
    eventually_all.mpr (size_eventually p hc)] with n hn h₁ h₂ h₃
  exact ⟨hn,h₁,h₂,h₃⟩

/-- Bound on an embedded Frobenius value. -/
lemma embed_val {q : Nat.Primes} (j) {T : ℝ} (hq : size q ≤ T) (hc : c ≤ C) (hC : 0 ≤ C) :
    ‖embed (pal.val q) j‖ ≤ C * T ^ p.α j := by
  rw [embed_norm]
  exact (pal.bound q j).trans (mul_le_mul hc
    (rpow_le_rpow (size_pos q).le hq (p.α_nonneg j))
    (rpow_nonneg (size_pos q).le _) hC)

namespace Layout

def tag (y : Fin p.N × P.Y) := (y.1, (P.src y).choose)

lemma tag_color (y) : pal.src.color (P.tag y).1 (P.tag y).2 = (P.s.cell y).g :=
  (P.src y).choose_spec

def spread : Spread (p:=p) (n:=n) (fun y => pal.col (P.s.cell y).g) where
  aug y := pal.spread.aug (P.tag y)
  D := pal.spread.D
  D_surj := pal.spread.D_surj
  k y := pal.spread.k (P.tag y)
  D_aug y := by
    rw [← P.tag_color y]
    exact pal.spread.D_aug _
  parity y := pal.spread.parity (P.tag y)

def point (z : P.Zn) := exp (P.nside.cell (0,z)).mid

def shear (z) := m.shear (P.point z / p.R n) (Int.fract (P.point z))

def invχ (g : pal.F.G) := p.red (p.b_le_M n) ((pal.chi g)⁻¹ : (p.W (p.M n))ˣ)

def changeBasis (z : P.Zn) :=
  let u := invχ (pal:=pal) (P.nside.cell (0,z)).g
  (affine p.u u (u * ⌊P.point z⌋)).mulVecLin

def shifted (z : P.Zn) (q : Nat.Primes) (i : Fin p.u) : 𝓞 p.E :=
  (q.val - ⌊P.point z⌋)^i.val

lemma changeBasis_apply {y z q}
    (he : P.gn.Edge pal.bad y (0,z) q) :
    P.changeBasis z (p.wd _ ∘ P.shifted z q) = P.spread.aug y := by
  funext i
  change _ = pal.spread.aug (P.tag y) i
  rw [pal.aug, P.tag_color]
  dsimp only [changeBasis, Function.comp_def, shifted]
  simp only [map_pow, map_sub, map_natCast, map_intCast]
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, affine_eval, ← mul_add, sub_add_cancel]
  rw [invχ, ← map_natCast (p.red (p.b_le_M n)), ← map_mul,
    ← chi_eq pal he.1 (he.conj (pal.unram q he.1)), map_mul pal.chi, map_inv,
    ← Units.val_mul, mul_left_comm, inv_mul_cancel, mul_one]

private lemma coeff_nonneg (z) : 0 ≤ P.point z / p.R n :=
  (div_pos (exp_pos _) (p.R_pos n)).le

variable (h : Gains p n C)
include h

private lemma coeff_le (z : P.Zn) :
    P.point z / p.R n + Int.fract (P.point z) ≤ p.B n^11 := by
  have hu : P.point z ≤ C * nearL p n :=
    le_trans (P.gn.snk (0,z) _ (Slot.mid_box _)).2
      (half_le_self (mul_nonneg P.gn.band.c0.le P.gn.band.l0.le))
  refine le_trans (add_le_add ?_ (Int.fract_lt_one _).le) h.slope
  rw [div_le_iff₀ (p.R_pos n), mul_assoc, mul_comm _ (p.R n)]
  exact hu

lemma shear_le (z : P.Zn) (i j : Fin p.u) :
    ‖P.shear m z i j‖ ≤ p.sh n := by
  calc
    _ ≤ _ := m.shear_le (P.coeff_nonneg z) (Int.fract_nonneg _) i j
    _ ≤ (p.B n ^ 11)^i.val * p.B n :=
      mul_le_mul (pow_le_pow_left₀ (add_nonneg (P.coeff_nonneg z) (Int.fract_nonneg _))
        (P.coeff_le h z) _) h.fact P.gn.band.c0.le
        (pow_nonneg (pow_nonneg (p.B_pos n).le _) _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ (p.one_le_B n) (by omega)

lemma shear_error {y z q} (he : P.gn.Edge pal.bad y (0,z) q) (i : Fin p.u) :
    ‖(P.shear m z i ⬝ᵥ m.eval (P.coord y) - embed (P.shifted z q i)) *
      (p.main n).arch‖ ≤ 1 := by
  let x := P.point z / p.R n * P.coord y + Int.fract (P.point z)
  let v := size q - ⌊P.point z⌋
  have heq : x - v = P.point z * exp (-(P.s.cell y).mid) - size q := by
    rw [← P.coord_eq]
    unfold x v Int.fract
    ring
  have hd : |x-v| ≤ C*nearL p n * (1/(p.X n)^6 + 1/(p.X n)^6) := by
    rw [heq]
    exact P.gn.hit_shear he.hit
  have hx : |x| ≤ p.B n^11 := by
    refine (abs_add_le ..).trans (le_trans ?_ (P.coeff_le h z))
    rw [abs_mul, abs_of_nonneg (P.coeff_nonneg z), abs_of_nonneg (Int.fract_nonneg (P.point z))]
    exact add_le_add (mul_le_of_le_one_right (P.coeff_nonneg z) (P.coord_le y)) le_rfl
  have hv : |v| ≤ p.B n^11 + 1 :=
    le_trans (show |v| ≤ |x| + |x-v| by simpa using abs_sub_le 0 x v)
      (add_le_add hx (hd.trans P.gn.band.fine_small.le))
  have hem : embed (P.shifted z q i) = ofR (v^i.val) := by
    unfold shifted v size
    rw [map_pow, map_pow, map_sub, map_sub, map_natCast, map_natCast, map_intCast, map_intCast]
  rw [shear, m.shear_eval, hem, ← map_sub]
  refine (norm_mul_le ..).trans (le_trans ?_ h.err)
  have := p.B_pos n
  have := p.X_pos n
  have := P.gn.band.c0
  rw [norm_algebraMap']
  refine mul_le_mul ((pow_err (hx.trans (le_add_of_nonneg_right zero_le_one)) hv hd i.val).trans ?_)
    (p.main_le n) (norm_nonneg _) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left P.gn.band.upper P.gn.band.c0.le) (by positivity))
    (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) i.isLt.le)
    (by positivity) (by positivity)

lemma near_size (hc : c ≤ C) {y z q} (he : P.gn.Edge pal.bad y z q) :
    ‖embed (pal.val q) * (p.main n).arch / (p.lowGen n).arch‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Pi.div_apply, Pi.mul_apply, mul_div_assoc, norm_mul]
  have := embed_val (pal:=pal) j he.size_le hc P.gn.band.c0.le
  exact (mul_le_mul this (p.main_low n j) (norm_nonneg _) ((norm_nonneg _).trans this)).trans
    (h.size j)

/-- Preparation for the near energy gap. -/
theorem gains (hc : c ≤ C) (hb : p.u * C ≤ p.B n)
    (g : Bip (Fin p.N) (Fin p.r) P.Y P.Zn (p.nearErr n))
    (hf : g.f = P.gn.flow pal.bad) :
    Nonempty (Near (source P m hb) g) := by
  refine ⟨{
    spread := P.spread
    row z := pal.row (P.nside.cell z).g
    parity := ?_
    near := ?_
    A := P.shear m
    bound := P.shear_le m h
    change := P.changeBasis
    shear := ?_
  }⟩
  · intro z i
    obtain ⟨w,he⟩ := P.snk z
    rw [← he]
    exact pal.parity z.1 w i
  · intro y z he
    rw [hf] at he
    obtain ⟨q,hq⟩ := P.gn.edge_of_pos he
    exact ⟨pal.val q, P.near_size h hc hq,
      pal.dot q hq.1 _ _ (hq.conj (pal.unram q hq.1))⟩
  · intro y z he
    rw [hf] at he
    obtain ⟨q,hq⟩ := P.gn.edge_of_pos he
    exact ⟨P.shifted z q, P.changeBasis_apply hq, P.shear_error m h hq⟩

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
