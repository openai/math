module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Finite-dimensional chart choices

For the determinant argument of ADS `tglide`: we work with chart
germs (to transform tests) but can **record** a chart as just its
higher coefficients and a length ratio. The actual charts use those
coefficients as polynomial. See `stamp`, `bend`, `map`.

This helps in two ways:

* To test from slightly different placements or after later updates,
  we use the very same higher coefficients (e.g. on a pair of
  opposite pockets!) and vary the linear part only.
* When returning from K to real certificates, we can do without
  arbitrary holomorphic charts in the data we have to read back.

Principal results:

* `Paper.join_stamp`, `light_stamp`: harvest a chart of controlled
  cost by Taylor truncation.
* `Film`: local geometry. After the paper choice we can complete
  a test chart by normalizing the frame (`basis`). We can then
  apply all the tests (at its `record`). `Film.turn`: apply the
  angular probe principle to this setup. `Film.Drift.safe`: for
  the persistence of a good test one can check a value estimate on
  metric changes on a disc.
* `Film.report`: corresponding real record; `ready_of_paper`
  gets back to test chart families.

See also `Det.Match` about matching jets between chart germs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false

@[expose] public section
noncomputable section
section

open ZoomCalc Glide Matrix Ultra

abbrev PaperCoeff (R : Type) (n : ℕ) :=
  (k : Fin n) → (Fin (k.val + 2) → Fin 4) → Fin 4 → R

structure Paper (R : Type) (n : ℕ) where
  ratio : R
  coeff : PaperCoeff R n

namespace Paper

variable {n : ℕ}

section
variable {R : Type} [Field R]

def blank : Paper R n := ⟨1, 0⟩

def base (y : Fin 4 → R) : Fin 4 → R :=
  ![0, 0, y 2, y 3]

def bend (p : Paper R n) (y : Fin 4 → R) : Fin 4 → R :=
  ∑ k, ∑ w, (∏ j, base y (w j)) • p.coeff k w

def map (p : Paper R n) (u : Fin 4 → R) (M : Matrix (Fin 4) (Fin 4) R)
    (y : Fin 4 → R) : Fin 4 → R :=
  u + M *ᵥ y + p.bend y

lemma base_zero : base (0 : Fin 4 → R) = 0 := by
  ext i; fin_cases i <;> rfl

lemma bend_zero (p : Paper R n) : p.bend 0 = 0 := by
  simp [bend, base_zero]

lemma map_zero (p : Paper R n) (u) (M) : p.map u M 0 = u := by
  simp [map, bend_zero]

end

variable [Zoom] {w : ℝ}

def Link (p : Paper K n) (r : Hy (Paper ℝ n)) : Prop :=
  Reads p.ratio r.ratio ∧ Reads p.coeff r.coeff

def Light (p : Paper K n) (w : ℝ) : Prop :=
  |p.ratio - 1| ≤ 1/10^7 ∧ Price (-w) p.coeff

variable {p : Paper K n}

lemma Light.mono {v : ℝ} (h : Light p w) (wv : w ≤ v) : Light p v :=
  ⟨h.1, h.2.mono (neg_le_neg wv)⟩

lemma light_blank : Light (n := n) blank w :=
  ⟨show |1 - (1 : K)| ≤ _ by norm_num, Price.zero⟩

lemma price_base {y : KV 4} (hy : Price w y) : Price w (base y) := by
  intro i
  fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact hy 2
  · exact hy 3

lemma disc_base {y : KV 4} (hy : y ∈ disc w 0) : base y ∈ disc w 0 := by
  rw [mem_disc, sub_zero] at *
  obtain ⟨_, h, h'⟩ := hy
  exact ⟨_, h, price_base h'⟩

lemma price_bend (hp : Price w p.coeff) {s : ℝ} (hs : 0 ≤ s)
    {y} (hy : Price s y) :
    Price (w + 2*s) (p.bend y) := by
  refine Price.sum fun k _ => Price.sum fun i _ =>
    ((Price.prod (fun j _ => price_base hy (i j))).smul ((hp k) i)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_ofNat]
  linear_combination (mul_nonneg (Nat.cast_nonneg (α := ℝ) k.val) hs)

lemma Light.disc (hp : Light p w) {s : ℝ} (hs : 0 ≤ s) (ws : w ≤ s)
    (u) {M : KMat 4 4} (hm : Price 0 M) {y} (hy : y ∈ disc s 0) :
    p.map u M y ∈ disc s u := by
  rw [mem_disc, sub_zero] at hy
  obtain ⟨t, h, h'⟩ := hy
  rw [map, mem_disc, add_assoc, add_sub_cancel_left]
  exact ⟨t, h, by zprice [hm, h', price_bend hp.2 (hs.trans h.le) h', ws, h]⟩

lemma hol_bend {s} : Hol p.bend s := by
  intro z hz _
  have h (i) : Arc (fun t => base (z t) i) := by
    fin_cases i
    · exact .const _
    · exact .const _
    · exact hz.apply 2
    · exact hz.apply 3
  exact .sum fun k _ => .sum fun i _ =>
    .smul (.prod_finset fun j _ => h (i j)) (.const _)

lemma hol_map (u M) {s} : Hol (p.map u M) s :=
  ((Hol.const u).add ((Hol.const M).mulVecZ Hol.id)).add hol_bend

open scoped Matrix.Norms.Elementwise in
lemma Link.draws {r : Hy (Paper ℝ n)} (h : Link p r)
    {u : KV 4} {ur : Hy (Fin 4 → ℝ)} (hu : Reads u ur)
    {M : KMat 4 4} {mr : Hy (Matrix (Fin 4) (Fin 4) ℝ)} (hm : Reads M mr)
    (x) : DrawsAt (p.map u M) (r.map ur mr) x := by
  have b (i) : DrawsAt (fun y => base y i) (fun y => base y i) x := by
    fin_cases i
    · exact .zero
    · exact .zero
    · exact DrawsAt.id.apply 2
    · exact DrawsAt.id.apply 3
  have bend : DrawsAt p.bend r.bend x :=
    .sum fun k _ => .sum fun i _ =>
      .smul (.prod fun j _ => b (i j)) (.const ((h.2.apply k).apply i))
  exact ((DrawsAt.const hu).add ((DrawsAt.const hm).mulVec DrawsAt.id)).add bend

lemma jac_map (p : Paper K n) (u M) : Glide.jac (p.map u M) 0 = M := by
  ext i j
  let v : KV 4 := Pi.single j 1
  have hv : Price 0 v := by
    intro i
    rw [show v i = _ from Pi.single_apply _ _ _]
    split <;> zprice []
  have bend : HasDifZ p.bend 0 v 0 := by
    obtain ⟨w, hw⟩ := exists_price p.coeff
    intro q
    refine ⟨max 0 (q-w), fun t ht hn => ?_⟩
    rw [sub_zero, bend_zero, sub_zero, zero_add]
    obtain ⟨s, hs⟩ := exists_exact hn
    obtain ⟨s0, sq⟩ := max_le_iff.mp (hs.price_iff.mp ht)
    zprice [hs, sq, price_bend (y := t • v) hw s0 (by zprice [hs, hv])]
  have diff : HasDifZ (p.map u M) 0 v (M *ᵥ v) :=
    (((HasDifZ.const u).add ((HasDifZ.const M).mulVecZ HasDifZ.id)).add bend).congr_value
      (by simp)
  exact (diff.apply i).difZ.trans (by simp [v])

lemma slide_map (u) (M : KMat 4 4) (hz : ∀ i, i ≠ 1 → M i 1 = 0)
    (hx : M 2 0 = 0) (hy : M 3 0 = 0) (t z : K) (y) :
    p.map u M (slide t z y) =
      slide (t*M 0 0) (t*M 1 0 + z*M 1 1) (p.map u M y) := by
  have eq : p.bend (slide t z y) = p.bend y := by
    have b : base (slide t z y) = base y := by
      simp [base, slide]
    rw [bend, b, bend]
  have e : M *ᵥ ![t,z,0,0] = ![t*M 0 0,t*M 1 0 + z*M 1 1,0,0] := by
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> simp [hz, hx, hy, mul_comm t, mul_comm z]
  rw [map, eq, slide, mulVec_add, e, slide, map]
  exact (congrArg (· + _) (add_assoc ..).symm).trans (add_right_comm ..)

/-! ## Preserving higher jets -/

private def e (i : Fin 4) : KV 4 := Pi.single i 1

def stamp (n : ℕ) (r : K) (f : KV 4 → KV 4) : Paper K n :=
  ⟨r, fun k i =>
    ((k.val + 2).factorial : K)⁻¹ • iterZ (k.val + 2) f 0 (fun j => Pi.single (i j) 1)⟩

private lemma e_sum (y : KV 4) : ∑ i, y i • e i = y := by
  ext j; simp [e, Pi.single_apply]

variable [ArcTheory] {f : KV 4 → KV 4}

lemma difZ_jac {x : KV 4} (h : HolAt f x) (y) :
    difZ f x y = Glide.jac f x *ᵥ y := by
  conv_lhs => rw [← e_sum y, h.difZ_dir_sum]
  ext i; simp only [Finset.sum_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [h.difZ_dir_smul]
  change y j * (difZ f x (e j)) i = difZ (fun z => f z i) x (e j) * y j
  rw [((h.hasDifZ (e j)).apply i).difZ, mul_comm]

private lemma expand (h : HolAt f 0) (y) :
    iterZ n f 0 (fun _ => y) =
      ∑ w : Fin n → Fin 4, (∏ j, y (w j)) • iterZ n f 0 (fun j => e (w j)) := by
  let L := h.iterZMultilinear n
  change L _ = ∑ w : Fin n → Fin 4, _ • L _
  simp_rw [← L.map_smul_univ, ← L.map_sum (fun _ i => y i • e i), e_sum]

private lemma taylor (h : HolAt f 0) (y r) :
    ∑ k ∈ Finset.range (n+2), (k.factorial : K)⁻¹ • iterZ k f 0 (fun _ => base y) =
    f 0 + Glide.jac f 0 *ᵥ base y + (stamp n r f).bend y := by
  rw [Nat.add_comm, Finset.sum_range_add]
  refine congrArg₂ _ ?_ ?_
  · simp [Finset.sum_range_succ, iterZ_one, difZ_jac h]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.add_comm, expand h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma light_stamp (h : Hol f (disc w 0)) (hw : 0 ≤ w)
    {q : ℝ} (cost : ∀ y ∈ disc w 0, Price q (f y))
    {r : K} (hr : |r - 1| ≤ 1/10^7) :
    Light (stamp n r f) (((n : ℝ)+1)*w-q) := by
  refine ⟨hr, fun k i => ?_⟩
  have he : Price 0 (fun j => e (i j)) := by
    intro j a; dsimp only [e]; rw [Pi.single_apply]; split <;> zprice []
  have fac : Price 0 (((k.val+2).factorial : K)⁻¹) := by zprice []
  refine (fac.smul (h.price_iterZ_disc' cost (by zprice []) _ he)).mono ?_
  have hk : (k.val + 2 : ℕ) ≤ n+1 := Nat.succ_le_succ k.isLt
  have hk' : ((k.val+2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
  linear_combination mul_le_mul_of_nonneg_right hk' hw

/-- Matching the Taylor polynomial: `split` says higher terms
don't have fiber dependence (as appropriate to stationary charts
respecting the two Killing vectors). -/
lemma join_stamp [Cal.ZoomTheory] (h : Hol f (disc w 0))
    {q : ℝ} (cost : ∀ y ∈ disc w 0, Price q (f y))
    (split : ∀ y ∈ disc w 0, f y = f (base y) + Glide.jac f 0 *ᵥ (y - base y))
    (r : K) (i) :
    JoinAt (n+1) 0 (fun y => f y i)
      (fun y => (stamp n r f).map (f 0) (Glide.jac f 0) y i) := by
  refine .of_close (p := q - (n+2 : ℕ) * w) (h.apply i) ((hol_map ..).apply i) ?_
  intro s hs y hy
  have d := disc_anti hs hy
  have e := h.price_taylor_disc cost (disc_base d)
    (show Price s (base y - 0) by zprice [disc_base hy]) (n+2)
  rw [sub_zero, taylor (h.atZ (.disc ..)) y r] at e
  have eq : f y - (stamp n r f).map (f 0) (Glide.jac f 0) y =
      f (base y) - (f 0 + Glide.jac f 0 *ᵥ base y + (stamp n r f).bend y) := by
    rw [split y d, map, mulVec_sub]
    abel
  change Price _ ((f y - (stamp n r f).map (f 0) (Glide.jac f 0) y) i)
  rw [eq]
  exact (e.apply i).mono (by ring_nf; exact le_rfl)

end Paper
end

open D.Geo D.Geo.Meridian D.E.Touch ZoomCalc Ultra Matrix

/-! ## Data at a pocket location -/

lemma mink_keta [Zoom] : mink = keta 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Recentered germ of the geometry in pocket units (frequency
includes lattice spacing). -/
structure Film (R : Type) where
  g : D.Geo.Vec R → D.Geo.Mat R
  lam : R
  freq : R

namespace Film

variable {n : ℕ}

section
variable {R : Type} [Field R] [Roots R]

def scaled (f : Film R) (p : Paper R n) :=
  (p.ratio ^ 2)⁻¹ • f.g 0

def basis (f : Film R) (p : Paper R n) :=
  ortho (f.scaled p)

def map (f : Film R) (p : Paper R n) :=
  p.map 0 (f.basis p)
end

variable [Zoom]

def metric (f : Film K) (p : Paper K n) (y) :=
  (p.ratio ^ 2)⁻¹ • Glide.pull f.g (f.map p) y

def record (f : Film K) (p : Paper K n) : Record K where
  spacing := f.freq * f.basis p 1 1
  germ
    | none => p.ratio^2 * f.lam
    | some (⟨k, row⟩, i, j) =>
      iterZ k (fun y => f.metric p y i j) 0 (fun a => Pi.single (row a) 1)

structure Level (f : Film K) : Prop where
  symm : (f.g 0).IsSymm
  room (i j) : 0 < 1.5e-4 - |f.g 0 i j - mink i j|
  gap (i j) : Low 0 (1.5e-4 - |f.g 0 i j - mink i j|)

variable {f g : Film K} {p : Paper K n} {w : ℝ}

lemma level_of_near (symm : (f.g 0).IsSymm)
    (near : ∀ i j, |f.g 0 i j - mink i j| ≤ 1 / 10000) : Level f where
  symm := symm
  room i j := sub_pos.mpr ((near i j).trans_lt (by norm_num))
  gap i j := by
    have h : 0.00005 ≤ 1.5e-4 - |f.g 0 i j - mink i j| :=
      le_sub_comm.mp ((near i j).trans (by norm_num))
    zprice +sign [h]

lemma Level.near (a : Level f) (symm : (g.g 0).IsSymm)
    (near : High 0 (g.g 0 - f.g 0)) : Level g := by
  have b (i j) :
      High 0 ((1.5e-4 - |g.g 0 i j - mink i j|) -
        (1.5e-4 - |f.g 0 i j - mink i j|)) := by
    rw [sub_sub_sub_cancel_left]
    apply High.of_abs_le (near.entry i j)
    rw [Matrix.sub_apply]
    simpa only [sub_sub_sub_cancel_right, abs_sub_comm (f.g 0 i j) (g.g 0 i j)]
      using abs_abs_sub_abs_le_abs_sub (f.g 0 i j - mink i j) (g.g 0 i j - mink i j)
  exact ⟨symm, fun i j => by zprice +sign [b i j, a.room i j, a.gap i j],
    fun i j => by zprice [b i j, a.gap i j]⟩

private lemma scaling (g η r : K) (h : |g-η| < 1.5e-4) (e : |η| ≤ 1)
    (hr : |r-1| ≤ 1/10^7) :
    |(r^2)⁻¹*g - η| ≤ 2e-4 := by
  have t : |r^2 - 1| ≤ 1e-6 := by
    rw [← one_pow 2, sq_sub_sq, abs_mul]
    have h1 : |r + 1| ≤ 3 := by
      rw [← sub_neg_eq_add]
      exact (abs_sub_le r 1 (-1)).trans ((add_le_add_left hr _).trans (by norm_num))
    exact (mul_le_mul h1 hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have b : (0.99 : K) ≤ r^2 :=
    le_trans (by norm_num) (le_sub_iff_add_le.mp (abs_le.mp t).1)
  rw [← div_eq_inv_mul, div_sub' (ne_of_gt (lt_of_lt_of_le (by norm_num) b))]
  rw [abs_div, abs_of_nonneg (sq_nonneg r)]
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) b)]
  calc
    _ = |(g-η) - (r^2-1)*η| := by congr 1; ring
    _ ≤ |g-η| + |(r^2-1)*η| := abs_sub _ _
    _ ≤ 1.5e-4 + 1e-6*1 := by
      rw [abs_mul]; exact add_le_add h.le (mul_le_mul t e (abs_nonneg _) (by norm_num))
    _ ≤ _ := le_trans (by norm_num) (mul_le_mul_of_nonneg_left b (by norm_num))

lemma ratio_exact (hp : p.Light w) : ExactPrice 0 p.ratio := by
  obtain ⟨l, u⟩ := abs_le.mp hp.1
  have l := le_sub_iff_add_le.mp l
  have u := sub_le_iff_le_add.mp u
  have l1 : 0.9 ≤ p.ratio := le_trans (by norm_num) l
  have u1 : p.ratio ≤ 1.1 := u.trans (by norm_num)
  zprice +sign [l1, u1]

lemma Level.close (a : Level f) (hp : p.Light w) :
    Meridian.Close (f.scaled p) where
  symm := a.symm.smul _
  bound i j :=
    scaling _ _ _ (sub_pos.mp (a.room i j))
      (by rw [mink_keta, keta, diagonal_apply]; split_ifs <;> simp)
      hp.1

variable [OrthoTheory]

lemma Level.price (a : Level f) (hp : p.Light w) : Price 0 (f.basis p) := by
  intro i j
  have h : |f.basis p i j - (1 : KMat 4 4) i j| ≤ _ :=
    (OrthoTheory.isOrtho (a.close hp)).bound i j
  rw [one_apply] at h
  split at h <;> zprice +sign [h]

lemma Level.diag (a : Level f) (hp : p.Light w) :
    ExactPrice 0 (f.basis p 1 1) := by
  have l : -0.01 ≤ f.basis p 1 1 - 1 := by
    have h := (OrthoTheory.isOrtho (a.close hp)).bound 1 1
    rw [one_apply_eq] at h
    exact (abs_le.mp h).1
  have h : 0.99 ≤ f.basis p 1 1 := le_trans (by norm_num) (le_sub_iff_add_le.mp l)
  zprice +sign [h, (a.price hp).entry 1 1]

end Film

namespace Film
variable [Zoom]

structure Clear (f : Film K) (w : ℝ) : Prop extends Level f where
  width : 0 ≤ w
  hol : Hol f.g (disc w 0)
  val : ∀ y ∈ disc w 0, Price 0 (f.g y)
  lam : Price (-w) f.lam

variable {f : Film K} {n : ℕ} {p : Paper K n} {w : ℝ}

private lemma unit_price (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split <;> zprice []

lemma Clear.mono (a : Clear f w) {v : ℝ} (h : w ≤ v) : Clear f v :=
  ⟨a.toLevel, a.width.trans h, a.hol.mono (disc_anti h),
    fun y hy => a.val y (disc_anti h hy), a.lam.mono (neg_le_neg h)⟩

variable [OrthoTheory]

lemma Clear.into (a : Clear f w) (hp : p.Light w) :
    Set.MapsTo (f.map p) (disc w 0) (disc w 0) :=
  fun _ hy => hp.disc a.width le_rfl 0 (a.price hp) hy

variable [ArcTheory]

lemma Clear.metric (a : Clear f w) (hp : p.Light w) :
    Hol (f.metric p) (disc w 0) := by
  have m : Hol (f.map p) (disc w 0) := Paper.hol_map ..
  have j : Hol (Glide.jac (f.map p)) (disc w 0) := by
    intro _ h hm i k
    exact (m.apply i).hol_difZ_const (.disc ..) (Pi.single k 1) h hm
  exact .smul (.const _)
    ((j.transposeZ.matMulZ (a.hol.comp m (a.into hp))).matMulZ j)

lemma Clear.cheap (a : Clear f w) (hp : p.Light w) :
    ∀ y ∈ disc w 0, Price 0 (f.metric p y) := by
  intro y hy
  have m : Hol (f.map p) (disc w 0) := Paper.hol_map ..
  have j : Price 0 (Glide.jac (f.map p) y) := by
    have val : ∀ y ∈ disc w 0, Price w (f.map p y) := by
      intro y hy; zprice [a.into hp hy]
    intro i k
    exact ((m.apply i).price_difZ_disc (fun y hy => (val y hy).apply i) hy
      (unit_price k)).mono (by rw [add_zero, sub_self])
  unfold Film.metric Glide.pull
  zprice [j, a.val _ (a.into hp hy), ratio_exact hp]

lemma Clear.germ (a : Clear f w) (hp : p.Light w) (i) :
    Price (-((depth i+1)*w)) ((f.record p).germ i) := by
  rcases i with _|⟨⟨k, row⟩, i, j⟩
  · change Price (-((((0:ℕ):ℝ)+1)*w)) (p.ratio^2 * f.lam)
    zprice [a.lam, ratio_exact hp]
  · change Price (-((((k:ℕ):ℝ)+1)*w)) _
    exact (((a.metric hp).entryZ i j).price_iterZ_disc'
      (fun y hy => (a.cheap hp y hy).entry i j)
      (by zprice []) k (fun _ => unit_price _)).mono
        (by rw [zero_add, zero_sub]; linear_combination a.width)

end Film

namespace Film

variable [Zoom] {w : ℝ}

structure Shuttle (F : K → Film K) (w : ℝ) : Prop where
  clear : ∀ t ∈ delta, Clear (F t) w
  g : ∀ y ∈ disc w 0, Arc (fun t => (F t).g y)
  lam : Arc (fun t => (F t).lam)
  freq : Arc (fun t => (F t).freq)

variable {n : ℕ} {p : Paper K n} {F : K → Film K}

lemma arc_jets [ArcTheory] {f : K → KV 4 → K}
    (hol : ∀ t ∈ delta, Hol (f t) (disc w 0))
    (arc : ∀ y ∈ disc w 0, Arc (fun t => f t y))
    {y} (hy : y ∈ disc w 0) (v : Fin n → KV 4) :
    Arc (fun t => iterZ n (f t) y v) := by
  induction n generalizing y with
  | zero => simpa only [iterZ_zero] using arc y hy
  | succ n ih =>
    simp only [iterZ_succ]
    apply arc_of_hasDifZ
      (fun t ht => (((hol t ht).hol_iterZ_const (.disc ..) _ _).atZ
        ((WideZ.disc ..).near hy)).hasDifZ _)
    exact ((limZ_line y (v 0)).tendsto.eventually
      (mem_nhdsZ.mpr ((WideZ.disc ..).near hy))).mono fun _ h => ih h _

variable [OrthoTheory]

lemma Shuttle.basis (a : Shuttle F w) (hp : p.Light w) :
    Arc (fun t => (F t).basis p) :=
  OrthoTheory.arc (.smul (.const _) (a.g _ (by zprice [])))
    (fun t ht => (a.clear t ht).close hp)

lemma Shuttle.spacing (a : Shuttle F w) (hp : p.Light w) :
    Arc (fun t => ((F t).record p).spacing) :=
  a.freq.mul ((a.basis hp) 1 1)

variable [ArcTheory]

lemma Shuttle.metric (a : Shuttle F w) (hp : p.Light w) {y} (hy : y ∈ disc w 0) :
    Arc (fun t => (F t).metric p y) := by
  have m (z) : Arc (fun t => (F t).map p z) :=
    .add (.add (.const _) ((a.basis hp).mulVecZ (.const z))) (.const _)
  have j : Arc (fun t => Glide.jac ((F t).map p) y) :=
    fun i _ => arc_difZ (f := fun t y => (F t).map p y i)
      (fun t _ => ((Paper.hol_map (s := Set.univ) ..).apply i)
        (.line ..) (fun _ _ => trivial))
      (fun _ _ => (m _).apply i)
  have h := arc_diag (fun t u => (F t).g ((F u).map p y))
    (fun t ht => (a.clear t ht).hol (m y)
      (fun u hu => (a.clear u hu).into hp hy))
    (fun u hu => a.g _ ((a.clear u hu).into hp hy))
  exact .smul (.const _) ((j.transposeZ.matMulZ h).matMulZ j)

lemma Shuttle.germ (a : Shuttle F w) (hp : p.Light w) (i) :
    Arc (fun t => ((F t).record p).germ i) := by
  rcases i with _|⟨⟨k, row⟩, i, j⟩
  · exact .mul (.const _) a.lam
  · exact arc_jets (fun t ht => ((a.clear t ht).metric hp).entryZ i j)
      (fun _ hy => a.metric hp hy i j) (by zprice []) _

end Film

namespace Film

variable [Zoom] {f g : Film K} {w q : ℝ}

/-- Comparisons need only values. Units and frequency are the
same, but possibly not the cosmological term (e.g., going
from exact vacuum to tiny cosmological term). -/
structure Drift (f g : Film K) (w q : ℝ) : Prop where
  left : Clear f w
  right : Clear g w
  near : ∀ y ∈ disc w 0, Price q (g.g y - f.g y)
  lam : Price q (g.lam - f.lam)
  freq : g.freq = f.freq
  cost : Price (-w) f.freq

lemma Drift.mono (a : Drift f g w q) {v r : ℝ} (h : w ≤ v) (l : r ≤ q) :
    Drift f g v r :=
  ⟨a.left.mono h, a.right.mono h, fun y hy => (a.near y (disc_anti h hy)).mono l,
    a.lam.mono l, a.freq, a.cost.mono (neg_le_neg h)⟩

lemma Drift.shuttle (a : Drift f g w q) :
    ∃ F, Shuttle F w ∧ F 0 = f ∧ F (mon q) = g ∧ ∀ t, (F t).freq = f.freq := by
  let r (t : K) := t * (mon q)⁻¹
  let F (t : K) : Film K := {
    g := fun y => f.g y + r t • (g.g y - f.g y)
    lam := f.lam + r t * (g.lam - f.lam)
    freq := f.freq }
  have u : Arc r := Arc.id.mul (.const _)
  refine ⟨F, ⟨?_, fun _ _ => .add (.const _) (u.smul (.const _)),
    .add (.const _) (u.mul (.const _)), .const _⟩, ?_, ?_, fun _ => rfl⟩
  · intro t ht
    have rt : High (-q) (r t) := by unfold r; zprice [ht]
    have near (y) (hy : y ∈ disc w 0) : High 0 ((F t).g y - f.g y) := by
      simp only [F, add_sub_cancel_left]
      zprice [rt, a.near y hy]
    exact {
      toLevel := a.left.near
        (a.left.symm.add ((a.right.symm.sub a.left.symm).smul _))
        (near 0 (by zprice []))
      width := a.left.width
      hol := a.left.hol.add (.smul (.const _) (a.right.hol.sub a.left.hol))
      val := fun y hy => by zprice [a.left.val y hy, near y hy]
      lam := by dsimp only [F]; zprice [a.left.lam, a.lam, a.left.width, rt] }
  · simp [F, r]
  · simp [F, r, (mon_pos _).ne', ← a.freq]

variable [ArcTheory] [OrthoTheory] {n : ℕ} {p : Paper K n}

lemma Drift.germ (a : Drift f g w q) (hq : 0 < q) (hp : p.Light w) (i) :
    Price (-((depth i+1)*w) + q)
      ((f.record p).germ i - (g.record p).germ i) := by
  obtain ⟨F, h, hf, hg, -⟩ := a.shuttle
  rw [←hf, ←hg]
  exact (h.germ hp i).price_sub (fun t ht => (h.clear t ht).germ hp i)
    zero_mem_delta (by zprice [hq]) (by zprice [])

lemma Drift.spacing (a : Drift f g w q) (hq : 0 < q) (hp : p.Light w) :
    Price (-w + q) ((f.record p).spacing - (g.record p).spacing) := by
  obtain ⟨F, h, hf, hg, freq⟩ := a.shuttle
  rw [←hf, ←hg]
  refine (h.spacing hp).price_sub ?_ zero_mem_delta (by zprice [hq]) (by zprice [])
  intro t ht
  change Price _ ((F t).freq * _)
  rw [freq]
  zprice [a.cost, (h.clear t ht).diag hp]

end Film

namespace Film

variable [Request] [Design] [Block] {f g : Film K}
    {n : ℕ} {p : Paper K n}

/-! ### Slot accounting -/

structure Broad (f : Film K) : Prop extends Clear f (s 450) where
  price : Price (-(s 402 : ℝ)) f.freq
  low : Low (s 402) f.freq

variable [ArcTheory] [OrthoTheory]

lemma Broad.budget (a : Broad f) (hp : p.Light (s 450)) :
    Record.Budget (f.record p) where
  germ i hi := (a.germ hp i).mono (by price [hi])
  freq := by change Price _ (f.freq * _); zprice [a.price, a.diag hp]
  low := by change Low _ (f.freq * _); zprice [a.low, a.diag hp]

variable [Battery] [Badge]

lemma sparse (a : Clear f (s 285)) (hp : p.Light (s 285))
    (price : Price (-(s 402 : ℝ)) f.freq) (low : Low (-(s 399 : ℝ)) f.freq) :
    (f.record p).Safe 0 := by
  apply Record.sparse (fun i hi => (a.germ hp i).mono (by price [hi]))
  · change Price _ (f.freq * _); zprice [price, a.diag hp]
  · change Low _ (f.freq * _); zprice [low, a.diag hp]

lemma Drift.safe {w b q : ℝ} (a : Drift f g w q)
    (hb : 0 ≤ b) (hq : b + s 500 + (s 210+1)*w ≤ q) (hp : p.Light w)
    (pass : (f.record p).Safe b) : (g.record p).Safe b := by
  have qpos : 0 < q := by price [hb, hq, a.left.width]
  exact pass.slide hb _
    (fun i hi => (a.germ qpos hp i).mono (by price [hi, hq, a.left.width]))
    ((a.spacing qpos hp).mono (by price [hq, a.left.width]))

open Filter

lemma turn {α : Type*} (F : K → Film K)
    (a : ∀ t ∈ disc (s 299) 0, Broad (F t))
    (g : ∀ y ∈ disc (s 450) 0, Hol (fun t => (F t).g y) (disc (s 299) 0))
    (lam : Hol (fun t => (F t).lam) (disc (s 299) 0))
    (freq : Hol (fun t => (F t).freq) (disc (s 299) 0))
    (hp : p.Light (s 450)) (pass : ((F 0).record p).Safe (s 576))
    (z : α → K) {c : K} (size : Price (s 399) c)
    (near : ∀ i, Price (s 520) (z i - c))
    (sep : ∀ i j, i ≠ j → Low (s 520) (z i - z j)) :
    ∀ᶠ i in cofinite, ((F (z i)).record p).Safe (s 577) :=
  have shuttle (u) (h : Arc u) (d : Set.MapsTo u delta (disc (s 299) 0)) :
      Shuttle (F ∘ u) (s 450) :=
    ⟨fun _ ht => (a _ (d ht)).toClear, fun y hy => g y hy h d, lam h d, freq h d⟩
  Record.turn _ (fun t ht => (a t ht).budget hp)
    (fun i u h d => (shuttle u h d).germ hp i)
    (fun u h d => (shuttle u h d).spacing hp) pass z size near sep

end Film

namespace Film

/-! ## Real records -/

open scoped Matrix.Norms.Elementwise

def rawJac (φ : D.Geo.Vec ℝ → D.Geo.Vec ℝ) (x : D.Geo.Vec ℝ) : D.Geo.Mat ℝ :=
  Matrix.of fun i j => pd j (fun y => φ y i) x

def rawPull (g : D.Geo.Vec ℝ → D.Geo.Mat ℝ) (φ : D.Geo.Vec ℝ → D.Geo.Vec ℝ) (x) :=
  (rawJac φ x)ᵀ * g (φ x) * rawJac φ x

variable {n : ℕ}

def rawMetric (f : Film ℝ) (p : Paper ℝ n) (y) :=
  (p.ratio ^ 2)⁻¹ • rawPull f.g (f.map p) y

def report (f : Film ℝ) (p : Paper ℝ n) : Record ℝ where
  spacing := f.freq * f.basis p 1 1
  germ
    | none => p.ratio^2 * f.lam
    | some (⟨k, row⟩, i, j) =>
      iteratedFDeriv ℝ k (fun y => f.rawMetric p y i j) 0 (fun a => Pi.single (row a) 1)

variable [Zoom]

structure Link (f : Film K) (r : Hy (Film ℝ)) : Prop where
  draw : DrawsAt f.g r.g 0
  lam : Reads f.lam r.lam
  freq : Reads f.freq r.freq

lemma draws_pull [TransferTheory] {φ : KV 4 → KV 4} {g : KV 4 → KMat 4 4}
    {ψ : Hy (D.Geo.Vec ℝ → D.Geo.Vec ℝ)} {r : Hy (D.Geo.Vec ℝ → D.Geo.Mat ℝ)}
    {x} (hφ : DrawsAt φ ψ x) (hg : DrawsAt g r (φ x)) :
    DrawsAt (Glide.pull g φ) (rawPull r ψ) x := by
  have j : DrawsAt (Glide.jac φ) (rawJac ψ) x :=
    .matrix fun i j => (hφ.apply i).pd j
  exact (j.transpose.matrix_mul (hg.comp hφ)).matrix_mul j

variable [OrthoTheory] {f : Film K} {r : Hy (Film ℝ)}
    {p : Paper K n} {q : Hy (Paper ℝ n)} {w : ℝ}

lemma Link.basis (h : Link f r) (a : Level f) (hp : p.Light w) (hq : p.Link q) :
    Reads (f.basis p) (r.basis q) :=
  OrthoTheory.reads (.smul
    ((hq.1.pow _).inv (by zprice [ratio_exact hp])) (h.draw.reads .zero)) (a.close hp)

lemma Link.report [TransferTheory] (h : Link f r)
    (a : Level f) (hp : p.Light w) (hq : p.Link q) :
    (f.record p).Link (r.report q) := by
  have b := h.basis a hp hq
  have m : DrawsAt (f.map p) (r.map q) 0 :=
    hq.draws .zero b 0
  have e : DrawsAt (f.metric p) (r.rawMetric q) 0 :=
    .smul (.const ((hq.1.pow _).inv (by zprice [ratio_exact hp])))
      (draws_pull m (by rw [map, Paper.map_zero]; exact h.draw))
  refine ⟨?_, h.freq.mul (b.entry 1 1)⟩
  rintro (_|⟨⟨k,row⟩,i,j⟩)
  · exact (hq.1.pow 2).mul h.lam
  · obtain ⟨_, z, model, tame⟩ := e.entry i j
    refine model.reads_iterZ tame z .zero ?_
    intro l i
    by_cases h : i = row l
    · simp only [Pi.single_apply, ite_eq_left h]; exact .one
    · simp only [Pi.single_apply, ite_eq_right h]; exact .zero

end Film

/-! ## Back to chart families -/

open Glide

variable [Zoom] {n : ℕ}

def pocket (b : Ann K) (lam mz : K) (u : KV 4) : Film K where
  g v := b.gPocket (u + v)
  lam := b.pocketUnit ^ 2 * lam
  freq := mz * (b.pocketUnit / 3)

variable {b : Ann K} {lam mz : K} {u : KV 4} {w : ℝ} {p : Paper K n}

lemma level_pocket (a : b.Regular w) (hu : u ∈ b.pocketBand) :
    (pocket b lam mz u).Level := by
  apply Film.level_of_near
  · exact a.pocket_symm (by simpa only [add_zero] using hu)
  · rw [mink_keta]
    exact a.close (by simpa only [add_zero] using hu)

def chart (b : Ann K) (lam mz : K) (u : KV 4) (p : Paper K n) : D.E.Touch.Chart where
  ratio := p.ratio
  coord := p.map u ((pocket b lam mz u).basis p)

lemma frame_chart :
    (chart b lam mz u p).frame = (pocket b lam mz u).basis p :=
  Paper.jac_map ..

lemma frequency_chart (k) :
    (chart b lam mz u p).frequency b (mz*k) =
      ((pocket b lam mz u).record p).spacing*k := by
  rw [Chart.frequency, frame_chart, mul_right_comm mz k, mul_right_comm _ k]
  rfl

lemma jac_add [ArcTheory] {φ : KV 4 → KV 4} {x} (h : HolAt φ x) (c : KV 4) :
    Glide.jac (fun y => c + φ y) x = Glide.jac φ x := by
  ext i j
  exact (((HasDifZ.const (c i)).add ((h.apply i).hasDifZ (Pi.single j 1))).difZ).trans
    (zero_add _)

variable [ArcTheory]

lemma metric_chart :
    (chart b lam mz u p).metric b = (pocket b lam mz u).metric p := by
  have eq : (chart b lam mz u p).coord = fun y => u + (pocket b lam mz u).map p y := by
    funext y
    simp only [chart, Film.map, Paper.map, zero_add, add_assoc]
  funext y
  rw [Chart.metric, Glide.pull, eq,
    jac_add (φ := (pocket b lam mz u).map p) ((Paper.hol_map ..).atZ .univ)]
  rfl

lemma germ_chart :
    (chart b lam mz u p).germ b lam = ((pocket b lam mz u).record p).germ := by
  funext i
  rcases i with _|⟨⟨k,row⟩,i,j⟩
  · rw [Chart.germ, Chart.cosmo, Chart.scale, mul_pow, mul_assoc]; rfl
  · rw [Chart.germ, metric_chart]; rfl

variable [OrthoTheory]

lemma fair_chart (h : (pocket b lam mz u).Level) (hp : p.Light w)
    (hw : 0 ≤ w) (hu : Price 0 u) :
    Fair b w u (chart b lam mz u p) := by
  have o := OrthoTheory.isOrtho (h.close hp)
  refine {
    origin := Paper.map_zero ..
    ratio := hp.1.trans (by norm_num)
    hol := Paper.hol_map ..
    size := ?_
    ortho := ?_
    frame := ?_
    slide_eq := ?_
    tangent := ?_
  }
  · intro y hy
    change Price 0 (p.map u ((pocket b lam mz u).basis p) y)
    zprice [hp.disc hw le_rfl u (h.price hp) hy, hu, hw]
  · rw [metric_chart, Film.metric, Glide.pull]
    simp only [Film.map, Paper.jac_map, Paper.map_zero]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← mink_keta]
    exact o.basis
  · intro i j; rw [frame_chart]
    exact (o.bound i j).trans (by norm_num)
  · intro y t z _ _; rw [frame_chart]
    exact Paper.slide_map _ _ o.ez o.et_x o.et_y t z y
  · rw [frame_chart]; exact o.ey

variable [Request] [Design] [Battery]

lemma pass_chart [TransferTheory] (h : (pocket b lam mz u).Level) (hp : p.Light w)
    {r : Hy (Film ℝ)} (link : (pocket b lam mz u).Link r)
    {q : Hy (Paper ℝ n)} (hq : p.Link q)
    {c : K} {cr : Hy ℝ} (hc : Reads c cr) (cost : Low w c) (pos : 0 < c)
    (pass : Ev ((r.report q).Pass cr)) :
    Pass Battery.tests b lam mz w (chart b lam mz u p) where
  low t ht k hk hi := by
    rw [frequency_chart, germ_chart]
    have e := Record.of_pass (link.report h hp hq) hc pass t ht k hk hi
    zprice +sign [cost, pos, e]

lemma ready_of_paper
    (P : KV 4 → Paper K n)
    (hw : 0 ≤ w)
    (bound : ∀ u ∈ centers b w, Price 0 u)
    (level : ∀ u ∈ centers b w, (pocket b lam mz u).Level)
    (light : ∀ u ∈ centers b w, (P u).Light w)
    (q : Hy (D.Geo.Vec ℝ → Paper ℝ n))
    (r : Hy (D.Geo.Vec ℝ → Film ℝ))
    (link : ∀ u ∈ centers b w, ∀ ur : Hy (D.Geo.Vec ℝ), Reads u ur →
      (P u).Link (q ur) ∧ (pocket b lam mz u).Link (r ur))
    (pass : ∀ u ∈ centers b w, Pass Battery.tests b lam mz w (chart b lam mz u (P u))) :
    Ready Battery.tests b lam mz w := by
  refine ⟨_, ⟨(fun x => (q x).ratio), fun _ hu x hr => (link _ hu x hr).1.1⟩,
    ⟨(fun x => (q x.1).map x.1 ((r x.1).basis (q x.1)) x.2), ?_⟩,
    fun u hu => fair_chart (level u hu) (light u hu) hw (bound u hu), pass⟩
  rintro ⟨u,y⟩ ⟨hu,-⟩ z hz
  obtain ⟨pq, fr⟩ := link _ hu _ hz.fst
  exact (pq.draws hz.fst (fr.basis (level u hu) (light u hu) pq) y).reads hz.snd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
