module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Extract

/-!
# Archimedean affordability

Like finite local affordability except that the error is small in
Frobenius norm, rather than integral. To use the different places
together we'll want some height control on the chosen approximations.

Suppose for large n the array x^n has:

* affordability (modulo integers), and
* for each infinite place a cheap approximation of at most
  exponential height, small error at that place.

Glue these approximations, giving y cheap, x^n − y small at all
infinite places. Then y scaled down, and x^n − y, provide a split
for the extraction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open NumberField H

variable {P Q I J K : Type} [Field K] [NumberField K] [Places K]

/-- Rough joint denominator and size bound. -/
structure Boxed (d : ℕ) (u : I → K) : Prop where
  clear : Whole ((d:K) • u)
  size (v) : archNorm v u ≤ d

variable {u : I → K} {d e : ℕ}

omit [NumberField K] [Places K] in
lemma whole_mul {u : I → K} (h : Whole ((d:K) • u)) (l : d ∣ e) : Whole ((e:K) • u) := by
  obtain ⟨n,rfl⟩ := l
  rw [Nat.cast_mul, mul_comm, ← smul_smul]
  exact h.smul (isIntegral_natCast (R := ℤ) _)

lemma Boxed.mono (h : Boxed d u) (p : 0 < e) (l : d ∣ e) : Boxed e u :=
  ⟨whole_mul h.clear l, fun v ↦ (h.size v).trans (Nat.cast_le.mpr (Nat.le_of_dvd p l))⟩

lemma arch_zero (v : IPlace K) : archNorm v (0 : I → K) = 0 := by simp [archNorm]

variable [Finite I]

lemma arch_scale (v : IPlace K) (s : K) (u : I → K) :
    archNorm v (s • u) = v.abs s * archNorm v u := by
  let := Fintype.ofFinite I
  simp [archNorm_eq, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (v.abs.nonneg s)]

lemma arch_add (v : IPlace K) (u z : I → K) :
    archNorm v (u + z) ≤ archNorm v u + archNorm v z := by
  let := Fintype.ofFinite I
  let f (u : I → K) : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i ↦ v.toInfinite.embedding (u i))
  have n x : archNorm v x = ‖f x‖ := by
    simp [archNorm_eq, EuclideanSpace.norm_eq,f,Sign.abs_inf,InfinitePlace.norm_embedding_eq]
  rw [n,n,n,show f (u+z) = f u + f z from by ext; simp [f]]
  exact norm_add_le ..

lemma arch_sum (v : IPlace K) (s : Finset J) (u : J → I → K) :
    archNorm v (∑ j ∈ s, u j) ≤ ∑ j ∈ s, archNorm v (u j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [arch_zero]
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (arch_add ..).trans (add_le_add le_rfl ih)

lemma boxed_exists (u : I → K) : ∃ d, 0 < d ∧ Boxed d u := by
  obtain ⟨d,p,g⟩ := clear_nat u
  obtain ⟨r,h⟩ := (Set.finite_range (fun v ↦ archNorm v u)).bddAbove
  obtain ⟨n,en⟩ := exists_nat_gt r
  refine ⟨d*(n+1), by positivity, whole_mul g (dvd_mul_right ..), fun v ↦ ?_⟩
  exact (h (Set.mem_range_self v)).trans (en.le.trans (Nat.cast_le.mpr
    ((Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ p))))

lemma Boxed.outer [Finite J] {z : J → K} (h : Boxed d u) (g : Boxed e z) :
    Boxed (d*e) (Lift.outer u z) := by
  constructor
  · rw [Nat.cast_mul, show _ • _ = Lift.outer ((d:K) • u) ((e:K) • z)
      from funext fun i ↦ mul_mul_mul_comm ..]
    exact h.clear.outer g.clear
  · intro v
    unfold Lift.outer; rw [archNorm_prod,Nat.cast_mul]
    exact mul_le_mul (h.size v) (g.size v) (archNorm_nonneg ..) (Nat.cast_nonneg _)

def Mini (d : ℕ) (x : K) : Prop :=
  IsIntegral ℤ (d*x) ∧ ∀ v : IPlace K, v.abs x ≤ d

lemma mini_exists (x : K) : ∃ d, 0 < d ∧ Mini d x :=
  let ⟨d,p,h⟩ := boxed_exists (fun _ : Unit ↦ x)
  ⟨d,p,h.clear (),fun v ↦ by simpa using h.size v⟩

lemma Mini.pow {x : K} (h : Mini d x) (n : ℕ) :
    Mini (d^n) (x^n) :=
  ⟨by rw [Nat.cast_pow, ← mul_pow]; exact h.1.pow _,
    fun v ↦ by rw [map_pow,Nat.cast_pow]; exact pow_le_pow_left₀ (v.abs.nonneg _) (h.2 v) n⟩

lemma Boxed.smul (h : Boxed d u) {x : K} (g : Mini e x) :
    Boxed (e*d) (x • u) := by
  constructor
  · rw [Nat.cast_mul, ← smul_smul, smul_comm (d:K), smul_smul]
    exact h.clear.smul g.1
  · intro v
    rw [Nat.cast_mul,arch_scale]
    exact mul_le_mul (g.2 v) (h.size v) (archNorm_nonneg ..) (Nat.cast_nonneg _)

omit [Finite I] in
lemma boxed_zero : Boxed d (0 : I → K) :=
  ⟨by rw [smul_zero]; exact whole_zero, fun _ ↦ by rw [arch_zero]; positivity⟩

lemma boxed_sum {s : Finset J} {u : J → I → K}
    (h : ∀ j ∈ s, Boxed d (u j)) (g : s.card ≤ e) :
    Boxed (e*d) (∑ j ∈ s, u j) := by
  constructor
  · refine whole_mul ?_ (dvd_mul_left d _)
    rw [Finset.smul_sum]
    intro i
    rw [Finset.sum_apply]
    exact IsIntegral.sum _ (fun j hj ↦ (h j hj).clear i)
  · intro v
    refine (arch_sum ..).trans ((Finset.sum_le_sum (fun j hj ↦ (h j hj).size v)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul]
    gcongr

lemma Boxed.words [Fintype J] {u : J → I → K} (h : ∀ j, Boxed d (u j)) :
    Boxed (d ^ Fintype.card J) (fun i : J → I ↦ ∏ᶠ j, u j (i j)) := by
  simp only [finprod_eq_prod_of_fintype]
  constructor
  · intro i
    rw [Nat.cast_pow,Pi.smul_apply,smul_eq_mul, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact IsIntegral.prod _ (fun j _ ↦ (h j).clear (i j))
  · intro v
    rw [archNorm_pi,Nat.cast_pow, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ archNorm_nonneg ..) (fun j _ ↦ (h j).size v)

/-! ### Selectors -/

lemma coarse_arch : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : IPlace K → K,
    ∃ z, IsIntegral ℤ z ∧ ∀ v : IPlace K, v.abs (t v - z) ≤ C := by
  obtain ⟨A,h,rnd⟩ := rounded K
  refine ⟨1+A,by linarith, fun t ↦ ?_⟩
  let e := IPlace.equivInfinite (K := K)
  obtain ⟨y,hy⟩ := Metric.denseRange_iff.mp (InfinitePlace.denseRange_algebraMap_pi K)
    (fun v ↦ algebraMap K _ (t (e.symm v))) 1 one_pos
  obtain ⟨z,hz,g⟩ := rnd y
  refine ⟨z,hz,fun v ↦ ?_⟩
  rw [← sub_add_sub_cancel (t v) y z]
  refine (map_add_le_add ..).trans (add_le_add ?_ ?_)
  all_goals rw [Sign.abs_inf]
  · have := (dist_le_pi_dist _ _ (e v)).trans hy.le
    rw [Equiv.symm_apply_apply,dist_eq_norm] at this
    exact this
  · rw [← InfinitePlace.norm_embedding_eq]
    exact g _

lemma abs_nat (v : IPlace K) (d : ℕ) : v.abs (d:K) = d := by
  rw [Sign.abs_inf, ← InfinitePlace.norm_embedding_eq]
  simp

lemma selectors {q : ℝ} (hq : 0 < q) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ t : IPlace K → K,
      ∃ x, IsIntegral ℤ ((↑(d^n : ℕ) : K)*x) ∧
        ∀ v : IPlace K, v.abs (t v - x) ≤ q^n := by
  obtain ⟨C,_,rnd⟩ := coarse_arch (K := K)
  obtain ⟨d,hd⟩ := exists_nat_gt (1/q)
  have d0 : 0 < (d:ℝ) := lt_trans (by positivity) hd
  refine ⟨d, by exact_mod_cast d0, ?_⟩
  filter_upwards [rate_gap C one_pos ((div_lt_iff₀ hq).mp hd)] with n hn t
  let m := d^n
  have p : (0:ℝ) < m := by simpa [m] using pow_pos d0 n
  have nz : (m:K) ≠ 0 := by exact_mod_cast p.ne'
  obtain ⟨y,hy,g⟩ := rnd (fun v ↦ m * t v)
  refine ⟨(m:K)⁻¹*y, by rwa [mul_inv_cancel_left₀ nz], fun v ↦ ?_⟩
  rw [← mul_le_mul_iff_right₀ p]
  conv_lhs => rw [← abs_nat v, ← map_mul, mul_sub, mul_inv_cancel_left₀ nz]
  exact (g v).trans (by simpa [m,mul_pow] using hn)

/-! ### Fitting together -/

lemma arch_sub (v : IPlace K) (u z : I → K) :
    archNorm v (u - z) ≤ archNorm v u + archNorm v z := by
  simpa [sub_eq_add_neg, archNorm] using arch_add v u (-z)

variable [Finite P] {i : P → Q} {x : Ten Q K} {w : ℝ}

def ArchLocal (i : P → Q) (v : IPlace K) (x : Ten Q K)
    (d : ℕ) (r : ℝ) {w} (p : TestPoint P K w → ℝ) :=
  ∃ y, Boxed d y ∧ archNorm v (x.val - y) ≤ r ∧ ∀ G, Safe i G.F (x.tensor y) (p G)

lemma patch_arch {r R : ℝ} (hr : 0 < r) (gap : r < R) (p : ℕ → TestPoint P K w → ℝ)
    (h : ∀ v, ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ArchLocal i v (x^n) (d^n) (r^n) (p n)) :
    ∃ l : ℕ, 0 < l ∧ ∀ᶠ n : ℕ in atTop, ∃ y, Whole ((↑(l^n : ℕ) : K) • y) ∧
      (∀ v, archNorm v ((x^n).val - y) ≤ R^n) ∧
      ∀ G, Safe i G.F ((x^n).tensor y) (p n G + n/4) := by
  classical
  let := Fintype.ofFinite (IPlace K)
  choose D pos g using h
  let d := ∏ v, D v
  have dp : 0 < d := Finset.prod_pos (fun _ _ ↦ pos _)
  obtain ⟨e,ep,s⟩ := selectors (K := K) (show 0 < r/d by positivity)
  let C : ℝ := Fintype.card (IPlace K)
  refine ⟨e*d,by positivity,?_⟩
  filter_upwards [eventually_all.mpr g, s, rate_gap (1+C) hr gap,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*(w*Real.log (C+1))))]
    with n g s b a
  choose y box err cheap using g
  have bd v : Boxed (d^n) (y v) :=
    (box v).mono (by positivity) (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem D (Finset.mem_univ v)) n)
  choose c cl h using fun u ↦ s (fun v ↦ if v = u then 1 else 0)
  refine ⟨∑ v, c v • y v, ?_, fun v ↦ ?_, fun G ↦ ?_⟩
  · rw [Finset.smul_sum]
    refine Whole.sum (fun v ↦ ?_)
    rw [mul_pow, Nat.cast_mul, ← smul_smul, smul_comm _ (c v), smul_smul]
    exact (bd v).clear.smul (cl v)
  · rw [show _ - _ = ((x^n).val - y v) +
        ∑ u, ((if v = u then 1 else 0) - c u) • y u by
          simp [sub_smul,Finset.sum_sub_distrib,ite_smul]]
    refine (arch_add ..).trans (le_trans (add_le_add (err v) ?_)
      (show r^n+C*r^n ≤ R^n by linarith only [b]))
    rw [show C*r^n = ∑ _ : IPlace K, r^n by simp [C]]
    refine (arch_sum ..).trans (Finset.sum_le_sum (fun u _ ↦ ?_))
    rw [arch_scale]
    refine (mul_le_mul (h u v) ((bd u).size v) (archNorm_nonneg ..) (by positivity)).trans ?_
    rw [Nat.cast_pow, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
  · exact (safe_sum _ (fun v ↦ (cheap v G).smul G.mod.triv _)
      (d := C+1) (by simp [C]) (by simp [C])).mono (by rw [G.width]; linarith only [a])

omit [NumberField K] [Places K] in
lemma Affordable.sub {p : TestPoint P K w → ℝ}
    (h : Affordable i x p) {y}
    (sy : ∀ G, Safe i G.F (x.tensor y) (p G))
    {q} (le : ∀ G, p G + w*Real.log 2 ≤ q G) :
    Affordable i (x.tensor (x.val - y)) q := by
  obtain ⟨z,j,s⟩ := h
  refine ⟨z-y,show Whole (x.val-y-(z-y)) by simpa, fun G B k ↦ ?_⟩
  change G.F (B.tensor (k.act (z-y))) ≤ _
  rw [show z-y = z + (-1 : K) • y by simp [sub_eq_add_neg], Ker.act_add]
  refine (G.F.add_le B.on_full ..).trans ((add_le_add
    (max_le (s G B k) (((sy G).smul G.mod.triv (-1)) B k)) le_rfl).trans ?_)
  rw [G.width, ← WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr (le G)

lemma split_cheap {p q : TestPoint P K w → ℝ}
    (aff : Affordable i x p)
    (le : ∀ G, p G + max (w*Real.log 2) 0 ≤ q G)
    {y} (sy : ∀ G, Safe i G.F (x.tensor y) (p G))
    {R : ℝ} (size : ∀ v, archNorm v (x.val - y) ≤ R)
    {d l : ℕ} (bx : Boxed d x.val)
    (cl : Whole ((l:K) • y))
    {t : ℕ} (t0 : 0 < t) (big : d + R ≤ t * R) :
    Two i q (t*(d*l)) R x := by
  have nz : (t:K) ≠ 0 := by exact_mod_cast t0.ne'
  refine ⟨x.val - y,(t:K)⁻¹ • y,⟨aff.sub sy (fun G ↦ (add_le_add le_rfl (le_max_left ..)).trans (le G)),
    ?_, size⟩,⟨?_,?_,fun v ↦ ?_⟩,(t:K), by rw [smul_inv_smul₀ nz,sub_add_cancel]⟩
  · change Whole (_ • (x.val - y))
    refine whole_mul ?_ (dvd_mul_left (d*l) t)
    rw [smul_sub]
    exact (whole_mul bx.clear (dvd_mul_right ..)).sub (whole_mul cl (dvd_mul_left ..))
  · refine ⟨(t:K)⁻¹ • y,?_,fun G ↦ ((sy G).smul G.mod.triv (t:K)⁻¹).mono ?_⟩
    · change Whole ((t:K)⁻¹ • y - _)
      rw [sub_self]
      exact whole_zero
    · exact (le_add_of_nonneg_right (le_max_right ..)).trans (le G)
  · change Whole (_ • (t:K)⁻¹ • y)
    rw [Nat.cast_mul,mul_comm, ← smul_smul, smul_inv_smul₀ nz]
    exact whole_mul cl (dvd_mul_left ..)
  · change archNorm v ((t:K)⁻¹ • y) ≤ _
    rw [arch_scale,map_inv₀,abs_nat,inv_mul_le_iff₀ (by positivity)]
    rw [← sub_sub_cancel x.val y]
    exact (arch_sub ..).trans ((add_le_add (bx.size v) (size v)).trans big)

lemma Interior.of_all_local [Finite Q] {d y : Ten P K}
    (s : Finset (FPlace K)) {M : ℕ} (hm : 0 < M)
    {R r : ℝ} (hr : 0 < r) (gap : r < R^M)
    (sup : x.Supplies ((d^M).push i)) (ho : x.GoodOutside s)
    (hs : ∀ v ∈ s, ∀ᶠ n : ℕ in atTop,
      Local i v (x^n) (fun G : TestPoint P K w ↦ n * (M * G.F.real y - 2)))
    (ha : ∀ v, ∃ l : ℕ, 0 < l ∧ ∀ᶠ n : ℕ in atTop,
      ArchLocal i v (x^n) (l^n) (r^n) (fun G : TestPoint P K w ↦ n * (M * G.F.real y - 2))) :
    Interior w d y R := by
  have g := hr.trans gap
  obtain ⟨l,pl,h⟩ := patch_arch hr gap _ ha
  obtain ⟨e,pe,b⟩ := boxed_exists x.val
  obtain ⟨t,pt⟩ := exists_nat_gt (max (e:ℝ) (R^M) / R^M)
  have tp : 0 < t := Nat.cast_pos.mp (lt_trans (by positivity) pt)
  obtain ⟨u,v⟩ := max_lt_iff.mp ((div_lt_iff₀ g).mp pt)
  refine ⟨_,‹_›,_,_,_,hm,sup,t*(e*l),by positivity,?_⟩
  have ev (c : ℝ) : ∀ᶠ n : ℕ in atTop, 4*c ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h, eventually_all.mpr (fun v : s ↦ hs v v.2),
    ev (w * Real.log (s.card+1)), ev (max (w*Real.log 2) 0),
    rate_gap 2 (by positivity) u, rate_gap 2 g v] with n hn hs c f u v
  obtain ⟨z,cl,g,sy⟩ := hn
  rw [mul_pow, mul_pow]
  refine split_cheap (affordable_local (ho.pow n) (fun v hv ↦ hs ⟨v,hv⟩)
    (fun G ↦ ?_)) (fun G ↦ ?_) sy g ?_ cl (by positivity) ?_
  · linarith only [c]
  · linarith only [f,Nat.cast_nonneg (α := ℝ) n]
  · simpa using! Boxed.words (fun _ : Fin n ↦ b)
  · rw [Nat.cast_pow,Nat.cast_pow, ← mul_pow]
    linarith only [u,v]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
