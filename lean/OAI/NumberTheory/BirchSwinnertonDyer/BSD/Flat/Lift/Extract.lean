module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Signs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Modular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Diagonal

/-!
# Extracting a boundary comparison

Fix integral nonzero boundary tensors d,y. To prove that y supplies d,
we do the following, for each required precision index.

* Build an interior array x supplying many copies of d.
* Show each high power of x is a linear combination of two very
  small (archimedean) arrays, agreeing modulo the integral lattice
  with arrays costing, at the boundary, less than y to a matching power.
* Round coefficients to the integral lattice and use sign decomposition.
* This gives the input for diagonal lifting.

To say something costs at most r at the boundary we only bound the cost
of every restriction back to boundary parties; this permits sums without
tracking any width of the interior.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open NumberField H

variable {P Q K I : Type} [Field K] {a b r w : ℝ}

lemma price_smul {x : Ten P K} {F : TF P K} (h : F.Triv) (c : K) :
    F (c • x) ≤ F x := by
  rw [F.apply_smul, h]
  exact add_le_of_nonpos_left (LogVal.trivial_le c)

def Safe (i : P → Q) (F : TF P K) (x : Ten Q K) (a : ℝ) : Prop :=
  ∀ (B : Box P) (k : Ker x.toBox (B.push i) K),
    F (B.tensor (k.act x.val)) ≤ a

variable {i : P → Q} {F : TF P K} {x : Ten Q K}

lemma Safe.mono (h : Safe i F x a) (e : a ≤ b) : Safe i F x b :=
  fun _ k ↦ (h _ k).trans (WithBot.coe_le_coe.mpr e)

lemma Safe.of_extension (G : TF Q K) (h : G.Triv) (g : G.pull i = F)
    (p : G x ≤ a) : Safe i F x a :=
  fun _ k ↦ by rw [← g]; exact (h.monotone ⟨k,rfl⟩).trans p

lemma Safe.smul (h : Safe i F x a) (tr : F.Triv) (c : K) : Safe i F (c • x) a := by
  intro B k
  change F (B.tensor (k.act (c • x.val))) ≤ _
  rw [Ker.act_smul]
  exact (price_smul tr _).trans (h B k)

variable [Finite P]

lemma price_sum [Fintype I] {B : Box P} (v : I → B.I → K)
    (h : ∀ j, F (B.tensor (v j)) ≤ a) {d}
    (hd : 1 ≤ d) (e : (Fintype.card I : ℝ) ≤ d) :
    F (B.tensor (∑ j, v j)) ≤ ↑(a + F.width (full P) * Real.log d) := by
  refine (F.sum_le B.on_full _ v (fun j _ ↦ h j)).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe, Finset.card_univ]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (F.width_nonneg _))
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card I)).eq_or_lt with hz|hz
  · rw [← hz, Real.log_zero]; exact Real.log_nonneg hd
  exact Real.log_le_log hz e

lemma safe_sum [Fintype I] {B : Box Q} (v : I → B.I → K)
    (h : ∀ j, Safe i F (B.tensor (v j)) a) {d}
    (hd : 1 ≤ d) (e : (Fintype.card I : ℝ) ≤ d) :
    Safe i F (B.tensor (∑ j, v j)) (a + F.width (full P) * Real.log d) := by
  intro C k
  change F (C.tensor (k.act (∑ j, v j))) ≤ _
  rw [Ker.act_sum]
  exact price_sum _ (fun j ↦ h j C k) hd e

structure TestPoint (P K : Type) [Finite P] [Field K] (w : ℝ) where
  F : TF P K
  mod : F.Modular
  width : F.width (full P) = w

def Affordable (i : P → Q) (x : Ten Q K) {w} (p : TestPoint P K w → ℝ) : Prop :=
  ∃ v, Whole (x.val - v) ∧ ∀ G, Safe i G.F (x.tensor v) (p G)

variable {p : TestPoint P K w → ℝ} {A D : ℝ}

def RoundedBy (K : Type) [Field K] (A : ℝ) :=
  ∀ s : K, ∃ z, IsIntegral ℤ z ∧ ∀ σ : K →+* ℂ, ‖σ (s-z)‖ ≤ A

lemma Affordable.round_term {d : K} (h : Affordable i x p) (hd : IsIntegral ℤ d)
    (clear : Whole (d • x.val)) (round : RoundedBy K A)
    {B : Box P} {u} (t : Tidy x (B.push i) r u) :
    ∃ v, Torus (A*r) (u-v) ∧ Whole (d • v) ∧ ∀ G, G.F (B.tensor v) ≤ p G := by
  obtain ⟨v,hv,safe⟩ := h
  obtain ⟨k,s,hk,sm,rfl⟩ := t
  obtain ⟨z,hz,e⟩ := round s
  refine ⟨z • k.act v, ⟨_,?_, sm.smul e⟩, ?_, fun G ↦ ?_⟩
  · rw [sub_smul, sub_sub_sub_cancel_left, ← smul_sub]
    refine Whole.smul ?_ hz
    rw [← show k.act (x.val-v) = k.act x.val - k.act v from
      map_sub (AddMonoidHom.mk' k.act k.act_add) x.val v]
    exact hv.act hk
  · rw [smul_comm, ← Ker.act_smul]
    refine Whole.smul (Whole.act hk ?_) hz
    simpa [smul_sub] using clear.sub (hv.smul hd)
  · exact (price_smul G.mod.triv z).trans (safe G B k)

def Clean (i : P → Q) {w} (p : TestPoint P K w → ℝ) (d : ℕ)
    (B : Box Q) (r : ℝ) (u : B.I → K) :=
  ∃ x, Affordable i x p ∧ Whole ((d:K) • x.val) ∧ Tidy x B r u

lemma Clean.convert {d : ℕ} (round : RoundedBy K A)
    {B : Box P} {u} (t : Combo (Clean i p d (B.push i) r) D a u)
    (hD : 1 ≤ D) (hr : 0 ≤ A*r) :
    ∃ v, Torus (a+D*(A*r)) (u-v) ∧ Whole ((d:K) • v) ∧
      ∀ G, G.F (B.tensor v) ≤ (↑(p G + w * Real.log D) : WithBot ℝ) := by
  obtain ⟨J,_,f,e,g,t⟩ := t
  choose _ h c z using g
  choose v hv cv pv using fun j ↦ (h j).round_term (isIntegral_natCast (R := ℤ) d) (c j) round (B := B) (z j)
  refine ⟨∑ j, v j, ?_, ?_, fun G ↦ ?_⟩
  · have H := Torus.sum hv
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_sub_distrib] at H
    simpa using t.add (H.mono (mul_le_mul_of_nonneg_right e hr))
  · rw [Finset.smul_sum]
    exact Whole.sum cv
  · simpa only [G.width] using price_sum v (fun j ↦ pv j G) hD e

lemma clean_iso {d} {y z : Ten Q K} (e : y.Iso z) (s : K)
    (h : Combo (Clean i p d z.toBox r) D a (s • z.val)) :
    Combo (Clean i p d y.toBox r) D a (s • y.val) := by
  rw [show s • y.val = (s • z.val) ∘ e from
    funext fun i ↦ congrArg (s * ·) (e.val_eq i).symm]
  refine h.map (fun v ↦ v ∘ e) (fun _ _ ↦ rfl) (fun _ g _ ↦ g _) (fun _ g _ ↦ g _) ?_
  rintro _ ⟨x,h,cl,k,c,hk,g,rfl⟩
  let l : Ker x.toBox y.toBox K :=
    ⟨fun i j ↦ k.val i (e j), k.sep.comp (F := x.fmt.prod y.fmt)
      (fun p ↦ (p.1,e p.2)) (fun _ _ _ h ↦ ⟨h.1,e.agrees_iff.mpr h.2⟩)⟩
  exact ⟨x,h,cl,l,c,fun _ _ ↦ hk .., fun _ ↦ g _,rfl⟩

variable [NumberField K]

lemma torus_to_error {u v : I → K} {n : ℕ}
    (h : Torus ((2^n)⁻¹^2) (((2:K)^n)⁻¹ • u - v)) :
    Error n (u - (2:K)^n • v) := by
  obtain ⟨z,e,g⟩ := h
  refine ⟨_,e,?_⟩
  have nz : (2:K)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [smul_sub, smul_sub, smul_inv_smul₀ nz, sub_sub_cancel]
  refine (g.smul (b := 2^n) (fun σ ↦ by simp [map_ofNat])).mono ?_
  rw [sq,mul_inv_cancel_left₀ (by positivity)]

lemma clear_nat [Finite I] (v : I → K) :
    ∃ d : ℕ, 0 < d ∧ Whole ((d:K) • v) := by
  obtain ⟨s,hs,h⟩ := scalar_whole v
  have hs' : IsAlgebraic ℤ (s⁻¹) := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ _)
  obtain ⟨z,z0,g⟩ := hs'.exists_integral_multiple
  have hd : Whole ((z:K) • v) := by
    rw [← inv_mul_cancel_right₀ hs (z:K), ← smul_smul]
    exact h.smul (by simpa using g)
  refine ⟨z.natAbs, by positivity, ?_⟩
  rcases Int.natAbs_eq z with e|e
  · nth_rw 1 [e] at hd
    simpa using hd
  · nth_rw 1 [e] at hd
    simpa using hd.neg

variable [Places K]

structure Spark (i : P → Q) {w} (p : TestPoint P K w → ℝ)
    (d : ℕ) (a : ℝ) (x : Ten Q K) : Prop where
  aff : Affordable i x p
  clear : Whole ((d:K) • x.val)
  size (v) : archNorm v x.val ≤ a

def Two (i : P → Q) {w} (p : TestPoint P K w → ℝ)
    (d : ℕ) (a : ℝ) (x : Ten Q K) : Prop :=
  ∃ y z, Spark i p d a (x.tensor y) ∧ Spark i p d a (x.tensor z) ∧
    ∃ c : K, x.val = y + c • z

lemma Two.tame [Finite Q] {d} (h : Two i p d a x)
    {b : Box Q} (hr : 0 ≤ r)
    (bound : Nat.card b.I * (Nat.card (IPlace K) * a^2) ≤ r^2)
    {m : ℕ} (hm : Nat.card x.I < 2^m)
    {u : b.I → K} (t : Term x b u) :
    Combo (Clean i p d b r) (2*(m:ℝ)^Nat.card Q) 0 u := by
  obtain ⟨y,z,hy,hz,c,e⟩ := h
  obtain ⟨k,s,hk,rfl⟩ := t
  have H (v) (h : Spark i p d a (x.tensor v)) (g : K) :
      Combo (Clean i p d b r) ((m:ℝ)^Nat.card Q) 0 (g • k.act v) :=
    (term_tame h.size hr bound hm ⟨k,g,hk,rfl⟩).mp (fun _ t ↦ ⟨_,h.aff,h.clear,t⟩)
  rw [e, Ker.act_add, Ker.act_smul, smul_add, smul_smul, two_mul]
  simpa using (H _ hy s).add (H _ hz (s*c))

theorem supply_tame [Finite Q] {x y : Ten Q K} (h : x.Supplies y)
    {p : ℕ → TestPoint P K w → ℝ} {l : ℕ}
    (hx : ∀ᶠ n : ℕ in atTop, Two i (p n) (l^n) (a^n) (x^n))
    (ha : 0 < a) (hr : 0 < r) {B} (hb : 0 < B) (by' : (Nat.card y.I : ℝ) ≤ B)
    (gap : B * a^2 < r^2)
    {c e} (hc : 1 < c) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ s : K,
      Combo (Clean i (p n) (l^n) (y^n).toBox (r^n)) (c^n) (e^n) (s • (y^n).val) := by
  obtain ⟨d,hd,dc⟩ := exists_between hc
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Nat.card x.I) (show (1:ℕ)<2 by decide)
  have d0 : 0 < d := by linarith
  filter_upwards [eventually_gt_atTop 0, h.2 d hd e he, rate_gap (Nat.card (IPlace K))
    (by positivity) gap, ((cheap_const 2).mul (((cheap_const (k:ℝ)).mul cheap_id).pow
      (Nat.card Q))).absorb d0 dc, hx] with n hn h g cost hx s
  have hm : Nat.card (x^n).I < 2^(k*n) := by
    change Nat.card (Fin n → x.I) < _
    rw [Nat.card_fun, Nat.card_fin, pow_mul]
    gcongr
  refine ((h n le_rfl s).split (by positivity)
    (fun _ ↦ hx.tame (by positivity) ?_ hm)).mono (by rwa [Nat.cast_mul, mul_comm]) le_rfl
  change (Nat.card (Fin n → y.I) : ℝ) * _ ≤ _
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, mul_left_comm, pow_right_comm, pow_right_comm r,
    ← mul_pow]
  exact le_trans (by gcongr) g

/-- Interior witnesses for the boundary comparison at arch radius R. -/
def Interior (w : ℝ) (d y : Ten P K) (R : ℝ) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (i : P → Q) (M : ℕ) (x : Ten Q K),
    0 < M ∧ x.Supplies ((d^M).push i) ∧
    ∃ l : ℕ, 0 < l ∧ ∀ᶠ n : ℕ in atTop,
      Two i (fun G : TestPoint P K w ↦ n * (M * G.F.real y - 1))
        (l^n) ((R^M)^n) (x^n)

variable {d y : Ten P K}

lemma interior_lift (hw : 0 < w) (hy : y.NZ) (h : ∀ R, 0 < R → Interior w d y R) :
    Liftable y d := by
  intro k _ j _
  let c := Real.exp (1/w)
  have hc : 1 < c := Real.one_lt_exp_iff.mpr (by positivity)
  have c0 : 0 < c := by linarith
  let r := ((2^k)⁻¹^2 / c) / 2
  have r0 : 0 < r := by unfold r; positivity
  have rg : c*r < (2^k)⁻¹^2 := by
    rw [← lt_div_iff₀' c0]
    exact half_lt_self (by positivity)
  let B := 1 + (Nat.card d.I : ℝ)
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨q,q0,g⟩ := exists_between (show 0 < r^2/B by positivity)
  obtain ⟨Q,_,i,M,x,hm,sup,l,hl,aff⟩ := h (√q) (by positivity)
  have sz : B^M * ((√q)^M)^2 < (r^M)^2 := by
    rw [pow_right_comm, Real.sq_sqrt q0.le, ← mul_pow, pow_right_comm r]
    exact pow_lt_pow_left₀ ((lt_div_iff₀' hb).mp g) (by positivity) hm.ne'
  have cd : (Nat.card ((d^M).push i).I : ℝ) ≤ B^M := by
    change (Nat.card (Fin M → d.I) : ℝ) ≤ _
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow]
    unfold B; gcongr; linarith
  have tame := supply_tame sup aff (by positivity) (by positivity) (by positivity)
    cd sz hc (show 0 < (c*r)^M by positivity)
  obtain ⟨A,ha,round⟩ := rounded K
  have a0 : 0 ≤ A := by linarith
  have den : ∀ᶠ n : ℕ in atTop, l^j ≤ 2^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop _)
  have err := rate_gap (1+A) (by positivity)
    (pow_lt_pow_left₀ rg (by positivity) hm.ne')
  obtain ⟨n,⟨⟨tn,jn⟩,dn⟩,en⟩ := (((tame.and
    (eventually_ge_atTop j)).and den).and err).exists
  have nN : n ≤ M*n := Nat.le_mul_of_pos_left n hm
  specialize tn ((2:K)^(k*(M*n)))⁻¹
  rw [← Ten.push_pow] at tn
  have t := clean_iso ((Ten.Iso.powMul d M n).push i) _ tn
  obtain ⟨v,tv,cv,pv⟩ := Clean.convert round
    (B := (d^(M*n)).toBox) t (one_le_pow₀ hc.le) (by positivity)
  clear den err tame aff tn t round
  refine ⟨M*n,jn.trans nN, (2:K)^(k*(M*n)) • v, torus_to_error (tv.mono ?_),
    ⟨l^n,by positivity,?_,?_⟩, ?_⟩
  · conv_rhs => rw [pow_mul, ← inv_pow, pow_right_comm, pow_mul]
    rw [add_mul, one_mul] at en
    refine le_trans (add_le_add le_rfl ?_) en
    rw [mul_left_comm, ← pow_mul, ← pow_mul, mul_pow]
    gcongr; exact hc.le
  · rw [pow_right_comm]
    calc
      _ ≤ (2^n)^n := by gcongr
      _ ≤ _ := by rw [← pow_mul]; gcongr
  · rw [smul_comm]
    exact cv.smul ((show IsIntegral ℤ (2:K) by exact_mod_cast
      (isIntegral_natCast (R := ℤ) (B := K) 2)).pow _)
  · intro F m nf
    refine (price_smul (x := (d^(M*n)).tensor v) m.triv _).trans
      ((wbScale_le hw ..).mp ?_)
    let G : TestPoint P K w := ⟨_,m.scale w hw, by simp [nf.2]⟩
    change G.F _ ≤ G.F (y^(M*n))
    refine (pv G).trans ?_
    rw [← G.F.coe_real (hy.pow _), WithBot.coe_le_coe, TF.real_pow, Real.log_pow,
      show Real.log c = 1/w from Real.log_exp _, Nat.cast_mul]
    exact le_of_eq (by field_simp; ring)

theorem extract [Nonempty P] (hw : 0 < w)
    (hd : d.Integral) (hy : y.Integral) (yn : y.NZ)
    (h : ∀ R, 0 < R → Interior w d y R) :
    y.Supplies d :=
  diagonal hy yn hd (interior_lift hw yn h)

/-! ### Local-global criterion for affordability -/

def Local (i : P → Q) (v : FPlace K) (x : Ten Q K)
    {w} (p : TestPoint P K w → ℝ) : Prop :=
  ∃ t, BasicAt v (x.val - t) ∧ ∀ G, Safe i G.F (x.tensor t) (p G)

lemma affordable_local {s : Finset (FPlace K)}
    (ho : x.GoodOutside s) (hs : ∀ v ∈ s, Local i v x p) {q}
    (hq : ∀ G, p G + w * Real.log (s.card+1) ≤ q G) :
    Affordable i x q := by
  classical
  choose t h g using fun v : s ↦ hs v v.property
  have patch (v : FPlace K) :
      ∃ f : s → K, ∀ j, v.abs (x.val j - ∑ u, f u * t u j) ≤ 1 := by
    by_cases hv : v ∈ s
    · exact ⟨fun u ↦ if u = ⟨v,hv⟩ then 1 else 0, fun j ↦ by
        simpa using h ⟨v,hv⟩ j⟩
    · exact ⟨0, fun j ↦ by simpa using ho v hv j⟩
  obtain ⟨f,e⟩ := patch_lattice _ _ patch
  refine ⟨∑ v, f v • t v, fun j ↦ by simpa [Finset.sum_apply] using e j, fun G ↦ ?_⟩
  exact (safe_sum _ (fun v ↦ (g v G).smul G.mod.triv _) (d := (s.card:ℝ)+1) (by simp)
    (by simp)).mono (by rw [G.width]; exact hq G)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
