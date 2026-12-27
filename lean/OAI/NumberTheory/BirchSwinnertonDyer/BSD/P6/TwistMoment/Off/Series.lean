module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Off.Phases

/-!
# Nonzero-frequency series

For each frequency and pair of characters after phase expansion, the
part away from M, a and the frequency. Euler product, normal correction,
primitive twist and convexity. Assemble with the finite part to continue
the original series.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.TwistMoment.Off

open scoped Real Complex Topology Classical

variable {s : Setup} {ℓ : ℤ} {j : ℕ+}

/-- Series continuation with bound to the right of x.
Agreement required only on `1 < z.re`, our initial line will be 2. -/
def Continues {ι : Type*} (f : ℂ → ι → ℂ) (x : ℝ) (cost : ℂ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z, 1 < z.re → HasSum (f z) (F z)) ∧
    ∀ z, x ≤ z.re → DifferentiableAt ℂ F z ∧ Tab (F z) (cost z)

section Correction
open Globe

/-- Unramified correction outside D. -/
private def fac (g : Globe) (D : ℕ+) (p : Nat.Primes) (w : ℂ) :=
  if (pp p).Coprime D then
    (1 + g.a (pp p) * localX p w) * g.poly p w
  else 1

private def prod (g : Globe) (D : ℕ+) (w : ℂ) :=
  ∏' p, fac g D p w

private def Bounded (g : Globe) (D : ℕ+) :=
  ∀ p : Nat.Primes, (pp p).Coprime D → ‖g.a (pp p)‖ ≤ 2 ∧ ‖g.det p‖ ≤ 1

private lemma local_bound {g : Globe} {D : ℕ+} (b : Bounded g D)
    (p : Nat.Primes) (w : ℂ) (hw : 0 ≤ w.re) :
    Tab (fac g D p w - 1) (7 + (-1-2*w.re)*ht (pp p)) := by
  unfold fac
  split
  · rename_i hp
    obtain ⟨ha,hd⟩ := b p hp
    have hx : ‖localX p w‖ ≤ 1 := (x_tab p w).le.trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ht_nonneg _)))
    rw [poly, show (1 + _)*(1 - _ + _) - 1 =
      (g.det p + -(g.a (pp p)*g.a (pp p)) + g.a (pp p) * localX p w * g.det p) *
        (localX p w * localX p w) by ring]
    refine Tab.mul ?_ (((x_tab p w).mul (x_tab p w)).mono (by linarith))
    unfold Tab
    calc
      _ ≤ (‖g.det p‖ + ‖g.a (pp p)‖*‖g.a (pp p)‖) +
           ‖g.a (pp p)‖*‖localX p w‖*‖g.det p‖ := by
            refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans ?_) ?_)
            · rw [norm_neg,norm_mul]
            · rw [norm_mul,norm_mul]
      _ ≤ 1 + 2*2 + 2*1*1 := by gcongr
      _ ≤ _ := by linarith [le_fee 7]
  · rw [sub_self]
    exact tab_zero _

private lemma prod_tab {η : ℝ} (he : 0 < η) :
    ∃ C, ∀ g D, Bounded g D → ∀ w : ℂ, η ≤ w.re →
      HasProd (fun p => fac g D p w) (prod g D w) ∧
      DifferentiableAt ℂ (prod g D) w ∧ Tab (prod g D w) C := by
  have pays : Pays (fun p => 7 + (-1-η)*ht (pp p)) :=
    ((pays_ht _ (by linarith)).comp pp pp_inj).const_add _
  refine ⟨_,fun g D b w hw =>
    pays.normal (f := fac g D)
      (isOpen_lt (continuous_const (y:=η/2)) Complex.continuous_re) ?_ ?_
      w (show η/2 < w.re by linarith)⟩
  · intro p w hw
    change η/2 < w.re at hw
    exact (local_bound b p w (by linarith)).mono
      (by nlinarith [ht_nonneg (pp p)])
  · intro p w _
    unfold fac
    split
    · unfold poly localX
      fun_prop
    · exact differentiableAt_const _

private lemma prod_id {g : Globe} {D : ℕ+} {w : ℂ}
    (hp : HasProd (fun p => fac g D p w) (prod g D w))
    (hw : 1 < w.re) :
    HasProd (fun p => if (pp p).Coprime D then
      1 + g.a (pp p) * localX p w else 1)
      (prod g D w * (g.cut D w * g.std w)) := by
  refine (hp.mul (g.cut_euler D hw)).congr_fun fun p => ?_
  unfold fac
  split
  · rw [mul_assoc, mul_inv_cancel₀, mul_one]
    exact left_ne_zero_of_mul ((g.poly_series p hw).symm ▸ one_ne_zero)
  · rw [mul_one]

end Correction

variable (s : Setup) (ℓ : ℤ)
  (ψ : DirichletCharacter ℂ s.M0) (w : Bool)

private def seed (z : ℂ) (c : ℕ+) :=
  if Squarefree c.val then s.L c * ξ s ℓ ψ w c * cexp ((-1-z)*ht c)
  else 0

def hard (a : ℕ+) (z : ℂ) (c : ℕ+) :=
  if c.Coprime (a*s.M0) ∧ Squarefree c.val then
    s.L c * ξ s ℓ ψ w c * cexp ((-1-z)*ht c)
  else 0

private lemma seed_one (z) : seed s ℓ ψ w z 1 = 1 := by
  simp [seed,s.one,ξ_one]

private lemma seed_mul (z) {a b : ℕ+} (h : a.Coprime b) :
    seed s ℓ ψ w z (a*b) = seed s ℓ ψ w z a * seed s ℓ ψ w z b := by
  simp only [seed, PNat.mul_coe, Nat.squarefree_mul_iff, PNat.coprime_coe, h, true_and,
    ξ_mul, s.mult h, ht_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  by_cases ha : Squarefree a.val
  · by_cases hb : Squarefree b.val
    · simp only [ha,hb,and_self,_root_.ite_true]
      ring
    · simp [hb]
  · simp [ha]

private lemma seed_sum {z : ℂ} (hz : 1 < z.re) :
    Summable (seed s ℓ ψ w z) := by
  obtain ⟨C,h⟩ := s.growth 0.5 (by norm_num)
  refine ((pays_ht (-1.5) (by norm_num)).const_add C).summable fun c => ?_
  unfold seed
  split
  · refine (((h c).mul (ξ_tab ..)).mul (tab_exp _)).mono ?_
    simp
    nlinarith [ht_nonneg c]
  · exact tab_zero _

private lemma seed_prime {z : ℂ} (hz : 1 < z.re) (p : Nat.Primes) :
    ∑' k : ℕ, seed s ℓ ψ w z (pp p ^ k) =
      1 + s.L (pp p) * ξ s ℓ ψ w (pp p) * Globe.localX p (z+1/2) := by
  have hs : Summable (fun k : ℕ => seed s ℓ ψ w z (pp p ^ k)) :=
    (seed_sum s ℓ ψ w hz).comp_injective (pp_pow_inj p)
  rw [hs.tsum_eq_zero_add]
  rw [pow_zero,seed_one,tsum_eq_single 0,pow_one]
  · have sf : Squarefree (pp p).val := (Nat.prime_iff.mp p.prop).squarefree
    rw [seed,_root_.ite_eq_left sf,
      Globe.localX, show -1/2-(z+1/2) = -1-z by ring]
  · intro k hk
    refine _root_.ite_eq_right fun h => ?_
    have := ((Nat.squarefree_pow_iff p.prop.ne_one (Nat.succ_ne_zero k)).mp h).2
    omega

private lemma hard_sum {z : ℂ} (hz : 1 < z.re) (a : ℕ+) (g : Globe)
    (hg : ∀ p, (pp p).Coprime (a*s.M0*j) →
      g.a (pp p) = s.L (pp p) * ξ s ℓ ψ w (pp p))
    (hp : HasProd (fun p => fac g (a*s.M0*j) p (z+1/2)) (prod g (a*s.M0*j) (z+1/2))) :
    HasSum (fun c : Hard j => hard s ℓ ψ w a z c.1)
      (prod g (a*s.M0*j) (z+1/2) *
        (g.cut (a*s.M0*j) (z+1/2) * g.std (z+1/2))) := by
  have u := seed_sum s ℓ ψ w hz
  have v := maskSeries (a*s.M0*j) u (seed_one ..) (seed_mul s ℓ ψ w z)
  rw [(prod_id hp (by simp; linarith)).unique (v.congr_fun fun p => by
        split
        · rw [seed_prime _ _ _ _ hz, hg p (by assumption)]
        · rfl)]
  apply mask_hard.mp
  refine (mask_sum _ u).hasSum.congr_fun fun c => ?_
  simp only [mask,hard,seed,cp_mul₂]
  split_ifs <;> first | rfl | tauto

private lemma primitive (h : s.Panorama) (hℓ : ℓ = j ∨ ℓ = -j) (a : ℕ+) :
    ∃ g : Globe,
      ht g.N ≤ 8 * ht s.M0 + 2 * ht j ∧ g.Shadows s ∧
      Bounded g (a*s.M0*j) ∧
      ∀ p, (pp p).Coprime (a*s.M0*j) →
        g.a (pp p) = s.L (pp p) * ξ s ℓ ψ w (pp p) := by
  obtain ⟨q,sf,qm,dv,φ,e⟩ := induced s hℓ ψ w
  obtain ⟨g,d,_,sh,hg⟩ := h.broad q sf qm φ
  refine ⟨g, (ht_le d).trans ?_, sh, fun p hp => ?_, fun p hp => ?_⟩
  · rw [ht_mul,ht_pow,ht_pow]
    push_cast
    linarith [ht_le dv]
  · have pm := (cp_mul₂.mp (cp_mul₂.mp hp).1).2
    constructor
    · refine (sh _ pm).trans ((s.divisor _).trans ?_)
      have := dd_prime p 1
      rw [pow_one] at this
      rw [this]
      norm_num
    · rw [(hg p pm).2,norm_pow]
      have u := cp_mul₂.mpr ⟨pm,(cp_mul₂.mp hp).2⟩
      change ‖chi q (pp p) * φ (pp p)‖ ^ 2 ≤ 1
      rw [← e _ u]
      exact pow_le_one₀ (norm_nonneg _) (by simpa using (ξ_tab s ℓ ψ w (pp p)).le)
  · rw [mul_assoc] at hp
    have u := (cp_mul₂.mp hp).2
    rw [(hg p (cp_mul₂.mp u).1).1,e _ u,mul_assoc]
    rfl

lemma hard_continues (h : s.Panorama) {η : ℝ} (he : 0 < η) (hs : η < 1/2) :
    ∃ C, ∀ {ℓ : ℤ} {j : ℕ+}, (ℓ = j ∨ ℓ = -j) → ∀ a ψ w,
      Continues (fun z (c : Hard j) => hard s ℓ ψ w a z c.1)
        (-1/2+η)
        (fun z => C + η/2*ht a + (1/2+η/2)*ht j + 1/2*wind z.im) := by
  obtain ⟨A,bound⟩ := prod_tab he
  obtain ⟨B,cut⟩ := Globe.cut_tab (half_pos he)
  obtain ⟨C,convex⟩ := Globe.convexity s (b:=1/2+η) (by linarith) (by linarith)
  refine ⟨A+B+C + (2+η/2)*ht s.M0, ?_⟩
  intro ℓ j hℓ a ψ w
  obtain ⟨g,d,sh,b,u⟩ := primitive s ℓ ψ w h hℓ a
  let D := a*s.M0*j
  have hb := bound g D b
  refine ⟨fun z => prod g D (z+1/2) * (g.cut D (z+1/2) * g.std (z+1/2)),
    fun z hz => hard_sum s ℓ ψ w hz a g u (hb _ (by simp; linarith)).1,
    fun z hz => ?_⟩
  have lo : η ≤ (z+1/2).re := by simp; linarith
  obtain ⟨_,df,c⟩ := hb _ lo
  constructor
  · exact (df.mul ((g.diff_cut D _).mul (g.diff_std _))).comp
      (f:=fun z => z + 1 / 2) z (by fun_prop)
  · refine (c.mul ((cut g D _ (he.le.trans lo)).mul (convex g sh _ ((show
      -(1/2+η) ≤ η by linarith).trans lo)))).mono ?_
    have r := mul_le_mul_of_nonneg_right
      (show max 0 (1/2+η-(z+1/2).re) ≤ 1/2 by exact max_le (by norm_num) (by linarith))
      (show 0 ≤ ht g.N / 2 + wind z.im by linarith [ht_nonneg g.N, wind_nonneg z.im])
    rw [show (z+1/2).im = z.im by simp, show ht D = _ from ht_mul .., ht_mul]
    linarith

end BSD.P6.TwistMoment.Off

/-! ## Assembly -/

namespace BSD.P6.TwistMoment.Off

open scoped Real Complex Topology Classical

variable (s : Setup) (a : ℕ+) (ℓ : ℤ)

/-- Common exponential part in the n-series. -/
def twist (z : ℂ) (n : ℕ+) (x : ℂ) :=
  if n.Coprime (a*s.M0) then
    s.L n * chi n (s.κ * s.M0) * x * G ℓ n *
      cexp ((-1-z)*ht n)
  else 0

def term (z : ℂ) (n : ℕ+) :=
  twist s a ℓ z n (spark s a ℓ n)

lemma term_exp (z : ℂ) (n : ℕ+) :
    term s a ℓ z n = term s a ℓ 0 n * cexp (-z*ht n) := by
  unfold term twist
  split
  · rw [mul_assoc _ _ (cexp (-z * _)), ← Complex.exp_add]
    ring_nf
  · rw [zero_mul]

private lemma twist_bound {η : ℝ} (he : 0 < η) :
    ∃ C, ∀ a ℓ z n x, ‖x‖ ≤ 1 →
      Tab (twist s a ℓ z n x) (C + (-1/2+η-z.re)*ht n) := by
  obtain ⟨C,h⟩ := s.growth _ he
  refine ⟨C,fun a ℓ z n x hx => ?_⟩
  unfold twist
  split
  · refine (((((h _).mul (tab_chi ..)).mul (tab_unit hx)).mul (G_tab ..)).mul
      (tab_exp _)).mono ?_
    simp
    linarith
  · exact tab_zero _

lemma term_zero_bound : ∃ C, ∀ a ℓ n, Tab (term s a ℓ 0 n) C := by
  obtain ⟨C,h⟩ := twist_bound s (η := 1/2) (by norm_num)
  refine ⟨C,fun a ℓ n => ?_⟩
  exact (h a ℓ 0 n _ (eNorm _).le).mono (by simp; linarith)

private lemma expand_term (b : DirichletCharacter ℂ s.M0 → ℂ)
    (hb : ∀ n, n.Coprime s.M0 → spark s a ℓ n = ∑ ψ, b ψ * ψ n)
    (z n) : term s a ℓ z n = ∑ ψ, b ψ * twist s a ℓ z n (ψ n) := by
  unfold term twist
  split
  · rename_i h
    rw [hb n (cp_mul₂.mp h).2, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  · simp

variable (ψ : DirichletCharacter ℂ s.M0)

private def soft (w : Bool) (z : ℂ) (r : ℕ+) :=
  twist s a ℓ z r (ψ r) * amp r w

private lemma split_term {j} (hℓ : ℓ = (j : ℕ+) ∨ ℓ = -(j : ℤ))
    (z : ℂ) (r c : ℕ+) (rc : r.Coprime c) (cj : c.Coprime j) :
    twist s a ℓ z (r*c) (ψ (r*c : ℕ+)) =
      ∑ w, soft s a ℓ ψ w z r * hard s ℓ ψ w a z c := by
  by_cases hr : r.Coprime (a*s.M0); swap
  · simp [soft,twist,cp_mul₁,hr]
  by_cases hc : c.Coprime (a*s.M0); swap
  · simp [twist,cp_mul₁,hard,hc]
  have ro := cp_odd s.eight (cp_mul₂.mp hr).2
  have co := cp_odd s.eight (cp_mul₂.mp hc).2
  rw [twist,_root_.ite_eq_left (cp_mul₁.mpr ⟨hr,hc⟩), G_crt _ ro co rc]
  by_cases sf : Squarefree c.val; swap
  · have zc : G ℓ c = 0 := by_contra fun ne => sf (G_hard hℓ cj ne)
    simp [zc,hard,sf]
  rw [G_sf _ co sf, mul_assoc (G ℓ r), mul_right_comm (phase c), rotate ro co,
    Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [soft,twist,_root_.ite_eq_left hr,hard,_root_.ite_eq_left ⟨hc,sf⟩,s.mult rc,mul_chi,
      ξ, chi_mul c _ ℓ, mul_assoc (sign w), chi_mul c (sign w),
      ht_mul,Complex.ofReal_add,mul_add,Complex.exp_add,
      PNat.mul_coe,Nat.cast_mul,map_mul]
  ring

private lemma tab_sum {ι : Type} [Fintype ι] {f : ι → ℂ} {A B : ℝ}
    (a : (Fintype.card ι : ℝ) ≤ rexp A) (h : ∀ i, Tab (f i) B) :
    Tab (∑ i, f i) (A+B) := by
  refine (norm_sum_le_of_le _ fun i _ => (h i).le).trans ?_
  simpa [Real.exp_add] using mul_le_mul_of_nonneg_right a (Real.exp_pos B).le

private lemma soft_continues {η : ℝ} (he : 0 < η) :
    ∃ C, ∀ {ℓ : ℤ} {j : ℕ+}, (ℓ = j ∨ ℓ = -j) → ∀ a ψ w,
      Continues (fun z (r : SoftPart j) => soft s a ℓ ψ w z r.1)
        (-1/2+η) (fun _ => C + η/2*ht j) := by
  obtain ⟨A,b⟩ := twist_bound s he
  obtain ⟨B,c⟩ := tau_exp (show 0 < η/4 by positivity)
  refine ⟨A+B, ?_⟩
  intro ℓ j hℓ a ψ w
  let : Fintype (Factor (j^2)) := Fintype.ofFinite _
  refine ⟨fun z => ∑ i : Factor (j^2), soft s a ℓ ψ w z i.d, fun z _ => ?_, fun z hz => ?_⟩
  · refine listVia (hasSum_fintype _)
      (fun i => ⟨i.d, ⟨2,dv i.eq⟩⟩)
      (fun _ _ h => Factor.ext (congrArg Subtype.val h)) ?_ (fun _ => rfl)
    intro r ne
    have dv := G_soft hℓ r.2 (fun e => ne (by simp [soft,twist,e]))
    obtain ⟨x,e⟩ := dv
    exact ⟨⟨_,x,e.symm⟩,rfl⟩
  · refine ⟨DifferentiableAt.fun_sum fun i _ => ?_, (tab_sum
      (A:=B+η/4*ht (j^2)) (B:=A) ?_ ?_).mono ?_⟩
    · unfold soft twist
      split <;> fun_prop
    · rw [← Finset.card_univ]
      exact (Nat.cast_le.mpr (card_fee _ Factor.d (fun _ _ _ _ h => Factor.ext h) _
        (fun i _ => dv i.eq))).trans (c _)
    · intro i
      refine ((b a ℓ z _ _ (ψ.norm_le_one _)).mul (amp_tab ..)).mono ?_
      nlinarith [ht_nonneg i.d]
    · rw [ht_pow]; push_cast; linarith

private lemma times {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ} {x y : ℂ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma term_continues (h : s.Panorama) {η : ℝ} (he : 0 < η) (hs : η < 1/2) :
    ∃ C, ∀ {ℓ : ℤ} {j : ℕ+}, (ℓ = j ∨ ℓ = -j) → ∀ a,
      Continues (term s a ℓ) (-1/2+η)
        (fun z => C + η*ht a + (1/2+η)*ht j + 1/2*wind z.im) := by
  obtain ⟨A,ca⟩ := soft_continues s he
  obtain ⟨B,cb⟩ := hard_continues s h he hs
  refine ⟨Fintype.card (DirichletCharacter ℂ s.M0) + Fintype.card Bool + (A+B), ?_⟩
  intro ℓ j hℓ a
  obtain ⟨b,bs,e⟩ := expand s a ℓ
  choose F f₁ f₂ using ca hℓ a
  choose H g₁ g₂ using cb hℓ a
  refine ⟨fun z => ∑ ψ, b ψ * ∑ w, F ψ w z * H ψ w z,
    fun z hz => ?_, fun z hz => ?_⟩
  · apply (Equiv.ofBijective _ (soft_split j)).hasSum_iff.mp
    have k ψ w := times (f₁ ψ w _ hz) (g₁ ψ w _ hz)
    refine (hasSum_sum fun ψ _ =>
      (hasSum_sum fun w _ => k ψ w).mul_left (b ψ)).congr_fun ?_
    rintro ⟨r,c⟩
    change term s a ℓ z (r.1*c.1) = _
    rw [expand_term s a ℓ b e]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [split_term s a ℓ ψ hℓ z _ _ (r.2.cp c.2) c.2]
  · have r ψ w := f₂ ψ w z hz
    have c ψ w := g₂ ψ w z hz
    refine ⟨.fun_sum fun ψ _ => (differentiableAt_const _).mul
      (.fun_sum fun w _ => (r ψ w).1.mul (c ψ w).1), ?_⟩
    refine (tab_sum (le_fee _) (fun ψ => (bs ψ).mul
      (tab_sum (le_fee _) (fun w => (r ψ w).2.mul (c ψ w).2)))).mono ?_
    nlinarith [ht_nonneg a]

end BSD.P6.TwistMoment.Off

end OAI.NumberTheory.BirchSwinnertonDyer
