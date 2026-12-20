module

public import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Defs
import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Grid
import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Sparse

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Motion

open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Geo Knot
open scoped Classical
open Config (Flavor)
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Deck E}
  {K : Type} [Field K] {σ : Arch K}

private lemma one_le_temp (t : ℕ+) : 1 ≤ (t:ℝ) := by
  exact_mod_cast t.pos

section Splice

variable {P : Primer D K} {t : ℕ+} (p : Panel P (.arch σ) t)

private lemma dom {X Y : Type} [Fintype X] [Fintype Y]
    {V : Quad X Y → ℂ} (hv : Sparse V)
    (N : Layout D.S.Site (Quad X Y)) :
    p.price.val N V ≤ P.cold.val N V +
      (↑((2 * vol X + vol Y) / t):WithBot ℝ) := by
  by_cases h : V = 0
  · rw [h, p.price.val_zero]; exact bot_le
  rw [P.cold.val_eq_real _ h, p.price.val_eq_real _ h, ← WithBot.coe_add,
      WithBot.coe_le_coe]
  have int (z) : ∃ a : K, P.σ₀ a = V z ∧ σ a = V z := by
    rcases hv.sign z with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose f h₀ hσ using int
  have u := p.dom N f
  rw [show (Flavor.arch σ).emb P.σ₀ ∘ f = V from funext hσ,
      Primer.cost, show P.σ₀ ∘ f = V from funext h₀, Flavor.mass] at u
  apply u.trans
  apply add_le_add le_rfl
  rw [ite_eq_right (by change ¬ false = true; decide), finsum_eq_sum_of_fintype]
  change 1 / (t:ℝ) * log (∑ z, ‖V z‖) ≤ _
  rw [one_div, ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨z, hz⟩ : ∃ z, V z ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  have hp : 0 < ∑ z, ‖V z‖ :=
    Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨z, Finset.mem_univ _, norm_pos_iff.mpr hz⟩
  have hxy := (hp.trans_le hv.normSum).ne'
  apply (log_le_log hp hv.normSum).trans
  rw [log_mul (left_ne_zero_of_mul hxy) (right_ne_zero_of_mul hxy), log_pow]
  norm_num [vol]

private lemma catalyst_loss (t : ℕ+) {w cap x y : ℝ}
    (hw : w ≤ √(1 / (t:ℝ))) (h : cap ≤ log t / 2 ∨ w + 1/t ≤ 0)
    (hx : x ≤ cap) (hy : y ≤ exp x) (hy0 : 0 ≤ y) :
    (w + 1/t)*y ≤ 2 := by
  rcases h with h | h
  · have ht := one_le_temp t
    have ht' : 0 < √(t:ℝ) := by positivity
    have y' : y ≤ √(t:ℝ) := by
      refine hy.trans ((exp_le_exp.mpr (hx.trans h)).trans ?_)
      rw [exp_half, exp_log (by positivity)]
    rw [sqrt_div (by norm_num), sqrt_one] at hw
    have w' : w + 1/t ≤ 2 / √(t:ℝ) := by
      rw [show (2:ℝ) = 1+1 by norm_num, add_div]
      exact add_le_add hw (one_div_le_one_div_of_le ht' (sqrt_le_left (by positivity) |>.mpr
        (le_self_pow₀ ht (by decide))))
    exact (mul_le_mul w' y' hy0 (by positivity)).trans
      (div_mul_cancel₀ _ ht'.ne').le
  · exact (mul_nonpos_of_nonpos_of_nonneg h hy0).trans (by norm_num)


private lemma splice (site : Knot → D.S.Site) {τ d cap : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (hex : ExactSegment P.cold site τ d)
    (hw : P.cold.dist (site R) (site L) - p.price.dist (site R) (site L) ≤ √(1 / (t:ℝ)))
    (hc : cap ≤ 2 * t)
    (hm : cap ≤ log t / 2 ∨
      site L ∈ Set.range D.a.site ∧ site R ∈ Set.range D.a.site) :
    CanSplit p.price site τ cap 6 := by
  intro s X _ _ hx
  obtain ⟨Y,_,_,V,V',he,sv,sv',hy,hv,hv'⟩ :=
    sparse_splice (X:=X) P.cold hτ hex s
  have h : cap ≤ log t / 2 ∨
      P.cold.dist (site R) (site L) - p.price.dist (site R) (site L) + 1/t ≤ 0 := by
    refine hm.imp id ?_
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rw [← ha, ← hb, p.dist, P.step (.apt D.a b a),
      ite_eq_right (by change ¬ false = true; decide)]
    exact le_of_eq (by ring)
  have hloss := catalyst_loss t hw h hx hy (vol_nonneg Y)
  have hx' : vol X / t ≤ 2 := (div_le_iff₀ (by positivity)).mpr (hx.trans hc)
  have route (q) (U : Quad X Y → ℂ) (hs : Sparse U)
      (hr : Routes P.cold U site τ s 0 q) :
      Routes p.price U site τ s 6 q := by
    intro i j hj
    apply (dom p hs _).trans
    apply (add_le_add (hr i j hj) le_rfl).trans
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    simp only [div_eq_mul_inv] at hloss hx' ⊢
    linarith only [hloss,hx']
  exact ⟨Y, inferInstance, inferInstance, V, V', he, route L V sv hv, route R V' sv' hv'⟩

end Splice

section Geometry

variable {S : Scene} {τ : ℝ} {x y z : S.Site}

private def knot (x y z : S.Site) : Knot → S.Site
  | L => x
  | R => y
  | M => z

private lemma steps (hm : Scene.Mix τ x y z) : ∃ d : ℝ, ∀ i j,
    Scene.Step (knot x y z i) (knot x y z j) (|coord τ i - coord τ j| * d) := by
  cases hm with
  | apt a p q =>
    let g (i : Knot) := (1-coord τ i) • p + coord τ i • q
    have h (i) :
        knot (a.site p) (a.site q) (a.site ((1-τ) • p + τ • q)) i = a.site (g i) := by
      cases i <;> simp [knot,g,coord]
    refine ⟨‖q - p‖, fun i j => ?_⟩
    rw [h, h, ← Real.norm_eq_abs, ← norm_smul,
      show (coord τ i - coord τ j) • (q - p) = g i - g j by unfold g; module,
      ← dist_eq_norm_sub]
    exact Scene.Step.apt a _ _


private lemma zero_mix (hm : Scene.Mix 0 x y z) : z = x := by
  cases hm; simp

private lemma one_mix (hm : Scene.Mix 1 x y z) : z = y := by
  cases hm; simp

end Geometry

section Bounds

variable [NumberField K] {B : Board D K} {u : Ultrafilter ℕ+}
    (s : Sample B u (.arch σ))

private lemma distBound {I : Type} [Finite I] (g : I → D.S.Site) :
    ∃ H : ℝ, ∀ᶠ i in s.f.toFilter, ∀ a b, i.2.price.dist (g a) (g b) ≤ H := by
  obtain ⟨H,hH⟩ := (Set.finite_range (fun a => B.cold.dist 0 (g a) + 1)).bddAbove
  have h : ∀ᶠ i in s.f.toFilter, ∀ a, i.2.price.dist 0 (g a) ≤ H := by
    rw [eventually_all]
    intro a
    obtain ⟨w,x,hx⟩ := Scene.exists_site (g a)
    have hstep := Scene.Step.apt w 0 x
    rw [Scene.Apt.site_zero, hx] at hstep
    filter_upwards [s.step hstep] with i hi
    apply le_trans _ (hH ⟨a,rfl⟩)
    dsimp only
    rw [B.step hstep, ← sub_le_iff_le_add']
    apply (le_of_abs_le hi).trans
    exact (sqrt_le_left (by norm_num)).mpr
      (by rw [one_pow]; exact div_le_self (by norm_num) (one_le_temp _))
  refine ⟨H+H, h.mono fun i hi a b => ?_⟩
  apply (i.2.price.dist_triangle (g a) 0 (g b)).trans
  rw [i.2.price.dist_comm (g a)]
  exact add_le_add (hi a) (hi b)

private lemma logLimit (hu : u.toFilter ≤ atTop) :
    Tendsto (fun i : B.Packet (.arch σ) => log i.1) s.f.toFilter atTop := by
  have hf : Tendsto Sigma.fst s.f.toFilter atTop := by
    change (s.f.map Sigma.fst).toFilter ≤ _
    rwa [s.fst]
  have ht : Tendsto (fun t : ℕ+ => (t:ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop (⟨n+1, by omega⟩ : ℕ+)] with t ht
    exact hn.trans (by exact_mod_cast Nat.le_of_succ_le ht)
  exact tendsto_log_atTop.comp (ht.comp hf)

end Bounds

private lemma cubeCover {x : ℝ} {N : ℕ} (h : (N:ℝ)^3 ≤ x) :
    ∃ n ≥ N, (n:ℝ)^3 ≤ x ∧ x ≤ ((n:ℝ)+1)^3 := by
  by_contra! h'
  have aux : ∀ n ≥ N, (n:ℝ)^3 ≤ x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih => rw [Nat.cast_succ]; exact (h' n hn ih).le
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hN,hx⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop x))).exists
  exact hx.not_ge (aux n hN)

private lemma params (C H J cost : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in (atTop : Filter ℝ), ∃ n : ℕ, 0 < n ∧
      (n:ℝ)^2 * C ≤ L / 2 ∧ 1 + L ≤ 9 * (n:ℝ)^3 ∧
      J * ((J * (H * (C * (9 * (n:ℝ)^3)))) / 2^n + cost/n) ≤ ε := by
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 3
    (show (1:ℝ) < 2 by norm_num)).const_mul (J*H*C*9)
  have h2 : Tendsto (fun n : ℕ => cost / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (h1.add h2).const_mul J
  rw [mul_zero, add_zero, mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C)))).and
    (ht.eventually (ge_mem_nhds hε)))
  filter_upwards [eventually_ge_atTop ((N:ℝ)^3)] with L hL
  obtain ⟨n,hn,hlo,hhi⟩ := cubeCover hL
  obtain ⟨⟨hn1,hnC⟩,he⟩ := hN n hn
  change 2*C ≤ (n:ℝ) at hnC
  refine ⟨n,hn1,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hnC (sq_nonneg (n:ℝ)), hlo]
  · have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hu : ((n:ℝ)+1)^3 ≤ (2*n)^3 := by gcongr; linarith only [hnr]
    linarith only [hu,hhi,one_le_pow₀ (n:=3) hnr]
  · rw [show (J * (H * (C * (9 * (n:ℝ)^3)))) / 2^n =
        (J*H*C*9) * ((n:ℝ)^3 / 2^n) by ring]
    exact he

private lemma capBound {t : ℕ+} {m C v : ℝ} (hm : 0 ≤ m) (h : m*C ≤ log t / 2)
    (hv : v ≤ C * (1 + log t)) : m*v ≤ 2*t := by
  have hL := log_nonneg (one_le_temp t)
  have h1 := add_one_le_exp (log t / 2)
  calc
    m*v ≤ m*(C*(1+log t)) := mul_le_mul_of_nonneg_left hv hm
    _ ≤ exp (log t / 2) * (2 * exp (log t / 2)) := by
      rw [← mul_assoc]
      exact mul_le_mul (h.trans (by linarith only [h1]))
        (by linarith only [h1]) (by positivity) (exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← exp_add, add_halves, exp_log (by positivity)]

/-- Quantitative asymptotic archimedean convexity. -/
public theorem arch_motion : ArchMotion := by
  constructor
  intro E _ _ _ D K _ _ B u hu σ s J _ τ hτ l r m hm C ε hC hε
  rcases hτ.1.eq_or_lt with he | ht
  · subst τ
    have : m = l := funext fun j => zero_mix (hm j)
    subst m
    exact Eventually.of_forall (fun i _ _ N _ T => by simpa using hε.le)
  rcases hτ.2.eq_or_lt with he | ht'
  · subst τ
    have : m = r := funext fun j => one_mix (hm j)
    subst m
    exact Eventually.of_forall (fun i _ _ N _ T => by simpa using hε.le)

  let := Fintype.ofFinite J
  let site (j : J) := knot (l j) (r j) (m j)
  choose d hd using fun j => steps (hm j)
  have hex (j : J) : ExactSegment B.cold (site j) τ (d j) :=
    fun a b => B.step (hd j a b)
  have hw : ∀ᶠ i in s.f.toFilter, ∀ j,
      B.cold.dist (site j R) (site j L) -
      i.2.price.dist (site j R) (site j L) ≤ √(1 / (i.1:ℝ)) := by
    rw [eventually_all]
    intro j
    filter_upwards [s.step (hd j R L)] with i hi
    rw [hex j]
    exact le_of_abs_le (by rw [abs_sub_comm]; exact hi)
  obtain ⟨H,hH⟩ := distBound s (fun x : Option (J × Knot) =>
    x.elim 0 (fun z => site z.1 z.2))

  filter_upwards [hw, hH, (logLimit s hu).eventually
    (params C H (Fintype.card J) (6 + tollCap J H) hε)] with i hwire hdist hp
  obtain ⟨n,hn,hnC,hnL,herr⟩ := hp
  intro A _ N hN T
  by_cases hzero : T = 0
  · subst T
    simpa using hε.le
  have hv (j : J) : vol (N.Leg j) ≤ C * (1 + log i.1) := by
    rcases hN j with h | h
    · exact h.trans (le_mul_of_one_le_right hC
        (le_add_of_nonneg_right (log_nonneg (one_le_temp _))))
    · exact h.2.2
  have hs (j : J) : CanSplit i.2.price (site j) τ ((n:ℝ)^2 * vol (N.Leg j)) 6 := by
    refine splice i.2 _ hτ (hex j) (hwire j) (capBound (sq_nonneg _) hnC (hv j)) ?_
    rcases hN j with h | h
    · exact Or.inl ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hnC)
    · exact Or.inr ⟨h.1,h.2.1⟩
  have hg := grid i.2.price site ⟨ht,ht'⟩ 0 (hdist none none)
    (fun j a => hdist none (some (j,a)))
    (fun j a b => hdist (some (j,a)) (some (j,b)))
    (show 0 ≤ C * (9 * (n:ℝ)^3) by positivity) hn N
    (fun j => (hv j).trans (mul_le_mul_of_nonneg_left hnL hC))
    hs T hzero
  exact hg.trans (add_le_add le_rfl herr)

end OAI.NumberTheory.BSD.RADCOM.TPM.Motion
