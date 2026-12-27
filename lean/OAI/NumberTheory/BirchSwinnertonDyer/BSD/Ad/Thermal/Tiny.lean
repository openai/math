module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Ticker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature

/-!
# Tiny gate consequences of Supply
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open World MatU Real Chart
variable {S : World} {X P : Type} [Finite X] [Nonempty X] [Finite P] [Nonempty P]
variable {x : S.Sky X} {a b c : ℝ}

private def slide (σ : Equiv.Perm P) (k : Bit) : Equiv.Perm (P × Bit) where
  toFun i := (if i.2 = k then σ.symm i.1 else i.1, i.2)
  invFun i := (if i.2 = k then σ i.1 else i.1, i.2)
  left_inv := by rintro ⟨p,j⟩; by_cases e : j = k <;> simp [e]
  right_inv := by rintro ⟨p,j⟩; by_cases e : j = k <;> simp [e]

private theorem tick_slide (σ : Equiv.Perm P) (t : Key X → P → ℂ)
    (h : Tick x (fun y p => spin (expU (t y p))) a) :
    Tick x (fun y p => scalar _ (expU (t y p - t y (σ p)))) (a+a) := by
  refine ((h.pay.reindex (slide σ 1)).mul (h.pay.reindex (slide σ 0)).inv).congr ?_
  intro m i y
  unfold spin scalar
  rw [block_diag,block_diag,reindex_diag,reindex_diag,← diag_inv,← diag_mul]
  congr 1
  funext ⟨p,j⟩
  fin_cases j <;> simp [slide,expU_sub,div_eq_mul_inv,mul_comm]

/-- Additional property needed only for GL. -/
def White (x : S.Sky X) : Prop :=
  ∀ {P : Type} [Finite P] [Nonempty P] (t : Key X → ℂ)
    {a : ℝ}, (∀ y, ‖t y‖ ≤ a) →
    Tick x (fun y (_ : P) => scalar _ (expU (t y))) (10*a)

omit [Finite P] [Nonempty P] in
private theorem orbit [Fintype (Equiv.Perm P)] (f : P → ℂ) (p q : P) :
    ∑ σ : Equiv.Perm P, f (σ p) = ∑ σ : Equiv.Perm P, f (σ q) := by
  classical
  exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap p q)) _ _ (by simp)

private theorem local_scalar (h : HighRule x b c) (hc : 0 < c)
    (w : White x) (P : Type) [Finite P] [Nonempty P] (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Key X → P → ℂ, (∀ y p, ‖u y p‖ ≤ δ) →
      Tick x (fun y p => scalar _ (expU (u y p))) ε := by
  classical
  let := Fintype.ofFinite (Equiv.Perm P)
  let n := Fintype.card (Equiv.Perm P)
  have n0 : 0 < n := Fintype.card_pos
  obtain ⟨r,r0,k⟩ := h.local_spin hc P (ε/(4*n)) (by positivity)
  let δ := min ((n:ℝ)*r) (ε/20)
  refine ⟨δ,by unfold δ; positivity,fun u hu => ?_⟩
  let t y p := u y p / (n:ℂ)
  have ht y p : ‖t y p‖ ≤ δ/n := by
    simp only [t,norm_div,Complex.norm_natCast]
    gcongr; apply hu
  have a := k t (fun y p => (ht y p).trans
    ((div_le_iff₀' (by positivity)).mpr (min_le_left ..)))
  have l := Tick.sum Finset.univ (fun z => scalar _ (expU z)) (by simp)
    (by simp [expU_add,scalar_mul])
    (fun (σ : Equiv.Perm P) y p => t y p - t y (σ p))
    (fun σ _ => tick_slide σ t a)
  let q : P := Classical.ofNonempty
  have d := w (P:=P) (fun y => ∑ σ : Equiv.Perm P, t y (σ q))
    (a:=ε/20) (fun y => by
      refine (norm_sum_le_of_le _ (fun σ _ => ht y (σ q))).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
        show Fintype.card (Equiv.Perm P) = n from rfl,mul_div_cancel₀ _ (by positivity)]
      exact min_le_right ..)
  refine ((l.mul d).mono ?_).congr ?_
  · rw [Finset.card_univ,show Fintype.card (Equiv.Perm P) = n from rfl]
    apply le_of_eq
    field_simp
    ring
  · intro y p
    rw [← scalar_mul,← expU_add,Finset.sum_sub_distrib,orbit (t y) p q, sub_add_cancel,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold t
    rw [show Fintype.card (Equiv.Perm P) = n from rfl,mul_div_cancel₀ _ (by exact_mod_cast n0.ne')]

theorem Supply.smooth_special (s : Supply) (hx : x.Lower 0) :
    (x.fog _ 1).Smooth (special X P) := by
  obtain ⟨_,_,_,hc,h⟩ := s
  apply Sky.smooth_special_of
  intro ε he
  obtain ⟨δ,d,k⟩ := HighRule.local_sl (h hx) hc P ε he
  exact ⟨δ,d,fun u f g => k (fun y => u y.1 y.2.1 y.2.2)
    (fun _ _ => f ..) (fun _ _ => g ..)⟩

theorem Supply.smooth_chambers (s : Supply) (hx : x.Lower 0) (w : White x) :
    (x.fog _ 1).Smooth (chambers X P) := by
  obtain ⟨_,_,_,hc,h⟩ := s
  apply Sky.smooth_chambers_of
  intro ε he
  obtain ⟨δ,d,k⟩ := HighRule.local_factor (h hx) hc P (ε/2) (by positivity)
  obtain ⟨r,p,l⟩ := local_scalar (h hx) hc w P (ε/2) (by positivity)
  obtain ⟨t,q,m⟩ := tiny p
  refine ⟨min δ t,lt_min d q,fun u f => ?_⟩
  rw [← add_halves ε]
  exact k (fun y => u y.1 y.2.1 y.2.2)
    (fun _ _ => le_min_iff.mp (f ..) |>.1)
    (l _ (fun _ _ => (m _ (le_min_iff.mp (f ..)).2).tint_le))

theorem white_read (S : World) {A : Type} (f : X → A) :
    White (S.read f 0 1) := by
  intro P _ _ t a h
  have l := Sky.Pays.read_scalar (S:=S) (G:=P × Bit) f zero_le_one 1
    (d:=fun m i y => expU (t (m,i,y))) (a:=a)
    (fun _ _ _ => by rw [log_norm_expU]; exact (Complex.abs_re_le_norm _).trans (h _))
  have k : 1 ≤ (S.k:ℝ) := by exact_mod_cast S.hk
  have μ : S.μ ≤ 10 :=
    (div_le_iff₀ S.k_pos).mpr (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  have a0 := le_trans (norm_nonneg _) (h Classical.ofNonempty)
  exact (l.mono (mul_le_mul_of_nonneg_right μ a0)).congr
    (fun m i y => (block_diag (fun (_:P) (_:Bit) => expU (t (m,i,y)))).symm)

theorem Supply.smooth_read (s : Supply) (S : World) {A : Type} (f : X → A) :
    ((S.read f 0 1).fog _ 1).Smooth (chambers X P) :=
  s.smooth_chambers (Sky.read_lower f zero_le_one) (white_read S f)

private theorem scalar_tiny {u : Key X → P → BitGate}
    (t : ∀ y p, ‖tint (u y p)‖ ≤ a)
    (d : (∀ y p, (u y p).det = 1) ∨
        ((∀ y p q, (u y p).det = (u y q).det) ∧ White x)) :
    Tick x (fun y p => scalar _ (expU (tint (u y p)))) (10*a) := by
  let p : P := Classical.ofNonempty
  rcases d with d|⟨d,w⟩
  · have l := le_trans (norm_nonneg _) (t Classical.ofNonempty p)
    exact (Tick.one.congr (fun _ _ => by simp [tint,d])).mono (by positivity)
  exact (w (P:=P) _ (fun y => t y p)).congr (fun y q => by
    simp only [tint,d y p q])

private theorem gate_tiny (h : HighRule x b c) (hb : 0 < b) (hc : 0 < c)
    {R} (pR : 0 < R) (z : Key X → ℂ)
    (hz : ∀ y, ‖z y‖ < R) (ha : 1/8 ≤ a)
    (small : ∀ y, (2/R)*‖z y‖ ≤ exp (-a*S.k))
    (v : P → ℂ → BitGate) (g : ∀ p, Scent R (v p))
    (d : (∀ y p, (v p (z y)).det = 1) ∨
        ((∀ y p q, (v p (z y)).det = (v q (z y)).det) ∧ White x)) :
    Tick x (fun y p => v p (z y))
      (10*exp (-a*S.k)+3*(HighRule.cap b c * exp (-c*a))) := by
  have t y p : ‖tint (v p (z y))‖ ≤ exp (-a*S.k) := by
    have k := (g p).tint_strip.toStrip.dist_le _ (hz y)
    rw [(g p).tint_strip.zero,dist_zero_right,mul_one] at k
    exact k.trans (small y)
  have r := h.rooted (P:=P) hb hc pR z hz ha small
  exact Tick.factor (fun y p => (g p).good _ (hz y))
    (scalar_tiny t d)
    (r _ (fun p => (g p).start_strip))
    (r _ (fun p => (g p).mid_strip))
    (r _ (fun p => (g p).last_strip))

private theorem constants {R M c : ℝ} (pR : 0 < R) (pM : 0 < M) (hc : 0 < c) :
    ∃ D : ℝ, 1 < D ∧ ∀ a k : ℝ, 1/4 ≤ a → 1 ≤ k → D ≤ a*k →
      exp (-a*k) < R ∧
      (2/R)*exp (-a*k) ≤ exp (-(a/2)*k) ∧
      10*exp (-(a/2)*k) + 3*(M*exp (-c*(a/2))) ≤ D*exp (-a/D) := by
  obtain ⟨D,h⟩ := exists_gt (max (10+3*M) (max (2/c) (4/R)))
  simp only [max_lt_iff] at h
  obtain ⟨d₁,d₂,d₃⟩ := h
  have d : 2 ≤ D := by linarith
  refine ⟨D,by linarith,fun a k ha hk l => ?_⟩
  have a0 : 0 < a := by linarith
  have d0 : 0 < D := by linarith
  have i : (2/R)*exp (-a*k) ≤ exp (-(a/2)*k) := by
    rw [← le_div_iff₀ (exp_pos _),← exp_sub]
    apply le_trans _ (add_one_le_exp _)
    rw [show (4:ℝ)/R = 2*(2/R) by ring] at d₃
    linarith
  have j : exp (-(a/2)*k) ≤ exp (-a/D) := by
    apply exp_le_exp.mpr
    rw [le_div_iff₀ d0]
    have u : 2 ≤ k*D := le_trans d (le_mul_of_one_le_left d0.le hk)
    linarith only [mul_le_mul_of_nonneg_left u a0.le]
  refine ⟨?_,i,?_⟩
  · have u := i.trans (j.trans (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) d0.le)))
    rw [div_mul_eq_mul_div,div_le_iff₀ pR] at u
    linarith
  · have v : exp (-c*(a/2)) ≤ exp (-a/D) := by
      apply exp_le_exp.mpr
      rw [le_div_iff₀ d0]
      rw [div_lt_iff₀ hc] at d₂
      linarith [mul_le_mul_of_nonneg_left d₂.le a0.le]
    apply le_trans _ (mul_le_mul_of_nonneg_right d₁.le (exp_pos _).le)
    rw [add_mul,mul_assoc 3 M]
    gcongr


theorem Supply.cost_tiny (s : Supply)
    {C : ℝ} (hc : 1 ≤ C) :
    ∃ D : ℝ, 1 < D ∧
    ∀ {S : World} {X P : Type} [Finite X] [Nonempty X] [Finite P] [Nonempty P]
      {x : S.Sky X} {a : ℝ} {z : X → ℂ} {v : P → ℂ → MatU (Fin 2)},
      x.Lower 0 →
      1/4 ≤ a →
      D ≤ a * S.k →
      (∀ y, ‖z y‖ ≤ Real.exp (-a * S.k)) →
      (∀ p, v p 0 = 1) →
      (∀ p i j w, ‖w‖ < C⁻¹ →
        DifferentiableAt ℂ (fun t => (v p t).mat i j) w) →
      (∀ p i j w, ‖w‖ < C⁻¹ → ‖(v p w).mat i j‖ ≤ C) →
      ((∀ y p, (v p (z y)).det = 1) ∨
        ((∀ y p q, (v p (z y)).det = (v q (z y)).det) ∧
          ∃ (A : Type) (f : X → A), x = S.read f 0 1)) →
      x.cost 1 (fun y => MatU.block (fun p => v p (z y))) ≤ D * Real.exp (-a / D) := by
  obtain ⟨b,c,hb,hc',h⟩ := s
  obtain ⟨R,pR,sc⟩ := scent (show 0 < C by linarith)
  obtain ⟨D,hD,k⟩ := constants pR (HighRule.cap_pos hb hc') hc'
  refine ⟨D,hD,?_⟩
  intro S X P _ _ _ _ x a z v hx ha ad hz e diff norm det
  obtain ⟨i,j,l⟩ := k a S.k ha (by exact_mod_cast S.hk) ad
  apply (Sky.pays_const _).mp
  let z' (y : Key X) := z y.2.2
  exact (gate_tiny (h hx) hb hc' pR z'
    (fun y => (hz _).trans_lt i)
    (a:=a/2) (by linarith)
    (fun y => (mul_le_mul_of_nonneg_left (hz _) (by positivity)).trans j)
    v (fun p => sc _ (e p) (fun i j => ⟨diff p i j,norm p i j⟩))
    (by
      rcases det with d|⟨d,A,f,rfl⟩
      · exact .inl (fun _ _ => d ..)
      exact .inr ⟨fun _ _ _ => d .., white_read S f⟩)).mono l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
