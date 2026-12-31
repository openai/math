module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Glow

/-!
# Archimedean recovery for torque twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

lemma calm_cut (t : Tw μ) :
    ∃ f : Poly μ, f ≠ 0 ∧ ∀ σ p, roam σ p f ≠ 0 → Calm σ p t := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp [Calm]⟩
  | cons g t ih =>
    obtain ⟨f,hf,c⟩ := ih
    refine ⟨g.f * f,mul_ne_zero g.good.2 hf,fun σ p h g' hg => ?_⟩
    rw [map_mul] at h
    rcases Multiset.mem_cons.mp hg with rfl|hg
    · exact left_ne_zero_of_mul h
    · exact c σ p (right_ne_zero_of_mul h) _ hg

lemma Calm.ease {σ : Emb} {p : μ → ℂ} {t : Tw μ} (h : Calm σ p t) (l : Leak) :
    Calm σ p (ease t l) := by
  intro g hg
  obtain ⟨g,ht,rfl⟩ := Multiset.mem_map.mp hg
  exact h g ht

lemma echo_agrees (t : Tw μ) (x : μ → K) (r : ℝ)
    {ι : Type} {u : Filter ι} {σ : ι → Emb} {τ : Emb}
    (h : ∀ a, ∀ᶠ i in u, σ i a = τ a) :
    ∀ᶠ i in u, bill (echo x r (σ i)) t = bill (echo x r τ) t := by
  induction t using Multiset.induction_on with
  | empty => simp [bill_zero]
  | cons g t ih =>
    filter_upwards [ih,h (eval x g.f)] with i hi e
    rw [bill_cons,bill_cons,hi]
    simp only [echo,e]

variable [Fintype μ]

lemma Calm.bill_bound {σ : Emb} {p : μ → ℂ} {t : Tw μ}
    (c : Calm σ p t) (hp : ‖p‖ ≤ 1) :
    bill (gust σ p) t ≤ bill h t :=
  bill_compare _ (fun g hg => (Real.log_le_iff_le_exp
    (norm_pos_iff.mpr (c g hg))).mpr ((roam_unit σ hp _).trans (mass_exp ..)))

namespace Case

variable {C : Case μ} {ι : Type}

lemma Stream.image_regular (S : C.Stream ι) {y : ι → PinPoint}
    {σ : ι → Emb} {τ : Emb}
    (hy : ∀ᶠ i in S.v, (y i).rational = noon ∧ Sees (σ i) (y i))
    (hσ : ∀ a, ∀ᶠ i in S.v, σ i a = τ a)
    {p : μ → ℂ} (hp : ‖p‖ < 1) (calm : Calm τ p C.t)
    {z : ι → μ → ℂ} (hz : Tendsto z S.v (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in S.v, ‖roam (σ i) (z i) (S.f i)‖ ≤
      Real.exp ((S.n i).factorial * (C.p.1 (y i) + bill (gust τ p) C.t + ε)) := by
  obtain ⟨x,r,hx,hr,low,safe⟩ := low_test hp calm (half_pos hε)
  filter_upwards [S.pass (C.checks_shine hx hr (half_pos hε)),hy,
    echo_agrees C.t x r hσ,hz.eventually safe,
    eventually_all.mpr (fun j => hσ (x j))] with i test good echo near same
  have safe' : Safe (liftPt (σ i) x) r (z i) := by
    rwa [show liftPt (σ i) x = liftPt τ x from funext same]
  refine (test _ good.1 (σ i) good.2 _ safe').trans (Real.exp_le_exp.mpr ?_)
  rw [echo]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- Root estimate for the quotient, on any inner radius. -/
lemma Stream.quot_bound (S : C.Stream ι) {g : ι → Poly μ}
    (hg : ∀ᶠ i in S.v, S.f i = C.M (S.n i) * g i)
    {y : ι → PinPoint} {σ : ι → Emb}
    (hy : ∀ᶠ i in S.v, (y i).rational = noon ∧ Sees (σ i) (y i))
    {R ε : ℝ} (hR : R < 1) (hε : 0 < ε) :
    ∀ᶠ i in S.v, ∀ z : μ → ℂ, ‖z‖ ≤ R → ‖roam (σ i) z (g i)‖ ≤
      Real.exp ((S.n i).factorial * (C.p.1 (y i) + C.l.r * bill h C.t + ε)) := by
  obtain ⟨τ,hσ⟩ := ultraemb S.v σ
  obtain ⟨f,hf,cf⟩ := calm_cut C.t
  refine roam_extend hf τ ?_ hR
  intro p hp nz z hz
  have calm := cf _ _ nz
  have calm' : Calm τ p C.twistSmall := calm.ease _
  filter_upwards [S.image_regular hy hσ hp calm hz (half_pos hε),hg,
    S.eventually (eventually_goodIndex C.twistSmall), calm'.stays hσ hz,
    (gust_limit calm' hσ hz).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))]
    with i bound eq idx ci close
  rw [eq,M,map_mul,norm_mul,ci.rope idx] at bound
  refine le_of_mul_le_mul_left (bound.trans ?_) (Real.exp_pos _)
  rw [← Real.exp_add,← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change bill (gust τ p) C.twistSmall - ε/2 < _ at close
  have e : bill (gust τ p) C.twistSmall = (1-(C.l.r:ℝ)) * bill (gust τ p) C.t :=
    bill_ease ..
  rw [e] at close
  linarith only [close,mul_le_mul_of_nonneg_left (calm.bill_bound hp.le) C.l.rpos.le]

lemma len_bound {f g : Poly μ} {n : ℕ} (eq : f = C.M n * g)
    (h : rectAt n 0 C.a f) {e : μ →₀ ℕ} (he : e ∈ g.support) :
    (len e : ℝ) ≤ n.factorial * (∑ i, C.a i) := by
  have nz : g ≠ 0 := by intro ne; simp [ne] at he
  have fn : f ≠ 0 := eq.symm ▸ mul_ne_zero (rope_ne _ _) nz
  have d : g ∣ f := by rw [eq]; exact dvd_mul_left ..
  rw [len,Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (le_width he i).trans ((width_dvd fn d i).trans ?_)
  obtain ⟨k,hk,w⟩ := width_attain fn i
  rw [← w]; exact (h _ hk i).2.le

lemma ultra_arrow {U : Ultrafilter ι} {X : Type} {P Q : ι → X → Prop}
    (h : ∀ x : ι → X, (∀ᶠ i in U, P i (x i)) → ∀ᶠ i in U, Q i (x i)) :
    ∀ᶠ i in U, ∀ x, P i x → Q i x := by
  cases isEmpty_or_nonempty X
  · simp
  apply ultra_all
  intro x
  by_cases p : ∀ᶠ i in U, P i (x i)
  · exact (h x p).mono fun _ q _ => q
  · exact (Ultrafilter.eventually_not.mpr p).mono fun _ n p => (n p).elim

theorem archLock (C : Case μ) : C.ArchLock := by
  let B := ∑ i, C.a i
  let ε : ℝ := C.l.r / 2
  have pe : 0 < ε := half_pos C.l.rpos
  obtain ⟨r,pr,small⟩ : ∃ r : ℝ, 0 < r ∧ B*r ≤ ε := by
    by_cases hB : 0 < B
    · exact ⟨ε/B,div_pos pe hB, by rw [mul_div_cancel₀ _ hB.ne']⟩
    · exact ⟨1,one_pos,by linarith⟩
  apply checks_stream
  intro ι S
  refine ultra_arrow fun g hg => ultra_arrow fun y hy => ?_
  suffices hh : ∀ᶠ i in S.v, ∀ σ, Sees σ (y i) → ∀ e,
      (y i).abv ((g i).coeff e) ≤ cap (S.n i) C.q.1 0 (y i) by
    filter_upwards [hh,hy] with i h yn
    obtain ⟨σ,e⟩ := arch_emb yn
    exact h σ e
  apply ultra_arrow
  intro σ hσ
  have R : Real.exp (-r) < 1 := by simpa using pr
  filter_upwards [hy,hσ,hg,S.pass checks_rect,S.quot_bound hg (hy.and hσ) R pe]
    with i yn sees eq box bound e
  rw [← sees _,cap,zero_mul,add_zero]
  refine (roam_coeff_exp pr.le bound e (fun he => len_bound eq box he)).trans
    (Real.exp_le_exp.mpr ?_)
  have qy : C.q.1 (y i) = C.p.1 (y i) + (C.l.r * bill h C.t + C.l.r) := by
    simp [q,widen,H_arch yn]
  rw [qy,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  dsimp [B,ε] at *
  linarith only [small]

end Case

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
