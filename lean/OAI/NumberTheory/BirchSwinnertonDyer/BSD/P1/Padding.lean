module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Room
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Step

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


universe u

namespace Interpolation

open Filter Real

variable {a B : ℝ} {E : Set ℝ} {m : ℝ → ℕ} {J : Type u}

namespace Iteration

/-- Cumulative cost multiplier at derivative index `j`. -/
def cost (S : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2
  | j+1 => 1 + S (j+1)*cost S j

variable {S : ℕ → ℝ}

lemma cost_pos (hS : ∀ j, 0 < S j) (j : ℕ) : 0 < cost S j := by
  induction j with
  | zero => exact zero_lt_two
  | succ j ih => exact add_pos zero_lt_one (mul_pos (hS _) ih)

lemma total (hS : ∀ j, 0 < S j) (hs : S 0 ≤ 1/2)
    (u : ℕ → ℕ → ℝ) (hu : ∀ j, 0 ≤ u j 0) (hm : Monotone (fun j => u j 0))
    (h : ∀ j i, u j (i+1) ≤ S j * u (j-1) i) (n j : ℕ) :
    ∑ i ∈ Finset.range n, u j i ≤ cost S j * u j 0 := by
  induction n generalizing j with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (cost_pos hS j).le (hu _)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    calc
      _ ≤ (∑ i ∈ Finset.range n, S j * u (j-1) i) + u j 0 :=
        add_le_add (Finset.sum_le_sum (fun _ _ => h ..)) le_rfl
      _ ≤ S j * (cost S (j-1) * u j 0) + u j 0 := by
        rw [← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left ((ih _).trans
          (mul_le_mul_of_nonneg_left (hm (Nat.sub_le _ _)) (cost_pos hS _).le)) (hS _).le) le_rfl
      _ = (1 + S j * cost S (j-1)) * u j 0 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hu j)
        cases j with
        | zero => simp [cost]; linarith
        | succ j => exact le_rfl

variable {R : ℕ → ℝ} {k : ℕ} {f : J → ℝ → ℝ}

theorem run (ha : 0 < a) (hB : a ≤ B) (hR : ∀ j, 0 < R j) (hS : ∀ j, 0 < S j)
    (hs : S 0 ≤ 1/2)
    {p u : (J → ℝ → ℝ) → J → ℝ → ℝ}
    (h : ∀ g, HasDecay a g → Step a B E m k R S g (p g) (u g))
    (hf : HasDecay a f) :
    ∃ P, Kept B E P ∧ JetMatch m P f ∧ (∀ i j, f i = f j → P i = P j) ∧
      ∀ j, decayNorm B j P ≤ R j * (cost S (j+k) * decayNorm a (j+k) f) := by
  let F : ℕ → J → ℝ → ℝ := Nat.rec f fun _ => u
  let P n := p (F n)
  have hF (n) : HasDecay a (F n) := by
    induction n with
    | zero => exact hf
    | succ n ih => exact (h _ ih).decay
  have hstep n : Step a B E m k R S (F n) (P n) (F (n+1)) := h _ (hF n)
  have hcost := total hS hs (fun j i => decayNorm a j (F i))
    (fun _ => decayNorm_nonneg ..) hf.monotone_norm (fun j i => (hstep i).discard j)
  have hsum (j) : Summable (fun i => decayNorm a j (F i)) :=
    summable_of_sum_range_le (fun _ => decayNorm_nonneg ..) (fun n => hcost n j)
  have hlim : DecayLimit a F atTop 0 :=
    .zero hF (fun j => (hsum j).tendsto_atTop_zero)
  have hp : DecaySeries B P :=
    ⟨ha.le.trans hB,fun i => (hstep i).kept.decay,fun j =>
      ((hsum (j+k)).mul_left (R j)).of_nonneg_of_le
        (fun _ => decayNorm_nonneg ..) (fun i => (hstep i).keep j)⟩
  have hl (i j) (he : f i = f j) : (∑' n, P n) i = (∑' n, P n) j := by
    have hs (n) : F n i = F n j := by
      induction n with
      | zero => exact he
      | succ n ih => exact ((hstep n).label ih).2
    funext x
    rw [hp.eval,hp.eval]
    exact tsum_congr fun n => congrFun ((hstep n).label (hs n)).1 x
  refine ⟨∑' i, P i, Kept.series (fun i => (hstep i).kept) hp, ?_, hl, fun j => ?_⟩
  · have hP := hp.seq.mono hB
    rw [← add_zero (∑' i, P i)]
    refine JetMatch.limit ha (hP.add hlim) (.const hf) ?_
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, zero_add]
      exact .refl
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (JetMatch.refl.add (hstep n).jets ha (hP.term n) (hP.term n)
        (((hp.term n).mono hB).add (hF (n+1))) (hF n)).trans ih
  · refine (hp.norm j).trans (((hp.summable_norm j).tsum_le_tsum
      (fun i => (hstep i).keep j) ((hsum (j+k)).mul_left _)).trans ?_)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ((hsum _).tsum_le_of_sum_range_le
      (fun n => hcost n (j+k))) (hR j).le

end Iteration

/-- Properties in the positive interpolation theorem. -/
public structure Interpolant (B : ℝ) (E : Set ℝ) (m : ℝ → ℕ) (f P : J → ℝ → ℝ) : Prop where
  decay : HasDecay B P
  nonneg : 0 ≤ P
  zero (j) (x) : x ∉ E → P j x = 0
  jets : JetMatch m P f

variable {f P : J → ℝ → ℝ}

public lemma Interpolant.reindex {J' : Type*} (h : Interpolant B E m f P) (s : J' → J) :
    Interpolant B E m (fun j => f (s j)) (fun j => P (s j)) :=
  ⟨h.decay.reindex s, fun _ => h.nonneg _, fun _ => h.zero _,
    fun y k hk => ⟨fun hy j => (h.jets y k hk).eq hy (s j),
      fun i j => (h.jets y k hk).diff (s i) (s j)⟩⟩

/-- Working form: the interpolant may also be taken to respect equality of
signals at different labels. -/
public theorem padding {C D : ℝ} (ha : 0 < a) (hB : a ≤ B)
    (hC : 0 < C) (hD : 0 < D) :
    ∃ (k : ℕ) (H : ℝ) (M : ℕ → ℝ), 0 < H ∧ (∀ j, 0 < M j) ∧
      ∀ {m : ℝ → ℕ} {δ : ℝ}, (∀ y, m (-y) = m y) → LogSparse m D → ZeroGap m δ →
      ∀ {E : Set ℝ} {T : ℝ}, Room E T C →
      ∀ {J : Type u} {f : J → ℝ → ℝ}, HasDecay a f →
        ∃ P, Interpolant B E m f P ∧ (∀ i j, f i = f j → P i = P j) ∧
          ∀ j, decayNorm B j (shift (-T) P) ≤
            M j * exp (H/δ) * exp (a*|T|) * decayNorm a (j+k) f := by
  obtain ⟨k,H,R,S,hH,hR,hS,hS₀,h⟩ := Step.contracting.{u} ha hB hC hD
  refine ⟨k,H,(fun j => R j * Iteration.cost S (j+k)),hH,
    (fun j => mul_pos (hR j) (Iteration.cost_pos hS _)), ?_⟩
  intro m δ hs hm hg E T he J f hf
  have he' := he.shift T
  rw [sub_self] at he'
  obtain ⟨p,u,hstep⟩ := h hs hm hg he' J
  obtain ⟨P,hP,hj,hlabel,hc⟩ := Iteration.run ha hB
    (fun j => mul_pos (hR j) (exp_pos (H/δ))) hS hS₀ hstep (hf.shift (-T))
  have hi : Interpolant B E m f (shift T P) := by
    refine ⟨hP.decay.shift T,fun j x => hP.nonneg j (x-T),
      fun j x hx => hP.zero j (x-T) (by simpa), ?_⟩
    have hv := hj.shift ha (hP.decay.mono hB) (hf.shift (-T)) T
    change JetMatch m _ (shift T (shift (-T) f)) at hv
    rwa [show shift T (shift (-T) f) = f by ext; simp [shift]] at hv
  refine ⟨_,hi,fun i j hij => funext fun x =>
    congrFun (hlabel i j (funext fun y => congrFun hij (y - -T))) (x-T),fun j => ?_⟩
  rw [show shift (-T) (shift T P) = P by ext; simp [shift]]
  refine (hc j).trans ?_
  have hshift := hf.norm_shift (-T) (j+k)
  rw [abs_of_pos ha, abs_neg] at hshift
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift
    (Iteration.cost_pos hS _).le) (mul_nonneg (hR j).le (exp_pos _).le)).trans_eq (by ring)

end Interpolation

public theorem positive_hermite_interpolation
    {a B C D : ℝ} (ha : 0 < a) (hB : a < B) (hC : 1 ≤ C) (hD : 0 < D) :
    ∃ (k : ℕ) (H : ℝ) (M : ℕ → ℝ), 0 < H ∧ (∀ j, 0 < M j) ∧
      ∀ {m : ℝ → ℕ} {δ : ℝ}, (∀ y, m (-y) = m y) → LogSparse m D → ZeroGap m δ →
      ∀ {E : Set ℝ} {T : ℝ}, Room E T C →
      ∀ {J : Type u} {f : J → ℝ → ℝ}, HasDecay a f →
      ∃ (P : J → ℝ → ℝ) (c : ℕ → ℝ),
        HasDecay B P ∧ (∀ h x, 0 ≤ P h x) ∧ (∀ h x, x ∉ E → P h x = 0) ∧
        (∀ (γ : ℝ) (l : ℕ), l < m γ → ∀ h,
          iteratedDeriv l
            (laplace (fun x => (P h x : ℂ)) - laplace (fun x => (f h x : ℂ)))
            (Complex.I * γ) = if γ = 0 then (c l : ℂ) else 0) ∧
        ∀ j, decayNorm B j (fun h x => P h (T+x)) ≤
          M j * Real.exp (H/δ) * Real.exp (a*|T|) * decayNorm a (j+k) f := by
  obtain ⟨k,H,M,hH,hM,h⟩ :=
    Interpolation.padding.{u} ha hB.le (zero_lt_one.trans_le hC) hD
  refine ⟨k,H,M,hH,hM,?_⟩
  intro m δ hs hm hg E T he J f hf
  obtain ⟨P,hP,_,hc⟩ := h hs hm hg he hf
  obtain ⟨c,hc'⟩ := hP.jets.jets ha (hP.decay.mono hB.le) hf
  refine ⟨P,c,hP.decay,hP.nonneg,hP.zero,hc',?_⟩
  rw [show (fun h x => P h (T+x)) = Interpolation.shift (-T) P by
    ext; simp [Interpolation.shift,add_comm]]
  exact hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
