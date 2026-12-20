module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Reflect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Function

variable {C : Sheet} {V : C.Ob} {I Λ Ξ k : Type} [Fintype I] [DecidableEq I]
  [Field k] [Algebra k V.End]

/-- Choice at the left coordinate matching j. -/
def tag (π : Λ → Equiv.Perm I) (t : I → Bool) (j : I) (l : Λ) : Bool :=
  t ((π l).symm j)

namespace Probe

variable (P : Probe V I Λ Ξ k) (π : Λ → Equiv.Perm I) (t : I → Bool)

/-- Color mask of lanes where the choice at right coordinate j was low. -/
def mark (j : I) : Mask V where
  p := P.B (fun w => cond (tag π t j w.1) 0 1)
  idem := by
    rw [IsIdempotentElem, ← map_mul]
    refine congrArg P.B (funext fun w => ?_)
    rw [Pi.mul_apply]
    cases tag π t j w.1 <;> simp

lemma mark_p (j : I) :
    (P.mark π t j).p = P.B (fun w => cond (tag π t j w.1) 0 1) := rfl

lemma mark_commutes (j) (f) : Commute (P.mark π t j).p (P.B f) :=
  (Commute.all ..).map P.B

end Probe

variable {P : Probe V I Λ Ξ k} {π : Λ → Equiv.Perm I}

/-- Sign, low negative. -/
def sign (b : Bool) : ℤ := cond b 1 (-1)

/-- Accumulated sign sum (s labels still to process; σ normalization factor). -/
def bias (σ : ℝ) (s : Finset I) (t : I → Bool) : ℝ :=
  ∑ i ∈ sᶜ, (sign (t i) : ℝ) * σ

@[simp] lemma bias_univ (σ : ℝ) (t : I → Bool) : bias σ Finset.univ t = 0 := by simp [bias]

lemma sum_update {M : Type*} [AddCommMonoid M] (f : I → Bool → M)
    {s : Finset I} {i} (hi : i ∈ s) (t : I → Bool) (b : Bool) :
    ∑ j ∈ (s.erase i)ᶜ, f j (update t i b j) = f i b + ∑ j ∈ sᶜ, f j (t j) := by
  have e : (s.erase i)ᶜ = insert i sᶜ := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [e, Finset.sum_insert (by simpa using hi), update_self]
  refine congrArg _ (Finset.sum_congr rfl (fun j hj => ?_))
  rw [update_of_ne (ne_of_mem_of_not_mem hi (Finset.mem_compl.mp hj)).symm]

lemma bias_erase (σ : ℝ) {s : Finset I} {i} (hi : i ∈ s) (t : I → Bool) (b : Bool) :
    bias σ (s.erase i) (update t i b) = (sign b : ℝ) * σ + bias σ s t := by
  exact sum_update (fun _ c => (sign c : ℝ) * σ) hi t b

variable [C.Length] [C.Complete]

namespace Beam

lemma sync_mark (D : Beam P π) {t x} (h : D.Sync ∅ t x) (j) :
    StableF (P.mark π t j).p x := by
  have k := h.right j
  rw [rightMask_empty] at k
  exact k

def Opposite (D E : Beam P π) : Prop :=
  ∀ i w, (E.f i w).proj = 1 - (D.f i w).proj

variable {D E : Beam P π}

omit [C.Length] [C.Complete] in
lemma Opposite.proj (h : D.Opposite E) (i w) : E.proj i w = 1 - D.proj i w := by
  simp [Beam.proj, h i w]

omit [C.Length] [C.Complete] in
lemma Opposite.mask (h : D.Opposite E) (i) : E.mask i = (D.mask i)ᶜ := by
  ext : 1
  rw [Mask.compl_p, mask_p, mask_p, ← map_one P.lift, ← map_sub]
  exact congrArg P.lift (funext (h.proj i))

lemma Opposite.sync (h : D.Opposite E) {t x} (hx : D.Sync Finset.univ t x) :
    E.Sync Finset.univ t x := by
  constructor
  · intro i hi
    rw [h.mask i]
    exact (D.mask i).stableF_compl (hx.left i hi)
  · intro j a
    have he : E.rightMask Finset.univ t j = 1 - D.rightMask Finset.univ t j := by
      funext w
      simp [rightMask_univ, h.proj]
    rw [he, map_sub, map_one]
    exact Stable.sub (act_one _).le (hx.right j a)

private def forecast (D : Beam P π) (σ : ℝ) (s : Finset I) (t : I → Bool) (y : V.Flag) :=
  bias σ s t * len y + σ * ∑ i ∈ s, (D.mask i).contrast y

private lemma Opposite.forecast_univ (h : D.Opposite E) (σ : ℝ) (t) (y : V.Flag) :
    E.forecast σ Finset.univ t y = -D.forecast σ Finset.univ t y := by
  simp [forecast, h.mask]

private lemma forecast_step {s t y} (h : D.Sync s t y) (σ : ℝ) {i} (hi : i ∈ s) :
    D.forecast σ (s.erase i) (update t i false) ((D.fork i).outF false y) +
      D.forecast σ (s.erase i) (update t i true) ((D.fork i).outF true y)
    = 2 * D.forecast σ s t y := by
  let f := D.fork i
  have e : StableF f.m.p y := h.left i hi
  have k : (∑ j ∈ s.erase i, (D.mask j).contrast (f.outF false y)) +
           (∑ j ∈ s.erase i, (D.mask j).contrast (f.outF true y))
           = 2 * ∑ j ∈ s.erase i, (D.mask j).contrast y := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      f.contrast_outF (D.keeps_mask (Finset.mem_erase.mp hj).1.symm) e
  simp only [forecast, bias_erase _ hi, sign, Bool.cond_true, Bool.cond_false,
    Int.cast_neg, Int.cast_one]
  rw [← Finset.add_sum_erase s _ hi, ← D.fork_m i]
  linear_combination σ * k + bias σ s t * (f.len_outF y) + σ * (f.contrast_self e)

end Beam

structure Game (P : Probe V I Λ Ξ k) (π : Λ → Equiv.Perm I) where
  D : Bool → Beam P π
  W : V.Flag → ℝ
  legal : Bool → Finset I → (I → Bool) → V.Flag → Prop
  score : Bool → Finset I → (I → Bool) → V.Flag → ℝ

namespace Game

variable (g : Game P π)

structure Law : Prop where
  opposite : (g.D false).Opposite (g.D true)
  width (o i) {y} : StableF ((g.D o).mask i).p y →
    let f := (g.D o).fork i
    g.W (f.outF false y) + g.W (f.outF true y) = 2 * g.W y
  step {o s t x i} : g.legal o s t x → i ∈ s →
    let f := (g.D o).fork i
    (∀ b, g.legal o (s.erase i) (update t i b) (f.outF b x)) ∧
    2 * g.score o s t x ≤
      g.score o (s.erase i) (update t i false) (f.outF false x) +
      g.score o (s.erase i) (update t i true) (f.outF true x)
  finish {o t x} : g.legal o ∅ t x → ∀ j,
    let x' := (P.mark π t j).gradeF x
    g.legal o ∅ t x' ∧ g.score o ∅ t x ≤ g.score o ∅ t x'

variable (b c σ : ℝ)

private def drift (s : Finset I) (t : I → Bool) :=
  bias σ s t ^ 2 + s.card * σ ^ 2

private lemma drift_step {s : Finset I} {i} (hi : i ∈ s) (t : I → Bool) :
    drift σ (s.erase i) (update t i false) + drift σ (s.erase i) (update t i true) =
    2 * drift σ s t := by
  have hcard : (s.card : ℝ) = (s.erase i).card + 1 := by
    exact_mod_cast (Finset.card_erase_add_one hi).symm
  simp only [drift, bias_erase _ hi, sign, Bool.cond_true, Bool.cond_false, Int.cast_neg, Int.cast_one, hcard]
  ring

private def potential (o : Bool) (s : Finset I) (t : I → Bool) (x y : V.Flag) :=
  g.W y - b * (dist x y ^ 2 + P.disp π x + drift σ s t) +
    c * (g.score o s t x - (g.D o).forecast σ s t y)

variable {g b c}

private lemma fork_step (hg : g.Law) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {o s t x y i} (hx : g.legal o s t x) (hy : (g.D o).Sync s t y) (hi : i ∈ s) :
    ∃ t' x' y', g.legal o (s.erase i) t' x' ∧ (g.D o).Sync (s.erase i) t' y' ∧
      g.potential b c σ o s t x y ≤ g.potential b c σ o (s.erase i) t' x' y' := by
  obtain ⟨hlegal, hscore⟩ := hg.step hx hi
  let f := (g.D o).fork i
  let pot := g.potential b c σ o s t x y
  let next (a : Bool) :=
    g.potential b c σ o (s.erase i) (update t i a) (f.outF a x) (f.outF a y)
  have improve : 2 * pot ≤ next false + next true := by
    unfold pot next potential
    linear_combination
      - (hg.width o i (hy.left i hi)) +
      b * (f.dist_outF x y) + b * (P.disp_out π f ((g.D o).keeps_B i) x) +
      b * (drift_step σ hi t) + c * hscore + c * (Beam.forecast_step hy σ hi)
  have : ∃ a, pot ≤ next a := by
    by_contra! h
    linarith only [improve, h true, h false]
  obtain ⟨a, ha⟩ := this
  exact ⟨_, _, _, hlegal a, (g.D o).sync_out hy hi a, ha⟩

private lemma mark_step (hg : g.Law) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {o t x y} (hx : g.legal o ∅ t x) (hy : (g.D o).Sync ∅ t y) (s : Finset I) :
    ∃ x', g.legal o ∅ t x' ∧ (∀ j ∈ s, StableF (P.mark π t j).p x') ∧
      g.potential b c σ o ∅ t x y ≤ g.potential b c σ o ∅ t x' y := by
  induction s using Finset.induction with
  | empty => exact ⟨x, hx, by simp, le_rfl⟩
  | @insert j s _ ih =>
    obtain ⟨z, hz, hz', hz''⟩ := ih
    obtain ⟨hlegal, hscore⟩ := hg.finish hz j
    let m := P.mark π t j
    refine ⟨m.gradeF z, hlegal, fun i hi => ?_, hz''.trans ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact m.stable_gradeF z
      · exact m.stable_gradeF_comm (P.mark_commutes π t i _) (hz' i hi)
    have hd := m.dist_gradeF z y
    rw [m.gradeF_fixed ((g.D o).sync_mark hy j)] at hd
    exact add_le_add
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hd (P.disp_grade π m (P.mark_commutes π t j) z)) le_rfl) hb))
      (mul_le_mul_of_nonneg_left (sub_le_sub hscore le_rfl) hc)

private lemma run (hg : g.Law) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {o s t x y} (hx : g.legal o s t x) (hy : (g.D o).Sync s t y) :
    ∃ t' x' y', g.legal o ∅ t' x' ∧ (∀ j, StableF (P.mark π t' j).p x') ∧
      g.potential b c σ o s t x y ≤ g.potential b c σ o ∅ t' x' y' := by
  induction s using Finset.strongInductionOn generalizing t x y with
  | _ s ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
    · obtain ⟨x', hx', h, hp⟩ := mark_step σ hg hb hc hx hy Finset.univ
      exact ⟨t, x', y, hx', fun j => h j (Finset.mem_univ j), hp⟩
    obtain ⟨_, _, _, hx₁, hy₁, hstep⟩ := fork_step σ hg hb hc hx hy hi
    obtain ⟨_, _, _, hx', h, hp⟩ := ih _ (Finset.erase_ssubset hi) hx₁ hy₁
    exact ⟨_, _, _, hx', h, hstep.trans hp⟩

private lemma absorb (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ b)
    (hmass : V.rk = 1) (hlip : ∀ x y, g.W y ≤ g.W x + b * dist x y)
    (o t x y) :
    g.potential b c σ o ∅ t x y ≤
      g.W x - b * P.disp π x + c * (g.score o ∅ t x - bias σ ∅ t * len x) + b/2 := by
  have k : rate V.Flag = 1 := (total_obj (X := V.Flag)).symm.trans hmass
  have h := abs_len_sub x y
  rw [k, Real.sqrt_one, one_mul] at h
  have h2 : (len x - len y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr h
  simp only [potential, Beam.forecast, Finset.sum_empty, mul_zero, add_zero, drift,
    Finset.card_empty, Nat.cast_zero, zero_mul]
  linear_combination
    (hlip x y) +
    b/2 * (sq_nonneg (dist x y - 1)) +
    c/2 * (sq_nonneg (bias σ ∅ t - (len x - len y))) + c/2 * h2 +
    ((dist x y)^2 + (bias σ ∅ t)^2)/2 * hc' +
    b/2 * (sq_nonneg (bias σ ∅ t))

/-- There is a play with bounded loss, including the bias-times-mean
correction at the end. D is the initial dispersion `P.disp π x`.
We pay at most `b * ((2 n² + 1) * D + 2)`, n the parity cost. -/
theorem play [CharZero k] (hg : g.Law) (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ b)
    (hmass : V.rk = 1) (hσ : (Fintype.card I : ℝ) * σ ^ 2 ≤ 1)
    (hlip : ∀ x y, g.W y ≤ g.W x + b * dist x y)
    {n} (hcost : (g.D false).LowCost n)
    {x} (hseed : P.Seed x)
    {z : ℝ} (hstart : ∀ o t,
      g.legal o Finset.univ t x ∧ z ≤ g.score o Finset.univ t x) :
    ∃ o t x', g.legal o ∅ t x' ∧ (∀ j, StableF (P.mark π t j).p x') ∧
      g.W x + c * z - b * ((2 * (n:ℝ)^2 + 1) * P.disp π x + 2) ≤
      g.W x' - b * P.disp π x' + c * (g.score o ∅ t x' - bias σ ∅ t * len x') := by
  obtain ⟨y, hy, hdist⟩ := (g.D false).exists_sync hcost hseed
  let t := fun _ : I => false
  obtain ⟨o, hsync, hf⟩ : ∃ o, (g.D o).Sync Finset.univ t y ∧
      (g.D o).forecast σ Finset.univ t y ≤ 0 := by
    rcases le_total ((g.D false).forecast σ Finset.univ t y) 0 with h|h
    · exact ⟨false, hy t, h⟩
    · exact ⟨true, hg.opposite.sync (hy t),
        by rwa [hg.opposite.forecast_univ, neg_nonpos]⟩
  obtain ⟨hx, hz⟩ := hstart o t
  obtain ⟨t', x', y', hx', hmark, hp⟩ := run σ hg hb hc hx hsync
  refine ⟨o, t', x', hx', hmark, ?_⟩
  rw [← add_le_add_iff_right (b/2)]
  refine le_trans ?_ (hp.trans (absorb σ hb hc hc' hmass hlip ..))
  have hd : dist x y ^ 2 ≤ (n:ℝ)^2 * P.disp π x := by
    rw [← Real.sq_sqrt (P.disp_nonneg π x), ← mul_pow]
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mpr hdist
  have h := hlip y x
  rw [dist_comm] at h
  simp only [potential, drift, bias_univ, Finset.card_univ]
  linear_combination
    h + b/2 * (sq_nonneg (dist x y - 1)) +
    b/2 * (sq_nonneg (dist x y)) +
    2*b * hd + b * hσ + c * hz + c * hf

end Game
end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
