module

public import OAI.NumberTheory.BSD.C05.Grid.Vol.Terminal
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Density
import OAI.NumberTheory.BSD.C05.Grid.Vol.Numeric
import OAI.NumberTheory.BSD.C13.CashRat
import OAI.NumberTheory.BSD.C04.Herm.Topology

/-!
# Finite trials yielding terminal families

We specify what will suffice to produce the sequence with the
determinant limit. For each finite set of positive rational samples and
each positive tolerance, we ask for one family and approximate profile.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

open ShaFiniteness Filter Topology
open scoped BSD.CashRat

def raw (h : ℚ → ℝ) (x : ℚ) := (x : ℝ) * h x

structure Step (h : ℚ → ℝ) (T : ℚ) (ε : ℝ) (S : Finset ℚ) (η : ℝ) : Prop where
  nn {x} : 0 < x → 0 ≤ h x
  le_one {x} : 0 < x → h x ≤ 1
  mono {x y} : 0 < x → x ≤ y → h x ≤ h y
  gap : ε ≤ h T - h 1
  convex {s δ} : 0 < δ → 2 * δ < s →
    0 ≤ raw h s - 2 * raw h (s-δ) + raw h (s-2*δ)
  rot {s δ} : 0 < δ → 40 * δ < s → s ∈ S → s-40*δ ∈ S →
    (raw h s - 2 * raw h (s-δ) + raw h (s-2*δ)) * raw h (s-40*δ)
      ≤ 10 * (s:ℝ)^2 * η

variable {M : MarkAlg} {C : Stage} [C.Tensor] {k : C.Scalars Kalg}
variable {b : Type} [Fintype b] {Y : Pad b C}

def value (D : EFam M b b Y) (m : ℝ) (t : Tier) (W : DWidth (t.axes b b b)) : ℝ :=
  ((D.tier t).cell ⟨⊥,rfl⟩ W).vol / m

def Matches (J : Type) [Finite J] (v : DWidth (Ax b) → ℝ) (w : DWidth (Big b J) → ℝ) : Prop :=
  ∀ W, W.PD → w W = v (schur W) * ((W false).res Sum.inr).delta

structure Trial (M : MarkAlg) (k : C.Scalars Kalg) (Y : Pad b C)
    (T : ℚ) (ε : ℝ) (S : Finset ℚ) (η : ℝ) where
  h : ℚ → ℝ
  step : Step h T ε S η
  D : EFam M b b Y
  reg : ∀ t, (D.tier t).Reg k
  m : ℝ
  mpos : 0 < m
  null : ∀ t W, ¬ W.PD → value D m t W = 0
  mono : ∀ U V, U.PD → U ≤ V → value D m .lo U ≤ value D m .lo V
  mid : Matches b (value D m .lo) (value D m .mid)
  hi : Matches (b ⊕ b) (value D m .lo) (value D m .hi)
  volume (e : QIso b b) (v : b → ℚ) (hv : ∀ i, v i ∈ S) :
    |value D m .lo ((diag v).lift (pair e).toEmb) - ∏ i, raw h (v i)| ≤
      Nat.card b * η * (diag v).det

variable {T : ℚ} {ε : ℝ} {S : ℕ → Finset ℚ} {η : ℕ → ℝ} {u : Ultrafilter ℕ}

private lemma limit_step
    (hs : ∀ x : ℚ, 0 < x → ∀ᶠ n in (u : Filter ℕ), x ∈ S n)
    (he : Tendsto η (u : Filter ℕ) (𝓝 0))
    (ht : 1 ≤ T) (heps : 0 < ε)
    (h : ℕ → ℚ → ℝ) (hh : ∀ n, Step (h n) T ε (S n) (η n)) :
    ∃ k κ : ℝ, 0 < k ∧ 0 < κ ∧ ∀ x : ℚ, 0 < x →
      Tendsto (fun n => raw (h n) x) (u : Filter ℕ) (𝓝 (k * max ((x:ℝ)-κ) 0)) := by
  have hex (x : ℚ) : ∃ z, 0 < x → z ∈ Set.Icc 0 1 ∧
      Tendsto (fun n => h n x) (u : Filter ℕ) (𝓝 z) := by
    by_cases hx : 0 < x
    · obtain ⟨z,hz,hl⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map (fun n => h n x))
        (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall
          fun n => ⟨(hh n).nn hx,(hh n).le_one hx⟩)))
      exact ⟨z,fun _ => ⟨hz,hl⟩⟩
    · exact ⟨0,fun hp => (hx hp).elim⟩
  choose z hz using hex
  have lim (x) (hx : 0 < x) :
      Tendsto (fun n => raw (h n) x) (u : Filter ℕ) (𝓝 (raw z x)) :=
    (hz x hx).2.const_mul _
  have dlim {s δ : ℚ} (hd : 0 < δ) (hd' : 2*δ < s) :
      Tendsto (fun n => raw (h n) s - 2*raw (h n) (s-δ) + raw (h n) (s-2*δ)) (u : Filter ℕ)
        (𝓝 (raw z s - 2*raw z (s-δ) + raw z (s-2*δ))) :=
    ((lim _ (by cash only [hd,hd'])).sub
      ((lim _ (by cash only [hd,hd'])).const_mul _)).add (lim _ (sub_pos.mpr hd'))
  have cv {s δ} (hd : 0 < δ) (hd' : 2*δ < s) :
      0 ≤ raw z s - 2*raw z (s-δ) + raw z (s-2*δ) :=
    ge_of_tendsto (dlim hd hd') (Eventually.of_forall fun n => (hh n).convex hd hd')
  have hp : IsProfile z (raw z) := by
    refine ⟨fun _ => rfl,fun hx => (hz _ hx).1.1,fun hx => (hz _ hx).1.2,?_,cv,?_⟩
    · exact fun hx hy => le_of_tendsto_of_tendsto (hz _ hx).2 (hz _ (hx.trans_le hy)).2
        (Eventually.of_forall fun n => (hh n).mono hx hy)
    intro s δ hd hd'
    have hd2 : 2*δ < s := by cash only [hd,hd']
    have hy := sub_pos.mpr hd'
    refine le_antisymm ?_ (mul_nonneg (cv hd hd2)
      (mul_nonneg (Rat.cast_nonneg.mpr hy.le) (hz _ hy).1.1))
    refine (le_of_tendsto_of_tendsto ((dlim hd hd2).mul (lim _ hy))
      (he.const_mul (10 * (s:ℝ)^2)) ?_).trans (mul_zero _).le
    filter_upwards [hs s (by cash only [hd,hd']),hs _ hy] with n h1 h2
    exact (hh n).rot hd hd' h1 h2
  have gap : z 1 < z T :=
    sub_pos.mp (heps.trans_le (ge_of_tendsto
      ((hz T (one_pos.trans_le ht)).2.sub (hz _ one_pos).2)
      (Eventually.of_forall fun n => (hh n).gap)))
  obtain ⟨k,κ,hk,hκ,hshape⟩ := hp.shape ht gap
  exact ⟨k,κ,hk,hκ,fun x hx => hshape x hx ▸ lim x hx⟩

private lemma tendsto_err {v w η : ℕ → ℝ} {z : ℝ}
    (hw : Tendsto w (u : Filter ℕ) (𝓝 z)) (he : Tendsto η (u : Filter ℕ) (𝓝 0))
    {c d : ℝ} (h : ∀ᶠ n in (u : Filter ℕ), |v n - w n| ≤ c * η n * d) :
    Tendsto v (u : Filter ℕ) (𝓝 z) := by
  have hl : Tendsto (fun n => v n - w n) (u : Filter ℕ) (𝓝 0) := by
    simp only [← Real.norm_eq_abs] at h
    exact squeeze_zero_norm' h (by simpa using (he.const_mul c).mul_const d)
  simpa using hl.add hw

private lemma limit_frame
    (hs : ∀ x : ℚ, 0 < x → ∀ᶠ n in (u : Filter ℕ), x ∈ S n)
    (he : Tendsto η (u : Filter ℕ) (𝓝 0))
    (m : ∀ n, Trial M k Y T ε (S n) (η n))
    {c κ : ℝ} (lim : ∀ x : ℚ, 0 < x →
      Tendsto (fun n => raw (m n).h x) (u : Filter ℕ) (𝓝 (c * max ((x:ℝ)-κ) 0)))
    (e : QIso b b) (v : b → ℚ) (hv : ∀ i, 0 < v i) :
    Tendsto (fun n => value (m n).D (m n).m .lo ((diag v).lift (pair e).toEmb))
      (u : Filter ℕ) (𝓝 (c^(Fintype.card b) * model κ ((diag v).lift (pair e).toEmb))) := by
  rw [model_lift, model_diag κ hv, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have hn : ∀ᶠ n in (u : Filter ℕ), ∀ i, v i ∈ S n :=
    eventually_all.mpr fun i => hs _ (hv i)
  exact tendsto_err (w := fun n => ∏ i, raw (m n).h (v i))
    (tendsto_finsetProd _ (fun i _ => lim _ (hv i))) he
    (hn.mono fun n h => (m n).volume e v h)

private lemma Matches.limit (J : Type) [Finite J]
    {v : ℕ → DWidth (Ax b) → ℝ} {w : ℕ → DWidth (Big b J) → ℝ}
    (hm : ∀ n, Matches J (v n) (w n))
    {c κ : ℝ} (hl : ∀ U, DWidth.PD U →
      Tendsto (fun n => v n U) (u : Filter ℕ) (𝓝 (c * model κ U)))
    (W) (h : DWidth.PD W) :
    Tendsto (fun n => w n W) (u : Filter ℕ) (𝓝 (c * padded .inl κ W)) := by
  rw [padded_inl, ← mul_assoc]
  exact ((hl _ (schur_pd h)).mul_const _).congr'
    (Eventually.of_forall fun n => (hm n W h).symm)

private lemma limit_trial
    (op : IsOpen {W : DWidth (Ax b) | W.PD})
    (ct : ∀ κ (W : DWidth (Ax b)), W.PD → ContinuousAt (model κ) W)
    (hs : ∀ x : ℚ, 0 < x → ∀ᶠ n in (u : Filter ℕ), x ∈ S n)
    (he : Tendsto η (u : Filter ℕ) (𝓝 0))
    (ht : 1 ≤ T) (heps : 0 < ε)
    (m : ∀ n, Trial M k Y T ε (S n) (η n)) :
    Nonempty (Terminal M k Y) := by
  obtain ⟨c,κ,hc,hκ,hlim⟩ := limit_step hs he ht heps (fun n => (m n).h) (fun n => (m n).step)
  let a := c^(Fintype.card b)
  have ha : 0 < a := pow_pos hc _
  have hl (W : DWidth (Ax b)) (h : W.PD) :
      Tendsto (fun n => value (m n).D (m n).m .lo W)
        (u : Filter ℕ) (𝓝 (a * model κ W)) :=
    squeeze_frames op (fun n _ _ => (m n).mono _ _) (limit_frame hs he m hlim)
      h ((ct _ _ h).const_mul a)
  have ht (t : Tier) (W) :
      Tendsto (fun n => value (m n).D (m n).m t W)
        (u : Filter ℕ) (𝓝 (a * padded (t.firstLeft b b) κ W)) := by
    by_cases h : W.PD
    · cases t
      · rw [Tier.firstLeft, padded_refl]
        exact hl W h
      · exact Matches.limit b (fun n => (m n).mid) hl W h
      · exact Matches.limit _ (fun n => (m n).hi) hl W h
    · rw [padded_of_not _ hκ h, mul_zero]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((m n).null _ _ h).symm)
  refine ⟨{ D := fun n => (m n).D
            reg := fun n => (m n).reg
            u := u
            mass := fun n => (m n).m * a
            mass_pos := fun n => mul_pos (m n).mpos ha
            κ := κ
            κ_pos := hκ
            limit := ?_ }⟩
  intro t W
  have hg := (ht t W).div_const a
  rw [mul_div_cancel_left₀ _ ha.ne'] at hg
  simpa only [value, padded, div_div] using hg

lemma terminal
    (ht : 1 ≤ T) (heps : 0 < ε)
    (h : ∀ S : Finset ℚ, (∀ x ∈ S, 0 < x) →
      ∀ η : ℝ, 0 < η → Nonempty (Trial M k Y T ε S η)) :
    Nonempty (Terminal M k Y) := by
  have op : IsOpen {W : DWidth (Ax b) | W.PD} := by
    rw [isOpen_iff_mem_nhds]
    intro W h
    exact Filter.eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (h i).eventually
  have ct (κ : ℝ) (W : DWidth (Ax b)) (h : W.PD) : ContinuousAt (model κ) W := by
    have a (i) : ContinuousAt (fun W => W i) W := (continuous_apply i).continuousAt
    have ci := (Herm.continuousAt_inv (h true).det_ne_zero).comp (a true)
    exact (Herm.continuous_delta.continuousAt.comp (a true)).mul
      (Herm.continuous_delta.continuousAt.comp ((a false).sub (ci.const_smul κ)))
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let S n := ((Finset.range n).image q).filter (0 < ·)
  have hs (x : ℚ) (hx : 0 < x) : ∀ᶠ n in atTop, x ∈ S n := by
    obtain ⟨i,hi⟩ := hq x
    filter_upwards [eventually_gt_atTop i] with n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hn,hi⟩,hx⟩
  exact limit_trial op ct
    (fun x hx => Ultrafilter.of_le _ (hs x hx))
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)) ht heps
    (fun n => (h (S n) (fun _ h => (Finset.mem_filter.mp h).2) _ (by positivity)).some)

end OAI.NumberTheory.BSD.C05.Vol

/-!
## Product induction

A volume profile for blocks in the workspace. Here we include the
determinant factor, and divide by the mass. We prove a simple error
bound for the finite-product formula, given that the operation of
peeling off one pair works to within error.
-/

namespace OAI.NumberTheory.BSD.C05.Vol

open scoped BSD.CashRat

abbrev Profile (W : Type) :=
  {A T : Type} → [Finite A] → [Finite T] → QIso (T ⊕ A) W → DWidth (Ax A) → ℝ

variable {W : Type}

structure Peels (cost : ℕ) (S : Finset ℚ) (η : ℝ) (F : Profile W) (p : ℚ → ℝ) : Prop where
  bound (y) : y ∈ S → |p y| ≤ y
  base {A T : Type} [Finite A] [Finite T] [IsEmpty A] (e : QIso (T ⊕ A) W)
    (U : DWidth (Ax A)) : F e U = 1
  step {A T B : Type} [Finite A] [Finite T] [Finite B]
    (e : QIso (T ⊕ A) W) (g : QIso (Unit ⊕ B) A)
    (hc : Nat.card B ≤ cost) (y) (hy : y ∈ S)
    (v : B → ℚ) (hv : ∀ i, v i ∈ S) :
    |F e ((frame g).joinWidth (thin y) (diag v)) - F (graft e g) (diag v) * p y| ≤
      (diag v).det * y * η

namespace Peels

private lemma combine {nη η d y f g P p : ℝ}
    (hb : |p| ≤ y) (hs : |f - g*p| ≤ d*y*η) (hr : |g - P| ≤ nη*d) :
    |f - p*P| ≤ (nη+η)*(y*d) := by
  have hm : |(g-P)*p| ≤ nη*d*y := by
    rw [abs_mul]
    exact mul_le_mul hr hb (abs_nonneg _) ((abs_nonneg _).trans hr)
  cash only [hs,hm]

variable {cost : ℕ} {S : Finset ℚ} {η : ℝ} {F : Profile W} {p : ℚ → ℝ}

lemma prod (h : Peels cost S η F p) {A T : Type} [Fintype A] [Finite T]
    (hc : Nat.card A ≤ cost) (e : QIso (T ⊕ A) W)
    (v : A → ℚ) (hv : ∀ i, v i ∈ S) :
    |F e (diag v) - ∏ i, p (v i)| ≤ Nat.card A * η * (diag v).det := by
  rw [Nat.card_eq_fintype_card] at *
  generalize hn : Fintype.card A = n at *
  induction n generalizing A T with
  | zero =>
    let := Fintype.card_eq_zero_iff.mp hn
    simp [h.base]
  | succ n ih =>
    have hc' : n ≤ cost := (Nat.le_succ n).trans hc
    let g : Unit ⊕ Fin n ≃ A := Fintype.equivOfCardEq (by simp [hn,add_comm])
    let w := v ∘ g ∘ Sum.inr
    let y := v (g (.inl ()))
    have pp : ∏ i, p (v i) = p y * ∏ j, p (w j) := by
      rw [← g.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique]
      rfl
    have dg : (frame (.reindex g)).joinWidth (thin y) (diag w) = diag v :=
      diag_join g v
    rw [pp, ← dg, frame_det, det_thin, Nat.cast_succ, add_mul, one_mul]
    refine combine (h.bound y (hv _))
      (h.step e (.reindex g) (by simpa) y (hv _) w (fun i => hv _)) ?_
    exact ih _ w (fun i => hv _) (Fintype.card_fin n) hc'

end Peels

end OAI.NumberTheory.BSD.C05.Vol
