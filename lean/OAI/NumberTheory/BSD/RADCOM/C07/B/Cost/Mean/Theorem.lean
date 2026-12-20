module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Mean
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Codomain

noncomputable section
/-! ## Scalar summation

Majorant for the sum of increments, by monotone convergence.
Translation costs nothing on average. The E-differences telescope
with overlap two; p-differences integrate to boundary terms.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Mean
open MeasureTheory Filter Set
open scoped ENNReal

private def scale (T : ℝ) (n : ℕ) := T * (1/2)^n

private lemma scale_pos {T : ℝ} (h : 0 < T) (n : ℕ) : 0 < scale T n := by
  unfold scale; positivity

private lemma scale_succ (T : ℝ) (n : ℕ) : scale T (n+1) = scale T n / 2 := by
  unfold scale; rw [pow_succ]; ring

private lemma majorize {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {M : ℝ}
    (nn : ∀ n t, 0 ≤ F n t) (mono : Monotone F)
    (meas : ∀ n, Measurable (F n)) (int : ∀ n, Integrable (F n) μ)
    (le : ∀ n, (∫ t, F n t ∂μ) ≤ M) :
    ∃ H, (∀ t, 0 ≤ H t) ∧ Integrable H μ ∧ (∫ t, H t ∂μ) ≤ M ∧
      ∀ᵐ t ∂μ, ∀ n, F n t ≤ H t := by
  let g t := ⨆ n, ENNReal.ofReal (F n t)
  have gm : Measurable g := Measurable.iSup fun n => (meas n).ennreal_ofReal
  have gl : (∫⁻ t, g t ∂μ) ≤ ENNReal.ofReal M := by
    unfold g
    rw [lintegral_iSup (fun n => (meas n).ennreal_ofReal)
      (fun _ _ h t => ENNReal.ofReal_le_ofReal (mono h t))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (int n) (Eventually.of_forall (nn n))]
    exact ENNReal.ofReal_le_ofReal (le n)
  have gt := (gl.trans_lt ENNReal.ofReal_lt_top).ne
  have ae := ae_lt_top gm gt
  refine ⟨fun t => (g t).toReal, fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top gm.aemeasurable gt, ?_, ?_⟩
  · have hM : 0 ≤ M := (integral_nonneg (nn 0)).trans (le 0)
    rw [integral_toReal gm.aemeasurable ae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top gl).trans_eq (ENNReal.toReal_ofReal hM)
  · filter_upwards [ae] with t ht n
    exact (ENNReal.toReal_ofReal (nn n t)).symm.trans_le
      (ENNReal.toReal_mono ht.ne (le_iSup (fun n => ENNReal.ofReal (F n t)) n))

private lemma bounded_ii {f : ℝ → ℝ} {C : ℝ}
    (mf : Measurable f) (bd : ∀ t, f t ∈ Icc 0 C) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_const (c := C) |>.mono_fun mf.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      change ‖f t‖ ≤ ‖C‖
      rw [Real.norm_of_nonneg (bd t).1]
      exact (bd t).2.trans (le_abs_self _))

private lemma edge {f : ℝ → ℝ}
    (hz : ∀ t ≤ 0, f t = 0)
    (ii : ∀ a b, IntervalIntegrable f volume a b)
    {d : ℝ} (hd : 0 ≤ d) (T : ℝ) :
    (∫ t in (0:ℝ)..T, f t) - (∫ t in (0:ℝ)..T, f (t - d)) =
      ∫ t in T-d..T, f t := by
  have h : (∫ t in 0-d..0, f t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) ?_,
      intervalIntegral.integral_const, smul_zero]
    rw [uIcc_of_le (sub_le_self _ hd)]
    exact fun t ht => hz t ht.2
  rw [intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_add_adjacent_intervals (ii (0-d) 0) (ii _ (T-d)),
    h, zero_add, sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (ii 0 (T-d)) (ii _ T)]

private lemma int_bound {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (ii : IntervalIntegrable f volume a b) (bd : ∀ t, f t ≤ C) :
    (∫ t in a..b, f t) ≤ (b-a) * C := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono hab ii intervalIntegrable_const bd

private def inc (T : ℝ) (E p : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  let u := t - scale T j / 8
  (E (j+2) u - E j u) + (p j u - p j (u - scale T j))

private lemma recurrence {T J K : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (f r : ℕ → ℝ)
    (bd : ∀ j, r j ∈ Icc 0 (T * J))
    (le : ∀ j, f j ≤ r (j+2) - r j + scale T j * (K * ((j:ℝ)+1)^2))
    (n : ℕ) :
    ∑ j ∈ Finset.range n, f j ≤ T * (2 * J + 12 * K) := by
  let g (n : ℕ) := 2 * (n:ℝ)^2 + 8*n + 12
  have step : ∑ j ∈ Finset.range n, f j + scale T n * (K * g n) ≤
      r n + r (n+1) + T * (K * 12) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, scale, pow_zero, mul_one,
        g, Nat.cast_zero]
      linarith [(bd 0).1, (bd 1).1]
    | succ n ih =>
      rw [Finset.sum_range_succ, scale_succ]
      dsimp only [g] at *
      rw [Nat.cast_succ]
      linear_combination ih + le n
  have gn : 0 ≤ g n := by unfold g; positivity
  linear_combination step + mul_nonneg (scale_pos hT n).le (mul_nonneg hK gn) +
    (bd n).2 + (bd (n+1)).2

private lemma scalar {T J K : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (E p : ℕ → ℝ → ℝ)
    (Em : ∀ j, Measurable (E j))
    (El : ∀ j t, E j t ≤ E (j+2) t)
    (Eb : ∀ j t, E j t ∈ Icc 0 J) (Ez : ∀ j t, t ≤ 0 → E j t = 0)
    (pm : ∀ j, Monotone (p j))
    (pb : ∀ (j : ℕ) t, p j t ∈ Icc 0 (K * ((j:ℝ)+1)^2)) (pz : ∀ j t, t ≤ 0 → p j t = 0) :
    ∃ H : ℝ → ℝ, (∀ t, 0 ≤ H t) ∧ IntegrableOn H (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, H t) ≤ T * (2 * J + 12 * K) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ n,
        ∑ j ∈ Finset.range n, inc T E p j t ≤ H t := by
  let q j u := p j (u - scale T j)
  let g j u := (E (j+2) u - E j u) + (p j u - q j u)
  let f := inc T E p
  have qm j : Monotone (q j) := fun _ _ h => pm j (sub_le_sub_right h _)
  have gm j : Measurable (g j) :=
    ((Em _).sub (Em _)).add ((pm _).measurable.sub (qm _).measurable)
  have gb (j : ℕ) u : g j u ∈ Icc 0 (J + K * ((j:ℝ)+1)^2) := by
    constructor
    · exact add_nonneg (sub_nonneg.mpr (El _ _)) (sub_nonneg.mpr
        (pm j (sub_le_self _ (scale_pos hT j).le)))
    · exact add_le_add
        ((sub_le_self _ (Eb _ _).1).trans (Eb _ _).2)
        ((sub_le_self _ (pb _ _).1).trans (pb _ _).2)
  have gz j t (ht : t ≤ 0) : g j t = 0 := by
    simp [g, q, Ez _ _ ht, pz _ _ ht,
      pz _ _ (sub_nonpos.mpr (ht.trans (scale_pos hT j).le))]
  have fm j : Measurable (f j) :=
    (gm j).comp (measurable_id'.sub_const _)
  have fi j : IntervalIntegrable (f j) volume 0 T :=
    bounded_ii (fm j) (fun t => gb j _) _ _
  have fn j t : 0 ≤ f j t := (gb j _).1
  refine majorize (fun n t => Finset.sum_nonneg fun j _ => fn j t)
    (monotone_nat_of_le_succ fun n t => ?_) (fun _ => ?_) (fun _ => ?_) (fun n => ?_)
  · dsimp
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (fn _ _)
  · exact Finset.measurable_sum _ fun j _ => fm j
  · exact integrable_finsetSum _ fun j _ => (fi j).1
  change (∫ t in Ioc 0 T, ∑ j ∈ Finset.range n, f j t) ≤ _
  rw [← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_finsetSum fun j _ => fi j]
  have Ei j := bounded_ii (Em j) (Eb j) 0 T
  apply recurrence hT hK _ (fun j => ∫ t in (0:ℝ)..T, E j t)
  · exact fun j => ⟨intervalIntegral.integral_nonneg hT.le (fun t _ => (Eb j t).1),
      by simpa using int_bound hT.le (Ei j) (fun t => (Eb j t).2)⟩
  intro j
  apply le_trans (b := ∫ t in (0:ℝ)..T, g j t)
  · have d := div_nonneg (scale_pos hT j).le (show (0:ℝ) ≤ 8 by norm_num)
    change (∫ t in (0:ℝ)..T, g j (t - scale T j / 8)) ≤ _
    rw [← sub_nonneg, edge (gz j) (bounded_ii (gm j) (gb j)) d]
    exact intervalIntegral.integral_nonneg (sub_le_self _ d) (fun t _ => (gb j t).1)
  have pi : IntervalIntegrable (p j) volume 0 T := (pm j).intervalIntegrable
  have qi : IntervalIntegrable (q j) volume 0 T := (qm j).intervalIntegrable
  have pg : IntervalIntegrable (fun u => p j u - q j u) volume 0 T := pi.sub qi
  have eg : IntervalIntegrable (fun u => E (j+2) u - E j u) volume 0 T :=
    (Ei _).sub (Ei _)
  dsimp only [g]
  rw [intervalIntegral.integral_add eg pg,
    intervalIntegral.integral_sub (Ei _) (Ei _), intervalIntegral.integral_sub pi qi]
  refine add_le_add le_rfl ?_
  dsimp only [q]
  rw [edge (pz j) (fun _ _ => (pm j).intervalIntegrable) (scale_pos hT j).le]
  simpa using int_bound (sub_le_self T (scale_pos hT j).le) (pm j).intervalIntegrable
    (fun t => (pb j t).2)

end OAI.NumberTheory.BSD.RADCOM.Coh.Mean

/-! ## Staircase -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {W : Coh} [W.Core] {A B : W.C.Ob}

private lemma Fee.lim {ι : Type*} {l : Filter ι} [l.NeBot]
    {X : ι → W.G.Cut} {C : ι → ℝ} {x : W.G.Cut} {c : ℝ}
    (hx : Tendsto X l (𝓝 x)) (hc : Tendsto C l (𝓝 c))
    (h : ∀ i, W.Fee A (X i) (C i)) : W.Fee A x c := by
  have t := (W.isClosed_deg A).mem_of_tendsto
    (hx.prodMk_nhds (hc.const_sub (W.d A)))
    (Eventually.of_forall fun i => ⟨(h i).reg, sub_le_comm.mp (h i).le⟩)
  exact ⟨t.1, sub_le_comm.mp t.2⟩

namespace Mean

private lemma stair (ha : W.Bundle A) (hb : W.Bundle B)
    {ι : Type} [LinearOrder ι] {x y : ι → W.G.Cut} {a b : ℝ}
    (hx : Antitone x) (hy : Monotone y)
    (hxa : 0 ≤ a) (hyb : 0 ≤ b)
    (xfee : ∀ i, W.Fee A (x i) a)
    (yfee : ∀ i, W.Fee B (y i) b) :
    W.Fee (A * B)
      (meets (W.η.ob A * W.η.ob B).full fun i =>
        (W.η.ob A).cross (W.η.ob B) (x i) (y i))
      (a * W.r B + W.r A * b) := by
  let X := W.η.ob A
  let Y := W.η.ob B
  let r i := X.cross Y (x i) (y i)
  let u := meetsFin X.full x
  let z := meetsFin (X * Y).full r
  -- Strengthen the bound using last x-cut and an upper bound v of y-cuts.
  have aux (s : Finset ι) (v : W.G.Cut) (hv : v ≤ Y.full) (hub : ∀ j ∈ s, y j ≤ v) :
      W.Reg A (u s) ∧ z s ≤ X.cross Y (u s) v ∧
      W.Fee (A * B) (z s)
        (a * Y.rk + X.codim (u s) * b - (a - W.qdeg A (u s)) * Y.codim v) := by
    induction s using Finset.induction_on_max generalizing v with
    | empty =>
      dsimp only [u,z]
      rw [meetsFin_empty, meetsFin_empty, Ob.cross_full_left X hv]
      refine ⟨ha.reg_full, le_rfl, ?_⟩
      rw [show X * Y = W.η.ob (A * B) from (W.η.ob_mulT ..).symm, Ob.codim_full]
      refine ⟨(ha.mul hb).reg_full, ?_⟩
      rw [qdeg_full, show W.qdeg A X.full = 0 from qdeg_full ..,
        sub_zero, zero_mul, add_zero, sub_nonneg]
      exact mul_le_mul_of_nonneg_left (Y.codim_le v) hxa
    | insert i s hi ih =>
      have xi := (xfee i).reg
      have yi := (yfee i).reg
      have xu : x i ≤ u s := le_meetsFin xi.le (fun j hj => hx (hi j hj).le)
      have yv := hub i (Finset.mem_insert_self ..)
      obtain ⟨us, le, zs⟩ := ih _ yi.le (fun j hj => hy (hi j hj).le)
      rw [show u (insert i s) = x i by
            dsimp only [u]
            rw [meetsFin_insert]
            exact inf_eq_right.mpr xu,
          show z (insert i s) = z s ⊓ r i from meetsFin_insert ..]
      have ri : W.Reg (A*B) (r i) := xi.cyl yi
      refine ⟨xi, inf_le_right.trans (X.cross_mono Y le_rfl yv),
        zs.reg.inf ri, ?_⟩
      have ov : z s ⊔ r i = X.cross Y (u s) (y i) := by
        refine le_antisymm (sup_le le (X.cross_mono Y xu le_rfl))
          (sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right le_sup_right))
        rw [← X.cross_bot_right]
        exact le_meetsFin (Ob.cross_le_full us.le bot_le)
          fun j hj => X.cross_mono Y (meetsFin_le _ _ hj) bot_le
      have sm := zs.reg.qdeg_submod ri
      rw [ov, us.qdeg_cross yi, xi.qdeg_cross yi] at sm
      have p := mul_nonneg (sub_nonneg.mpr (X.codim_anti xu))
        (sub_nonneg.mpr (yfee i).le)
      have q := mul_nonneg (sub_nonneg.mpr (xfee i).le)
        (sub_nonneg.mpr (Y.codim_anti yv))
      linear_combination sm + zs.le + p + q
  refine Fee.lim (tendsto_meetsFin _ r) tendsto_const_nhds fun s => ?_
  apply (aux s Y.full le_rfl (fun i _ => (yfee i).reg.le)).2.2.mono
  rw [Y.codim_full, mul_zero, sub_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (X.codim_le _) hyb)

/-! ## Comparison: pole penalty and submodularity across a rational arrow -/

private def pen (A B : W.C.Ob) (f : W.G.Arr) (U : W.G.Cut) :=
  W.qdeg (W.codomain B A f) U - W.qdeg A U

variable {f : W.G.Arr} {U V : W.G.Cut}

private lemma pen_bdd (hf : W.Rational B A f) (hu : W.Reg A U) :
    pen A B f U ∈ Set.Icc 0 (W.pole B A f) := by
  refine ⟨sub_nonneg.mpr (hf.below_codomain.qdeg_le hu), ?_⟩
  unfold pen qdeg
  rw [hf.d_codomain]
  linarith [hf.below_codomain.deg_le hu]

private lemma pen_anti (hf : W.Rational B A f) (hu : W.Reg A U)
    (hv : W.Reg A V) (le : U ≤ V) :
    pen A B f V ≤ pen A B f U := by
  have h := hf.below_codomain.toIntegral.qdeg_submod hv
    (hf.below_codomain.reg_iff.mp hu)
  rw [Ob.comap_id, Ob.map_id, inf_eq_left.mpr hu.le, inf_eq_left.mpr hv.le,
    inf_eq_right.mpr le, sup_eq_right.mpr le] at h
  unfold pen
  linarith

private lemma graph (hf : W.Rational B A f) (hu : W.Reg A U) (hv : W.Reg B V) :
    W.qdeg B (V ⊓ f.comap U) + W.qdeg A (U ⊔ f.map V) ≤
      W.qdeg B V + W.qdeg A U + (pen A B f U - pen A B f (U ⊔ f.map V)) := by
  unfold pen
  linear_combination hf.integral_codomain.qdeg_submod hv (hf.below_codomain.reg_iff.mp hu)

/-! ## Comparison: one step

Energy envelope E at each scale. Incremental improvement of a
cut between two y-cuts via the rational arrow, paying a difference
of E and a difference of p.
-/

open MeasureTheory

private structure Envelope (A : W.C.Ob) (X : ℝ → W.G.Cut)
    (T J : ℝ) (E : ℕ → ℝ → ℝ) : Prop where
  meas j : Measurable (E j)
  le j t : E j t ≤ E (j+2) t
  bd j t : E j t ∈ Set.Icc 0 J
  zero j t : t ≤ 0 → E j t = 0
  inf {j t a b} {U} : a < t → X a ≤ U → t - scale T j < b → U ≤ X b →
    W.Reg A U → E j t ≤ W.qdeg A U
  pick j t c : E j t < c → ∃ U a b, a < t ∧ X a ≤ U ∧
    t - scale T j < b ∧ U ≤ X b ∧ W.Fee A U c

variable {X Y : ℝ → W.G.Cut} {T J K : ℝ}

omit [W.Core] in
private lemma envelope (hT : 0 < T)
    (nn : ∀ x, W.Reg A x → 0 ≤ W.qdeg A x)
    (xz : ∀ t ≤ 0, X t = (W.η.ob A).full)
    (xf : ∀ t, W.Fee A (X t) J) :
    ∃ E, Envelope A X T J E := by
  let S j t := { c | ∃ U a b, a < t ∧ X a ≤ U ∧
    t - scale T j < b ∧ U ≤ X b ∧ W.Fee A U c }
  have hj j t : J ∈ S j t := by
    obtain ⟨x,hx,hxt⟩ := exists_between (sub_lt_self t (scale_pos hT j))
    exact ⟨_, x, x, hxt, le_rfl, hx, le_rfl, xf x⟩
  have ne j t : (S j t).Nonempty := ⟨_, hj j t⟩
  have lb j t : 0 ∈ lowerBounds (S j t) := by
    rintro c ⟨U,a,b,_,_,_,_,h⟩
    exact (nn U h.reg).trans h.le
  have bd j t : BddBelow (S j t) := ⟨_, lb j t⟩
  have lo j t := le_csInf (ne j t) (lb j t)
  refine ⟨fun j t => sInf (S j t), ?_, ?_,
    fun j t => ⟨lo j t, csInf_le (bd j t) (hj j t)⟩, ?_, ?_, ?_⟩
  · intro j
    refine measurable_of_Iio fun c => IsOpen.measurableSet ?_
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨d,⟨U,a,b,hat,ha,htb,hb,h⟩,hd⟩ :=
      (csInf_lt_iff (bd j t) (ne j t)).mp ht
    refine ⟨Set.Ioo a (b + scale T j), fun t' h' => ?_, isOpen_Ioo,
      hat, sub_lt_iff_lt_add.mp htb⟩
    exact (csInf_lt_iff (bd j t') (ne j t')).mpr
      ⟨d, ⟨U,a,b,h'.1,ha,sub_lt_iff_lt_add.mpr h'.2,hb,h⟩,hd⟩
  · intro j t
    apply le_csInf (ne _ _)
    rintro c ⟨U,a,b,hat,ha,htb,hb,h⟩
    rw [scale_succ, scale_succ] at htb
    exact csInf_le (bd _ _) ⟨U,a,b,hat,ha,by linarith [scale_pos hT j],hb,h⟩
  · intro j t ht
    obtain ⟨x,hx,hxt⟩ := exists_between (sub_lt_self t (scale_pos hT j))
    refine le_antisymm (csInf_le (bd j t)
      ⟨_, x,x,hxt,le_rfl,hx,le_rfl,(xf x).reg,?_⟩) (lo j t)
    rw [xz _ (hxt.le.trans ht), qdeg_full]
  · exact fun ha hu hb hv h => csInf_le (bd _ _) ⟨_,_,_,ha,hu,hb,hv,h,le_rfl⟩
  · intro j t c hc
    obtain ⟨d,⟨U,a,b,hat,ha,htb,hb,h⟩,hd⟩ :=
      (csInf_lt_iff (bd j t) (ne j t)).mp hc
    exact ⟨U,a,b,hat,ha,htb,hb,h.mono hd.le⟩

private lemma step {E : ℕ → ℝ → ℝ} (he : Envelope A X T J E)
    (hx : Antitone X) (hy : Antitone Y) (rx : ∀ t, W.Reg A (X t))
    (hT : 0 < T) (j : ℕ) {t : ℝ} (ht : t ≤ T)
    (hf : W.Rational B A f)
    (arr : ∀ t, t + scale T j / 16 ≤ T →
      Y (t + scale T j / 16) ≤ f.comap (X t) ∧
      f.comap (X t) ≤ Y (t - scale T j / 16))
    (p : ℕ → ℝ → ℝ) (hp : ∀ x, p j x = pen A B f (X x))
    {m ε : ℝ} (vlo : Y t ≤ V) (vhi : V ≤ Y (t - scale T j)) (vf : W.Fee B V m)
    (hε : 0 < ε) :
    ∃ Z, Y t ≤ Z ∧ Z ≤ Y (t - scale T (j+1)) ∧
      W.Fee B Z (m + inc T E p j t + ε) := by
  let u := t - scale T j / 8
  have eu : u = t - scale T j / 8 := rfl
  obtain ⟨U,a,b,ha,hxa,hb,hxb,uf⟩ :=
    he.pick (j+2) u _ (lt_add_of_pos_right (E (j+2) u) hε)
  rw [scale_succ, scale_succ] at hb
  have hs := scale_pos hT j
  have ulo : X u ≤ U := (hx ha.le).trans hxa
  have uhi : U ≤ X (u - scale T j / 2 / 2) := hxb.trans (hx hb.le)
  refine ⟨V ⊓ f.comap U, le_inf vlo ?_, inf_le_right.trans ?_,
    vf.reg.inf (hf.reg_comap uf.reg), ?_⟩
  · exact le_trans (hy (by linarith)) ((arr u (by linarith)).1.trans (f.comap_mono ulo))
  · rw [scale_succ]
    exact (f.comap_mono uhi).trans ((arr _ (by linarith)).2.trans (hy (by linarith)))
  let l := (t - scale T j) - scale T j / 16
  have hl : l + scale T j / 16 = t - scale T j := sub_add_cancel ..
  have zhi : U ⊔ f.map V ≤ X l := by
    refine sup_le (uhi.trans (hx (by linarith))) ?_
    rw [Arr.map_le_iff_le_comap (by rw [hf.on.src]; exact vf.reg.le)]
    exact vhi.trans (hl ▸ (arr l (by linarith)).1)
  have zr := uf.reg.sup (hf.reg_map vf.reg)
  have hl' : u - scale T j < l := by linarith
  have inf := he.inf ha (hxa.trans le_sup_left) hl' zhi zr
  have pen1 := pen_anti hf (rx u) uf.reg ulo
  have pen2 := pen_anti hf zr (rx _) (zhi.trans (hx hl'.le))
  dsimp only [inc]
  rw [← eu, hp, hp]
  linear_combination graph hf uf.reg vf.reg + inf + uf.le + vf.le + pen1 + pen2

/-! ## Comparison: iteration and limit -/

private lemma pass (hT : 0 < T) (hy : Antitone Y)
    (F : ℕ → ℝ → ℝ) {M : ℝ}
    (fin : ∀ n t, t ≤ T → ∀ ε > 0, ∃ Z, Y t ≤ Z ∧ Z ≤ Y (t - scale T n) ∧
      W.Fee B Z (F n t + ε))
    (maj : ∃ H : ℝ → ℝ, (∀ t, 0 ≤ H t) ∧ IntegrableOn H (Set.Ioc 0 T) ∧
      (∫ t in Set.Ioc 0 T, H t) ≤ T * M ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ∀ n, F n t ≤ H t) :
    W.MeanFee T B Y M := by
  obtain ⟨H,h0,hi,hM,h⟩ := maj
  refine ⟨H,h0,hi,hM,?_⟩
  have mono : Antitone (fun t => len (Y t)) := fun _ _ le => len_mono (hy le)
  have ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ContinuousAt (fun x => len (Y x)) t :=
    mono.countable_not_continuousAt.measure_zero _
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h, ae] with t ht h ct
  choose Z zl zr zf using fun n => fin n t ht.2 _ (scale_pos hT n)
  have ts : Tendsto (scale T) atTop (𝓝 0) := by
    unfold scale
    simpa only [mul_zero] using tendsto_const_nhds (x := T) |>.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (show (1:ℝ)/2 < 1 by norm_num))
  have tx : Tendsto (fun n => H t + scale T n) atTop (𝓝 (H t)) := by
    simpa using ts.const_add (H t)
  refine Fee.lim (X := Z) ?_ tx fun n => (zf n).mono (add_le_add (h n) le_rfl)
  rw [tendsto_iff_dist_tendsto_zero]
  have ty : Tendsto (fun n => len (Y (t - scale T n))) atTop (𝓝 (len (Y t))) :=
    ct.tendsto.comp (by simpa using ts.const_sub t)
  refine squeeze_zero (g := fun n => len (Y (t-scale T n)) - len (Y t))
    (fun _ => dist_nonneg) (fun n => ?_) (by simpa using ty.sub_const (len (Y t)))
  rw [dist_comm, Cut.dist_eq, d1_of_le (zl n)]
  exact sub_le_sub (len_mono (zr n)) le_rfl

private lemma comparison
    (hb : W.Bundle B) (hx : Antitone X) (hy : Antitone Y)
    (hT : 0 < T) (hK : 0 ≤ K) (nn : ∀ x, W.Reg A x → 0 ≤ W.qdeg A x)
    (xz : ∀ t ≤ 0, X t = (W.η.ob A).full)
    (yz : ∀ t ≤ 0, Y t = (W.η.ob B).full)
    (xf : ∀ t, W.Fee A (X t) J)
    (arrows : ∀ j : ℕ, ∃ f, W.Rational B A f ∧
      W.pole B A f ≤ K * (j + 1 : ℝ) ^ 2 ∧
      ∀ t, t + scale T j / 16 ≤ T →
        Y (t + scale T j / 16) ≤ f.comap (X t) ∧ f.comap (X t) ≤ Y (t - scale T j / 16)) :
    W.MeanFee T B Y (2 * J + 12 * K) := by
  choose f hf hp arr using arrows
  obtain ⟨E,he⟩ := envelope hT nn xz xf
  let p j t := pen A B (f j) (X t)
  have pm j : Monotone (p j) :=
    fun _ _ le => pen_anti (hf j) (xf _).reg (xf _).reg (hx le)
  have pb (j : ℕ) t : p j t ∈ Set.Icc 0 (K * ((j:ℝ)+1)^2) :=
    Set.Icc_subset_Icc_right (hp j) (pen_bdd (hf j) (xf t).reg)
  have pz j t (ht : t ≤ 0) : p j t = 0 := by
    unfold p pen
    rw [xz t ht, qdeg_full, (hf j).below_codomain.eta, qdeg_full, sub_zero]
  refine pass hT hy (fun n t => ∑ j ∈ Finset.range n, inc T E p j t) ?_
    (scalar hT hK E p he.meas he.le he.bd he.zero pm pb pz)
  intro n t ht
  induction n with
  | zero =>
    intro ε hε
    rw [show scale T 0 = T by simp [scale]]
    refine ⟨Y (t-T), hy (by linarith), le_rfl, ?_⟩
    rw [yz _ (by linarith)]
    exact ⟨hb.reg_full, by simpa [qdeg_full] using hε.le⟩
  | succ j ih =>
    intro ε hε
    obtain ⟨V,l,r,h⟩ := ih _ (half_pos hε)
    obtain ⟨Z,zl,zr,zf⟩ :=
      step he hx hy (fun t => (xf t).reg) hT j ht (hf j) (arr j) p (fun _ => rfl)
        l r h (half_pos hε)
    rw [Finset.sum_range_succ]
    exact ⟨Z,zl,zr,zf.mono (by linarith)⟩

end Mean

public theorem feeTheory : FeeTheory where
  stair := Mean.stair
  compare := by
    intro W _ A B ha hb nn X Y hx hy T J K hT hK xz yz xf arrows
    refine Mean.comparison (X := fun t => X (min t T)) hb
      (fun _ _ le => hx (min_le_min_right _ le)) hy hT hK nn
      (fun t ht => xz _ (le_trans (min_le_left t T) ht)) yz
      (fun _ => xf _ (min_le_right ..)) (fun j => ?_)
    obtain ⟨f,hf,hp,arr⟩ := arrows j
    refine ⟨f,hf,hp, fun t ht => ?_⟩
    rw [min_eq_left (show t ≤ T by linarith [Mean.scale_pos hT j])]
    exact arr t ht

end OAI.NumberTheory.BSD.RADCOM.Coh
