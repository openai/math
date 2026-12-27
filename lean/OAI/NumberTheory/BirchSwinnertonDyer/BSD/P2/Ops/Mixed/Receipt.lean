module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec.Pitch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

open Real Canvas

variable {K : Type} [Fintype K] {P : K → Pencil} {F : Level}
    {f g : ℕ → Sec P} {X Y : Rectangle K}

lemma fac_pos (n : ℕ) : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n

lemma fac_top : Tendsto (fun n : ℕ => (n.factorial : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)

lemma fac_absorb (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C ≤ exp (n.factorial * ε) :=
  ((Real.tendsto_exp_atTop.comp (fac_top.atTop_mul_const' hε)).eventually (eventually_ge_atTop C))

/-- Packed at width `X.2` in degree and `X.1` on places. Uniform versions:
slack only at infinity, and not depending on the place. -/
structure Receipt (F : Level) (f : ℕ → Sec P) (X : Rectangle K) : Prop where
  girth : Girth f X.2
  lvl : ∀ᶠ n in atTop, (f n).AtLevel F
  fin : ∀ᶠ n in atTop, ∀ v : AbsPlace, ¬ v.IsArch →
    norm v (f n) ≤ exp (n.factorial * X.1 (.inl v))
  arch (ε) : 0 < ε → ∀ᶠ n in atTop, ∀ v : AbsPlace, v.IsArch →
    norm v (f n) ≤ exp (n.factorial * (X.1 (.inl v) + ε))

namespace Receipt

lemma raise (h : Receipt F f X) (le : ∀ v, X.1 (.inl v) ≤ Y.1 (.inl v)) (eq : X.2 = Y.2) :
    Receipt F f Y where
  girth := eq ▸ h.girth
  lvl := h.lvl
  fin := h.fin.mono fun n hn v hv => (hn v hv).trans (by specialize le v; gcongr)
  arch ε hε := (h.arch ε hε).mono fun n hn v hv => (hn v hv).trans (by specialize le v; gcongr)

lemma one : Receipt F (1 : ℕ → Sec P) 0 where
  girth := .one
  lvl := Eventually.of_forall fun _ => .one
  fin := Eventually.of_forall fun n v _ => by simpa using norm_one (P:=P) v
  arch ε hε := Eventually.of_forall fun n v _ => by
    simp; exact (norm_one v).trans (Real.one_le_exp (by positivity))

variable (hP : ∀ i, (P i).AtLevel F)
include hP

lemma mul (hf : Receipt F f X) (hg : Receipt F g Y) :
    Receipt F (f*g) (X+Y) where
  girth := hf.girth.mul hg.girth
  lvl := (hf.lvl.and hg.lvl).mono fun _ h => h.1.mul hP h.2
  fin := by
    filter_upwards [hf.fin, hg.fin] with n hf hg v hv
    rw [Prod.fst_add, Pole.add_apply, mul_add, exp_add]
    exact (norm_mul ..).trans (mul_le_mul (hf _ hv) (hg _ hv) (norm_nonneg ..) (exp_nonneg _))
  arch ε hε := by
    filter_upwards [hf.arch _ (half_pos hε), hg.arch _ (half_pos hε)] with n hf hg v hv
    apply (norm_mul ..).trans
    apply (mul_le_mul (hf _ hv) (hg _ hv) (norm_nonneg ..) (exp_nonneg _)).trans
    rw [Prod.fst_add, Pole.add_apply, ← exp_add]; apply le_of_eq; ring_nf

lemma prod {ι : Type*} {s : Finset ι} {f : ι → ℕ → Sec P} {X : ι → Rectangle K}
    (hf : ∀ i ∈ s, Receipt F (f i) (X i)) :
    Receipt F (∏ i ∈ s, f i) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (F:=F) (P:=P))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).mul hP (ih fun _ h => hf _ (Finset.mem_insert_of_mem h))

omit hP in
lemma fin_ink (h : Receipt F f X) (a b : K → ℚ) :
    ∀ᶠ n in atTop, ∀ v : AbsPlace, ¬ v.IsArch → ∀ i j,
      v.abs (ink a b f n i j) ≤ exp (n.factorial * X.1 (.inl v)) := by
  filter_upwards [h.fin] with n hn v hv i j
  rw [ink, Matrix.of_apply]
  exact (coeff_le_norm ..).trans ((norm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg ..) (norm_entire hv (Sec.entire_ofMon _ _))).trans (hn v hv)))

lemma ink_bound (u : Factorial) (h : Receipt F f X) (a b : K → ℚ) :
    MatBound ((cv u F).scale K) F X.1 (ink a b f) where
  mem := u.toFilter_le <| h.lvl.mono fun _ hn _ => Sec.AtLevel.ofMon.mul hP hn _
  point v ε hε := by
    apply u.toFilter_le
    by_cases hv : v.IsArch
    · filter_upwards [h.arch _ (half_pos hε), fac_absorb (cap P) (half_pos hε)]
        with n hn hc i
      change v.abs (ink _ _ _ _ _ _) ≤ exp (n.factorial * _)
      rw [ink, Matrix.of_apply]
      apply (coeff_le_norm ..).trans
      apply (norm_mul ..).trans
      apply (mul_le_mul ((norm_ofMon ..).trans hc) (hn v hv) (norm_nonneg ..) (exp_nonneg _)).trans
      rw [← exp_add]; apply le_of_eq; ring_nf
    · filter_upwards [h.fin_ink a b] with n hn i
      change _ ≤ exp (n.factorial * _)
      exact (hn v hv _ _).trans (by gcongr; linarith)
  outside := by
    classical
    refine ⟨insert (.infinite ratInf) X.1.finite_baseSupport.toFinset, u.toFilter_le ?_⟩
    filter_upwards [h.fin_ink a b] with n hn i v hv
    simp only [Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at hv
    have he : X.1 (.inl v) = 0 := by
      by_contra h; exact hv.2 (Pole.mem_baseSupport h)
    exact (hn v hv.1 _ _).trans (by simp [he])

lemma ready {R : Rectangle K} (h : Receipt F f R)
    (hx : (std X.1).Valid F) (hy : (std Y.1).Valid F)
    (hle : R.1 ≤ std Y.1 - std X.1) (u : Factorial) :
    Ready u F X Y f :=
  ⟨hx, hy, (h.ink_bound hP u _ _).mono hle⟩

end Receipt

open scoped NNReal NNRat

/-- Factorial mesh count at a nonnegative rational rate. -/
def takes (r : ℚ≥0) (n : ℕ) : ℕ :=
  Twist.copies r n.factorial

lemma takes_rat (r : ℚ≥0) :
    ∀ᶠ n in atTop, (takes r n : ℚ) = n.factorial * (r:ℚ) := by
  simpa only [takes, mul_comm _ (r:ℚ)] using Twist.copies_factorial r

lemma takes_real (r : ℚ≥0) :
    ∀ᶠ n in atTop, (takes r n : ℝ) = n.factorial * (r:ℝ) :=
  (takes_rat r).mono fun n h => by exact_mod_cast h

lemma takes_degrees (σ : TSec P) (r : ℚ≥0) :
    ∀ᶠ n in atTop,
      degrees P (fun i => (r:ℚ) * (σ.width i:ℚ)) n = takes r n • σ.weight := by
  let d := fun i => (r:ℚ) * (σ.width i:ℚ)
  have h : 0 ≤ d := fun _ => mul_nonneg r.coe_nonneg (by positivity)
  filter_upwards [eventually_degrees_mul P h, takes_real r] with n h hr
  ext i
  rw [← Nat.cast_inj (R:=ℝ)]
  apply mul_right_cancel₀ (show ((P i).deg:ℝ) ≠ 0 by exact_mod_cast (P i).deg_pos.ne')
  rw [h]; simp [d, TSec.width, hr]; ring

lemma takes_girth (σ : TSec P) (r : ℚ≥0) :
    Girth (fun n => σ.s ^ takes r n) (fun i => (r:ℚ) * (σ.width i:ℚ)) :=
  ⟨fun _ => by positivity, (takes_degrees σ r).mono fun _ h => h.symm ▸ σ.pure.pow _⟩

lemma power_norm (σ : TSec P) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ), (k:ℝ) ≤ n.factorial * R →
      ∀ v : AbsPlace, v.IsArch →
        norm v (σ.s^k) ≤ exp (k * σ.height + n.factorial * ε) := by
  let δ := (ε/2) / max R 1
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C, -, hC⟩ := σ.exponential hd
  filter_upwards [fac_absorb (exp C) (half_pos hε)] with n hn k hk v hv
  apply (hC k v hv).trans
  rw [← exp_nat_mul, ← exp_add]
  rw [exp_le_exp] at *
  have : k * δ ≤ n.factorial * (ε/2) := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right hk (half_pos hε).le).trans
    rw [mul_right_comm]
    gcongr; exact le_max_left ..
  linarith

lemma takes_receipt (hP : ∀ i, (P i).AtLevel F) (σ : TSec P) (hσ : σ.s.AtLevel F) (r : ℚ≥0) :
    Receipt F (fun n => σ.s ^ takes r n)
      (((r:ℝ) * σ.height) • Pole.H, fun i => (r:ℚ) * (σ.width i:ℚ)) where
  girth := takes_girth ..
  lvl := Eventually.of_forall fun _ => hσ.pow hP _
  fin := Eventually.of_forall fun n v hv => by
    simpa [Pole.H_inl, hv] using norm_entire hv (σ.entire.pow (takes r n))
  arch ε hε := by
    filter_upwards [power_norm σ r hε, takes_real r] with n hn hr v hv
    apply (hn (takes r n) hr.le v hv).trans
    simp [hr, Pole.H_inl, hv]; apply le_of_eq; ring

lemma takes_scalar (hP : ∀ i, (P i).AtLevel F) {a : Qbar}
    (ha : IsIntegral ℤ a) (hne : a ≠ 0)
    (h : (TSec.scalar P ha hne).s.AtLevel F) (r : ℚ≥0) :
    Receipt F (fun n => (TSec.scalar P ha hne).s ^ takes r n)
      ((r:ℝ) • Pole.growth a, 0) := by
  let σ := TSec.scalar P ha hne
  have hw : ∀ᶠ n in atTop, ∀ v : AbsPlace, norm v (σ.s ^ takes r n) =
      exp (n.factorial * (((r:ℝ) • Pole.growth a) (.inl v))) := by
    filter_upwards [takes_real r] with n hr v
    unfold σ; rw [TSec.s_scalar, ← map_pow, norm_scalar, map_pow, Pole.smul_apply, Pole.growth_inl]
    rw [← mul_assoc, ← hr, exp_nat_mul, exp_log (v.abs.pos_iff.mpr hne)]
  exact {
    girth := by simpa [σ, Pi.zero_def] using takes_girth σ r
    lvl := Eventually.of_forall fun _ => h.pow hP _
    fin := hw.mono fun _ hw v _ => (hw v).le
    arch ε hε := hw.mono fun _ hw v _ =>
      (hw v).le.trans (by gcongr; exact le_add_of_nonneg_right hε.le) }

lemma Receipt.congr (h : Receipt F f X) (e : f =ᶠ[atTop] g) :
    Receipt F g X where
  girth := ⟨h.girth.nn, by filter_upwards [h.girth.pure, e] with n h e; rwa [←e]⟩
  lvl := by filter_upwards [h.lvl, e] with n h e; rwa [←e]
  fin := by filter_upwards [h.fin, e] with n h e; rwa [←e]
  arch ε hε := by filter_upwards [h.arch ε hε, e] with n h e; rwa [←e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
