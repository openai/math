module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Soft

/-!
# Formal implicit closure

About vaned series. A zero-fixed solution of
Y = X ∑ Aᵢ(Y) Bᵢ + Y² D(Y)
is approximated modulo Xⁿ⁺¹ by the n-th iterate starting at Y=0.
If the inputs have soft envelope h(n), we can use a fixed constant
multiple of h(n) (after overbooking for archimedean costs)
uniformly in the number of iterations.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Cascade
open PowerSeries Filter Topology
local notation "Ω" => AlgebraicClosure ℚ

variable {ι : Type*} [Fintype ι]

section
variable {R : Type*} [CommRing R]
  (A B : ι → R⟦X⟧) (D : R⟦X⟧) {Y Z : R⟦X⟧}

lemma dvd_subst (P : R⟦X⟧) (hy : constantCoeff Y = 0) (hz : constantCoeff Z = 0)
    {n : ℕ} (h : X^n ∣ Y-Z) :
    X^n ∣ P.subst Y - P.subst Z := by
  apply X_pow_dvd_iff.mpr
  intro m hm
  rw [map_sub,coeff_subst_range hy,coeff_subst_range hz,sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := X_pow_dvd_iff.mp (h.trans (sub_dvd_pow_sub_pow _ _ j)) m hm
  rw [map_sub,sub_eq_zero] at he
  rw [he]

def step (Y : R⟦X⟧) :=
  X * ∑ i, (A i).subst Y * B i + Y^2 * D.subst Y

lemma dvd_step (hy : constantCoeff Y = 0) (hz : constantCoeff Z = 0)
    {n : ℕ} (h : X^n ∣ Y-Z) :
    X^(n+1) ∣ step A B D Y - step A B D Z := by
  rw [step,step,pow_succ', add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  apply dvd_add
  · exact mul_dvd_mul dvd_rfl (Finset.dvd_sum fun i _ => by
      rw [← sub_mul]; exact dvd_mul_of_dvd_left (dvd_subst _ hy hz h) _)
  rw [show _ - _ = Y^2 * (D.subst Y - D.subst Z) + (Y+Z)*(Y-Z)*D.subst Z by ring]
  have hy' := X_dvd_iff.mpr hy
  have hz' := X_dvd_iff.mpr hz
  rw [sq]
  exact dvd_add (mul_dvd_mul (dvd_mul_of_dvd_left hy' _) (dvd_subst _ hy hz h))
    (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_add hy' hz') h) _)

def iter : ℕ → R⟦X⟧
  | 0 => 0
  | n+1 => step A B D (iter n)

lemma zero_iter (n : ℕ) : constantCoeff (iter A B D n) = 0 := by
  induction n with
  | zero => rw [iter,map_zero]
  | succ n ih => simp [iter,step,ih]

lemma coeff_iter (hy : constantCoeff Y = 0) (he : Y = step A B D Y) (n : ℕ) :
    coeff n (iter A B D n) = coeff n Y := by
  suffices X^(n+1) ∣ iter A B D n - Y by
    have := X_pow_dvd_iff.mp this n (by omega)
    rwa [map_sub,sub_eq_zero] at this
  induction n with
  | zero => simp [iter,X_dvd_iff,hy]
  | succ n ih => rw [iter,he]; exact dvd_step _ _ _ (zero_iter ..) hy ih

lemma map_iter {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (iter A B D n).map f =
      iter (fun i => (A i).map f) (fun i => (B i).map f) (D.map f) n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter,step,map_add,map_mul,map_X,map_sum,map_pow,map_subst _ _ (zero_iter ..),ih]

end

variable {A B : ι → Ω⟦X⟧} {D : Ω⟦X⟧}

lemma budget {N : ℕ} {v : Place ℚ} {g : GalAbs ℚ} {c : ℝ}
    (ho : overhead N v ≤ c) (hk : Fintype.card ι * spike v ≤ c)
    (ha : ∀ i, Bud v g N c (A i) c)
    (hb : ∀ i, Bud v g N c (B i) c)
    (hd : Bud v g N c D c) (n : ℕ) :
    Bud v g N (40*c) (iter A B D n) (-10*c) := by
  have hc := (overhead_soft.pos N v).trans ho
  have hl := (overhead_log N v).trans ho
  have hs := (overhead_spike N v).trans ho
  have hfit : c + -10*c + c ≤ 0 := by linarith
  induction n with
  | zero => rw [iter]; exact .zero
  | succ n ih =>
    rw [iter,step]
    refine (Bud.add (c := -11*c) ?_ ?_).mono (by linarith)
    · have he : ((Finset.univ (α := ι)).card : ℝ) ≤ Real.exp (Fintype.card ι) := by
        rw [Finset.card_univ]
        linarith [Real.add_one_le_exp (Fintype.card ι)]
      exact (Bud.X.mul (Bud.sum (fun i _ =>
        ((ha i).subst ih (zero_iter ..) hl hfit).mul ((hb i).widen (by linarith)) hl) he) hl).mono
        (by linarith)
    · exact ((ih.pow hl 2).mul (hd.subst ih (zero_iter ..) hl hfit) hl).mono
        (by push_cast; linarith)

lemma vaned_diag (ha : ∀ i, Vaned (A i)) (hb : ∀ i, Vaned (B i)) (hd : Vaned D) :
    Vaned (mk fun n => coeff n (iter A B D n)) := by
  choose f hf ho fa fb using fun i => fund_pair (ha i) (hb i)
  obtain ⟨l,hl,hlo,fd,_⟩ := fund_pair hd hd
  let k : ℕ → Bill := fun _ => (Fintype.card ι : ℝ) • spike
  have hk : Soft k := Soft.const (smul_nonneg (by positivity) spike_nonneg)
  have hf' : Soft (∑ i, f i) := Soft.sum fun i _ => hf i
  let h := l + ∑ i, f i + k
  have hh : Soft h := (hl.add hf').add hk
  have hl' : l ≤ h := (le_add_of_nonneg_right hf'.nonneg).trans (le_add_of_nonneg_right hk.nonneg)
  have hfi (i : ι) : f i ≤ h :=
    (Finset.single_le_sum (fun j _ => (hf j).nonneg) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left hl.nonneg).trans (le_add_of_nonneg_right hk.nonneg))
  have hk' : k ≤ h := le_add_of_nonneg_left (add_nonneg hl.nonneg hf'.nonneg)
  apply funded (hh.smul (by norm_num : (0:ℝ) ≤ 40))
  · filter_upwards [eventually_all.mpr (fun i => (ha i).fixed'),
      eventually_all.mpr (fun i => (hb i).fixed'),hd.fixed'] with g ga gb gd
    ext n
    unfold σact at *
    rw [coeff_map,coeff_mk,← coeff_map,map_iter, gd]
    simp only [ga,gb]
  · intro N v g n hn
    rw [coeff_mk, Pi.smul_apply, Finsupp.smul_apply,smul_eq_mul]
    exact (budget ((hlo.trans hl') N v) (hk' N v)
      (fun i => (fa i).mono (hfi i) N v g)
      (fun i => (fb i).mono (hfi i) N v g)
      (fd.mono hl' N v g) n n hn).mono (by linarith [hh.pos N v])

public lemma plume {a b : ι → ℂ → ℂ} {d f : ℂ → ℂ}
    (ha : ∀ i, Plume (a i)) (hb : ∀ i, Plume (b i)) (hd : Plume d)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, f z = z * ∑ i, a i (f z) * b i z + f z ^ 2 * d (f z)) :
    Plume f := by
  choose A hA eA using fun i => (ha i).lifts
  choose B hB eB using fun i => (hb i).lifts
  obtain ⟨D,hD,eD⟩ := hd.lifts
  refine ⟨hf, _, vaned_diag hA hB hD, ?_⟩
  ext n
  rw [coeff_map,coeff_mk,← coeff_map,map_iter,eD]
  simp only [eA,eB]
  apply coeff_iter _ _ _ ((constantCoeff_series hf).trans h0)
  let u (i : ι) := a i ∘ f
  have hu (i : ι) : AnalyticAt ℂ (u i) 0 :=
    (show AnalyticAt ℂ (a i) (f 0) from h0.symm ▸ (ha i).analytic).comp hf
  have hd' : AnalyticAt ℂ (d ∘ f) 0 :=
    (show AnalyticAt ℂ d (f 0) from h0.symm ▸ hd.analytic).comp hf
  have he' : f =ᶠ[𝓝 0] (fun z => z) * (∑ i, u i * b i) + f ^ 2 * (d ∘ f) := by
    filter_upwards [he] with z hz
    simpa [u,Finset.sum_apply]
  have hs : AnalyticAt ℂ (∑ i, u i * b i) 0 :=
    Finset.analyticAt_sum _ fun i _ => (hu i).mul (hb i).analytic
  refine (series_congr he').trans ?_
  rw [map_add,series_mul (show AnalyticAt ℂ (fun z => z) (0:ℂ) from analyticAt_id) hs,
    series_mul (hf.pow _) hd', map_sum, series_id, series_pow hf, series_comp hd.analytic hf h0, step]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    rw [series_mul (hu i) (hb i).analytic]
    unfold u; rw [series_comp (ha i).analytic hf h0]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Cascade
