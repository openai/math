module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountBounds

/-!
# Operations on bounded lists
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

namespace Count

variable {σ : Scale} {I J A B : ℕ → Type}

namespace LocalBound

section

variable {h h' : ℝ} {K : Type} [Norm K] {x : ∀ n, I n → K}

theorem mono (hx : LocalBound σ h x) (hh : h ≤ h') : LocalBound σ h' x := by
  intro ε hε
  exact (hx ε hε).mono fun n hxn i =>
    (hxn i).trans (σ.rad_mono n (by gcongr))

theorem of_le {K' : Type} [Norm K'] {y : ∀ n, I n → K'} (hx : LocalBound σ h x)
    (hy : ∀ᶠ n in σ.f, ∀ i, ‖y n i‖ ≤ ‖x n i‖) :
    LocalBound σ h y := by
  intro ε hε
  filter_upwards [hy, hx ε hε] with n hy hx i using (hy i).trans (hx i)

theorem congr {y} (hx : LocalBound σ h x)
    (hy : ∀ᶠ n in σ.f, x n = y n) : LocalBound σ h y :=
  hx.of_le (hy.mono fun _ he _ => by rw [he])

theorem reindex (hx : LocalBound σ h x) (f : ∀ n, J n → I n) :
    LocalBound σ h (fun n j => x n (f n j)) :=
  fun ε hε => (hx ε hε).mono fun _ hx _ => hx _

theorem of_const_mul {C : ℝ}
    (hx : ∀ᶠ n in σ.f, ∀ i, ‖x n i‖ ≤ C * σ.rad n h) : LocalBound σ h x := by
  intro ε hε
  filter_upwards [hx, σ.mul_rad_le (show h < h+ε by linarith) C] with n hx hn i
  exact (hx i).trans hn

theorem of_exact (hx : ∀ᶠ n in σ.f, ∀ i, ‖x n i‖ ≤ σ.rad n h) :
    LocalBound σ h x :=
  of_const_mul (C := 1) (by simpa)

theorem of_constant {C : ℝ} (hx : ∀ᶠ n in σ.f, ∀ i, ‖x n i‖ ≤ C) :
    LocalBound σ 0 x :=
  of_const_mul (C := C) (by simpa)

end

variable {h h' : ℝ} {K : Type}

section
variable [SeminormedAddCommGroup K] {x y : ∀ n, I n → K}

theorem zero : LocalBound σ h (0 : ∀ n, I n → K) :=
  of_exact (Eventually.of_forall fun _ _ => by simpa using (σ.rad_pos ..).le)

theorem neg (hx : LocalBound σ h x) : LocalBound σ h (-x) :=
  hx.of_le (by simp)

theorem add (hx : LocalBound σ h x) (hy : LocalBound σ h y) :
    LocalBound σ h (x+y) := by
  intro ε hε
  filter_upwards [hx _ (half_pos hε), hy _ (half_pos hε),
    σ.mul_rad_le (show h + ε/2 < h + ε by linarith) 2] with n hx hy h2 i
  exact (norm_add_le ..).trans ((add_le_add (hx i) (hy i)).trans (by rwa [← two_mul]))

theorem sub (hx : LocalBound σ h x) (hy : LocalBound σ h y) :
    LocalBound σ h (x-y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum_inner [∀ n, Fintype (A n)] {z : ∀ n, I n × A n → K}
    (hz : LocalBound σ h z) (hA : Slow σ (fun n => Fintype.card (A n))) :
    LocalBound σ h (fun n i => ∑ j, z n (i,j)) := by
  intro ε hε
  filter_upwards [hz _ (half_pos hε), hA _ (half_pos hε)] with n hz hA i
  refine (norm_sum_le_of_le _ (fun j _ => hz (i,j))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hA (σ.rad_pos ..).le).trans (by
    rw [← Scale.rad_add]; apply le_of_eq; congr 1; ring)

theorem of_range (hx : LocalBound σ h x) {z : ∀ n, J n → K}
    (hz : ∀ᶠ n in σ.f, ∀ j, z n j = 0 ∨ z n j ∈ Set.range (x n)) :
    LocalBound σ h z := by
  intro ε hε
  filter_upwards [hx ε hε, hz] with n hx hz j
  rcases hz j with e | ⟨i,e⟩
  · rw [e,norm_zero]; exact (σ.rad_pos ..).le
  · rw [← e]; exact hx _

end

theorem mul [SeminormedRing K] {x y : ∀ n, I n → K}
    (hx : LocalBound σ h x) (hy : LocalBound σ h' y) :
    LocalBound σ (h+h') (x*y) := by
  intro ε hε
  filter_upwards [hx _ (half_pos hε), hy _ (half_pos hε)] with n hx hy i
  rw [show h+h'+ε = (h+ε/2)+(h'+ε/2) by ring, Scale.rad_add]
  exact (norm_mul_le ..).trans (mul_le_mul (hx i) (hy i) (norm_nonneg _) (σ.rad_pos ..).le)

end LocalBound

/-! ### Global bound -/

namespace Bound

variable {F L : Level} {p q : Pole} {x y : ∀ n, I n → Qbar}

theorem mono (hx : Bound σ F p x) (h : p ≤ q) : Bound σ F q x :=
  { hx with
    point := fun v ε hε => (hx.point v ε hε).mono fun n hx i =>
      (hx i).trans (σ.rad_mono n (add_le_add_left (h _) _)) }

theorem extend (hx : Bound σ F p x) (h : F ≤ L) : Bound σ L p x :=
  { hx with mem := hx.mem.mono fun _ hx i => h (hx i) }

theorem inf (hx : Bound σ F p x) (hy : Bound σ F q x) : Bound σ F (p ⊓ q) x := by
  refine { hx with point := ?_ }
  intro v ε hε
  simp only [Pole.inf_apply]
  rcases le_total (p (.inl v)) (q (.inl v)) with h | h
  · rw [inf_eq_left.mpr h]; exact hx.point v ε hε
  · rw [inf_eq_right.mpr h]; exact hy.point v ε hε

lemma abs_nonarch {v : AbsPlace} (hv : v.base ≠ .infinite ratInf) :
    IsNonarchimedean v.abs := by
  intro a b
  obtain ⟨F,ha⟩ := Level.exists_mem a
  obtain ⟨L,hb⟩ := Level.exists_mem b
  let M := F ⊔ L
  let a' : M := ⟨a, (show F ≤ M from le_sup_left) ha⟩
  let b' : M := ⟨b, (show L ≤ M from le_sup_right) hb⟩
  change v.abs ↑(a'+b') ≤ max (v.abs a') (v.abs b')
  rw [v.abs_coe, v.abs_coe, v.abs_coe, map_add]
  rw [← v.below M] at hv
  generalize v.res M = w at *
  cases w with
  | infinite w =>
    exact (hv (congrArg Place.infinite (Subsingleton.elim ..))).elim
  | finite w =>
    exact IsUltrametricDist.norm_add_le_max (S := w.Completion) _ _

theorem local_abs (hx : Bound σ F p x) (v : AbsPlace) :
    letI := v.abs.toNormedField
    LocalBound σ (p (.inl v)) x := hx.point v

theorem of_range (hx : Bound σ F p x) {z : ∀ n, J n → Qbar}
    (hz : ∀ᶠ n in σ.f, ∀ j, z n j = 0 ∨ z n j ∈ Set.range (x n)) :
    Bound σ F p z where
  mem := by
    filter_upwards [hx.mem, hz] with n hx hz j
    rcases hz j with e | ⟨i,e⟩
    · rw [e]; exact zero_mem _
    · rw [← e]; exact hx _
  point v := by
    let := v.abs.toNormedField
    exact (hx.local_abs v).of_range hz
  outside := by
    obtain ⟨s,h⟩ := hx.outside
    refine ⟨s, ?_⟩
    filter_upwards [h,hz] with n hx hz j v hv
    rcases hz j with e | ⟨i,e⟩
    · simp [e]
    · rw [← e]; exact hx _ _ hv

theorem congr (hx : Bound σ F p x) (hy : ∀ᶠ n in σ.f, x n = y n) :
    Bound σ F p y :=
  hx.of_range (hy.mono fun _ h i => Or.inr ⟨i,congrFun h i⟩)

theorem reindex (hx : Bound σ F p x) (f : ∀ n, J n → I n) :
    Bound σ F p (fun n j => x n (f n j)) :=
  hx.of_range (Eventually.of_forall fun _ _ => Or.inr ⟨_,rfl⟩)

theorem zero : Bound σ F p (0 : ∀ n, I n → Qbar) where
  mem := Eventually.of_forall fun _ _ => zero_mem _
  point v := by let := v.abs.toNormedField; exact LocalBound.zero (K := Qbar) (I := I)
  outside := ⟨∅, by simp⟩

theorem one : Bound σ F 0 (1 : ∀ n, I n → Qbar) where
  mem := Eventually.of_forall fun _ _ => one_mem _
  point _ ε hε := by
    filter_upwards [σ.le_rad hε 1] with n hn i
    simpa
  outside := ⟨∅, by simp⟩

theorem neg (hx : Bound σ F p x) : Bound σ F p (-x) where
  mem := hx.mem.mono fun _ h _ => neg_mem (h _)
  point v := by let := v.abs.toNormedField; exact (hx.local_abs v).neg
  outside := by simpa using hx.outside

theorem add (hx : Bound σ F p x) (hy : Bound σ F p y) : Bound σ F p (x+y) where
  mem := (hx.mem.and hy.mem).mono fun _ h _ => add_mem (h.1 _) (h.2 _)
  point v := by let := v.abs.toNormedField; exact (hx.local_abs v).add (hy.local_abs v)
  outside := by
    classical
    obtain ⟨s,hs⟩ := hx.outside
    obtain ⟨t,ht⟩ := hy.outside
    refine ⟨insert (.infinite ratInf) (s ∪ t), ?_⟩
    filter_upwards [hs, ht] with n hx hy i v hv
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hv
    exact (abs_nonarch hv.1 _ _).trans (max_le (hx i v hv.2.1) (hy i v hv.2.2))

theorem sub (hx : Bound σ F p x) (hy : Bound σ F p y) : Bound σ F p (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Bound σ F p x) (hy : Bound σ F q y) : Bound σ F (p+q) (x*y) where
  mem := (hx.mem.and hy.mem).mono fun _ h _ => mul_mem (h.1 _) (h.2 _)
  point v := by let := v.abs.toNormedField; exact (hx.local_abs v).mul (hy.local_abs v)
  outside := by
    classical
    obtain ⟨s,hs⟩ := hx.outside
    obtain ⟨t,ht⟩ := hy.outside
    refine ⟨s ∪ t, ?_⟩
    filter_upwards [hs, ht] with n hx hy i v hv
    simp only [Finset.mem_union, not_or] at hv
    rw [Pi.mul_apply, Pi.mul_apply, map_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (hx i v hv.1)) (hy i v hv.2)

theorem sum_inner [∀ n, Fintype (A n)] {z : ∀ n, I n × A n → Qbar}
    (hz : Bound σ F p z) (hA : Slow σ (fun n => Fintype.card (A n))) :
    Bound σ F p (fun n i => ∑ j, z n (i,j)) where
  mem := hz.mem.mono fun _ h _ => sum_mem fun _ _ => h _
  point v := by let := v.abs.toNormedField; exact (hz.local_abs v).sum_inner hA
  outside := by
    classical
    obtain ⟨s,h⟩ := hz.outside
    refine ⟨insert (.infinite ratInf) s, ?_⟩
    filter_upwards [h] with n hz i v hv
    simp only [Finset.mem_insert, not_or] at hv
    exact Finset.sum_induction _ (fun a => v.abs a ≤ 1)
      (fun _ _ h k => (abs_nonarch hv.1 _ _).trans (max_le h k)) (by simp)
      (fun _ _ => hz _ v hv.2)

end Bound

/-! ### Vector and matrix bounds -/

namespace BB

variable {F : Level} {p q : Pole}
variable {x y : ∀ n, I n → A n → Qbar}

theorem zero : BB σ F p (0 : ∀ n, I n → A n → Qbar) :=
  Bound.zero (I := fun n => I n × A n)

theorem mono (hx : BB σ F p x) (h : p ≤ q) : BB σ F q x :=
  Bound.mono hx h

theorem congr (hx : BB σ F p x) (h : ∀ᶠ n in σ.f, x n = y n) :
    BB σ F p y :=
  Bound.congr hx (h.mono fun _ hn => by simp only [hn])

theorem add (hx : BB σ F p x) (hy : BB σ F p y) : BB σ F p (x+y) :=
  Bound.add hx hy

theorem neg (hx : BB σ F p x) : BB σ F p (-x) :=
  Bound.neg hx

theorem sub (hx : BB σ F p x) (hy : BB σ F p y) : BB σ F p (x-y) :=
  Bound.sub hx hy


theorem reindex (hx : BB σ F p x) (f : ∀ n, J n → I n) :
    BB σ F p (fun n j => x n (f n j)) :=
  Bound.reindex hx (fun n (j : J n × A n) => (f n j.1, j.2))

end BB

namespace MatBound

variable {F : Level} {p q : Pole}
variable {x y : ∀ n, Matrix (I n) (A n) Qbar}

theorem zero : MatBound σ F p (0 : ∀ n, Matrix (I n) (A n) Qbar) :=
  Bound.zero (I := fun n => I n × A n)

theorem mono (hx : MatBound σ F p x) (h : p ≤ q) : MatBound σ F q x :=
  Bound.mono hx h

theorem congr (hx : MatBound σ F p x) (h : ∀ᶠ n in σ.f, x n = y n) :
    MatBound σ F p y :=
  Bound.congr hx (h.mono fun _ hn => by simp only [hn])

theorem add (hx : MatBound σ F p x) (hy : MatBound σ F p y) : MatBound σ F p (x+y) :=
  Bound.add hx hy

theorem neg (hx : MatBound σ F p x) : MatBound σ F p (-x) :=
  Bound.neg hx

theorem sub (hx : MatBound σ F p x) (hy : MatBound σ F p y) : MatBound σ F p (x-y) :=
  Bound.sub hx hy


variable [∀ n, Fintype (A n)]

theorem act {z : Lists J A Qbar} (hx : MatBound σ F p x) (hz : BB σ F q z)
    (hA : Slow σ (fun n => Fintype.card (A n))) :
    BB σ F (p+q) (run x z) :=
  Bound.sum_inner (Bound.mul
    (Bound.reindex hx (fun n (aji : (J n × I n) × A n) => (aji.1.2,aji.2)))
    (Bound.reindex hz (fun n (aji : (J n × I n) × A n) => (aji.1.1,aji.2)))) hA

theorem mul {z : ∀ n, Matrix (A n) (J n) Qbar} (hx : MatBound σ F p x)
    (hz : MatBound σ F q z) (hA : Slow σ (fun n => Fintype.card (A n))) :
    MatBound σ F (p+q) (fun n => x n * z n) :=
  Bound.sum_inner (Bound.mul
    (Bound.reindex hx (fun n (aij : (I n × J n) × A n) => (aij.1.1,aij.2)))
    (Bound.reindex hz (fun n (aij : (I n × J n) × A n) => (aij.2,aij.1.2)))) hA

end MatBound

namespace LocalBB

variable {K : Type} [SeminormedRing K] {p q : ℝ}
variable {x y : ∀ n, I n → A n → K}

theorem zero : LocalBB σ p (0 : ∀ n, I n → A n → K) :=
  LocalBound.zero (K := K) (I := fun n => I n × A n)

theorem mono (hx : LocalBB σ p x) (h : p ≤ q) : LocalBB σ q x :=
  LocalBound.mono hx h

theorem congr (hx : LocalBB σ p x) (h : ∀ᶠ n in σ.f, x n = y n) :
    LocalBB σ p y :=
  LocalBound.congr hx (h.mono fun _ hn => by simp only [hn])

theorem add (hx : LocalBB σ p x) (hy : LocalBB σ p y) : LocalBB σ p (x+y) :=
  LocalBound.add hx hy

theorem neg (hx : LocalBB σ p x) : LocalBB σ p (-x) :=
  LocalBound.neg hx

theorem sub (hx : LocalBB σ p x) (hy : LocalBB σ p y) : LocalBB σ p (x-y) :=
  LocalBound.sub hx hy


theorem reindex (hx : LocalBB σ p x) (f : ∀ n, J n → I n) :
    LocalBB σ p (fun n j => x n (f n j)) :=
  LocalBound.reindex hx (fun n (j : J n × A n) => (f n j.1, j.2))

end LocalBB

namespace LocalMatBound

variable {K : Type} [SeminormedRing K] {p q : ℝ}
variable {x y : ∀ n, Matrix (I n) (A n) K}

theorem zero : LocalMatBound σ p (0 : ∀ n, Matrix (I n) (A n) K) :=
  LocalBound.zero (K := K) (I := fun n => I n × A n)

theorem mono (hx : LocalMatBound σ p x) (h : p ≤ q) : LocalMatBound σ q x :=
  LocalBound.mono hx h

theorem congr (hx : LocalMatBound σ p x) (h : ∀ᶠ n in σ.f, x n = y n) :
    LocalMatBound σ p y :=
  LocalBound.congr hx (h.mono fun _ hn => by simp only [hn])

theorem add (hx : LocalMatBound σ p x) (hy : LocalMatBound σ p y) : LocalMatBound σ p (x+y) :=
  LocalBound.add hx hy

theorem neg (hx : LocalMatBound σ p x) : LocalMatBound σ p (-x) :=
  LocalBound.neg hx

theorem sub (hx : LocalMatBound σ p x) (hy : LocalMatBound σ p y) : LocalMatBound σ p (x-y) :=
  LocalBound.sub hx hy


variable [∀ n, Fintype (A n)]

theorem act {z : Lists J A K} (hx : LocalMatBound σ p x) (hz : LocalBB σ q z)
    (hA : Slow σ (fun n => Fintype.card (A n))) :
    LocalBB σ (p+q) (run x z) :=
  LocalBound.sum_inner (LocalBound.mul
    (LocalBound.reindex hx (fun n (aji : (J n × I n) × A n) => (aji.1.2,aji.2)))
    (LocalBound.reindex hz (fun n (aji : (J n × I n) × A n) => (aji.1.1,aji.2)))) hA

theorem mul {z : ∀ n, Matrix (A n) (J n) K} (hx : LocalMatBound σ p x)
    (hz : LocalMatBound σ q z) (hA : Slow σ (fun n => Fintype.card (A n))) :
    LocalMatBound σ (p+q) (fun n => x n * z n) :=
  LocalBound.sum_inner (LocalBound.mul
    (LocalBound.reindex hx (fun n (aij : (I n × J n) × A n) => (aij.1.1,aij.2)))
    (LocalBound.reindex hz (fun n (aij : (I n × J n) × A n) => (aij.2,aij.1.2)))) hA

end LocalMatBound

section

variable [∀ n, DecidableEq (A n)]

theorem MatBound.one {F : Level} :
    MatBound σ F 0 (1 : ∀ n, Matrix (A n) (A n) Qbar) :=
  (Bound.one (I := fun _ => Unit)).of_range (Eventually.of_forall fun n i => by
    by_cases h : i.1 = i.2 <;> simp [Matrix.one_apply,h])

theorem LocalMatBound.one {K : Type} [SeminormedRing K] :
    LocalMatBound σ 0 (1 : ∀ n, Matrix (A n) (A n) K) :=
  LocalBound.of_constant (C := ‖(1:K)‖) (Eventually.of_forall fun n i => by
    simp [Matrix.one_apply]; split <;> simp)

end

section

variable {K : Type} [Ring K] [∀ n, Fintype (A n)] (M N : ∀ n, Matrix (B n) (A n) K)
variable (x y : Lists I A K)

@[simp] theorem run_zero : run M (0 : Lists I A K) = 0 := by
  funext n i; simp [run]

@[simp] theorem zero_run : run (0 : ∀ n, Matrix (B n) (A n) K) x = 0 := by
  funext n i; simp [run]

theorem run_add : run M (x+y) = run M x + run M y := by
  funext n i; simp [run,Matrix.mulVec_add]

theorem run_sub : run M (x-y) = run M x - run M y := by
  funext n i; simp [run,Matrix.mulVec_sub]

theorem add_run : run (M+N) x = run M x + run N x := by
  funext n i; simp [run,Matrix.add_mulVec]

theorem sub_run : run (M-N) x = run M x - run N x := by
  funext n i; simp [run,Matrix.sub_mulVec]

theorem run_run [∀ n, Fintype (B n)] (D : ∀ n, Matrix (J n) (B n) K) :
    run D (run M x) = run (fun n => D n * M n) x := by
  funext n i; simp [run]

@[simp] theorem one_run [∀ n, DecidableEq (A n)] :
    run (1 : ∀ n, Matrix (A n) (A n) K) x = x := by
  funext n i; simp [run]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
