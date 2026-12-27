module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.TailDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Step

/-!
# An explicit almost-orthogonal frequency decomposition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open S Band IsUltrametricDist Filter

namespace Fast
-- shorten instance paths through the two subtypes
variable {n : ℕ}

scoped instance (priority:=2001) : NormedAddCommGroup (S p J) := inferInstance
scoped instance (priority:=2001) : SeminormedAddCommGroup (S p J) :=
  NormedAddCommGroup.toSeminormedAddCommGroup
scoped instance (priority:=2001) : NormedSpace ℚ_[p] (S p J) := inferInstance
scoped instance (priority:=2001) : AddCommGroup (S p J) :=
  SeminormedAddCommGroup.toAddCommGroup
scoped instance (priority:=2001) : Module ℚ_[p] (S p J) := NormedSpace.toModule

scoped instance (priority:=2001) : NormedAddCommGroup (level p J n) := inferInstance
scoped instance (priority:=2001) : SeminormedAddCommGroup (level p J n) :=
  NormedAddCommGroup.toSeminormedAddCommGroup
scoped instance (priority:=2001) : NormedSpace ℚ_[p] (level p J n) := inferInstance
scoped instance (priority:=2001) : AddCommGroup (level p J n) :=
  SeminormedAddCommGroup.toAddCommGroup
scoped instance (priority:=2001) : Module ℚ_[p] (level p J n) := NormedSpace.toModule

end Fast
open scoped Fast

namespace Step
variable (s : Step p) {n i : ℕ}


lemma res_phase (h : Ready p J n) (e : I ≤ J) (i) :
    res e (s.phase J n i) = s.phase I n i :=
  res_ypow (s.rk' h) ..

lemma norm_phase_mul (h : Ready p J n) (i) (x) :
    ‖s.phase J n i * x‖ = ‖x‖ :=
  norm_ypow_mul (s.rk' h) ..

lemma chi_small : ‖1-chiQp p s.σ‖ ≤ (p.val:ℝ)⁻¹ := by
  rw [s.chi]
  push_cast
  rw [← sub_sub, sub_self, zero_sub, norm_neg,norm_mul,norm_pow,Padic.norm_p,s.unit,mul_one,pow_succ]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Ready.p1 p).le))

lemma norm_residue_D (x : S p J) :
    ‖residue (s.D x)‖ ≤ (p.val:ℝ)⁻¹ * ‖residue x‖ := by
  have n1 : ‖chiQp p s.σ‖=1 := by rw [chiQp_apply]; exact PadicInt.norm_units _
  rw [D_apply,map_sub,← one_mul ‖_‖, ← n1, ← norm_mul,mul_sub,residue_gal,
    ← one_sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right s.chi_small (norm_nonneg _)

/-- The new frequencies have zero residue: vertical operator larger there
than its action on residues. -/
lemma zero (h : Ready p J n) (hi : New p i) {x} (hx : x ∈ s.L J n) :
    residue (s.phase J n i*x)=0 := by
  let f : s.L J n →L[ℚ_[p]] ℚ_[p] :=
    residue.comp ((ContinuousLinearMap.mul ℚ_[p] (S p J) (s.phase J n i)).comp
      (s.L J n).toSubmodule.subtypeL)
  have hp := Ready.rad_pos p J.hi (n+1)
  have t : ‖f‖ ≤ (p.val:ℝ)⁻¹ / B.radX p J.hi (n+1) * ‖f‖ := by
    refine f.opNorm_le_bound (by positivity) ?_
    intro y
    obtain ⟨z,rfl⟩ := s.surj_op h hi y
    calc ‖f (s.op h i z)‖
      _ ≤ (p.val:ℝ)⁻¹ * ‖f z‖ := by
        change ‖residue (s.phase J n i * s.desk n i z.val)‖ ≤ _
        rw [← s.D_phase h]
        exact s.norm_residue_D _
      _ ≤ (p.val:ℝ)⁻¹ * (‖f‖*‖z‖) :=
        mul_le_mul_of_nonneg_left (f.le_opNorm z) (by positivity)
      _ ≤ _ := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (s.op_norms h hi z).1
          (show 0 ≤ (p.val:ℝ)⁻¹ / B.radX p J.hi (n+1) * ‖f‖ by positivity))
        apply le_of_eq
        field_simp
  have : f=0 := by
    by_contra ne
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne)
      ((div_lt_one hp).mpr (rad_gt ((h.sub J.pt_hi).mono (Nat.le_succ _))))).not_ge t
  exact DFunLike.congr_fun this ⟨x,hx⟩

lemma zero_int (h : Ready p J n) (j : ℤ) (lo : -(p.val:ℤ) < j) (hi : j < p.val)
    (j0 : j ≠ 0) {x} (hx : x ∈ s.L J n) :
    residue (ypow p J (s.k n+1) j*x)=0 := by
  obtain hj | hj := lt_or_gt_of_ne j0
  · let b := (p.val+j).toNat
    have e : (b:ℤ) = p.val+j := by unfold b; omega
    have hb : New p b := ⟨by omega,by omega⟩
    rw [show j=b+p.val*(-1) by rw [e]; ring, ypow_add,ypow_step (s.rk h),mul_assoc]
    exact s.zero h hb (mul_mem (ypow_mem (s.rk h) _) hx)
  · rw [← Int.toNat_of_nonneg hj.le]
    exact s.zero h (show New p j.toNat from ⟨by omega,by omega⟩) hx

/-- Slots in the decomposition starting at level k a. -/
@[ext] structure Slot (p : Nat.Primes) (a : ℕ) where
  n : ℕ
  i : ℕ
  le : a ≤ n
  bound : i < p.val
  base : i = 0 → n = a

def ground (p : Nat.Primes) (a : ℕ) : Slot p a := ⟨a,0,le_rfl,p.2.pos,fun _ => rfl⟩

abbrev Idx (p : Nat.Primes) (a : ℕ) := Slot p a × ℤ
variable {a : ℕ}

def atom (J : Band) (z : Idx p a) : S p J :=
  s.phase J z.1.n z.1.i * mon p J (s.k z.1.n) z.2

def coef (J : Band) (z : Idx p a) : S p J :=
  mon p J (s.k z.1.n) (-1-z.2) * (1 + X p J (s.k z.1.n))

def dual (J : Band) (z : Idx p a) : S p J :=
  ypow p J (s.k z.1.n+1) (-z.1.i) * s.coef J z

lemma coef_mem (h : Ready p J a) (z : Idx p a) :
    s.coef J z ∈ s.L J z.1.n :=
  mul_mem (mon_mem _ _) (add_mem (one_mem _) (X_mem (s.rk (h.mono z.1.le))))

lemma grow (h : Ready p J a) {n} (z : Idx p a) (hz : z.1.n < n) :
    s.atom J z ∈ s.L J n ∧ s.dual J z ∈ s.L J n := by
  have hr := s.rk (h.mono z.1.le)
  have hr' := s.rk' (h.mono z.1.le)
  exact ⟨mul_mem
    (level_mono hr' (s.km hz) (ypow_mem hr' _))
    (level_mono hr (s.km hz).le (mon_mem _ _)), mul_mem
    (level_mono hr' (s.km hz) (ypow_mem hr' _))
    (level_mono hr (s.km hz).le (s.coef_mem h z))⟩

lemma res_atom (h : Ready p J a) (e : I ≤ J) (z : Idx p a) :
    res e (s.atom J z)=s.atom I z := by
  rw [atom,map_mul,res_phase _ (h.mono z.1.le),res_mon (s.rk (h.mono z.1.le))]; rfl

lemma res_dual (h : Ready p J a) (e : I ≤ J) (z : Idx p a) :
    res e (s.dual J z)=s.dual I z := by
  rw [dual,coef,map_mul,res_ypow (s.rk' (h.mono z.1.le)),map_mul,
    res_mon (s.rk (h.mono z.1.le)),map_add,map_one,res_X]
  rfl

lemma Slot.new (x : Slot p a) (hx : a < x.n) : New p x.i :=
  ⟨Nat.pos_of_ne_zero (mt x.base hx.ne'), x.bound⟩

lemma pair [DecidableEq (Idx p a)] (h : Ready p J a) (x y : Idx p a) :
    residue (s.atom J x * s.dual J y) = if x=y then 1 else 0 := by
  have bx := x.1.bound
  have by' := y.1.bound
  rcases lt_trichotomy x.1.n y.1.n with lt|e|lt
  · rw [_root_.ite_eq_right (by rintro rfl; omega),mul_comm,dual,mul_assoc]
    have pos := (y.1.new (x.1.le.trans_lt lt)).1
    exact s.zero_int (h.mono y.1.le) _ (by omega) (by omega) (by omega)
      (mul_mem (s.coef_mem h y) (s.grow h x lt).1)
  · rw [atom,dual,mul_mul_mul_comm,phase,e,← ypow_add]
    by_cases eq : x.1.i=y.1.i
    · rw [eq,add_neg_cancel,ypow_zero,one_mul,coef,← mul_assoc, ← mon_add,
        residue_mon (s.rk (h.mono y.1.le))]
      simp only [show x.2+(-1-y.2) = -1 ↔ x=y from
        ⟨fun _ => Prod.ext (Slot.ext e eq) (by omega), by rintro rfl; omega⟩]
    · rw [_root_.ite_eq_right (by rintro rfl; exact eq rfl)]
      exact s.zero_int (h.mono y.1.le) _ (by omega) (by omega) (by omega)
        (mul_mem (mon_mem _ _) (s.coef_mem h y))
  · rw [_root_.ite_eq_right (by rintro rfl; omega),atom,mul_assoc]
    exact s.zero (h.mono x.1.le) (x.1.new (y.1.le.trans_lt lt))
      (mul_mem (mon_mem _ _) (s.grow h y lt).2)

lemma layer (h : Ready p J n)
    (N : Submodule ℚ_[p] (S p J)) (closed : IsClosed (N : Set (S p J)))
    (H : ∀ (i : ℕ), i < p.val → ∀ x ∈ level p J n, ypow p J (n+1) i*x ∈ N)
    (x) (hx : x ∈ level p J (n+1)) : x ∈ N := by
  have hn := h.mono (Nat.le_succ _)
  have gen (j : ℤ) (i : ℕ) (y) (hy : y ∈ level p J n) :
      mon p J (n+1) j * (ypow p J (n+1) i * y) ∈ N := by
    induction j using Int.induction_on generalizing i y with
    | zero =>
      rw [mon_zero,one_mul, ← Nat.mod_add_div i p.val,Nat.cast_add,Nat.cast_mul,
        ypow_add,ypow_step h,mul_assoc]
      exact H _ (Nat.mod_lt _ p.2.pos) _ (mul_mem (ypow_mem h _) hy)
    | succ _ ih =>
      have eq : X p J (n+1) = ypow p J (n+1) 1 - 1 := by simp [ypow,Y_eq hn]
      rw [mon_add,mon_one hn,eq,mul_assoc,sub_mul,one_mul,← mul_assoc (ypow ..),
        ← ypow_add,← (Nat.cast_one : (↑(1:ℕ):ℤ)=1), ← Nat.cast_add,mul_sub]
      exact sub_mem (ih _ _ hy) (ih _ _ hy)
    | pred j ih =>
      have eq : mon p J (n+1) (-1) =
          (∑ k ∈ Finset.range p.val, ypow p J (n+1) k) * mon p J n (-1) := by
        apply hn.unit.mul_left_cancel
        rw [X_mul_neg_one hn, ← mul_assoc]
        simp only [ypow_nat hn]
        conv_rhs => lhs; lhs; rw [← add_sub_cancel_left 1 (X ..)]
        rw [mul_geom_sum,X_step,add_sub_cancel_left,X_mul_neg_one h]
      rw [sub_eq_add_neg,mon_add,mul_assoc,eq,mul_mul_mul_comm,
        Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine sum_mem fun k _ => ?_
      rw [← ypow_add, ← Nat.cast_add]
      exact ih _ _ (mul_mem (mon_mem _ _) hy)
  exact level_ind x hx closed (fun j => by simpa using gen j 0 _ (one_mem _))
    (fun _ _ => add_mem) (fun _ _ => N.smul_mem _)

lemma atom_ground (j) : s.atom J (ground p a,j) = mon p J (s.k a) j := by
  simp [atom,phase,ground]

lemma finite_dense (h : Ready p J a) (ha : a ≤ n)
    (N : Submodule ℚ_[p] (S p J)) (closed : IsClosed (N : Set (S p J)))
    (H : ∀ x : Slot p a, x.n < n ∨ x.i=0 → ∀ j, s.atom J (x,j) ∈ N) :
    ∀ y ∈ s.L J n, y ∈ N := by
  induction ha with
  | refl =>
    exact fun y hy => level_ind y hy closed (fun j => s.atom_ground j ▸ H _ (.inr rfl) j)
      (fun _ _ => add_mem) (fun _ _ => N.smul_mem _)
  | @step n ha ih =>
    unfold L
    rw [s.ks]
    apply layer (s.rk (h.mono ha)) N closed
    intro i hi y hy
    by_cases z : i = 0
    · simpa [z] using ih (fun x lt => H x (lt.imp_left fun _ => by omega)) y hy
    refine level_ind y hy (closed.preimage (continuous_const.mul continuous_id))
      (H ⟨n,i,ha,hi,(z · |>.elim)⟩ (.inl (Nat.lt_succ_self n))) ?_ ?_
    · intro _ _ x y; rw [mul_add]; exact add_mem x y
    · intro _ _ x; rw [mul_smul_comm]; exact N.smul_mem _ x

lemma dense_atom (h : Ready p J a) :
    Dense (Submodule.span ℚ_[p] (Set.range (s.atom (a:=a) J)) : Set (S p J)) := by
  intro x
  let N := (Submodule.span ℚ_[p] (Set.range (s.atom (a:=a) J))).topologicalClosure
  have closed : IsClosed (N : Set (S p J)) := Submodule.isClosed_topologicalClosure _
  refine dense_test N closed ?_ x
  filter_upwards [eventually_ge_atTop a] with n hn
  intro j
  exact s.finite_dense h hn N closed
    (fun _ _ _ => Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _))) _
    (level_mono (h.mono hn) (show n ≤ s.k n by unfold k; omega) (mon_mem _ _))

variable {r : Rad}

lemma norm_atom (h : Ready p (pt r) a) (z : Idx p a) :
    ‖s.atom (pt r) z‖ = B.radX p r (s.k z.1.n) ^ z.2 := by
  rw [atom,norm_phase_mul s (h.mono z.1.le),norm_mon_pt (s.rk (h.mono z.1.le))]

lemma dual_cost (h : Ready p (pt r) a) (z : Idx p a) :
    ‖s.dual (pt r) z‖ * ‖s.atom (pt r) z‖ ≤ (B.radX p r a)⁻¹ := by
  have hr := s.rk (h.mono z.1.le)
  rw [dual,norm_ypow_mul (s.rk' (h.mono z.1.le)),coef,mul_comm (mon ..),← Y_eq hr,
    norm_Y_mul hr,norm_mon_pt hr,s.norm_atom h, ← zpow_add₀ (Ready.rad_pos ..).ne',
    sub_add_cancel,zpow_neg_one]
  exact inv_anti₀ (Ready.rad_pos ..) ((rad_mono ..).monotone (z.1.le.trans (by unfold k; omega)))

lemma coeff_cost (h : Ready p J a) (z : Idx p a) (x : S p J) :
    ‖residue (x*s.dual J z)‖ * ‖s.atom J z‖ ≤ (B.radX p J.hi a)⁻¹ * ‖x‖ := by
  have aux (r) (e : pt r ≤ J) :
      ‖residue (x*s.dual J z)‖ * ‖res e (s.atom J z)‖ ≤ (B.radX p J.hi a)⁻¹ * ‖x‖ := by
    rw [← residue_res e,map_mul,s.res_dual h,s.res_atom h]
    refine (mul_le_mul_of_nonneg_right (norm_residue _) (norm_nonneg _)).trans ?_
    rw [norm_mul,mul_assoc,mul_comm ‖res e x‖]
    exact mul_le_mul ((s.dual_cost (h.sub e) z).trans
      (inv_anti₀ (Ready.rad_pos ..) ((rad_anti ..).antitone e.2)))
      (norm_res ..) (norm_nonneg _) (inv_pos.mpr (Ready.rad_pos ..)).le
  rw [norm_boundary (s.atom J z),mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact max_le (aux ..) (aux ..)

/-- All-level almost-orthogonal Laurent basis; cost tends to one. -/
lemma frame (h : Ready p J a) : Frame p (B.radX p J.hi a)⁻¹ (s.atom (a:=a) J) where
  one_le := (one_le_inv₀ (Ready.rad_pos ..)).mpr (Ready.rad_lt_one ..).le
  ne z := by
    classical
    intro hz
    have := s.pair h z z
    simp [hz] at this
  dense := s.dense_atom h
  le F b z hz := by
    classical
    simpa [Finset.sum_mul,s.pair h,hz] using s.coeff_cost h z (∑ i ∈ F,b i • s.atom J i)

lemma coeff (h : Ready p J a) (z : Idx p a) (x : S p J) :
    (s.frame h).coord z x = residue (x*s.dual J z) := by
  classical
  let f := residue.comp (ContinuousLinearMap.mul ℚ_[p] _ (s.dual J z))
  have e : (s.frame h).coord z = f := (s.frame h).ext (fun i => by
    rw [(s.frame h).coord_e]
    change _ = residue (s.dual J z * s.atom J i)
    rw [mul_comm,s.pair h])
  rw [mul_comm,e]
  rfl

end Step

lemma nondeg {x : S p J} (h : ∀ y, residue (y*x)=0) : x=0 := by
  obtain ⟨s,_⟩ := Step.exists_step p 1 (by decide)
  obtain ⟨a,ha⟩ := (Ready.eventually_ready p J).exists
  have := (s.frame ha).hasSum x
  simp_rw [s.coeff ha,mul_comm x,h,zero_smul] at this
  exact this.unique hasSum_zero

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
