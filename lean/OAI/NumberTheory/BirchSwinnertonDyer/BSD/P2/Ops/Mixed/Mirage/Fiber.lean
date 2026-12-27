module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Relation


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Filter Function
open scoped Classical
variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}
variable {v : AbsPlace}

@[expose] def small (z : Qbar) : Prop :=
  ∀ v : AbsPlace, v.abs z ≤ if v.IsArch then 2 else 1

@[expose] def circle (z : Qbar) : Prop :=
  ∃ n : ℕ, 0 < n ∧ z^n = 1

theorem circle.unit {z} (hz : circle z) (v : AbsPlace) : v.abs z = 1 := by
  obtain ⟨n,hn,h⟩ := hz
  apply (pow_left_strictMonoOn₀ hn.ne').injOn (Set.mem_Ici.mpr (v.abs.nonneg _))
    (Set.mem_Ici.mpr zero_le_one)
  change v.abs z ^ n = 1 ^ n
  rw [← map_pow,h,map_one,one_pow]

theorem circle.small {z} (hz : circle z) : small z := by
  intro v; rw [hz.unit]; split <;> norm_num

open Polynomial in
theorem infinite_circle : Set.Infinite {z | circle z} := by
  intro f
  let n := f.toFinset.card + 1
  have h : nthRootsFinset n (1 : Qbar) ⊆ f.toFinset := by
    intro z hz
    exact f.mem_toFinset.mpr ⟨n, Nat.zero_lt_succ _,(mem_nthRootsFinset (Nat.zero_lt_succ _) _).mp hz⟩
  simpa [net_card (Nat.zero_lt_succ _) one_ne_zero,n] using card_le_card h


theorem peer_low {z : K → Qbar} (hz : ∀ i, small (z i)) {p : Pt P}
    (hp : p ∈ peers P z) (i) : p i ∈ Low (P i) := by
  obtain ⟨h,e⟩ := mem_fiber.mp (Fintype.mem_piFinset.mp hp i)
  exact ⟨h,e.symm ▸ hz i⟩

theorem finite_dirty {Q : Pencil} (full : Q.IsFull) :
    Set.Finite {z | ¬Q.Clean z} :=
  eventually_cofinite.mp full.clean

private def FieldGrid (Q : Pencil) (n : ℕ) (G : Finset Q.Point) : Prop :=
  ∃ S : Finset Qbar, S.card = n ∧
    (∀ z ∈ S, circle z ∧ Q.Clean z) ∧ G = S.biUnion (fiber Q)

private theorem grid_one {Q : Pencil} (full : Q.IsFull) (n : ℕ) (A) (hA : A ∈ cofinite) :
    ∃ G, FieldGrid Q n G ∧ (G : Set Q.Point) ⊆ A := by
  obtain ⟨S,hS,c⟩ := (infinite_circle.sdiff
    ((finite_dirty full).union ((mem_cofinite.mp hA).image Q.x0))).exists_subset_card_eq n
  have hz z (h : z ∈ S) : circle z ∧ Q.Clean z :=
    ⟨(hS h).1,by_contra fun hn => (hS h).2 (.inl hn)⟩
  refine ⟨_,⟨S,c,hz,rfl⟩,?_⟩
  intro p hp
  obtain ⟨z,h,k⟩ := mem_biUnion.mp hp
  exact by_contra fun hn => (hS h).2 (.inr ⟨p,hn,(mem_fiber.mp k).2⟩)


variable {x : Sec P} {w : K → ℕ}

private theorem clean_grid (full : ∀ i, (P i).IsFull)
    (hx : x.Pure w) (ne : x ≠ 0) (n : ℕ) :
    ∃ G : Patch P, (∀ i, FieldGrid (P i) n (G i)) ∧
      ∀ p, onPatch G p → ptEval p x ≠ 0 := by
  obtain ⟨G,h,k⟩ := grid (fun _ : Unit => x) (fun _ => ⟨ne,_,hx⟩)
    (fun i => grid_one (full i) n)
  exact ⟨G,h,fun p hp => k p hp ()⟩

theorem witness (full : ∀ i, (P i).IsFull) (hx : x.Pure w) (ne : x ≠ 0) :
    ∃ z : K → Qbar, (∀ i, circle (z i) ∧ (P i).Clean (z i)) ∧
      ∀ p ∈ peers P z, ptEval p x ≠ 0 := by
  obtain ⟨G,h,k⟩ := clean_grid full hx ne 1
  choose S c d e using h
  choose z hz using fun i => card_pos.mp (show 0 < (S i).card by rw [c]; omega)
  refine ⟨z,fun i => d i _ (hz i),fun p hp => k p (fun i => ?_)⟩
  rw [e]
  exact mem_biUnion.mpr ⟨_,hz i,Fintype.mem_piFinset.mp hp i⟩

/-- A grid scale for interpolation.
Grid side J as large as needed; depth L beats degree/gridside at cost A per order. -/
theorem side (D : ℕ) {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) (B : ℝ) :
    ∃ J : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ L : ℕ, D*n < J*L ∧ A*L+B ≤ n*ε := by

  let t := ε/2/(A+1)
  have ht : 0 < t := by positivity
  have hat : A*t ≤ ε/2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show A ≤ A+1 by linarith) ht.le).trans
      (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨J,hJ⟩ := exists_nat_gt ((D : ℝ)/t)
  rw [div_lt_iff₀ ht] at hJ
  refine ⟨J,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((A+B)/(ε/2)))] with n hn h
  rw [div_le_iff₀ (by positivity)] at h
  refine ⟨⌈t*n⌉₊,?_,?_⟩
  · have lt := mul_lt_mul_of_pos_right hJ (show (0 : ℝ) < n by exact_mod_cast hn)
    rw [mul_assoc] at lt
    exact_mod_cast lt.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hat (Nat.cast_nonneg n),h,
    mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ t*n by positivity)).le hA]


/-- Divisibility from finitely many transverse tests. -/
theorem transverse (full : ∀ i, (P i).IsFull) (hx : x.Pure w) (ne : x ≠ 0)
    (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ G : Finset (Pt P),
      (∀ p ∈ G, (∀ i, p i ∈ Low (P i)) ∧ ptEval p x ≠ 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (s : Sec P) (c) (m t : ℕ), m + n*ε ≤ t →
        s.Pure (c+m • w) → (∀ i, (c+m • w) i ≤ D*n) →
        (∀ p ∈ G, Tilted x s p t) →
        ∃ f : Sec P, f.Pure c ∧ s = x^m*f := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun i => (P i).deg).bddAbove
  let D' := D*d
  obtain ⟨C,hC⟩ := (Set.finite_range fun i => D' + D'*w i).bddAbove
  obtain ⟨J,hJ⟩ := side C (show 0 ≤ 3*(Fintype.card K : ℝ) by positivity) he 3

  obtain ⟨G,hG,h⟩ := clean_grid full hx ne J
  have low p (hp : onPatch G p) i : p i ∈ Low (P i) := by
    obtain ⟨S,_,hS,e⟩ := hG i
    obtain ⟨z,hz,k⟩ := mem_biUnion.mp (e ▸ hp i)
    obtain ⟨a,b⟩ := mem_fiber.mp k
    exact ⟨a,b.symm ▸ (hS z hz).1.small⟩
  refine ⟨Fintype.piFinset G, fun p hp =>
    ⟨low p (Fintype.mem_piFinset.mp hp), h p (Fintype.mem_piFinset.mp hp)⟩, ?_⟩
  filter_upwards [hJ] with n hn
  obtain ⟨L,big,cost⟩ := hn
  intro s c m t hm hs deg test
  refine peel_divisor full hx ne hs (D := D'*n) (fun i => ?_) G
    (fun p hp => ⟨fun i => (low p hp i).1, h p hp⟩)
    (L := L) (Nat.lt_succ_self _) ?_ (fun p hp i z j hj => ?_)
  · exact (Nat.mul_le_mul (deg i) (hd (Set.mem_range_self i))).trans_eq (by unfold D'; ring)
  · -- Projected obstruction: interpolate its polynomial entries.
    intro y a hy hdeg vanish
    choose Z card center over using hG
    apply disk_detect hy (Z := Z) (L := L)
    · intro i
      rw [card]
      apply lt_of_le_of_lt _ big
      apply le_trans (hdeg i)
      apply le_trans _ (Nat.mul_le_mul_right n (hC (Set.mem_range_self i)))
      exact le_of_eq (by ring)
    intro z hz j hj g
    refine fiber_zero full (fun i => (center i _ (hz i)).2) (fun p hp => ?_) g
    have e := vanish p (fun i => by
      rw [over]
      exact mem_biUnion.mpr ⟨_,hz i,Fintype.mem_piFinset.mp hp i⟩)
    rw [← map_zero (through p j)]
    rw [← map_zero (snap p L)] at e
    exact box_eq.mpr fun n hn => box_eq.mp e n fun i =>
      lt_of_lt_of_le (hn i) (hj i)
  apply test p (Fintype.mem_piFinset.mpr hp) i z j
  apply hj.trans_le
  apply Nat.mul_le_mul_right
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith only [cost, hm]


abbrev Square (P : K → Pencil) := Matrix (Gens P) (Gens P) Qbar

@[expose] def axisGen (g : Gens P) : Sec P :=
  Sec.ofMon P fun i => ⟨g i,0,0⟩

variable {z : K → Qbar}

@[expose] def vector (z : K → Qbar) (s : Sec P) (g : Gens P) := entry z g s

omit [DecidableEq K] in
theorem unit_vector (z : K → Qbar) (g h : Gens P) :
    vector z (axisGen h) g = if g = h then 1 else 0 := by
  simp [vector,entry,diskData,axisGen,see_ofMon,disks,disk_zero,poly_mon,apply_ite
    (Polynomial.eval _), prod_boole,funext_iff]

@[expose] def mult (z : K → Qbar) (s : Sec P) : Square P :=
  Matrix.of fun g h => vector z (s * axisGen h) g

@[expose] def gram (P : K → Pencil) (z : K → Qbar) : Square P :=
  Matrix.of fun g h => (mult z (axisGen g * axisGen h)).trace

@[expose] def Clean (P : K → Pencil) (z : K → Qbar) : Prop :=
  (∀ i, (P i).IsFull) ∧ (∀ i, (P i).Clean (z i))

namespace Clean

variable (hz : Clean P z)

def enumPeers (hz : Clean P z) : Gens P ≃ peers P z :=
  Fintype.equivOfCardEq (by rw [Fintype.card_pi,Fintype.card_coe,peers_card hz.2]; rfl)

@[expose] def values (hz : Clean P z) (s : Sec P) (g : Gens P) :=
  ptEval (hz.enumPeers g) s

@[expose] def basis (hz : Clean P z) : Square P :=
  Matrix.of fun g h => hz.values (axisGen h) g


open scoped Matrix

include hz

theorem from_values (s : Sec P) (c : Gens P → Qbar)
    (h : hz.basis *ᵥ c = hz.values s) :
    vector z s = c := by
  have k (g) : vector z (s - ∑ i, c i • axisGen i) g = 0 := by
    apply fiber_zero hz.1 hz.2
    intro p hp
    apply through_zero
    obtain ⟨i,hi⟩ := hz.enumPeers.surjective ⟨p,hp⟩
    rw [map_sub,map_sum,sub_eq_zero,← show (hz.enumPeers i).val = p from congrArg _ hi]
    apply (congrFun h i).symm.trans
    exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  funext g
  specialize k g
  rw [vector,map_sub,map_sum,sub_eq_zero] at k
  rw [vector,k]
  simp [← vector.eq_def,unit_vector]

theorem basis_unit : IsUnit hz.basis.det := by
  rw [isUnit_iff_ne_zero,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨c,ne,h⟩
  apply ne
  rw [← hz.from_values 0 c (by simp [h,values,funext_iff])]
  ext
  simp [vector]

theorem read (s : Sec P) : hz.basis *ᵥ vector z s = hz.values s := by
  have h : hz.basis *ᵥ (hz.basis⁻¹ *ᵥ hz.values s) = hz.values s := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hz.basis_unit,Matrix.one_mulVec]
  rwa [hz.from_values s _ h]

theorem intertwine (s : Sec P) :
    hz.basis * mult z s = Matrix.diagonal (hz.values s) * hz.basis := by
  ext i j
  rw [Matrix.diagonal_mul]
  exact (congrFun (hz.read (s*axisGen j)) i).trans (map_mul ..)


theorem apply_mult (s t : Sec P) :
    vector z (s*t) = mult z s *ᵥ vector z t := by
  apply hz.from_values
  rw [Matrix.mulVec_mulVec,hz.intertwine,← Matrix.mulVec_mulVec,hz.read]
  ext i
  rw [Matrix.mulVec_diagonal]
  exact (map_mul ..).symm

theorem mult_det (s : Sec P) :
    (mult z s).det = ∏ i, hz.values s i := by
  apply mul_left_cancel₀ hz.basis_unit.ne_zero
  rw [← Matrix.det_mul,hz.intertwine,Matrix.det_mul,Matrix.det_diagonal,mul_comm]

theorem mult_trace (s : Sec P) :
    (mult z s).trace = ∑ i, hz.values s i := by
  rw [← Matrix.trace_diagonal]
  conv_lhs =>
    rw [← one_mul (mult z s), ← Matrix.nonsing_inv_mul _ hz.basis_unit]
  rw [mul_assoc,hz.intertwine,Matrix.trace_mul_comm,mul_assoc,
    Matrix.mul_nonsing_inv _ hz.basis_unit,mul_one]

theorem gram_eq : gram P z = hz.basis.transpose * hz.basis := by
  ext i j
  rw [gram,Matrix.of_apply,hz.mult_trace]
  exact sum_congr rfl fun k _ => map_mul ..

theorem gram_unit : IsUnit (gram P z).det := by
  rw [hz.gram_eq,Matrix.det_mul,Matrix.det_transpose]
  exact hz.basis_unit.mul hz.basis_unit

theorem left_inverse :
    hz.basis * ((gram P z)⁻¹ * hz.basis.transpose) = 1 := by
  rw [mul_eq_one_comm,mul_assoc,← hz.gram_eq,Matrix.nonsing_inv_mul _ hz.gram_unit]

end Clean

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
