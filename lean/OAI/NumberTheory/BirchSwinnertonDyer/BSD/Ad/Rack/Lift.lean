module

public import OAI.NumberTheory.BirchSwinnertonDyer.Plot

/-! Matrix lifts to layouts. Orientation source first, for right multiplication on column layouts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical

open scoped _root_.Matrix Kronecker
variable {I J K L A B C D : Type} {lam : ℝ}
variable {s : Finset Base} {p q : Base}
variable {R : Rack I} {S : Rack J}

namespace Rack
variable {T : Rack L}

/-- Lift a label-level matrix to an actual operator between diagrams. -/
def Lifts [Zero K] (R : Rack I) (S : Rack J)
    (m : Matrix I J K) (M : Matrix R.box.I S.box.I K) : Prop :=
  ∀ i b, M (R.code i) b = S.pack (m i) b

/-- Sparse lift, zero on all other words. -/
def seat [Zero K] (R : Rack I) (S : Rack J)
    (m : Matrix I J K) : Matrix R.box.I S.box.I K :=
  Matrix.of fun a b => (R.prod S).pack (fun z => m z.1 z.2) (a,b)

variable [Semiring K]
variable {m : Matrix I J K} {M : Matrix R.box.I S.box.I K}

theorem seat_lifts (R : Rack I) (S : Rack J) (m : Matrix I J K) :
    R.Lifts S m (R.seat S m) := by
  intro i b
  simp [seat,pack_prod]

@[simp] theorem seat_off (S : Rack J) (m : Matrix I J K) {a} (ha : a ∉ Set.range R.code) (b) :
    R.seat S m a b = 0 := by
  rw [seat,Matrix.of_apply,pack_prod]
  exact R.pack_of_not _ ha

theorem lifts_iff :
    R.Lifts S m M ↔
      (∀ i j, M (R.code i) (S.code j) = m i j) ∧
      ∀ i b, M (R.code i) b ≠ 0 → b ∈ Set.range S.code := by
  constructor
  · intro h
    refine ⟨fun i j => by rw [h i,pack_code],?_⟩
    intro i b e
    rw [h i] at e
    obtain ⟨j,hj,-⟩ := S.pack_nonzero _ e
    exact ⟨j,hj⟩
  · rintro ⟨h,g⟩ i b
    exact (congrFun (S.pack_eq (m i)
      (y := M (R.code i)) (fun j => (h i j).symm)
      (fun b hb => not_not.mp (mt (g i b) hb))) b).symm

theorem Lifts.code (h : R.Lifts S m M) (i j) :
    M (R.code i) (S.code j) = m i j := (lifts_iff.mp h).1 _ _

theorem Lifts.off (h : R.Lifts S m M) (i) {b} (hb : b ∉ Set.range S.code) :
    M (R.code i) b = 0 :=
  (h _ _).trans (S.pack_of_not _ hb)

theorem eq_seat (h : R.Lifts S m M)
    (off : ∀ a ∉ Set.range R.code, ∀ b, M a b = 0) :
    M = R.seat S m := by
  ext a b
  by_cases ha : a ∈ Set.range R.code
  · obtain ⟨i,rfl⟩ := ha
    rw [h i b,seat_lifts R S m i b]
  · rw [off a ha,seat_off _ _ ha]

@[simp] theorem transpose_seat (R : Rack I) (S : Rack J) (m : Matrix I J K) :
    (R.seat S m)ᵀ = S.seat R mᵀ := by
  apply eq_seat
  · intro j a
    by_cases ha : a ∈ Set.range R.code
    · obtain ⟨i,rfl⟩ := ha
      rw [Matrix.transpose_apply,(seat_lifts _ _ _).code,pack_code]
      rfl
    rw [R.pack_of_not _ ha,Matrix.transpose_apply,seat_off _ _ ha]
  · intro b hb a
    rw [Matrix.transpose_apply]
    by_cases ha : a ∈ Set.range R.code
    · obtain ⟨i,rfl⟩ := ha
      exact (seat_lifts _ _ _).off _ hb
    · rw [seat_off _ _ ha]

theorem lifts_zero (R : Rack I) (S : Rack J) :
    R.Lifts S (0 : Matrix I J K) 0 :=
  fun _ b => (congrFun S.pack_zero b).symm

theorem Lifts.add (h : R.Lifts S m M) {n N} (g : R.Lifts S n N) :
    R.Lifts S (m+n) (M+N) := by
  intro i b
  rw [Matrix.add_apply,h i b,g i b]
  exact (congrFun (S.pack_add (m i) (n i)) b).symm

theorem Lifts.smul (h : R.Lifts S m M) (r : K) :
    R.Lifts S (r • m) (r • M) := by
  intro i b
  rw [Matrix.smul_apply,h i b]
  exact (congrFun (S.pack_smul (m i) r) b).symm

theorem lifts_one (R : Rack I) [DecidableEq I] [DecidableEq R.box.I] :
    R.Lifts R (1 : Matrix I I K) 1 := by
  rw [lifts_iff]
  constructor
  · simp [Matrix.one_apply,R.code.injective.eq_iff]
  · intro i b h
    exact ⟨i,by_contra fun e => h (by rw [Matrix.one_apply, _root_.ite_eq_right e])⟩

theorem Lifts.mul [Fintype J] [Fintype S.box.I]
    (h : R.Lifts S m M) {n N} (g : S.Lifts T n N) :
    R.Lifts T (m*n) (M*N) := by
  have e i c : (M * N) (R.code i) c = ∑ j, m i j * N (S.code j) c :=
    Eq.symm (Fintype.sum_of_injective S.code S.code.injective
      _ (fun b => M (R.code i) b * N b c)
      (fun b hb => by rw [h.off _ hb, zero_mul])
      (fun j => by rw [h.code]))
  rw [lifts_iff]
  constructor
  · intro i k
    rw [e]
    simp only [g.code, Matrix.mul_apply]
  · intro i c hc
    by_contra he
    exact hc ((e i c).trans (Finset.sum_eq_zero fun j _ => by rw [g.off _ he,mul_zero]))

theorem Lifts.seat_mul [Fintype I] [Fintype R.box.I]
    (h : R.Lifts S m M) (T : Rack L) (x : Matrix L I K) :
    T.seat R x * M = T.seat S (x * m) :=
  eq_seat ((T.seat_lifts R x).mul h)
    (fun c hc b => by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun a _ => by rw [seat_off _ _ hc, zero_mul])

theorem seat_mul [Fintype I] [Fintype R.box.I]
    (S : Rack J) (T : Rack L) (x : Matrix L I K) (m : Matrix I J K) :
    T.seat S (x * m) = T.seat R x * R.seat S m :=
  ((seat_lifts _ _ _).seat_mul _ _).symm

theorem Lifts.kron (h : R.Lifts S m M)
    {U : Rack D} {n N} (g : T.Lifts U n N) :
    (R.prod T).Lifts (S.prod U) (m ⊗ₖ n) (M ⊗ₖ N) := by
  rw [lifts_iff]
  constructor
  · simp [h.code,g.code]
  · rintro ⟨i,l⟩ ⟨b,c⟩ hb
    rw [Matrix.kroneckerMap_apply,prod_code] at hb
    obtain ⟨j,hj⟩ := (lifts_iff.mp h).2 _ _ (left_ne_zero_of_mul hb)
    obtain ⟨d,hd⟩ := (lifts_iff.mp g).2 _ _ (right_ne_zero_of_mul hb)
    exact ⟨(j,d),Prod.ext hj hd⟩

theorem Lifts.map (h : R.Lifts S m M) [Semiring L] (f : K →+* L) :
    R.Lifts S (m.map f) (M.map f) := by
  rw [lifts_iff]
  constructor
  · simp [h.code]
  · intro i b hb
    by_contra e
    exact hb (by rw [Matrix.map_apply, h.off _ e, map_zero])

@[simp] theorem seat_map (R : Rack I) (S : Rack J) [Semiring L] (f : K →+* L)
    (m : Matrix I J K) :
    (R.seat S m).map f = R.seat S (m.map f) :=
  eq_seat ((seat_lifts _ _ _).map f)
    (fun a ha _ => by rw [Matrix.map_apply, seat_off _ _ ha, map_zero])

theorem opNorm_eq_of_sparse_rows [Finite I] [Finite J]
    (R : Rack I) (m : Matrix I J ℂ) (M : Matrix R.box.I J ℂ)
    (h : ∀ i j, M (R.code i) j = m i j)
    (off : ∀ a ∉ Set.range R.code, ∀ j, M a j = 0) :
    M.opNorm = m.opNorm := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite R.box.I
  have e (x : J → ℂ) : l2 (M *ᵥ x) = l2 (m *ᵥ x) := by
    rw [← sq_eq_sq₀ (l2_nonneg _) (l2_nonneg _), l2_sq,l2_sq]
    apply Eq.symm
    refine Fintype.sum_of_injective R.code R.code.injective _ _ ?_ ?_
    · intro a ha
      simp [Matrix.mulVec, dotProduct, off a ha]
    · simp [Matrix.mulVec,dotProduct,h]
  apply le_antisymm
  · rw [Matrix.opNorm_le_iff _ m.opNorm_nonneg]
    simp_rw [e]
    exact m.l2_mulVec_le
  · rw [Matrix.opNorm_le_iff _ M.opNorm_nonneg]
    simp_rw [← e]
    exact M.l2_mulVec_le

@[simp] theorem opNorm_seat [Finite I] [Finite J]
    (R : Rack I) (S : Rack J) (m : Matrix I J ℂ) :
    (R.seat S m).opNorm = m.opNorm := by
  rw [opNorm_eq_of_sparse_rows R (S.pad m) _
    (R.seat_lifts S m) (fun a ha => seat_off _ _ ha),
    ← Matrix.opNorm_transpose, ← Matrix.opNorm_transpose m]
  exact opNorm_eq_of_sparse_rows S _ _
    (fun j i => pad_code S m i j)
    (fun b hb i => pad_of_not S m i hb)

end Rack

namespace Rack

/-- Implementation by local operations, with norm budget r. Note
 kernel direction reflects that `M` is right-acting. -/
def Pass (R : Rack I) (S : Rack J) (m : Matrix I J ℂ) (r : ℝ) : Prop :=
  ∃ k : Ker S.box R.box ℂ, R.Lifts S m k.matrix ∧ k.matrix.opNorm ≤ r

namespace Pass

variable {T : Rack L} {m : Matrix I J ℂ} {r t : ℝ}

theorem nonneg (h : R.Pass S m r) : 0 ≤ r := by
  obtain ⟨k,-,h⟩ := h
  exact k.matrix.opNorm_nonneg.trans h

theorem mono (h : R.Pass S m r) (e : r ≤ t) :
    R.Pass S m t := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,h.trans e⟩

theorem zero (R : Rack I) (S : Rack J) : R.Pass S 0 0 :=
  ⟨0,lifts_zero _ _,by simp⟩

theorem one (R : Rack I) [DecidableEq I] : R.Pass R 1 1 :=
  ⟨.id _ _, by simpa using (lifts_one (K:=ℂ) R), Ker.opNorm_id⟩

theorem smul (h : R.Pass S m r) (z : ℂ) : R.Pass S (z • m) (‖z‖*r) := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨z • k,hk.smul z,by
    rw [Ker.matrix_smul,Matrix.opNorm_smul]
    gcongr⟩

theorem neg (h : R.Pass S m r) : R.Pass S (-m) r := by simpa using h.smul (-1)

theorem mul [Fintype J] (h : R.Pass S m r) {n} (g : S.Pass T n t) :
    R.Pass T (m*n) (r*t) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,g⟩ := g
  let := Fintype.ofFinite S.box.I
  refine ⟨l.trans k, by rw [Ker.matrix_trans]; exact hk.mul hl, ?_⟩
  rw [Ker.matrix_trans]
  exact (Matrix.opNorm_mul_le ..).trans
    (mul_le_mul h g l.matrix.opNorm_nonneg (k.matrix.opNorm_nonneg.trans h))

theorem kron (h : R.Pass S m r) {U : Rack D} {n} (g : T.Pass U n t) :
    (R.prod T).Pass (S.prod U) (m ⊗ₖ n) (r*t) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,g⟩ := g
  refine ⟨k.prod l,hk.kron hl,?_⟩
  rw [Ker.opNorm_prod]
  exact mul_le_mul h g l.matrix.opNorm_nonneg (k.matrix.opNorm_nonneg.trans h)

theorem at_point [Finite I] [Finite J] (h : R.On {p}) (g : S.On {p})
    (m : Matrix I J ℂ) : R.Pass S m m.opNorm := by
  let k : Ker S.box R.box ℂ := {
    val b a := R.seat S m a b
    sep := Format.Local.sep (p:=p) (by
      intro x y e
      suffices x = y by rw [this]
      refine (S.box.prod R.box).fmt.sep fun q => ?_
      by_cases hp : q = p
      · exact hp ▸ e
      exact (g.prod h) q (by simpa) x y)
  }
  exact ⟨k,seat_lifts R S m,(opNorm_seat ..).le⟩

theorem of_sub [DecidableEq J] {f} (h : R.Sub S f)
    (hm : ∀ i j, m i j = if f i = j then 1 else 0) :
    R.Pass S m 1 := by
  refine ⟨(R.matchKer S f ℂ).transpose, lifts_iff.mpr ⟨?_,?_⟩, ?_⟩
  · intro i j
    change (R.matchKer S f ℂ).val _ _ = _
    rw [h.matchKer_code,hm]
    simp
  · intro i b hb
    refine ⟨f i,?_⟩
    change (R.matchKer S f ℂ).val _ _ ≠ 0 at hb
    simpa [h.matchKer_code] using hb
  · rw [Ker.transpose_matrix,Matrix.opNorm_transpose]
    exact h.matchKer_opNorm

theorem of_sub_rev [DecidableEq J] {f} (h : R.Sub S f)
    (detect : ∀ j ∉ Set.range f, ∃ p, ∀ i, ¬ S.same p j (f i))
    {m} (hm : ∀ j i, m j i = if f i = j then 1 else 0) :
    S.Pass R m 1 := by
  refine ⟨R.matchKer S f ℂ, lifts_iff.mpr ⟨?_,?_⟩, h.matchKer_opNorm⟩
  · intro j i
    simp [Ker.matrix,hm,h.matchKer_code]
  · intro j a ha
    have e : R.Match S f a (S.code j) := by
      simpa [Ker.matrix,matchKer_val] using ha
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨i,h.match_left (R.match_code S f i) e⟩
    obtain ⟨p,hp⟩ := detect j hj
    obtain ⟨i,-,hi⟩ := e p
    exact (hp i hi).elim

end Pass
end Rack

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
