module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Chart

/-! # Triangular Maurer–Cartan systems -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open BSD.Plate

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι]
variable (t : Tag ι) (M : Stage X)

/-- Connection matrix for a flagged system. -/
structure Wire where
  w : ι → ι → M.dR
  deg (i j) : M.dR.Deg 1 (w i j)
  low (i j) : t.level i ≤ t.level j → w i j = 0
  dip (i j) : t.fuel i < t.fuel j → w i j = 0
  mc (i j) : M.dR.d (w i j) = ∑ k, w i k * w k j

namespace Wire

variable {t M} (W : Wire t M)

/-- RHS in the flatness equation for a coefficient row (arbitrary degree). -/
def bend (v : ι → M.dR) (j) := -(∑ i, M.dR.odd (v i) * W.w i j)

lemma bend_eq {u v : ι → M.dR} (j) (e : ∀ i, t.level j < t.level i → u i = v i) :
    W.bend u j = W.bend v j := by
  unfold bend
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt (t.level i) (t.level j) with h|h
  · rw [W.low _ _ h, mul_zero, mul_zero]
  · rw [e _ h]

lemma cycle_bend {v : ι → M.dR} (j)
    (p : ∀ i, t.level j < t.level i → M.dR.d (v i) = W.bend v i) :
    M.dR.Cycle (W.bend v j) := by
  have mul (a b) : M.dR.odd (a * b) = M.dR.odd a * M.dR.odd b :=
    M.dRCup.odd_apply _ _
  have eq (i) : M.dR.d (M.dR.odd (v i)) * W.w i j =
      -∑ k, (v k * W.w k i) * W.w i j := by
    rcases le_or_gt (t.level i) (t.level j) with h|h
    · simp [W.low _ _ h]
    rw [DG.d_odd, p i h]
    simp [bend, mul, (W.deg ..).odd, Finset.sum_mul]
  unfold DG.Cycle bend
  rw [map_neg, neg_eq_zero, map_sum]
  simp_rw [M.dR_d_mul, eq, DG.odd_odd, W.mc, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm, neg_add_cancel]

lemma deg_bend {n} {v : ι → M.dR} (j)
    (d : ∀ i, t.level j < t.level i → M.dR.Deg n (v i)) :
    M.dR.Deg (n+1) (W.bend v j) := by
  unfold bend
  refine DG.Deg.neg (DG.deg_sum fun i _ => ?_)
  rcases le_or_gt (t.level i) (t.level j) with h|h
  · simp [W.low _ _ h]
  · exact M.dR_deg_mul (DG.deg_odd.mpr (d i h)) (W.deg ..)

/-- Solve row equations from top to bottom. -/
lemma solve (n : ℤ) (P : ι → M.dR → Prop)
    (step : ∀ (v : ι → M.dR) (j),
      (∀ i, t.level j < t.level i → M.dR.Deg n (v i) ∧ P i (v i)) →
      M.dR.Deg (n+1) (W.bend v j) → M.dR.Cycle (W.bend v j) →
      ∃ x, M.dR.Deg n x ∧ P j x ∧ M.dR.d x = W.bend v j) :
    ∃ v : ι → M.dR, ∀ j, M.dR.Deg n (v j) ∧ P j (v j) ∧ M.dR.d (v j) = W.bend v j := by
  let OK (v : ι → M.dR) (j) :=
    M.dR.Deg n (v j) ∧ P j (v j) ∧ M.dR.d (v j) = W.bend v j
  obtain ⟨k, hk⟩ := (Set.finite_range t.level).bddAbove
  have at_k : ∃ v, ∀ j, k+1 ≤ t.level j → OK v j :=
    ⟨0, fun j h => False.elim (not_lt_of_ge (hk (Set.mem_range_self j)) h)⟩
  suffices ∀ l, l ≤ k+1 → ∃ v, ∀ j, l ≤ t.level j → OK v j by
    obtain ⟨v, hv⟩ := this 0 (Nat.zero_le _)
    exact ⟨v, fun j => hv _ (Nat.zero_le _)⟩
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self => exact at_k
  | of_succ l _ ih =>
    obtain ⟨v, hv⟩ := ih
    have aux (j) (hj : t.level j = l) := step v j
      (fun i hi => ⟨(hv i (by omega)).1, (hv i (by omega)).2.1⟩)
      (W.deg_bend _ fun i hi => (hv i (by omega)).1)
      (W.cycle_bend _ fun i hi => (hv i (by omega)).2.2)
    choose w hw using aux
    let u (j) := if h : t.level j = l then w j h else v j
    refine ⟨u, fun j hj => ?_⟩
    unfold OK
    rw [W.bend_eq (v:=v) _ (fun i hi => _root_.dite_eq_right (by omega) : ∀ i, _ → u i = v i)]
    by_cases h : t.level j = l
    · simpa only [u, _root_.dite_eq_left h] using hw j h
    · simpa only [u, _root_.dite_eq_right h] using hv j (by omega)

/-- Connection equation for cochains in a DG module. -/
structure Song {A : DG} (r : M.dR.Pair A A) (e : ι → A) : Prop where
  deg (i) : A.Deg 0 (e i)
  sing (i) : A.d (e i) = ∑ j, r (W.w i j) (e j)

lemma Song.cycle {A : DG} {r : M.dR.Pair A A} {e : ι → A} (s : W.Song r e)
    (mul : ∀ u v a, r (u*v) a = r u (r v a)) {x : ι → M.dR}
    (d : ∀ i, M.dR.d (x i) = W.bend x i) :
    A.Cycle (∑ i, r (x i) (e i)) := by
  simp only [DG.Cycle, map_sum, r.d_apply, s.sing, d, bend,
    map_neg, AddMonoidHom.neg_apply, AddMonoidHom.coe_finsetSum, Finset.sum_apply,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, mul]
  rw [Finset.sum_comm, neg_add_cancel]

/-- Pullback along a smooth map. -/
def pull (N : Stage Y) {p} (h : N.Smooth M p) : Wire t N where
  w i j := N.dRPull M h (W.w i j)
  deg i j := (N.dRPull M h).deg₀ (W.deg ..)
  low i j k := by simp [W.low i j k]
  dip i j k := by simp [W.dip i j k]
  mc i j := by rw [DG.Hom.d_apply₀, W.mc, map_sum]; simp

end Wire

def eval (x : X) : M.dR →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ x).comp (M.scalar.comp M.dRVal)

lemma scalarize {a} (d : M.dR.Deg 0 a) : M.fn (fun x => eval M x a) = a.val := by
  change M.fn (M.scalar _) = _
  rw [← M.part_zero]
  exact (M.dR_deg.mp d)

lemma valize {a} (d : M.dR.Deg 0 a) (x) : a.val x = eval M x a • 1 := by
  simpa [Stage.fn_apply] using congrFun (scalarize M d).symm x

def Primitives : Prop :=
  ∀ u, M.dR.Deg 1 u → M.dR.Cycle u → ∃ f, M.dR.Deg 0 f ∧ M.dR.d f = u

namespace Wire

variable {t M} [DecidableEq ι] (W : Wire t M)

/-- Flat row solutions normalized at a point. -/
structure Harp (x : X) where
  g : ι → ι → M.dR
  deg (i j) : M.dR.Deg 0 (g i j)
  bend (i j) : M.dR.d (g i j) = W.bend (g i) j
  base (i j) : eval M x (g i j) = (1 : Matrix ι ι ℂ) i j
  low (y i j) : t.level i ≤ t.level j → eval M y (g i j) = (1 : Matrix ι ι ℂ) i j
  dip (i j) : t.fuel i < t.fuel j → g i j = 0

lemma exists_harp (p : Primitives M) (x : X) : Nonempty (W.Harp x) := by
  let c := (1 : Matrix ι ι ℂ)
  let P (i j : ι) (f : M.dR) := eval M x f = c i j ∧
    (t.level i ≤ t.level j ∨ t.fuel i < t.fuel j → f = c i j • 1)
  have row (i) : ∃ v : ι → M.dR, ∀ j,
      M.dR.Deg 0 (v j) ∧ P i j (v j) ∧ M.dR.d (v j) = W.bend v j := by
    apply W.solve
    intro v j h d b
    by_cases e : t.level i ≤ t.level j ∨ t.fuel i < t.fuel j
    · refine ⟨c i j • 1, M.dR_deg_one.smul _, ⟨by simp, fun _ => rfl⟩, ?_⟩
      rw [DG.d_smul, M.dR_d_one, smul_zero, bend, Finset.sum_eq_zero, neg_zero]
      intro k _
      rcases le_or_gt (t.level k) (t.level j) with l|l
      · rw [W.low _ _ l, mul_zero]
      by_cases d : t.fuel k < t.fuel j
      · rw [W.dip _ _ d, mul_zero]
      rw [(h k l).2.2 (by omega), show c i k = 0 from Matrix.one_apply_ne
          (by rintro rfl; omega)]
      simp
    · obtain ⟨f, df, ef⟩ := p _ d b
      refine ⟨f + (c i j - eval M x f) • 1, df.add (M.dR_deg_one.smul _),
        ⟨by simp, fun a => absurd a e⟩, ?_⟩
      simp [ef]
  choose g h using row
  refine ⟨⟨g, fun i j => (h i j).1, fun i j => (h i j).2.2,
    fun i j => (h i j).2.1.1, fun y i j e => ?_, fun i j d => ?_⟩⟩
  · rw [(h i j).2.1.2 (.inl e)]
    simp [c]
  rw [(h i j).2.1.2 (.inr d)]
  rw [show c i j = 0 from Matrix.one_apply_ne (by rintro rfl; omega), zero_smul]

variable {W} {x : X}

namespace Harp

variable (H : W.Harp x)

def mat (y : X) : Matrix ι ι ℂ := Matrix.of fun i j => eval M y (H.g i j)

lemma mat_base : H.mat x = 1 := Matrix.ext fun i j => H.base i j

lemma smooth (i j) : M.Smooth (Room ℂ) (fun y => H.mat y i j) :=
  fun y => (M.dR_good (H.g i j) y).scalar

lemma df (i j y) :
    M.df (fun y => H.mat y i j) y = -(∑ k, H.mat y i k • (W.w k j).val y) := by
  change M.d (M.fn (fun y => eval M y (H.g i j))) y = _
  rw [scalarize _ (H.deg ..), ← M.dR_d_val, H.bend, Wire.bend]
  simp_rw [(H.deg ..).odd]
  simp only [tw_zero_apply, M.dR_neg_val, M.dR_sum_val, M.dR_mul_val, Pi.neg_apply,
    Finset.sum_apply, Pi.mul_apply]
  simp_rw [valize _ (H.deg ..), smul_mul_assoc, one_mul]
  rfl

end Harp
end Wire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
