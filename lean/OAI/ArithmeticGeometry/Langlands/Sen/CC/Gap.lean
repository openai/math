module

public import OAI.Analysis.Langlands.MNA.NA

/-!
# Bounded gap for an operator modulo a subspace

We use estimates expressing effective surjectivity and injectivity,
formulated with positive radii to pass directly to closure.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open Analysis.Langlands

open IsUltrametricDist

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Effective surjectivity and injectivity at x, with cost C.
Here L is the low level and U the high level. -/
structure GapAt (D : E →+ E) (L U : Set E) (C : ℝ) (x : E) : Prop where
  upper {r ε : ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r) (hε : 0 < ε) :
    ∃ y ∈ U, ∃ z ∈ L, ‖x - (D y + z)‖ ≤ ε ∧ ‖y‖ ≤ C * r ∧ ‖z‖ ≤ C * r
  lower {r : ℝ} {z : E} (hr : 0 < r) (hz : z ∈ L) (hx : ‖D x - z‖ ≤ r) :
    ∃ y ∈ L, ‖x - y‖ ≤ C * r

/-- D effectively bijective on U modulo L. -/
def Gap (D : E →+ E) (L U : Set E) (C : ℝ) : Prop :=
  ∀ x ∈ U, GapAt D L U C x

variable {D : E →+ E} {L M U : Set E} {B C : ℝ}

lemma gap_refl (h : 0 ∈ U) : Gap D U U 1 := by
  intro x hx
  constructor
  · intro r ε hr hn hε
    refine ⟨0, h, x, hx, ?_⟩
    simpa using And.intro hε.le (And.intro hr.le hn)
  · intro r z hr _ _
    exact ⟨x, hx, by simpa using hr.le⟩

lemma GapAt.mono {x} (h : GapAt D L M B x) (le : M ⊆ U) (hle : B ≤ C) :
    GapAt D L U C x where
  upper hr hx he := by
    obtain ⟨y, hy, z, hz, hε, hyn, hzn⟩ := h.upper hr hx he
    have e := mul_le_mul_of_nonneg_right hle hr.le
    exact ⟨y, le hy, z, hz, hε, hyn.trans e, hzn.trans e⟩
  lower hr hz hx := by
    obtain ⟨y, hy, he⟩ := h.lower hr hz hx
    exact ⟨y, hy, he.trans (mul_le_mul_of_nonneg_right hle hr.le)⟩

lemma Gap.weaken (h : Gap D L U B) (hle : B ≤ C) : Gap D L U C :=
  fun x hx ↦ (h x hx).mono .rfl hle

section

variable [IsUltrametricDist E]

lemma norm_sub_chain {x y z : E} {r : ℝ} (hx : ‖x-y‖ ≤ r) (hy : ‖y-z‖ ≤ r) :
    ‖x-z‖ ≤ r := by
  rw [← sub_add_sub_cancel _ y]
  exact (norm_add_le_max ..).trans (max_le hx hy)

lemma Gap.trans (h : Gap D L M B) (g : Gap D M U C)
    (hD : ∀ x, ‖D x‖ ≤ ‖x‖) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (le₁ : L ⊆ M) (le₂ : M ⊆ U)
    (add : ∀ ⦃x y⦄, x ∈ U → y ∈ U → x+y ∈ U) :
    Gap D L U (B*C) := by
  intro x hx
  have hc := zero_lt_one.trans_le hC
  constructor
  · intro r ε hr hn he
    obtain ⟨a, ha, z, hz, e₁, na, nz⟩ := (g x hx).upper hr hn he
    obtain ⟨b, hb, w, hw, e₂, nb, nw⟩ := (h z hz).upper (mul_pos hc hr) nz he
    rw [mul_assoc]
    refine ⟨_, add ha (le₂ hb), w, hw, norm_sub_chain e₁ ?_,
      (norm_add_le_max ..).trans (max_le (na.trans
        (le_mul_of_one_le_left (mul_pos hc hr).le hB)) nb), nw⟩
    rwa [map_add, add_assoc, add_sub_add_left_eq_sub]
  · intro r z hr hz he
    obtain ⟨y, hy, ey⟩ := (g x hx).lower hr (le₁ hz) he
    have hey : ‖D y - z‖ ≤ C*r :=
      norm_sub_chain (by rw [norm_sub_rev, ← map_sub]; exact (hD _).trans ey)
        (he.trans (le_mul_of_one_le_left hr.le hC))
    obtain ⟨w, hw, ew⟩ := (h y hy).lower (mul_pos hc hr) hz hey
    rw [mul_assoc]
    exact ⟨w, hw, norm_sub_chain
      (ey.trans (le_mul_of_one_le_left (mul_pos hc hr).le hB)) ew⟩

lemma GapAt.closure (hD : ∀ x, ‖D x‖ ≤ ‖x‖) (hC : 1 ≤ C)
    {s : Set E} (h : ∀ x ∈ s, GapAt D L U C x) {x} (hx : x ∈ closure s) :
    GapAt D L U C x where
  upper {r ε} hr hn he := by
    obtain ⟨w, hw, e⟩ := Metric.mem_closure_iff.mp hx _ (lt_min hr he)
    rw [dist_eq_norm, lt_min_iff] at e
    have nw : ‖w‖ ≤ r := by
      rw [← sub_add_cancel w x]
      exact (norm_add_le_max ..).trans (max_le ((norm_sub_rev ..).trans_le e.1.le) hn)
    obtain ⟨y, hy, z, hz, ee, h'⟩ := (h w hw).upper hr nw he
    exact ⟨y, hy, z, hz, norm_sub_chain e.2.le ee, h'⟩
  lower hr hz he := by
    obtain ⟨w, hw, e⟩ := Metric.mem_closure_iff.mp hx _ hr
    rw [dist_eq_norm] at e
    obtain ⟨y, hy, ey⟩ := (h w hw).lower hr hz (norm_sub_chain
      (by rw [norm_sub_rev, ← map_sub]; exact (hD _).trans e.le) he)
    exact ⟨y, hy, norm_sub_chain (e.le.trans (le_mul_of_one_le_left hr.le hC)) ey⟩

end

open scoped MNA
variable (d : Type*) [Fintype d]

/-- Matrices with entries in S. -/
def entries (S : Set E) : Set (Matrix d d E) := {x | ∀ i j, x i j ∈ S}

lemma Gap.matrix (h : Gap D L U C) (hC : 0 ≤ C)
    (dmat : Matrix d d E →+ Matrix d d E)
    (he : ∀ x i j, dmat x i j = D (x i j)) :
    Gap dmat (entries d L) (entries d U) C := by
  intro x hx
  constructor
  · intro r ε hr hn hε
    have hh (i j) :=
      (h (x i j) (hx i j)).upper hr ((MNA.entry_le ..).trans hn) hε
    simp only [← exists_and_left] at hh
    choose y z hy hz e ny nz using hh
    refine ⟨Matrix.of y, hy, Matrix.of z, hz,
      (Matrix.norm_le_iff hε.le).mpr (fun i j ↦ ?_),
      (Matrix.norm_le_iff (by positivity)).mpr ny,
      (Matrix.norm_le_iff (by positivity)).mpr nz⟩
    rw [Matrix.sub_apply, Matrix.add_apply, he]
    exact e i j
  · intro r z hr hz e
    rw [Matrix.norm_le_iff hr.le] at e
    simp only [Matrix.sub_apply, he] at e
    choose y hy ey using fun i j ↦ (h _ (hx i j)).lower hr (hz i j) (e i j)
    exact ⟨Matrix.of y, hy, (Matrix.norm_le_iff (by positivity)).mpr ey⟩

variable {G : Type*} [Group G] [DistribMulAction G E]

/-- Difference operator. -/
def diff (g : G) : E →+ E where
  toFun x := g • x - x
  map_zero' := by simp
  map_add' := by intros; rw [smul_add, add_sub_add_comm]

lemma diff_apply (g : G) (x : E) : diff g x = g • x - x := rfl

lemma diff_norm [IsUltrametricDist E] [IsIsometricSMul G E] (g : G) (x : E) :
    ‖diff g x‖ ≤ ‖x‖ := by
  have he : ‖g • x‖ = ‖x‖ := by simpa using (isometry_smul E g).dist_eq x 0
  rw [diff_apply, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le he.le (norm_neg _).le)

lemma Gap.diff_matrix {g : G} (h : Gap (diff g) L U C) (hC : 0 ≤ C) :
    Gap (diff g) (entries d L) (entries d U) C :=
  h.matrix d hC _ (fun _ _ _ ↦ rfl)

end OAI.ArithmeticGeometry.Langlands.Sen.CC
