module
public import OAI.NumberTheory.BSD.C04.First.Chart
public import OAI.NumberTheory.ShaFiniteness.Green.Base
import OAI.NumberTheory.BSD.C04.First.Geometry.Kernel
import OAI.NumberTheory.BSD.C04.First.Geometry.Transverse

/-!
## Acting on points, avoidance of wall equations
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.Chart

open RankCircuits RankCircuits.EC
open Function
open BSD.C04.First.GeoInj

variable {ι : Type} [Fintype ι] [DecidableEq ι] (c : Chart ι)
  {G : Type} [AddCommGroup G]

/-- Chart isogeny on points. -/
def act (x : ι → G) (i : ι) : G := ∑ j, c.v i j • x j

lemma act_apply (x : ι → G) (i : ι) : c.act x i = ∑ j, c.v i j • x j := rfl

lemma act_sub (x y : ι → G) : c.act (x - y) = c.act x - c.act y :=
  by ext; simp [act_apply, smul_sub, Finset.sum_sub_distrib]

lemma act_mem (A : AddSubgroup G) {x : ι → G} (hx : ∀ i, x i ∈ A) (i : ι) :
    c.act x i ∈ A :=
  A.sum_mem (fun _ _ => A.zsmul_mem (hx _) _)

lemma act_self (hM : c.M = 1) (x : ι → G) : c.act x = x := by
  change move c.M x = x
  rw [hM, move_one]

@[simp] lemma diag_act (a : ι → ℚ) (ha : ∀ i, 0 < a i) (x : ι → G) :
    (diag a ha).act x = x :=
  (diag a ha).act_self (diag_M ..) x

lemma act_finite (x : ι → Pt) : {y | c.act y = x}.Finite :=
  move_finite c.M c.det_M_ne x

lemma act_surjective : Surjective (c.act (G := Pt)) :=
  move_surjective_pt c.M c.det_M_ne

lemma act_algebraic (E : Geo) (x : ι → Pt) :
    (∀ i, c.act x i ∈ ShaFiniteness.Algebraic E) ↔ ∀ i, x i ∈ ShaFiniteness.Algebraic E := by
  let A := ShaFiniteness.Algebraic E
  refine ⟨fun h i => ?_, c.act_mem A⟩
  rw [← zsmul_algebraic E c.det_M_ne]
  change (c.M.det • x) i ∈ A
  rw [← move_adjugate_left, move_apply]
  exact A.sum_mem (fun j _ => A.zsmul_mem (h j) _)

lemma alg_grid (E : Geo) (m : ℕ) :
    ∃ g : Fin m → Pt, Injective g ∧ ∀ k, g k ∈ ShaFiniteness.Algebraic E := by
  have := algInfinite E
  let f := Infinite.natEmbedding (ShaFiniteness.Algebraic E)
  refine ⟨fun k => f k, fun _ _ e => ?_, fun k => (f k).2⟩
  exact Fin.ext (f.injective (Subtype.ext e))

/-- Grid avoiding every nonparallel wall. -/
lemma avoid (E : Geo) (m : ℕ) (i : ι) (S : Set Pt) (hS : S.Finite)
    (walls : Finset (Wall ι)) (L : ℕ) (hL : 0 < L) (Q : Wall ι → Pt) :
    ∃ g : ι → Fin m → Pt, (∀ j, Injective (g j)) ∧ (∀ j k, g j k ∈ ShaFiniteness.Algebraic E) ∧
      ∀ x, c.act x i ∈ S → (∀ j, j ≠ i → c.act x j ∈ Set.range (g j)) →
        ∀ w ∈ walls, L • (∑ j, w.col j • x j) = Q w → w.col.Parallel (c.v i) := by
  obtain ⟨g, hg, ha⟩ := alg_grid E m
  let T := S ∪ Set.range g
  let X := c.act ⁻¹' {z | ∀ j, z j ∈ T}
  have hX : X.Finite :=
    (Set.Finite.pi' (fun _ => hS.union (Set.finite_range g))).preimage' (fun _ _ => c.act_finite _)
  have := Set.finite_coe_iff.mpr hX
  obtain ⟨s, hs, hz, hav⟩ := transverse E (c.v i)
    (W := X × {w : walls // ¬ w.val.col.Parallel (c.v i)})
    (fun t => t.2.1.1.col) (fun t => Q t.2.1.1 - L • (∑ j, t.2.1.1.col j • t.1.1 j))
    (fun t => t.2.2) L hL
  change c.act s i = 0 at hz
  refine ⟨fun j k => g k + c.act s j, fun j _ _ e => hg (add_right_cancel e), fun j k =>
    (ShaFiniteness.Algebraic E).add_mem (ha k) (c.act_mem _ hs j), ?_⟩
  intro x h hx w hw eq
  by_contra hn
  have mem : x - s ∈ X := by
    intro j
    rw [act_sub, Pi.sub_apply]
    by_cases hj : j = i
    · rw [hj, hz, sub_zero]; exact Or.inl h
    · obtain ⟨k, he⟩ := hx j hj
      exact Or.inr ⟨k, eq_sub_iff_add_eq.mpr he⟩
  apply hav (⟨x - s, mem⟩, ⟨⟨w, hw⟩, hn⟩)
  simp [smul_sub, Finset.sum_sub_distrib, eq]

end OAI.NumberTheory.BSD.C04.First.Chart
