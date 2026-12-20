module

public import OAI.NumberTheory.EllipticRank.Star.Grove

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Apartments for our scene. Any positively homogeneous isometry
supported on common finite axes. -/
structure IsFlat (a : E → Grove) : Prop where
  zero : a 0 = 0
  smul {t : ℝ} : 0 ≤ t → ∀ v, a (t • v) = t • a v
  gap (v w) : sqGap (a v) (a w) = dist v w ^ 2
  axes : ∃ U : Set ℕ, U.Finite ∧ ∀ v, On U (a v)

theorem IsFlat.sub {a : E → Grove} (ha : IsFlat a) (f : F →ₗᵢ[ℝ] E) :
    IsFlat (a ∘ f) where
  zero := by simp [ha.zero]
  smul ht v := by rw [Function.comp_apply, map_smul, ha.smul ht]; rfl
  gap v w := by rw [Function.comp_apply, Function.comp_apply, ha.gap, f.dist_map]
  axes := ha.axes.imp fun _ ⟨h,g⟩ => ⟨h,fun _ => g _⟩

theorem IsFlat.reindex {a : E → Grove} (ha : IsFlat a) (e : ℕ ↪ ℕ) :
    IsFlat (fun v => (a v).embDomain e) where
  zero := by simp [ha.zero]
  smul ht v := by rw [ha.smul ht, reindex_smul]
  gap v w := by rw [sqGap_reindex, ha.gap]
  axes := by
    obtain ⟨U,h,g⟩ := ha.axes
    exact ⟨_, h.image e, fun v => (g v).reindex e⟩

theorem IsFlat.prod {a : E → Grove} {b : F → Grove} (ha : IsFlat a) (hb : IsFlat b)
    {U V : Set ℕ} (ha' : ∀ v, On U (a v)) (hb' : ∀ v, On V (b v)) (h : Disjoint U V) :
    IsFlat (fun v : WithLp 2 (E × F) => overlay (a v.fst) (b v.snd)) where
  zero := by simp [ha.zero, hb.zero, zero_overlay]
  smul ht v := by
    rw [smul_overlay (ha' _) (hb' _) h, ← ha.smul ht, ← hb.smul ht]
    rfl
  gap v w := by
    rw [sqGap_overlay (ha' _) (ha' _) (hb' _) (hb' _) h, ha.gap, hb.gap]
    simp only [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  axes := by
    obtain ⟨_,h₁,g₁⟩ := ha.axes
    obtain ⟨_,h₂,g₂⟩ := hb.axes
    exact ⟨_, h₁.union h₂, fun v => on_overlay (g₁ _) (g₂ _)⟩

theorem flat_chart {ι : Type} [Fintype ι] (e : ι ↪ ℕ) {r s : ι → Ray}
    (h : ∀ i, r i ≠ s i) : IsFlat (chart e r s) where
  zero := (plant_eq_iff ..).mpr ⟨fun _ _ => rfl, by simp⟩
  smul ht v := by
    refine (plant_eq_iff ..).mpr ⟨?_, ?_⟩
    · intro i hi
      rw [Finsupp.smul_apply, on_chart _ _ _ _ i hi, Hub.smul_zero]
    · intro i
      rw [Finsupp.smul_apply, chart_apply, Hub.smul_line ht]; rfl
  gap v w := by
    rw [chart, chart, sqGap_plant, PiLp.dist_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [(Hub.isometry_line (h i)).dist_eq]
  axes := ⟨_, Set.finite_range e, fun _ => on_chart _ _ _ _⟩

/-- Line on one axis. -/
def branch (i : ℕ) (r s : Ray) (t : ℝ) : Grove :=
  Finsupp.single i (Hub.line r s t)

theorem on_branch (i : ℕ) (r s : Ray) (t : ℝ) : On {i} (branch i r s t) := by
  intro j hj
  have : i ≠ j := Ne.symm hj
  simp [branch, this]

theorem flat_branch (i : ℕ) {r s : Ray} (h : r ≠ s) : IsFlat (branch i r s) where
  zero := by simp [branch]
  smul ht v := by
    apply Finsupp.ext
    intro j
    by_cases hij : i = j
    · simp [branch, hij, Hub.smul_line ht, smul_eq_mul]
    simp [branch, hij]
  gap v w := by
    have g (v) : On ↑({i} : Finset ℕ) (branch i r s v) := by
      rw [Finset.coe_singleton]
      exact on_branch _ _ _ _
    rw [sqGap_eq (g _) (g _), Finset.sum_singleton]
    simp [branch, (Hub.isometry_line h).dist_eq]
  axes := ⟨_, Set.finite_singleton _, fun _ => on_branch _ _ _ _⟩

theorem flat_cover (x : Grove) :
    ∃ a : ℝ → Grove, IsFlat a ∧ ∃ t, a t = x := by
  let e : x.support ↪ ℕ := Function.Embedding.subtype _
  have hx : On (Set.range e) x := (on_support x).mono (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  obtain ⟨r,s,h,⟨v,hv⟩,-⟩ := pair_chart e hx hx
  by_cases g : v = 0
  · rw [g, (flat_chart e h).zero] at hv
    have f := flat_branch 0 (show (0 : Ray) ≠ 1 from by decide)
    exact ⟨_, f, 0, f.zero.trans hv⟩
  have p := norm_pos_iff.mpr g
  have q : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  refine ⟨_, (flat_chart e h).sub (LinearIsometry.toSpanSingleton ℝ _ q), ‖v‖, ?_⟩
  rw [Function.comp_apply, LinearIsometry.toSpanSingleton_apply,
    smul_smul, mul_inv_cancel₀ p.ne', one_smul, hv]

/-- The star scene. -/
abbrev scene : Scene where
  Y := Grove
  IsApt := IsFlat
  map_zero := IsFlat.zero
  map_smul ha := ha.smul
  sub := IsFlat.sub
  cover := flat_cover

theorem isFlat_apt [FiniteDimensional ℝ E] (a : scene.Apt E) : IsFlat a.y := a.property

/-- Add ballast in initial axes, shifting existing axes by k. -/
def ballast (k : ℕ) : scene.Ballast scene k :=
  let e : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let f : ℕ ↪ ℕ := ⟨(· + k), fun _ _ => Nat.add_right_cancel⟩
  let r : Fin k → Ray := fun _ => 0
  let s : Fin k → Ray := fun _ => 1
  { y := fun x v => overlay (Finsupp.embDomain f x) (chart e r s v)
    isApt := fun a => by
      have h : ∀ i, r i ≠ s i := fun _ => show (0 : Ray) ≠ 1 from by decide
      refine ((isFlat_apt a).reindex f).prod (flat_chart e h)
        (U := Set.range f) (fun _ _ => Finsupp.embDomain_of_notMem_range _ _ _)
        (fun _ => on_chart _ _ _ _) ?_
      rw [Set.disjoint_left]
      rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
      change j.val = i + k at hj
      omega }

end OAI.NumberTheory.EllipticRank.Star
