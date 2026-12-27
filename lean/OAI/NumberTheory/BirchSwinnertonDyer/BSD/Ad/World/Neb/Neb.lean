module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.NebStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Drift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb.NebLimit

/-!
# W structure on stabilized spaces

For spaces `S.Neb p` of D, a W structure transferring through any
representatives and raw flows. Tensor and stagewise actions preserve it.

* `instWSpace`, `regular`
* `j_lim`, `j_bare`, `solve_rep`
* `preserves_act`, `preserves_perm`, `preserves_rebase`, `preserves_ten`
* `solve_act`, etc
* `j_act`, `j_perm`, `j_rebase`, `j_drift`; for tensor use
  `preserves_ten.j_eq` from `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase`
  with `dist_sq_ten`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open RS H.Row CAT Set _root_.Filter Filter
open scoped Real Topology

variable {S : World} {A B : Slot} [Live A] [Live B]
variable {p : S.Space A} {q : S.Space B}
variable {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
variable {w v : S.Layout}

namespace Neb

open Layout

theorem readyW (p : S.Space A) : ReadyW p := by
  exact readyW_limit p

/-- Bottom-limit W structure. -/
instance instWSpace : WSpace (S.Neb p) :=
  (readyW p).choose

theorem liftW (H : Config X ι) : Lift (p:=p) H :=
  (readyW p).choose_spec H

/-- Regularity with constants uniform over all stabilized spaces. -/
theorem regular (H : Config X ι) :
    ∃ C δ, ∀ {S : World} {A : Slot} [Live A] (p : S.Space A),
      W.Regular (S.Neb p) H C δ := by
  obtain ⟨C,δ,hr⟩ := (mezz.works H).regular
  exact ⟨C,δ,fun _ => (liftW H).2 C δ hr⟩

theorem j_lim (H : Config X ι) {x : ι → S.Neb p}
    {a : ι → w.Shot A} (ha : ∀ i, (x i).val.Rep w (a i)) :
    Tendsto (fun n => S.μ ^ 2 * Core.fee H (fun i => a i n)) deep (𝓝 (W.j H x)) :=
  (liftW H).1.j_lim ha

theorem solve_rep {H : Config X ι} {x : ι → S.Neb p}
    {a : ι → w.Shot A} {u : X → w.Shot A}
    (ha : ∀ i, (x i).val.Rep w (a i)) (hu : w.Pump H a u) (z : X) :
    (W.solve H x z).val.Rep w (u z) :=
  (liftW H).1.solve_rep ha hu z

theorem j_bare (H : Config X ι) {x : ι → S.Neb p} {a : ι → ℕ → Core S.e A}
    (ha : ∀ i, (x i).val = S.bare (a i)) :
    Tendsto (fun n => S.μ ^ 2 * Core.fee H (fun i => a i n)) deep (𝓝 (W.j H x)) := by
  have ha' (i) : (x i).val.Rep default (fun n => a i n ⊗ₛ (default : S.Layout).seat n) := by
    rw [ha]; exact S.bare_rep ..
  simpa only [Core.fee_ten_const] using j_lim H ha'

theorem solve_bare {H : Config X ι} {x : ι → S.Neb p} {a : ι → ℕ → Core S.e A}
    {u : X → ℕ → Core S.e A}
    (ha : ∀ i, (x i).val = S.bare (a i))
    (hu : ∀ n, Core.Flow H (fun i => a i n) (fun z => u z n)) (z : X) :
    (W.solve H x z).val = S.bare (u z) := by
  have ha' (i) : (x i).val.Rep default (fun n => a i n ⊗ₛ (default : S.Layout).seat n) := by
    rw [ha]; exact S.bare_rep ..
  refine (solve_rep (H:=H) (u:=fun z n => u z n ⊗ₛ (default : S.Layout).seat n) ha'
    (fun n => (hu n).ten (.const ..)) z).uniq ?_
  exact S.bare_rep ..

variable (H : Config X ι)

/-- Cost does not depend on basepoint (even stated pointwise). -/
theorem j_congr {p' : S.Space A} {x : ι → S.Neb p} {y : ι → S.Neb p'}
    (he : ∀ i, (x i).val = (y i).val) :
    W.j H x = W.j H y := by
  obtain ⟨w,a,ha⟩ := Space.common (fun i => (x i).val)
  exact tendsto_nhds_unique (j_lim H ha) (j_lim H fun i => he i ▸ ha i)

theorem j_rebase {p' : S.Space A} (h : p.Same p') (x : ι → S.Neb p) :
    W.j H (fun i => (x i).rebase h) = W.j H x :=
  j_congr H (fun _ => rfl)

theorem solve_congr {p' : S.Space A} {x : ι → S.Neb p} {y : ι → S.Neb p'}
    (he : ∀ i, (x i).val = (y i).val) (z : X) :
    (W.solve H x z).val = (W.solve H y z).val := by
  obtain ⟨w,a,u,ha,hu⟩ := stage H x
  exact (solve_rep ha hu z).uniq (solve_rep (fun i => he i ▸ ha i) hu z)

theorem solve_rebase {p' : S.Space A} (h : p.Same p') (x : ι → S.Neb p) (z : X) :
    W.solve H (fun i => (x i).rebase h) z = (W.solve H x z).rebase h :=
  Neb.ext (solve_congr H (x:=fun i => (x i).rebase h) (y:=x) (fun _ => rfl) z)

theorem preserves_rebase {p' : S.Space A} (h : p.Same p') :
    W.Preserves (rebase h) :=
  .of_solve (isometry_rebase h).continuous (fun _ _ _ => (solve_rebase ..).symm)

variable (g : ℕ → Gate S.e A B) (r : Reindex A B) (x : ι → S.Neb p)

theorem j_act :
    W.j H (fun i => (x i).act g) = W.j H x := by
  obtain ⟨w,a,ha⟩ := Space.common (fun i => (x i).val)
  refine tendsto_nhds_unique ?_ (j_lim H ha)
  simpa only [Core.fee_act] using
    j_lim H (x:=fun i => (x i).act g) (fun i => (ha i).act g)

theorem j_perm :
    W.j H (fun i => r ◂ₛ x i) = W.j H x :=
  j_act ..

theorem solve_act (z : X) :
    W.solve H (fun i => (x i).act g) z = (W.solve H x z).act g := by
  obtain ⟨w,a,u,ha,hu⟩ := stage H x
  refine Neb.ext ?_
  exact (solve_rep (x:=fun i => (x i).act g) (fun i => (ha i).act g) (hu.act g) z).uniq
    ((solve_rep ha hu z).act g)

theorem solve_perm (z : X) :
    W.solve H (fun i => r ◂ₛ x i) z = r ◂ₛ W.solve H x z :=
  solve_act ..

theorem preserves_act : W.Preserves (act (p:=p) g) :=
  .of_solve (isometry_act g).continuous (fun _ _ _ => (solve_act ..).symm)

theorem preserves_perm : W.Preserves (perm (p:=p) r) :=
  preserves_act _

theorem solve_ten (y : ι → S.Neb q) (z : X) :
    W.solve H (fun i => x i ⊗ₛ y i) z = (W.solve H x z) ⊗ₛ (W.solve H y z) := by
  obtain ⟨w,a,u,ha,hu⟩ := stage H x
  obtain ⟨v,b,t,hb,ht⟩ := stage H y
  refine Neb.ext ?_
  exact (solve_rep (x:=fun i => x i ⊗ₛ y i) (fun i => (ha i).ten (hb i)) (hu.pairs ht) z).uniq
    ((solve_rep ha hu z).ten (solve_rep hb ht z))

theorem preserves_ten : W.Preserves₂ (ten (p:=p) (q:=q)) := by
  refine .of_solve ?_ (fun _ _ _ _ => (solve_ten ..).symm)
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h (a b : S.Neb p × S.Neb q) :
      dist (Function.uncurry ten a) (Function.uncurry ten b) =
        √(dist a.1 b.1 ^ 2 + dist a.2 b.2 ^ 2) := by
    rw [← dist_sq_ten, Real.sqrt_sq dist_nonneg]
    rfl
  simp only [h]
  have : Continuous (fun a : S.Neb p × S.Neb q =>
      √(dist a.1 x.1 ^ 2 + dist a.2 x.2 ^ 2)) := by fun_prop
  simpa using this.tendsto x

/-- Stagewise ray pushes contract cost. -/
theorem j_drift (d : ℕ → Direction (Core S.e A)) (t : ℕ → ℝ) :
    W.j H (fun i => (x i).drift d t) ≤ W.j H x := by
  obtain ⟨w,a,ha⟩ := Space.common (fun i => (x i).val)
  apply le_of_tendsto_of_tendsto'
    (j_lim H (x:=fun i => (x i).drift d t) (fun i => (ha i).drift d t)) (j_lim H ha)
  exact fun _ => mul_le_mul_of_nonneg_left (Core.fee_flow_le ..) (sq_nonneg _)

end Neb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
