module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ.DZSolve

/-!
# Station lemmas

* Solve DZ with a twist, periodic reference data.
* Periodize compact test fields and intertwine D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WDZ Energy Energy.Size EAlg EAlg.Weak Ultra Cyl Matrix MeasureTheory Set Metric Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open scoped FastInstances.Elementwise Topology ENNReal

sb_fix_matrix

local notation "T" => V 4

variable {E : Type} {p : ℕ} {g : Tensor} {b : BlockField} {f : VField}

local notation "I" => Fin 2

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def enter (l : ℕ) (j : I) : (T → E) →ₗ[ℝ] (I → T → E) :=
  (LinearMap.single ℝ _ j).comp (wrap l)

/-- A single periodized test with physical weight. -/
def send (p : ℕ) (z : Circle) (l : ℕ) (j : I) : (T → E) →ₗ[ℝ] (I → T → E) :=
  (twistSum p z).comp (enter l j)

variable {z : Circle} {ι : Type}

section
variable {v : T → E} {n : WithTop ℕ∞}

theorem enter_eq (l) (i j : I) (v : T → E) :
    enter l j v i = if i = j then wrap l v else 0 := by
  change Pi.single (M := fun _ => T → E) j (wrap l v) i = _
  simp [Pi.single_apply]

theorem enter_test (h : Test n X v) (l j i) : Test n X (enter l j v i) := by
  rw [enter_eq]
  split
  · exact wrap_test h l
  · exact Test.zero

theorem enter_ann (h : Test n X v) (l j i) : Annular (enter l j v i) :=
  inside_iff.mp (enter_test h l j i).inside

theorem send_twist (hp : 0 < p) (h : Test n X v) (l j) :
    Twists p z (send p z l j v) :=
  twists_twistSum hp z (enter_ann h l j)

end

section
variable {n : ℕ} {v : ι → T → E}

theorem packet_mono {S : Set T} (hs : S ⊆ X) (h : Packet n S v) : Packet n X v := by
  obtain ⟨K, hk, ht, hv⟩ := h.supp
  obtain ⟨c, -, hc⟩ := h.bound
  exact ⟨⟨fun i => ((h.test i).mono hs).reg, fun _ _ _ => ⟨c, fun i x _ => hc i x⟩⟩,
    K, hk, ht.trans hs, hv⟩

theorem send_bound [FiniteDimensional ℝ E] (h : Packet n X v) (hp : 0 < p) (z : Circle)
    (l) : ∃ r ≥ 0, ∀ k j i, CdBall n (send p z l j (v k) i) r := by
  obtain ⟨K, hk, hs, hv⟩ := (wrap_packet h l).supp
  obtain ⟨r, hr, bd⟩ := packet_cd (wrap_packet h l)
  obtain ⟨c, hc, ht⟩ := cdBall_twistSum (E := E) hk (fun h => hs h rfl)
  refine ⟨c*r, mul_nonneg hc hr, fun k j i => ht p hp z _ _ _ ?_ ?_ i⟩
  · intro t
    rw [enter_eq]
    split
    · exact (subset_tsupport _).trans (hv k)
    · simp
  · intro t
    rw [enter_eq]
    split
    · exact bd k
    · exact CdBall.mono (cdGauge_valid _).zero hr

end

theorem periodD (hg : Loops p g) : PeriodOp 1 p (divert g) := by
  rw [← show WDZ.D g 0 = _ from funext (D_zero _)]
  exact periodWD hg (map_zero _)

theorem send_op {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hp : 0 < p)
    {op : (T → E) → T → F} (ho : PeriodOp 1 p op)
    {v : T → E} {w : T → F} {l k : ℕ} (hv : Test 1 X v)
    (e : op (wrap l v) = wrap k w) (j i) :
    op (send p z l j v i) = send p z k j w i := by
  have h : (fun t => op (enter l j v t)) = enter k j w := by
    funext t
    rw [enter_eq, enter_eq]
    split
    · exact e
    · simpa using ho.map_smul 0 (IsCd.zero (n := 4) (E := E))
  exact (ho.map_twistSum hp z (enter_ann hv l j)
    (fun t => test_cd (enter_test hv l j t)) i).trans (by rw [h]; rfl)

theorem sendD (hp : 0 < p) (hg : Loops p g) {s : Tensor} (hs : Test 1 X s) (j i) :
    divert g (send p z 2 j s i) = send p z 3 j (dOp (conn g) s) i := by
  refine send_op hp (periodD hg) hs ?_ j i
  have h := wrap_d g 0 hs.reg
  rw [D_zero, inflation_zero] at h
  exact h

variable {α : ℝ}

theorem station [Tube.API] [Damping.HamAPI] [Coord.KillingAPI]
    (hp : 0 < p) (hr : Reference α p g b) {n : ℕ} (hn : 3 ≤ n)
    (cb : IsCd ↑(3+2*(n+6)) b)
    {f : I → VField} (ht : Twists p z f) (cf : ∀ i, IsCd ↑(1+(n+6)) (f i)) :
    ∃ u, Twists p z u ∧ (∀ i, IsCd n (u i)) ∧ ∀ i, dz g 0 b (u i) = f i := by
  have h : Ready n p g 0 b := by
    refine ready hn (setup_exact hp hr) (fun i => ?_) (hr.loop_b.echo.cd_mem hp cb)
      (fun A hA hs => ?_)
    · rw [map_zero, hr.loop_g.scroll_mul, hr.loop_b.scroll_mul]
      exact match_zero hr.adapted
    · have cont : ContinuousOn (B b) A :=
        Block.bMap.continuous.comp_continuousOn
          (fun _ hx => (cb.continuousAt (hs hx)).continuousWithinAt)
      refine ⟨_, hA.image_of_continuousOn cont,
        forall_mem_image.mpr (fun _ hx => (hr.pos (hs hx)).2), fun i => ?_⟩
      rw [lowerB, hr.loop_b.scroll_mul]
      exact mapsTo_image ..
  choose u cu eu using fun i => h.solve (ht.cd_mem hp cf i)
  refine ⟨u, h.setup.twists hr.loop_g (map_zero _) hr.loop_b (fun i => reduce (cu i) hn)
    (by simp_rw [eu]; exact ht), fun i => cd (cu i), eu⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ
