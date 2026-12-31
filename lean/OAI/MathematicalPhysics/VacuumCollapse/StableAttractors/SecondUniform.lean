module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Compactness and uniformity shortcuts

* Ordinary safety and limits.
* Unit-cost symbol estimates and global derivative bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Filter Set Topology

variable {α : Type*} {x : ℋ α} {s : Set α} {G : Gauge}

theorem Cv.safe [TopologicalSpace α] [LocallyCompactSpace α] {a : α} (h : Cv x a)
    (hs : s ∈ 𝓝 a) : G.Safe s x := by
  obtain ⟨K, hk, ha, hsub⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hs)
  exact (Gauge.Safe.of_compact hk (h.ev (mem_interior_iff_mem_nhds.mp ha))).mono
    (hsub.trans interior_subset)

namespace Gauge

theorem Safe.exists_cv [TopologicalSpace α] (h : ordinary.Safe s x) : ∃ a ∈ s, Cv x a := by
  obtain ⟨n, hn, K, hk, hx⟩ := h
  obtain ⟨c, hc⟩ := hn Nat.cast
  obtain ⟨i, -, hi⟩ := Ev.exists_mem_const (x := n) (Set.finite_Iic ⌈c⌉₊) (hc.mono fun b => by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (by simpa using b : _ ≤ c).trans (Nat.le_ceil c))
  obtain ⟨a, ha, lim⟩ := exists_cv_mem (x := x) (hk i).1 (by evt [hi, hx]; rwa [← hi])
  exact ⟨a, (hk i).2 ha, lim⟩

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {k : ℕ} {r : ℋ ℝ}

theorem Sym.of_cb (hf : Ev (CBd k f r)) (y : ℋ E) : G.Sym k f y 1 r := by
  refine .of_one_cost (fun n hn => ?_) (fun w hw _ => ?_)
  · evt [hf]
    exact (hf.reg.of_le (by exact_mod_cast hn)).contDiffAt
  exact Dom.of_le (hf.mono fun h =>
    (h.bound w (by exact_mod_cast hw) y).trans (le_abs_self _))

/-- Uniform bounds on an internal domain at unit cost. -/
theorem uniform_one [Finite ι] {D : ℋ (Set E)}
    (hf : ∀ y : ℋ E, Ev (y ∈ D) → G.Sym k f y 1 r) :
    ∃ M : ℋ ℝ, G.Dom M r ∧ Ev (∀ y ∈ D, CAt k f y ∧
      ∀ w : List ι, w.length ≤ k → ‖pds w f y‖ ≤ M) := by
  let ok : ℋ (ℝ → Prop) := fun c => ∀ y ∈ D, CAt k f y ∧
    ∀ w : List ι, w.length ≤ k → ‖pds w f y‖ ≤ |c| * |r|
  have bound (c : ℋ ℝ) (hc : ¬ G.Dom c 1) : Ev (ok c) :=
    Ev.forall_imp.mpr fun y hy => Ev.and ((hf y hy).uc k le_rfl)
      (Ev.forall_words fun w hw => ((hf y hy).bound_one w (by exact_mod_cast hw)).factor_big hc)
  obtain ⟨c, hc, hp⟩ := Dom.underspill (p := ok) fun c h _ => bound c h
  refine ⟨_, ?_, hp.mono (·.2)⟩
  simpa only [one_mul] using hc.abs_left.mul_real (Dom.refl (G := G) (a := r)).abs_left

theorem cb_of_sym [Finite ι] (hf : ∀ y : ℋ E, G.Sym k f y 1 r) :
    ∃ M : ℋ ℝ, G.Dom M r ∧ Ev (CBd k f M) := by
  obtain ⟨M, hM, hb⟩ := uniform_one (D := univ) fun y _ => hf y
  refine ⟨M, hM, ?_⟩
  evt [hb]
  exact ⟨contDiff_iff_contDiffAt.mpr (fun y => (hb y trivial).1),
    fun w hw y => (hb y trivial).2 w hw⟩

end Gauge

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
