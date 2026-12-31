module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectanglesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! # From the projection estimate to stencils -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections Filter
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {R : Arith} [R.Ambient] {Λ : Cardinal}
variable {P : PrimePlaces R} {s : Sample P G} {m : ℝ} {k : KernelSource R G}

theorem kernel_stencil [KernelAPI] [RectanglesAPI]
    (ec : R.EC Λ) (hk : k.Good s m)
    {X : R.N} {p : Sb (R.nGen X)} (hx : s.Core (R.ofN X) p)
    (proj : ∀ δ : ℝ, 0 < δ → ∀ᶠ w in atTop, ∀ᶠ f in Profile.thin G,
      dist (k.sections s w (R.ofN X) p ⊔ (tLeft (R.nGen X)).sub (k.ker w f))
        (p.boxPlus (k.ker w f)) ≤ k.mult * f.mass * δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : R.N) (L : Sb (R.nGen Y)), s.Core (R.ofN Y) L ∧
      ∃ (ι : Type) (_ : Fintype ι) (a : ι → Sb X) (b : ι → Sb Y),
        Stencil p L (fun i => R.nGen.sub (a i)) (fun i => R.nGen.sub (b i)) ε := by
  obtain ⟨w, hw, hf⟩ := ((eventually_gt_atTop 0).and (proj _ (half_pos hε))).exists
  obtain ⟨u,t,n,-,-,hn,hle,hproj⟩ := Profile.Cell.exists_repeat_layer hf hw zero_le_one
  let f := u.layer t
  let r := k.mult * f.mass
  let Y := (hk.source.neutral hw.le).inN
  let L : Sb (R.nGen Y) := k.ker w f
  have hr : 0 < r := by
    refine mul_pos hk.source.mult_pos ?_
    by_contra! hz
    exact not_le_of_gt one_pos (hn ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hz)
  have size : len R.G (R.nGen Y) - rk L = r := by
    change (k.T w).rank - rk (k.ker w f) = k.mult * f.mass
    rw [hk.source.rank hw.le, hk.rk_ker hw.le, max_eq_left (sub_nonneg.mpr hle)]
    ring

  obtain ⟨ι,fin,a',b',ha,hb,close⟩ :=
    RectanglesAPI.approx ec hk hw.le hx (mul_pos hr (half_pos hε))
  choose a ha using fun i => (R.exists_sub_nGen_iff X (a' i)).mpr (ha i)
  choose b hb using fun i => (R.exists_sub_nGen_iff Y (b' i)).mpr (hb i)
  refine ⟨Y, L, hk.sectionLaws.core_ker hw.le f, ι, fin, a, b, ?_⟩
  rw [funext ha, funext hb]

  let c := (tLeft (R.nGen X)).sub L
  let z := k.sections s w (R.ofN X) p
  have near : dist z (maskCut a' b') < r * (ε / 2) := by
    simpa only [dist_eq_rdist, maskCut, Finset.inf_eq_iInf, Finset.mem_univ,
      iInf_true] using close
  have d : dist (z ⊔ c) (maskCut a' b' ⊔ c) < r * (ε / 2) := by
    apply lt_of_le_of_lt _ near
    have h := dist_sup_add_dist_inf z c (maskCut a' b') c
    rw [dist_self, add_zero] at h
    exact (le_add_of_nonneg_right dist_nonneg).trans h
  have d' : dist (p.boxPlus L) (z ⊔ c) ≤ r * (ε / 2) :=
    (dist_comm _ _).trans_le hproj
  rw [Stencil, size]
  exact (dist_triangle _ (z ⊔ c) _).trans_lt
    ((add_lt_add_of_le_of_lt d' d).trans_le (le_of_eq (by ring)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
