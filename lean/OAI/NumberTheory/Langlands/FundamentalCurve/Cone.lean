module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diagram
import OAI.NumberTheory.Langlands.FundamentalCurve.SmallLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Dense

/-!
# Constructing the cone

Assume directedness. Given a central section, take the limit of the
compact factors and twist projections by the central section. To stay
small despite our large diagram, we use the common observations from
prime displacements (ratios, for density). Corrected by the section,
these already give observations on compact factors, compatible along a
filter, so `exists_small_limit` applies.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections LevelObject Function TimeGroup Filter Topology

variable {R : Arith} {P : PrimePlaces R}

local notation "Line" => Multiplicative ℝ

namespace CentralSection

variable (s : CentralSection P)

private def adjust (i : LevelObject P) (z : i.Z) : i.G :=
  (z / s.app i z.1).2

private theorem adjust_continuous (i) : Continuous (s.adjust i) :=
  (continuous_id.div' ((map_continuous _).comp continuous_fst)).snd

private theorem adjust_right (i : LevelObject P) (g : i.G) :
    s.adjust i (1, g) = g := by simp [adjust]

private theorem adjust_arrow {i j : LevelObject P} (h : i ≤ j) (z : j.Z) :
    compactPart (arrow h) (s.adjust j z) = s.adjust i (arrow h z) := by
  have e : z / s.app j z.1 = (1, s.adjust j z) :=
    Prod.ext (by simp [s.time]) rfl
  have hm := congrArg (arrow h) e
  rw [map_div, s.compat h, (time_arrow h).compact] at hm
  unfold adjust
  rw [(time_arrow h).fst]
  have hr := congrArg Prod.snd hm.symm
  exact hr

private abbrev Obs (P : PrimePlaces R) :=
  (Σ p, P.Eval p) × (Σ p, P.Eval p)

private def obsFilter (P : PrimePlaces R) : Filter (Obs P) :=
  (cosparse.comap fun a => a.1.1) ⊓ (cosparse.comap fun a => a.2.1)

private def obs (i : LevelObject P) (a : Obs P) : i.G :=
  s.adjust i (i.m.alpha a.1.1 a.1.2 / i.m.alpha a.2.1 a.2.2)

private theorem obs_compat (i j) (h : i ≤ j) :
    compactPart (arrow h) ∘ s.obs j =ᶠ[obsFilter P] s.obs i := by
  have hc := (transition_arrow h).event
  exact mem_inf_iff_superset.mpr ⟨_, ⟨_, hc, subset_rfl⟩, _, ⟨_, hc, subset_rfl⟩, by
    rintro a ⟨h₁, h₂⟩
    rw [Set.mem_preimage] at h₁ h₂
    show compactPart (arrow h) (s.obs j a) = _
    rw [obs, adjust_arrow, map_div, h₁ a.1.2, h₂ a.2.2]
    rfl⟩

private theorem obs_neBot (i : LevelObject P) (x : i.G) :
    (obsFilter P ⊓ comap (s.obs i) (𝓝 x)).NeBot := by
  apply forall_mem_nonempty_iff_neBot.mp
  intro s₁ hs₁
  obtain ⟨u, hu, v, ⟨v', hv', hv⟩, hsub⟩ := mem_inf_iff_superset.mp hs₁
  obtain ⟨l, ⟨l', hl', hl⟩, r, ⟨r', hr', hr⟩, hsub'⟩ := mem_inf_iff_superset.mp hu
  have hnh : s.adjust i ⁻¹' v' ∈ 𝓝 (1, x) :=
    (s.adjust_continuous i).continuousAt.preimage_mem_nhds (by rwa [s.adjust_right])

  obtain ⟨_, hx, p, hp, e, q, hq, d, rfl⟩ := mem_closure_iff_nhds.mp
      (i.level.dense (inter_mem hl' hr') _) _ hnh
  exact ⟨(⟨p, e⟩, ⟨q, d⟩), hsub ⟨hsub' ⟨hl hp.1, hr hq.2⟩, hv hx⟩⟩

private def twist {K : Type} [Group K] [TopologicalSpace K]
    (i : LevelObject P) (f : K →ₜ* i.G) : TimeGroup K →ₜ* i.Z where
  toFun z := s.app i z.1 * (1, f z.2)
  map_one' := by simp
  map_mul' z w := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul,
      show ((1 : Line), f z.2 * f w.2) = (1, f z.2) * (1, f w.2) from Prod.ext (one_mul _).symm rfl]
    exact (s.central i w.1 _).mul_mul_mul_comm _ _
  continuous_toFun := ((map_continuous _).comp continuous_fst).mul
    (continuous_const.prodMk ((map_continuous f).comp continuous_snd))

include s

/-- Small cone existence from a central section. -/
public theorem exists_cone_app
    [IsDirectedOrder (LevelObject P)] [ne : Nonempty (LevelObject P)] :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K),
      IsTopologicalGroup K ∧ CompactSpace K ∧ T2Space K ∧
      ∃ C : MotionCone P K, ∀ i t, C.proj i (t, 1) = s.app i t := by
  have : Nonempty (Obs P) := by
    let i := ne.some
    have := s.obs_neBot i 1
    exact nonempty_of_neBot (obsFilter P ⊓ comap (s.obs i) (𝓝 1))
  obtain ⟨K, g, t, topo, cmp, t2, π, hsurj, hcompat, hext⟩ :=
    exists_small_limit (G := LevelObject.G)
      (fun {_ _} h => compactPart (arrow h)) (obsFilter P) s.obs
      s.obs_neBot s.obs_compat
  let pr i := s.twist i (π i)
  have epr i z : pr i z = s.app i z.1 * (1, π i z.2) := rfl
  have ht i : TimePreserving (pr i) :=
    ⟨fun z => by rw [epr, Prod.fst_mul, s.time]; exact mul_one _⟩
  have hp i : compactPart (pr i) = π i :=
    DFunLike.ext _ _ fun x => show (pr i (1, x)).2 = _ by simp [epr]
  refine ⟨K, g, t, topo, cmp, t2, ⟨pr, ht, ?_, ?_, ?_⟩, fun i t =>
    show pr i (t, 1) = _ by simp [epr]⟩
  · intro i
    apply (ht i).surjective
    rw [hp]
    exact hsurj i
  · intro i j hij
    apply DFunLike.ext
    intro z
    change arrow hij (pr j z) = _
    rw [epr j, epr i, map_mul, s.compat hij, (time_arrow hij).compact, hcompat]
  · intro z w h
    have h₁ : z.1 = w.1 := by
      let i := ne.some
      rw [← (ht i).fst z, ← (ht i).fst w, h]
    refine Prod.ext h₁ (hext _ _ (fun i => ?_))
    specialize h i
    rw [epr, epr, h₁, mul_right_inj] at h
    exact (Prod.mk.inj h).2

end CentralSection
end OAI.NumberTheory.Langlands.FundamentalCurve
