module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.AddLat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpRapid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Bootstrap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.EvalRank

/-!
# Sharp rank for evaluated prices
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory
open P3.Vol Log Depth Depth.RankCat

namespace P5

lemma SharpRank.pull {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [RankCat D] [Price D] [SharpRank D]
    (F : C ⥤ D) [F.Additive] [F.Faithful] :
    letI := RankCat.pull F; letI := Price.pull F
    SharpRank C :=
  letI := RankCat.pull F; letI := Price.pull F
  ⟨fun f => SharpRank.shrink (F.map f)⟩

variable {P : Probe} [P.Saturated] (W : Lat P)

instance : SharpRank (Lat P) where
  shrink {X _} f := Ban.canShrink X.finite f.arch

instance : SharpRank (Raw W.Λ) := .pull W.eval

instance : SharpRank (Raw W.A) := .pull W.evalA

open Filter

/-- Rank-approximation criterion specialized to integral raw matrices. -/
theorem Affordable.bootstrapA {I : Type*} {X Y : I → Raw W.A}
    {u : I → ℝ} {r : Rate} {f : ∀ i, X i ⟶ Y i}
    (approx :
      ∃ g : ∀ z : I × ℝ, X z.1 ⟶ Y z.1,
        Affordable r (boostedScale u) g ∧
        ∀ᶠ z in large (boostedScale u),
          rk (f z.1 - g z) ≤ Real.exp (-8 * pace (boostedScale u z))) :
    Affordable r u f := by
  obtain ⟨g,h,a⟩ := approx
  refine Affordable.bootstrap (f:=fun i => (W.evalA.map (f i)).arch)
    (fun i x => ⟨_, Ban.costRank (W.evalA.obj _).finite x⟩)
    ⟨fun z => (W.evalA.map (g z)).arch, h, a.mono (fun z e => ?_)⟩
  rw [← Lat.sub_arch, ← W.evalA.map_sub]
  refine (Ban.costRank (W.evalA.obj _).finite _).toCostShrink.mono ?_
  change rk (g z - f z.1) ≤ _
  rwa [← neg_sub, rk_neg]

end P5
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
