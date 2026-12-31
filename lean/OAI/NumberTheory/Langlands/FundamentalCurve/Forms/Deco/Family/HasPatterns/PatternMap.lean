module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Patterns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global

/-! # Naturality of tensor patterns -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

open Analysis.Langlands

open CategoryTheory Sites HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k] {D E : Display k}
variable {V W : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

theorem HasPatterns.transport {F : Family D} {F' : Family E}
    {h : V →ₗ[ℝ] Γₘ F.O} {h' : W →ₗ[ℝ] Γₘ F'.O}
    (p : F.HasPatterns h) (p' : F'.HasPatterns h')
    {A : DisplayMap E D} (a : F.Mapping F' A)
    (g : V →L[ℝ] W) (hg : ∀ v, a.gpull (h v) = h' (g v)) (t) :
    (decMor _ a).sections (F.pattern h t) = F'.pattern h' (PSquare.map g t) :=
  Γₘ.ext fun Y => p.natural p' g (a Y) (fun v => congrArg (fun x => x.app Y) (hg v)) t

namespace HasPatterns

variable {F : Family D} {h : W →ₗ[ℝ] Γₘ F.O} (p : F.HasPatterns h) (g : V →L[ℝ] W)
include p

theorem pre_reads :
    PSquare.Reads (F.paper (h.comp g.toLinearMap))
      ((F.pattern h).comp (PSquare.map g).toLinearMap) := by
  intro t a ha
  change F.pattern h (PSquare.map g t) = _
  rw [p.reads (ha.map g)]
  refine Γₘ.ext fun X => congrArg (F.dec X).tsq (funext fun i => ?_)
  change Square.map (F.atO h X) (Square.map g.toLinearMap (a i)) =
    Square.map ((F.atO h X).comp g.toLinearMap) _
  rw [Square.map_comp]
  rfl

theorem pre : F.HasPatterns (h.comp g.toLinearMap) := ⟨_, p.pre_reads g⟩

theorem pattern_pre (t) :
    F.pattern (h.comp g.toLinearMap) t = F.pattern h (PSquare.map g t) :=
  LinearMap.congr_fun ((p.pre g).reads.unique (p.pre_reads g)) t

end HasPatterns
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
