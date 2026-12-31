module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules.GameEyes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.DiffuseMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # A diffuse parameter independent of a word -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Shadow Cardinal

variable {G : Ground} {k : Type} [Field k] {A : Arena G} {c : Context G.Z}

/-- Diffuse clear singleton parameter, constant in poses. -/
structure Spark (g : Game G k) (s : Scores A g.R)
    (j : g.pool.I) (x : g.Chart c) : Prop where
  word : x ∈ (g.stage c).word {j}
  const (p q) : g.read p x = g.read q x
  clear (p) : s.Clear (g.read p x)
  diffuse (p) : g.model.Diffuse {j} (g.read p x)

variable {g : Game G k} {s : Scores A g.R} [s.Play g.model]
variable (h : g.OperatorRules s)

include h in
lemma OperatorRules.spark (c : Context G.Z) [NeZero c.n] (hd : g.model.HasDiffuse s)
    (I : Set g.pool.I) (hI : #I < g.pool.κ) :
    ∃ j ∉ I, ∃ x : g.Chart c, g.Spark s j x := by
  obtain ⟨j,x,dx,cx⟩ := hd
  have hb : (fun _ => x) ∈ (g.stage c).bg {j} := by
    simpa only [s.tr_clear _ cx] using h.unary (c.coord 0) dx.mem cx.strict
  obtain ⟨p,hp,ho⟩ := Stage.fresh_observable hb I hI
  refine ⟨_, hp, ?_⟩
  refine ⟨ho.chart, ho.chart_mem, fun _ _ => rfl, fun _ => (s.pres_move p).clear cx,
    fun _ => ?_⟩
  have := Pairing.diffuse_move dx p
  rw [Finset.map_singleton] at this
  exact this

lemma Spark.diffuse_eye {j} {x : g.Chart c} (hx : g.Spark s j x) (p y) :
    g.model.Diffuse {j} (h.eye p y x) := by
  rw [h.eye_clear x p (hx.clear p)]
  exact hx.diffuse p

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
