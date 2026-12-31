module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Hue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Pooled
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Unary envelopes at one leg of a chart
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context
variable {G : Ground} {k : Type} [Field k] {g : Game G k}
variable {A : Arena G} {σ : Scores A g.R}
variable {c : Context G.Z}

@[expose] public section

/-- Displayed unary unit with upper and lower bounds. -/
def Cadence (g : Game G k) (σ : Scores A g.R)
    (i : Fin c.n) (x : g.Chart c) (p q : G.Pt → ℝ) : Prop :=
  ∃ u : g.Rˣ, σ.Sounds u p q ∧ ∀ t, g.read t x = σ.tr (t i) u

end

variable [σ.Play g.model]
variable {i : Fin c.n} {x y : g.Chart c} {p q r t : G.Pt → ℝ}

omit [σ.Play g.model] in
lemma pres_hue {f : g.R → g.R} (hf : σ.Pres σ 1 f) {a m}
    (h : σ.Hue a m) : σ.Hue (f a) m where
  rat := hf.rat_iff.mpr h.rat
  depth v := (h.depth v).trans (hf.depth _ h.rat).ge
  wand v w := (h.wand v w).trans (hf.depth _ h.rat).ge

variable (o : g.OperatorRules σ)
include o

public lemma cadence {a : g.Chart (free G.Z 1)} {u : g.Rˣ}
    (e : g.read 1 a = u) (s : σ.Sounds u p q)
    (v : g.Plan (coord c i).toOne) :
    g.Cadence σ i (g.map v a) p q := by
  let z := (g.subst _).wireMove v
  have d := σ.pres_move z
  refine ⟨Units.map (g.model.move z).toMonoidHom u, ⟨pres_hue d s.1, ?_⟩, ?_⟩
  · rw [← map_inv]; exact pres_hue d s.2
  · intro t
    rw [g.read_map]
    have f : (coord c i).toOne.act t = fun _ => 1 * t i := rfl
    erw [f,(o.read a).equivariant 1 (t i), e]
    exact (d.tr _ s.1.rat).symm

public lemma Cadence.dvd (h : g.Cadence σ i x p q) (l : g.Cadence σ i y r t)
    (e : q ≤ r) : x ∣ y := by
  obtain ⟨u,a,eu⟩ := h
  obtain ⟨v,b,ev⟩ := l
  let z := (u⁻¹).val * v.val
  have cost (j) := σ.mul.depth j a.2.rat b.1.rat
  have rat := σ.mul.rat a.2.rat b.1.rat
  have hue : σ.Hue z 0 := by
    refine ⟨rat, fun j => ?_, fun j w => ?_⟩
    · refine le_trans ?_ ((add_le_add (a.2.depth j) (b.1.depth j)).trans (cost _))
      rw [← EReal.coe_add,EReal.coe_le_coe_iff,Pi.neg_apply,Pi.zero_apply,
        add_comm, ← sub_eq_add_neg, sub_nonneg]
      exact e _
    · exact (add_nonneg (a.2.wand _ w) (b.1.wand _ w)).trans (cost _)
  obtain ⟨_,mz⟩ := g.model.cover z
  have h : (g.stage c).Pooled (fun t => σ.tr (t i) z) := by
    exact ⟨_,by simpa using o.unary (coord c i) mz (hue.strict le_rfl)⟩
  have e : ∀ t, Pays (g.read t x) (g.read t y) (σ.tr (t i) z) := by
    intro t
    rw [eu, ev]
    constructor
    · rw [← σ.mul.tr _ a.1.rat rat]; simp
    · right
      exact ⟨⟨_,σ.tr (t i) (u⁻¹).val,
        by rw [← σ.mul.tr _ a.1.rat a.2.rat]; simp,
        by rw [← σ.mul.tr _ a.2.rat a.1.rat]; simp⟩,rfl⟩
  obtain ⟨_,d,_⟩ := h.divide e
  exact ⟨_,d.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
