module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Decal.Cover
public import OAI.NumberTheory.Langlands.BlochKato.SR.Fasten
import OAI.NumberTheory.Langlands.BlochKato.SR.Positive
import OAI.NumberTheory.Langlands.BlochKato.Tone.Copies

/-!
# Readings that remain visible after removing a meter
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

variable {Y Z W : Lab finiteKit}

namespace Tack

/-- Readable on the residue side. -/
def Visible (j : Tack Y Z W) (t : Tone W) :=
  ∃ u : Tone Y, u.Good ∧ j.carry u = t

lemma visible_zero (j : Tack Y Z W) : j.Visible 0 :=
  ⟨0,Tone.good_zero,j.carry_zero⟩

open scoped Classical

/-- Double spectator extension. -/
lemma carry_double (j : Tack Y Z W) {A : Lab finiteKit} (t : Tone A) :
    (j.tack A).carry (t.product 0) = t.product 0 := by
  funext x y
  let x₁ := j.l x.2
  let y₁ := j.l y.2
  let x₂ := j.r x.2
  let y₂ := j.r y.2
  change ((t.product 0).product 0) ((x.1,x₁),x₂) ((y.1,y₁),y₂) = _
  have eq : x.2 = y.2 ↔ x₁ = y₁ ∧ x₂ = y₂ :=
    j.gate.injective.eq_iff.symm.trans Prod.ext_iff
  by_cases h₀ : x.1 = y.1
  · simp [Tone.product,h₀]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;>
    simp [Tone.product,h₀,h₁,h₂,eq] <;>
    exact fun e => by have u := congrArg Prod.fst e; exact (h₀ u).elim

end Tack

theorem Decal.of_visible {j : Tack Y Z W} {O : Outline T} {i : T.I} (e : Decal O i W)
    (h : O.OK)
    (ha : ∀ b k l, j.Visible (e.axis b k l))
    (hg : ∀ a l, j.Visible (e.leg a l)) :
    ∃ d : Decal O i Y, d.OK ∧ d.cover j = e := by
  choose a ga ea using ha
  choose r gr er using hg
  refine ⟨⟨a,r⟩, ⟨h,ga,gr⟩, ?_⟩
  exact congrArg₂ Decal.mk (funext fun b => funext fun k => funext (ea b k))
    (funext fun a => funext (er a))

namespace Render.Pick

variable {r : Render a} {d : r.Tag} (p : r.Pick d) {i : T.I}

lemma visible_spread {t : T.Label i → Tone (T.reg i a).lab} {l} (h : (t l).Good) :
    (p.skip i).Visible (r.spread i t l) :=
  ⟨_,h.product Tone.good_zero,Tack.carry_double ..⟩

lemma visible_tint {d'} (ne : d' ≠ d) {t : T.Label i → Tone (T.plus i a).lab} {l}
    (h : (t l).Good) (hn : 0 ≤ t l) :
    (p.skip i).Visible (r.tint i d' t l) := by
  obtain ⟨π,s,w⟩ := p.survive i ne
  have g := (pull_measure (T.E i).X π s h hn).1
  refine ⟨_,g,?_⟩
  rw [Tack.carry_proj _ g (fun x y => hn (π x) (π y)),tint,funext w]
  rfl

lemma hasRig (i) : ∃ q, (r.plan i).rig = (p.skip i).patchRig q := by
  refine ⟨(r.E i).remote.tens (A' := p.rest i) (T.house i r.o a) 0, ?_⟩
  funext b v
  let j := T.clip i p.j
  change T.house i r.o a b v ⊗ₑ 0 =
    (j.tack _).merge (T.house i r.o a b v ⊗ₑ 0) 0
  have w := (j.tack_assoc _).merge (T.house i r.o a b v) 0 0
  simpa using! w.symm

end Render.Pick
end OAI.NumberTheory.Langlands.BlochKato.SR
