module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.CollarWings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BF.BringClosure

/-!
# Literal generators and actors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings

open CategoryTheory.Langlands

open scoped Ac
open BF Jensen BLine Reel

variable {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
  [SemTensor N] [TailTensor N] [LMS.CompletionTheory.{0}]

variable {A B D : Row (FB N)}

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {b : Box K}
  {W : Wings b (FB.system N)}

lemma Actor.fixed (f : Wire A B) : W.Actor (fun _ => f) :=
  ⟨.fixed f, fun _ _ => .fixed f⟩

lemma Actor.seq {f : K → Wire A B} {g : K → Wire B D}
    (hf : W.Actor f) (hg : W.Actor g) : W.Actor (fun z => f z ≫ₐ g z) :=
  ⟨.seq hf.trunk hg.trunk, fun v hv => .seq (hf.collar v hv) (hg.collar v hv)⟩

lemma Actor.pad {f : K → Wire A B} (hf : W.Actor f) (D : Row (FB N)) :
    W.Actor (fun z => BF.pad (f z) D) where
  trunk := hf.trunk.padded D fun {_ _} i {_} hx =>
    MarkOn.act (MarkOn.mul hx (.const 0)) i
  collar v hv := (hf.collar v hv).padded D fun {_ _} i {_} hx =>
    MarkOn.act (MarkOn.mul hx (.const 0)) i

end

variable {p : ℕ} [Fact p.Prime] {b : Box (Ground p)}
  (W : Wings b (FB.system N))

/-- Includes all literal generators on each wing. -/
structure HasLiterals (d : Shelf p (BF N)) (S : StudyOf p) : Prop where
  trunk : d.literals S b.trunk ≤ W.gens
  collar : ∀ v ∈ b.bd, d.literals S (W.U v) ≤ W.collar v

variable {W} {d : Shelf p (BF N)} {S : StudyOf p} (hd : W.HasLiterals d S)
  {V : Region p} (t : b.trunk ⊆ V) (u : ∀ v ∈ b.bd, W.U v ⊆ V)

include hd t u

lemma HasLiterals.insign [GenericKit.{0}] [LengthComplete N] [Subsingleton (Eval N)]
    {c} (h : pt c ∈ b.trunk) {x} (hx : x ∈ d.literals S V A) (σ) :
    W.Insign (collarStage h) σ (fun i => A.asCell (x (param c i))) :=
  insign_generator _ (hd.trunk _ (d.literals_anti S t _ hx))
    (fun v hv => hd.collar v hv _ (d.literals_anti S (u v hv) _ hx)) σ

lemma HasLiterals.actor {X Y : Block} {a : PosReal} {F : Fountain p X Y}
    {h k f} (pr : d.Projects S V a F h k f) : W.Actor f := by
  have key {U g} (i : d.literals S V ≤ g) (j : Jensen.On (FB.system N) U g) :
      Player (pt ⁻¹' U) (fun _ => {z | MarkOn _ U g z}) f := by
    refine .plume ⟨_,fun z _ => pr.bound z⟩ fun n => ?_
    obtain ⟨A,x,hx,e,m⟩ := pr.graph n
    simp only [m]
    exact (j.markOn (i _ hx)).act e
  exact ⟨key ((d.literals_anti S t).trans hd.trunk) W.on,
    fun v hv => key ((d.literals_anti S (u v hv)).trans (hd.collar v hv)) (W.collarOn v hv)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings
