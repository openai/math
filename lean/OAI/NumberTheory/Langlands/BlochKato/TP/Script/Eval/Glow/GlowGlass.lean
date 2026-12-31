module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.StageSea
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowSlot
import OAI.NumberTheory.Langlands.ED.Family

/-!
# Framing at each slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script
open scoped Ac

attribute [local instance] scriptScalar stageSea

variable [Division] {B : Base} [B.Valid] {T : Tower B}
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

def slideShow (f : Profile q.G) : Diagram d B.R.G where
  obj W := B.R.gen (g.film f W)
  map a := B.R.gen.map ((g.film f).map a)

variable [ParadeAPI] {f : Profile q.G}

lemma mass (hf : g.OK f) (W) : len B.R.G (g.slideShow f W) = f.mass :=
  g.trip.facts.rank _ hf _

variable [PencilExtension.{0}]

set_option backward.isDefEq.respectTransparency.types false in
lemma glass (hf : g.OK f) : Glass (g.slideShow f) where
  add a b := by simp [slideShow,(g.pencil hf).add trivial trivial]; rfl
  seq a b := by simp [slideShow,(g.pencil hf).comp trivial trivial trivial]
  id W := by simp [slideShow,(g.pencil hf).id W trivial]
  joint W v x hs ht := by
    apply ((g.pencil hf).sq_short g.trip.scalar.effective Upper.univ (gen_short _) (Set.mem_univ W)
      v).monic.eq_zero.mp
    simp only [slideShow] at hs ht
    simp [hs,ht]
    rfl
  scalar a := by
    simp only [slideShow,(g.pencil hf).scalar _ trivial]
    exact generic_smul _ _
  length W := by rw [g.mass hf,g.mass hf]

open ED.Torsion
variable [HaveManyScalars]

/-- A framed reading at one slot, delivered onto one fixed space D
as the room is slid along effective twists. -/
structure Port (D : B.R.G) where
  slot : Profile q.G
  ok : g.OK slot
  still : Still d D
  focus (W) : IsoA (g.slideShow slot W) D
  law {W V} (a : Division.Arrow W V) :
    (g.slideShow slot).map a ≫ₐ (focus V).hom =
      (focus W).hom ≫ₐ still.op (still.point.eval a)

variable [T.Valid]

def Port.read {g : Glow q χ w} {D : B.R.G} (p : g.Port D) (i : g.Step) :
    Mor (g.deck i).space D :=
  g.eval i p.slot ≫ₐ (p.focus i.val).hom

lemma port [Division.Laws] (hf : g.OK f) {D : B.R.G}
    (e : IsoA (g.screen g.root f) D) :
    ∃ p : g.Port D, p.slot = f ∧ p.read g.root = g.eval g.root f ≫ₐ e.hom := by
  obtain ⟨x,φ,hφ,law⟩ := (g.glass hf).frame e
  subst e
  exact ⟨⟨f,hf,x,φ,law⟩,rfl,rfl⟩

namespace Port
variable {g} {D : B.R.G} (p : g.Port D)

set_option backward.isDefEq.respectTransparency.types false in
omit [ParadeAPI] [PencilExtension.{0}] in
lemma go_read [TorsionData] [TorsionLaws] (i j : g.Step) (s : Fun d) :
    g.ray.go i j s ≫ₐ p.read j =
      p.read i ≫ₐ p.still.op (p.still.point.eval (emit i.val j.val s)) := by
  rw [read,read,← Mor.seq_assoc,g.eval_go p.ok,Mor.seq_assoc,Mor.seq_assoc]
  exact congrArg (g.eval i p.slot ≫ₐ ·) (p.law _)

omit [ParadeAPI] [PencilExtension.{0}] in
lemma ker_read [SetupPricesAPI] [PennantAPI] (i : g.Step) :
    (p.read i).ker = g.ker i p.slot := by
  ext x
  erw [← g.eval_ker p.ok, Mor.mem_ker, Mor.mem_ker, read, Mor.seq_apply]
  exact (p.focus _).hom_monic.eq_zero

omit [T.Valid] [PencilExtension.{0}] in
lemma len_eq : len B.R.G D = p.slot.mass :=
  ((len B.R.G).iso (p.focus 0)).symm.trans (g.mass p.ok _)

end Port
end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
