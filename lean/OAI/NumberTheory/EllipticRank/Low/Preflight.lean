module
public import OAI.NumberTheory.EllipticRank.Low.Auto

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

section
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X : C.Obj} {x : D.Obj}
variable {t : Tune G L}

@[relay] theorem sends_on (a : Portal t X x) {P : RadialView X} {p : RadialView x} {l r}
    (h : ∀ b, a.Maps a (P b) (p b)) (k : Legal p) :
    Sends t (P.On l r) (p.On l r) :=
  fun e => ⟨k,
    fun i j => ((h i).comp (h j)).eq (h _) (e.comp i j),
    (h l).eq (a.zero a) e.left, (h r).eq a.id e.right⟩

open Classical in
@[relay] theorem span_cond (A : Prop) [Decidable A]
    {u v : G.R} {c d : L.R} (h : t.Span u c) (k : t.Span v d) :
    t.Span (if A then u else v) (if A then c else d) := by
  split <;> assumption

end

/-- Clauses to transfer separately, not by portal inference. -/
structure Crew (z : Plates true) : Prop where
  fly_mask_le {s p m} :
    z.Live s → z.Has p → z.Valid m → ∀ U f, (z.fly s p m m (z.mask f)).image U ≤ U
  Y_off {s} : ¬ z.Live s → ∀ p m, z.Y s p m = z.Vy s.mu p
  ht_v (x : ℝˢ) : z.height (z.v x) = 0
  vx_desc {x y A} : z.Pass x y A →
    ∃ h : Descends (z.V x) (z.V y) (z.track A), z.vx x y A = h.hom
  vy₂_desc {p x y A} : z.Has p → z.Pass x y A →
    ∃ h : Descends (z.V₂ x p) (z.V₂ y p) (z.track A), z.vy₂ p x y A = h.hom

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

attribute [relay] red_pair

theorem flies {s p m n A} :
    z.Flies s p m n A ↔ o.out.Flies s p m n A := by
  let pred (P : z.Passports) : Prop := ★(P s p m n A)
  change pred z.permit ↔ pred o.out.permit
  rw [F.permit]

@[relay] theorem sends_flies {s p m n A} :
    Sends F.tune (z.Flies s p m n A) (o.out.Flies s p m n A) := F.flies.mp

set_option linter.unusedSectionVars false

theorem pass {x y A} (h : o.out.Pass x y A) : z.Pass x y A :=
  ⟨h.left,h.right,h.ok,h.covers⟩

theorem mod {x} (h : o.out.G.Mod x) : z.G.Mod x := by
  change ρ.L.Mod x at h
  trop [ρ.le]

end Render
