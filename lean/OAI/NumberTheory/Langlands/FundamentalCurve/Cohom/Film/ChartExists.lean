module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Approach
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotGap
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Chart realization by PP extension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)
    (d : Anchor) (r : Page) (w : ℝ)

theorem chart_exists [R.Coherent] [k.Ready] [HasDenseExtensions.{0}] :
    Nonempty (k.Chart d r w) := by
  let s := k.reel d r w
  let G := ((SeqA.const H).seq (tLeft s)).seq (Q H)
  let x (X : H) : Shot (G X) := plain (k.spool d r w X)
  have map {X Y} (f : Mor X Y) :
      (x X).Pose (x Y) (G.map f) (fun n => k.obj (r.slot w n) ◁ₐ f) :=
    ⟨s ◁ₐ (SeqA.const H).map f, fun _ => rfl, (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩
  have hv (X) (S : Sb (i X)) : ∃ U, (x X).Veil U (fun n => k.mask (r.slot w n) S) :=
    veil_exists (fun n => k.roll_push d r w n S)
  choose cut veil using @hv
  have test {X : H} {U} {S}
      (a : ∀ {u} (y : Guard u), Sb (k.obj y ⊗ₒ X))
      (ha : k.Hit S (fun u => a (.yes u.2)))
      (h : (x X).Veil U (fun n => a (r.slot w n))) :
      cut X S = U :=
    (k.approach a ha (x X).iso h (veil X S)).symm
  have lifting : ∃ p : i.pp.Hom G.pp, ∀ X (S : Sb (i X)), p S = cut X S := by
    refine ⟨⟨fun {X} => cut X, ?_,?_,?_,?_,?_,?_⟩, fun _ _ => rfl⟩
    · intro X
      refine test (S := ⊤) (fun _ => ⊤) ?_ (x X).top
      simpa only [k.top] using k.hit (⊤ : Sb (i X))
    · intro X
      refine test (S := ⊥) (fun _ => ⊥) ?_ (x X).bot
      simpa only [k.bot] using k.hit (⊥ : Sb (i X))
    · intro X S T
      exact test (fun y => k.mask y S ⊔ k.mask y T)
        ((k.hit S).lattice (k.hit T)).1 ((veil _ S).sup (veil _ T))
    · intro X S T
      exact test (fun y => k.mask y S ⊓ k.mask y T)
        ((k.hit S).lattice (k.hit T)).2 ((veil _ S).inf (veil _ T))
    · intro X Y f S
      exact test (fun y => (k.obj y ◁ₐ f).push (k.mask y S))
        ((k.hit S).push f) ((veil _ S).push (map f))
    · intro X Y f T
      exact test (fun y => (k.obj y ◁ₐ f).pull (k.mask y T))
        ((k.hit T).pull f) ((veil _ T).pull (map f))
  obtain ⟨p,hp⟩ := lifting
  obtain ⟨F,ex,τ,h⟩ := k.dense.exists_extension p
  let C : k.Plate d r w := ⟨F,ex,fun X => (τ.app X).symm⟩
  refine ⟨C, ?_,?_⟩
  · intro X Y f
    exact ⟨s ◁ₐ (SeqA.const H).map f, fun _ => rfl, τ.symm.natural f⟩
  · intro X S
    obtain ⟨u,hu,he⟩ := veil X S
    refine ⟨u,hu,?_⟩
    replace he : (Q H).sub u = cut X S := (Mor.aid_push _).symm.trans he
    refine (congrArg (τ.app X).inv.push (he.trans ((hp X S).symm.trans (h S).symm))).trans ?_
    change (τ.app X).inv.push ((τ.app X).hom.push (F.sub S)) = F.sub S
    rw [← Mor.seq_push]
    simp

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
