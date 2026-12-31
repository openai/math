module

public import OAI.NumberTheory.Langlands.AG.Pick
public import OAI.NumberTheory.Langlands.AG.TestBasis
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Gluing picked operations from affine tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.PickGlue

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {E : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}
variable {T U : Space k} {u : T ⟶ X} {v : U ⟶ Z} {q : U ⟶ T}

/-- The upper map on the base changed picking diagram. -/
def mark (w : i ≫ p = f) (s : IsPullback v q f u) : U ⟶ pb p u :=
  pb.lift (v ≫ i) q (by rw [Category.assoc,w]; exact s.w)

lemma fac (w : i ≫ p = f) (s : IsPullback v q f u) :
    mark w s ≫ pb.snd .. = q := pb.lift_snd ..

lemma sq (w : i ≫ p = f) (s : IsPullback v q f u) :
    IsPullback v (mark w s) i (pb.fst ..) :=
  .of_bot (by rw [w, fac]; exact s) (pb.lift_fst ..).symm (pb.isPullback ..)

variable [ChowBM k] [Biv (Space k)] [Orientation k]

structure OK (w : i ≫ p = f) : Prop where
  bij : Function.Bijective (fun α : Op f => α.pick w)
  degree (α : Op f) (n : ℤ) : (α.pick w).HasDegree n → α.HasDegree n

def cond (w : i ≫ p = f) (β : Op i) : Op.Spec f :=
  fun _ _ _ _ _ s α => α.pick (fac w s) = β.base (sq w s)

variable [FlatBasic k] {w : i ≫ p = f} {β : Op i}

lemma valid (hf : BRep f) (d : OpenImm (Space.diagonal p))
    (s : IsPullback v q f u) (ok : OK (fac w s)) :
    ∃ α, (cond w β).Valid s α := by
  obtain ⟨α,e⟩ := ok.bij.2 (β.base (sq w s))
  refine ⟨α,e,?_⟩
  intro L M a b r t c j l eu ev γ h
  change γ.pick (fac w t) = _ at h
  obtain ⟨g,m,mg⟩ := map_pb (pb.isPullback p u) (pb.isPullback p a) eu
  obtain ⟨j',m',mj⟩ := map_pb (sq w s) (sq w t) mg
  have jj : j' = j := t.hom_ext (mj.trans ev.symm) (by
    rw [l.w, ← fac w t, ← Category.assoc, m'.w, Category.assoc, m.w, ← Category.assoc, fac])
  subst j'
  refine ok.bij.1 (Eq.trans ?_ e.symm)
  change (γ.base l).pick (fac w s) = _
  rw [← γ.pick_base (fac w t) (hf.base t)
      (Diag.base _ d (pb.isPullback p a)) m' l _ m.w, h,
    Op.base_base]
  simp only [mj,mg]

lemma commute (hf : BRep f) (d : OpenImm (Space.diagonal p))
    (w : i ≫ p = f) (α : Op f) (s : IsPullback v q f u) :
    (α.pick w).base (sq w s) = (α.base s).pick (fac w s) :=
  α.pick_base w hf d _ s _ (pb.isPullback ..).w

theorem of_basis [GradeLaw (Space k)] {P : Space k → Prop}
    (hf : BRep f) (d : OpenImm (Space.diagonal p))
    (h : TestBasis P)
    (test : ∀ {T U} {u : T ⟶ X} {v : U ⟶ Z} {q : U ⟶ T}
      (s : IsPullback v q f u), P T → OK (fac w s)) :
    OK w where
  degree α n e := Op.of_cofinal_degree hf (.of_basis h fun _ _ _ _ _ s p =>
    (test s p).degree _ _ (by rw [← commute hf d w α s]; exact e.base _))
  bij := by
    constructor
    · intro α γ e
      change α.pick w = γ.pick w at e
      refine Op.of_cofinal_eq hf (.of_basis h fun _ _ _ _ _ s p =>
        (test s p).bij.1 ?_)
      exact ((commute hf d w α s).symm.trans (by rw [e,commute hf d w γ s]))
    intro β
    have en : (cond w β).Enough :=
      Op.Spec.enough_of_basis h fun _ _ _ _ _ s p => valid hf d s (test s p)
    let α := (cond w β).glue
    refine ⟨α, Op.of_cofinal_eq (Op.rep_pick w hf d) (.of_basis h ?_)⟩
    intro T U a b r t ht
    have s := pb.isPullback f (a ≫ p)
    obtain ⟨δ,hδ⟩ := valid (β := β) hf d s (test s ht)
    have e : α.base s = δ := en.solution hf s hδ.1
    have eq := commute hf d w α s
    rw [e] at eq
    have eq := eq.trans hδ.1
    let j := pb.lift a (𝟙 T) (Category.id_comp (a ≫ p)).symm
    have ej : j ≫ pb.fst .. = a := pb.lift_fst ..
    obtain ⟨_,m,mv⟩ := map_pb t (sq w s) ej
    have eq' := congrArg (fun μ => Op.base μ m) eq
    simpa only [Op.base_base,mv,ej] using eq'

end OAI.NumberTheory.Langlands.AG.PickGlue
