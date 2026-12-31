module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ReroleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RoundLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Kit.Wander
import OAI.NumberTheory.Langlands.DG.DMapH

/-!
# Fee uniqueness on grown crews
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo DG _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {S : Theme I} {c : Crew K S}
    {m : S.Records} {s : ℕ → ℕ} {F : Face}
    [ReroleLaw] [RoundLaw]

private lemma across {k j : Kit} (grow : c.years.Grown U c.p s F m)
    (h : k.Edge j) (step : k.seed = j.seed ∨ k.rolesSeed = j.rolesSeed)
    (v : (j.venue c U F m).C.Obj) :
    ∃ a, Nonempty ((k.grow j c U F m).obj a ≅ v) := by
  rcases step with e|e
  · have r : c.years.Reroles U (k.layouts c) (j.layouts c) c.p s F m :=
      ⟨⟨h.growth,.of_forall fun _ => Room.le _ (by rw [e])⟩,
        h.src.grown grow,h.tgt.grown grow⟩
    let d := k.grow j c U F m
    have : IsIso d := r.iso
    exact ⟨_,⟨d.hCounit.app v⟩⟩
  let f := Set.Infinite.natEmbedding _ h.src.seed
  let w : ℕ ↪ ℕ := f.trans (Function.Embedding.subtype _)
  let ν := fun i => (c.streets i).route w
  have shr : c.years.Shrinks U (k.layouts c) (j.layouts c) c.p s F m ν := by
    refine ⟨⟨h.growth,.of_forall fun _ => show j.rolesSeed ⊆ k.rolesSeed by rw [e]⟩,
      h.src.grown grow,h.tgt.grown grow,.of_forall ?_⟩
    intro i
    change (c.years i).bench.S.act ((c.streets i).route w)
      (j.seed.eval (c.streets i).place) ≤ k.seed.eval (c.streets i).place
    rw [Room.eval_place, Room.eval_place, Store.Routes.act]
    apply Store.Routes.mono
    rintro _ ⟨n,_,rfl⟩
    exact (f n).property
  let d := c.years.shrink U (k.layouts c) (j.layouts c) .direct F m ν
  obtain ⟨z⟩ := (RoundLaw.backThere shr .direct).obj v
  exact ⟨d.obj v, ⟨(z ≪≫ (DMap.hComp d (k.grow j c U F m)).app v).symm⟩⟩

namespace Levy

variable {E D : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup D] [NormedSpace ℂ D] {A : Set E} {B : Set D}
    {b b' : Beam F} {r r' : ℝ} {x : Award c U m F E}

lemma parity_at {y : Award c U m F D}
    (hx : Levy b A r x) (hy : Levy b' B r' y)
    (grow : c.years.Grown U c.p s F m)
    {k : Kit} (ok : k.Fits)
    {p : E} (hp : p ∈ A) {q : D} (hq : q ∈ B) (eq : x k p = y k q) :
    ∀ j : Kit, j.Fits → x j p = y j q := by
  intro j g
  refine (Kit.wander (fun k => x k p = y k q) ?_ ok g).mp eq
  intro i j h d
  constructor
  · intro e
    funext v
    obtain ⟨a,⟨z⟩⟩ := across grow h d v
    rw [← ((hx.allowance _ h.tgt).charge hp).iso z,
      ← ((hy.allowance _ h.tgt).charge hq).iso z,
      ← hx.grow h p hp, ← hy.grow h q hq, e]
  · intro e
    funext v
    rw [hx.grow h p hp, hy.grow h q hq, e]

lemma parity {y : Award c U m F E}
    (hx : Levy b A r x) (hy : Levy b' A r' y)
    (grow : c.years.Grown U c.p s F m)
    {k : Kit} (ok : k.Fits) (eq : A.EqOn (x k) (y k)) :
    Parity A x y :=
  fun j g _ hp => hx.parity_at hy grow ok hp hp (eq hp) j g

end Levy
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
