module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.OrbitChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.FiberJet

/-!
# Fiber action for finite étale push
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon
open Plate

namespace Box

variable {X Y : Land} {f : Y ⟶ X}
  {A : Box X} {B : Box Y} {x x' : X.Pt}

theorem fly_pushCoord {y y'} (s : Jet y y') {t : Jet x x'} (e : (s.map f).Same t) (α) :
    B.fly s (pushCoord f B y e.src α) = pushCoord f B y' e.tgt ((push f B).fly t α) := by
  obtain ⟨rfl, rfl, e⟩ := e
  cases e
  rw [fly_map]
  exact (revPush f B).fly s _

theorem Lives.push (b : B.Lives) (hf : Et f) (h : FinMap f) : (push f B).Lives := by
  intro x x' t
  obtain ⟨i, s⟩ := hf.jet_equiv h.proper _ _ t
  choose s e using s
  constructor
  · refine fun α β eq => pushCoord_ext h.thin.uc fun y r => ?_
    apply (b (s ⟨y,r⟩)).1
    rw [fly_pushCoord _ (e _), fly_pushCoord _ (e _), eq]
  · intro β
    choose a ha using fun y => (b (s y)).2 (pushCoord f B _ (i y).property β)
    obtain ⟨α, hα⟩ := exists_pushCoord h.thin (fun y r => a ⟨y,r⟩)
    suffices ∀ y' : {y // f y = x'}, pushCoord f B _ y'.property ((Box.push f B).fly t α) =
        pushCoord f B _ y'.property β from
      ⟨α, pushCoord_ext h.thin.uc fun _ r => this ⟨_,r⟩⟩
    intro y'
    obtain ⟨y, rfl⟩ := i.surjective y'
    rw [← fly_pushCoord _ (e y), hα]
    exact ha y

theorem RawCart.lives {u : (pull f A).raw B} (k : RawCart f u)
    (hf : Et f) (h : FinMap f) (b : B.Lives) : A.Lives :=
  ((cartPush f B).lift_bij k).lives_iff.mpr (b.push hf h)

end Box

open Box

variable {R K S : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Algebra R K] [Countable K] {Y : Land}
  {ρ : Gabs K →* Equiv.Perm S} {f : Y ⟶ spec R}

/-- Realizing a permutation module. -/
theorem OrbitChart.permutation (c : OrbitChart ρ f) (p : Pin K) (M : Type) [AddCommGroup M] :
    ∃ e : ((pull (germPt R K) (push f (constant Y M))).stalk p.pt) ≃+ (S → M),
      ∀ σ α i, e ((pull (germPt R K) (push f (constant Y M))).gal p σ α) (ρ σ i) = e α i := by
  let x := germPt R K p.pt
  let v := c.label (.germ R p)
  let A := push f (constant Y M)
  let φ : A.stalk x →+ (S → M) := AddMonoidHom.pi fun i =>
    (pushCoord f (constant Y M) _ (v.symm i).property).toAddMonoidHom
  have bij : Function.Bijective φ := by
    constructor
    · intro α β h
      have eq (y : {y // f y = x}) :
          pushCoord f _ _ y.property α = pushCoord f _ _ y.property β := by
        obtain ⟨i, rfl⟩ := v.symm.surjective y
        exact congrFun h i
      exact pushCoord_ext c.fin.thin.uc fun _ r => eq ⟨_,r⟩
    · intro a
      obtain ⟨α, h⟩ := exists_pushCoord (B := constant Y M) c.fin.thin
        (fun y r => a (v ⟨y,r⟩))
      refine ⟨α, funext fun i => (h _ (v.symm i).property).trans ?_⟩
      exact congrArg a (v.apply_symm_apply i)
  refine ⟨AddEquiv.ofBijective φ bij, fun σ α i => ?_⟩
  obtain ⟨s, e⟩ := c.jet_galois p σ i
  have h := fly_pushCoord (B := constant Y M) s e α
  rw [fly_map, fly_constant] at h
  exact h.symm

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
