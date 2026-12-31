module

public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
public import OAI.NumberTheory.Langlands.WireSys.RankHom

/-!
# Viaduct: sampling a joint position (P5, bridge theorem)

`Joint H L Ω` realizes two systems of cuts in a larger one; their relative position can
vary with a sample point in Ω. We suppose overlap ranks vary continuously; we do not
require any other measurability. In the bridge theorem, H is high and L low; `J.pair ω`
is the manuscript's pointwise pairing.

`Thin i F t` tests F against cuts in a smaller system B (with embedding i into H); for bounded
F, saying that its projection to B is ≤ constant t.
Two hypotheses:
* `Sums`: a fragment of the scalar projection law, `ret:additive`.
* `Joint.Test`: the basic one-sided test for commutation in `bridge:comparison`. We use
  it also in a fixed fiber (relative to a larger common base).

Whole development uses raw ranks and pairings, not divided by wire mass.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open MeasureTheory
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
variable {Ω : Type} [TopologicalSpace Ω] {X : W}

/-- High and low cuts, in a common system varying with sample point. -/
structure Joint (H L : WireSys W) (Ω : Type) [TopologicalSpace Ω] where
  world : Ω → WireSys W
  complete (ω : Ω) : (world ω).Complete
  independent (ω : Ω) : (world ω).Independent
  left (ω : Ω) : H.Emb (world ω)
  right (ω : Ω) : L.Emb (world ω)
  overlap {X : W} (x : H.pred X) (y : L.pred X) :
    Continuous fun ω => rk ((left ω).app x ⊓ (right ω).app y)

attribute [instance] Joint.complete Joint.independent

variable (J : Joint H L Ω)

/-- Common subsystem B. -/
def Joint.Agree (i : B.Emb H) (j : B.Emb L) : Prop :=
  ∀ (ω : Ω) {X : W} (x : B.pred X),
    (J.left ω).app (i.app x) = (J.right ω).app (j.app x)

section

variable [H.Complete]

def Thin (i : B.Emb H) (F : Score (H.pred X)) (t : ℝ) : Prop :=
  ∀ x : B.pred X, F.pair (.ind (i.app x)) ≤ t * rk x

def Sums [H.Independent] (i : B.Emb H) : Prop :=
  ∀ ⦃X Y : W⦄ ⦃F : Score (H.pred X)⦄ ⦃G : Score (H.pred Y)⦄ ⦃t u : ℝ⦄,
    F.Bounded → G.Bounded → Thin i F t → Thin i G u →
    Thin i ((H.pair X Y).tensor F G) (t + u)

variable [L.Complete]

def Joint.pair (ω : Ω) (F : Score (H.pred X)) (G : Score (L.pred X)) : ℝ :=
  (((J.left ω).rankHom X).mapScore F).pair (((J.right ω).rankHom X).mapScore G)

def Joint.Test [MeasurableSpace Ω] (i : B.Emb H) (m : Measure Ω) : Prop :=
  ∀ ⦃X : W⦄ ⦃F : Score (H.pred X)⦄ ⦃t : ℝ⦄,
    F.Bounded → Thin i F t →
    ∀ y : L.pred X, ∫ ω, J.pair ω F (.ind y) ∂m ≤ t * rk y

end

namespace Joint

/-- Exchange high and low. -/
def swap : Joint L H Ω where
  world := J.world
  complete := J.complete
  independent := J.independent
  left := J.right
  right := J.left
  overlap x y := by simpa only [inf_comm] using J.overlap y x

@[simp] theorem swap_swap : J.swap.swap = J := rfl

theorem Agree.swap {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L} (h : J.Agree i j) :
    J.swap.Agree j i :=
  fun ω _ x => (h ω x).symm

variable {Ω' : Type} [TopologicalSpace Ω']

/-- Change of sample space. -/
def pull (f : Ω' → Ω) (hf : Continuous f) : Joint H L Ω' where
  world ω := J.world (f ω)
  complete ω := J.complete (f ω)
  independent ω := J.independent (f ω)
  left ω := J.left (f ω)
  right ω := J.right (f ω)
  overlap x y := (J.overlap x y).comp hf

@[simp]
theorem pair_pull [H.Complete] [L.Complete] (f : Ω' → Ω) (hf : Continuous f)
    (ω : Ω') (F : Score (H.pred X)) (G : Score (L.pred X)) :
    (J.pull f hf).pair ω F G = J.pair (f ω) F G := rfl

theorem Agree.pull {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L} (h : J.Agree i j)
    (f : Ω' → Ω) (hf : Continuous f) : (J.pull f hf).Agree i j :=
  fun ω => h (f ω)

end Joint
end OAI.ArithmeticGeometry.Langlands.Viaduct
