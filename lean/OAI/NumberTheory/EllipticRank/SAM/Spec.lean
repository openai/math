module
public import OAI.NumberTheory.EllipticRank.SAM.Rig
public import OAI.NumberTheory.EllipticRank.SAM.Port

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {c : Clock G}
open scoped Clock

/-- Goal: Port supplies solving menu. -/
def Sampling (c : Clock G) (V : C.Obj) : Prop :=
  ∀ [c.Fast],
  Port c V → V.dim ≼ₐ[c.d] 1 →
  ∀ (I D : NSA.Obj.{0}) [HFinite I] [HFinite D],
    (∃ s : ℕˢ, hcard I = 2^s) →
    (∃ s : ℕˢ, hcard D = 2^s) →
    (hcard I : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1 →
    (hcard D : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1 →
    ∀ (P : ℝˢ), 2 ≤ P → P ≼ₐ[(c.q : ℝˢ)] 1 →
    ∀ (ε : G.R), 0 < ε → 1 ≼ₐ[c.d] ε →
    ∀ (a : ℕ) [G.Small (HFin (c.q^a))],
    ∃ M : Menu I D (c.q^a), M.Solves V c P ε

/-- Common parabolic averaging shift. -/
def phaseShift (c : Clock G) (a b : HFin c.N) (i : ℕˢ) : ℤˢ :=
  (hval a : ℤˢ)*i + (hval b : ℤˢ)*(i : ℤˢ)^2

variable {X Z : C.Obj} {I : NSA.Obj.{0}} [G.Small I]

def echo (v : Beat c Z) (num : I ⟶ᵢ fixed ℕ)
    (f : I → (X ⟶ₕ Z)) (a b : HFin c.N) : X ⟶ₕ Z :=
  ∑ₕ i, (v.w (phaseShift c a b (num i))).comp (f i)

/-- Goal: high-rank superposition. -/
def Synchrony (c : Clock G) (C : HX G kx) : Prop :=
  ∀ [G.Small (HFin c.N)] [Nonempty (HFin c.N)],
  ∀ {X Z : C.Obj} {I : NSA.Obj.{0}} [G.Small I]
    (u : Beat c X) (v : Beat c Z) (num : I ⟶ᵢ fixed ℕ)
    (f : I → (X ⟶ₕ Z)) (U : X.Sub),
    (∀ i j, num i = num j → i = j) →
    (∀ i, (num i : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1) →
    Legal f → (∀ i, u.Locks v (f i)) → u.Stable U → U.dim ≼ₐ[c.d] 1 →
    ∀ j, ((f j).image U).dim ≤ₐ[c.d]
      ravg fun a => ravg fun b => ((echo v num f a b).image U).dim

end OAI.NumberTheory.EllipticRank.SAM
