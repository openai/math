module

public import OAI.NumberTheory.Langlands.Calibration.HC
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Word-level horizontal coefficient comparison

One really can ask *only* for a representation of the
underlying quiver and rank agreement on parallel path-coefficient
tests (here `Word` allows integer sums of paths).
Thus the additive-shape convention of `ByDiagrams` does not require
a stronger comparison on non-free shapes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration.HCPath

open scoped Ac
open Law CategoryTheory.Langlands.BoxAc

variable {B C : Ac.{0}}

/-- Assignment on the underlying quiver. -/
structure Rep (B C : Ac.{0}) where
  v : B → C
  letter : ∀ {X Y}, Mor X Y → Mor (v X) (v Y)

def rep (F : AF B C) : Rep B C := ⟨F, F.map⟩

inductive Word : (X Y : B) → Type
  | letter {X Y} : Mor X Y → Word X Y
  | ident (X) : Word X X
  | comp {X Y Z} : Word X Y → Word Y Z → Word X Z
  | add {X Y} : Word X Y → Word X Y → Word X Y
  | neg {X Y} : Word X Y → Word X Y

def Rep.apply (r : Rep B C) : ∀ {X Y}, Word X Y → Mor (r.v X) (r.v Y)
  | _, _, .letter f => r.letter f
  | _, _, .ident _ => aid _
  | _, _, .comp u v => r.apply u ≫ₐ r.apply v
  | _, _, .add u v => r.apply u + r.apply v
  | _, _, .neg u => -r.apply u

def Word.eval {X Y : B} (u : Word X Y) : Mor X Y := (rep (.id B)).apply u

private theorem rep_apply (F : AF B C) {X Y : B} (u : Word X Y) :
    (rep F).apply u = F.map u.eval := by
  induction u with
  | letter => rfl
  | ident X => exact (F.map_aid _).symm
  | comp _ _ hu hv =>
    rw [Rep.apply,hu,hv]; exact (F.map_seq _ _).symm
  | add _ _ hu hv =>
    rw [Rep.apply,hu,hv]; exact (F.map_add _ _).symm
  | neg _ hu =>
    rw [Rep.apply,hu]; exact (F.map_neg _).symm

variable [Serre.Available.{0}] {A H : Ac.{0}}
  [Abel A] [Measured A]
  [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {F : AF (cat B H) (Step U A)}

/-- Rank agreement on parallel path-coefficient tests. -/
def Reads (F : AF (cat B H) (Step U A)) (r : Rep B (Step V H)) : Prop :=
  ∀ {n} {X Y : B} (u : Fin n → Word X Y) (g : Fmt H (Fin n)),
    (len _).rk (∑ i, r.apply (u i) ⊗ₐ (V.rankedDiag H).map (g.arr i)) =
    (len _).rk (∑ i, F.map ((box B H).map (u i).eval (g.arr i)))

private theorem forced {r : Rep B (Step V H)} (hr : Reads F r)
    {X Y : B} (u : Word X Y) (z : u.eval = 0) :
    r.apply u = 0 := by
  let i := AF.id (Step V H)
  let j := V.rankedDiagT H
  apply (len_faithful _).rk_eq_zero.mp
  change (len _).rk (i.map (r.apply u)) = _
  rw [← observe_rk i j, TLaw.rk, observe_single]
  have h := hr (fun _ => u) (.one (aid (tUnit H)))
  simp [z] at h
  refine h.trans ?_
  change (len _).rk (F.map (((box B H).right _).map 0)) = 0
  simp

private theorem letters {r : Rep B (Step V H)} (hr : Reads F r)
    {X Y : B} (u : Word X Y) :
    r.letter u.eval = r.apply u :=
  sub_eq_zero.mp (by
    rw [sub_eq_add_neg]
    exact forced hr (.add (.letter u.eval) (.neg u)) (add_neg_cancel _))

theorem exists_iff (V : UFrame J) (F : AF (cat B H) (Step U A)) :
    (∃ r : Rep B (Step V H), Reads F r) ↔
    ∃ R : AF B (Step V H),
      observe R (V.rankedDiag H) = observeBi ((box B H).post F) := by
  constructor
  · rintro ⟨r,hr⟩
    let R : AF B (Step V H) := {
      obj := r.v
      map := r.letter
      map_aid X := letters hr (.ident X)
      map_seq f g := letters hr (.comp (.letter f) (.letter g))
      map_add f g := letters hr (.add (.letter f) (.letter g)) }
    exact ⟨R, funext fun t => hr (fun i => .letter (t.left.arr i)) t.right⟩
  · rintro ⟨R,h⟩
    refine ⟨rep R, fun u g => ?_⟩
    simp only [rep_apply]
    exact congrFun h ⟨_, ⟨_, _, fun i => (u i).eval⟩, g⟩

theorem iff [Tensor A] [TensorMeasured A] [QLinear H] (j : TFun A H) :
    j.HC ↔
    ∀ (B : Ac.{0}) [QLinear B] {I : Type} {U : UFrame I} (F : AF (cat B H) (Step U A)),
      IsBalanced ((action B H).restrict j) (observe F (U.rankedDiag A)) →
      ∃ (J : Type) (V : UFrame J) (r : Rep B (Step V H)), Reads F r := by
  simp_rw [exists_iff]
  exact hc_iff j

end OAI.NumberTheory.Langlands.Calibration.HCPath
