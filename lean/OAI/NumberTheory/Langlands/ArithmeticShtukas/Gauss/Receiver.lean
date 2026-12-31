module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Heat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
Receiving families with exact transmission over two parameters. Building
the digit cable: the constant-colength hypothesis makes heat a valid
step of transmission. The only additional hypothesis `Fires` is physical
heating and cooling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open EN Lab _root_.Filter

universe u

variable {I J Z : Type*} {U : Ultrafilter I} {V : Ultrafilter J}

section
variable {K : LabelKit} {G : Geo K} {P : Pool G U}

/-- Two floating parameters (left and right) and a bridge. -/
structure Receiver (P : Pool G U) (V : Ultrafilter J) (Z : Type*) where
  bridge : Bridge.{u} P V
  l : I → Z
  r : J → Z

namespace Receiver

variable (S : Receiver P V Z) {A B : Lab K}

def Pass (x : Z → State G A) :=
  S.bridge.Sends (fun i => x (S.l i)) (fun j => x (S.r j))

lemma steady (x : State G A) : S.Pass (fun _ => x) := S.bridge.steady x

lemma both {x : Z → State G A} {y : Z → State G B} :
    S.Pass (fun z => x z ⊗ₑ y z) ↔ S.Pass x ∧ S.Pass y := S.bridge.sends_tens

variable {S}

lemma Pass.push {x : Z → State G A} (h : S.Pass x) (e : Gate A B) :
    S.Pass (fun z => push e (x z)) :=
  Bridge.Sends.push h e

lemma Pass.congr {x y : Z → State G A} (h : S.Pass x) (e : ∀ z, x z = y z) :
    S.Pass y := funext e ▸ h

/-- When Busemann cost doesn't change, heat is another transmitted state. -/
lemma Pass.ray {x : Z → State G A} (h : S.Pass x) (ξ : Tits (State G A))
    (hc : ∀ z z', ξ.busemann 0 (x z) = ξ.busemann 0 (x z')) (t : ℝ) :
    S.Pass (fun z => ξ.ray (x z) t) := by
  unfold Pass at *
  apply h.ray
  have a := h.has.light.breeze ξ
  have b := h.light.breeze ξ
  obtain ⟨i,_⟩ := (show ∀ᶠ _ in (U : Filter I), True from Eventually.of_forall fun _ => trivial).exists
  have ca : (fun i' => ξ.busemann 0 (x (S.l i'))) = fun _ => ξ.busemann 0 (x (S.l i)) :=
    funext (fun _ => hc _ _)
  have cb : (fun j => ξ.busemann 0 (x (S.r j))) = fun _ => ξ.busemann 0 (x (S.l i)) :=
    funext (fun _ => hc _ _)
  rw [ca] at a
  rw [cb] at b
  rw [tendsto_nhds_unique a tendsto_const_nhds,tendsto_nhds_unique b tendsto_const_nhds]

end Receiver
end

open Digit ArithmeticIntersections.Meters

variable {G : Geo finiteKit} {P : Pool G U} {p : Nat.Primes} {T w : ℝ}

abbrev wire (D : Type) [AddCommGroup D] [Finite D] : ALab finiteKit := .ofFinite D

variable {D E : Type} [AddCommGroup D] [Finite D] [PPower p D]
    [AddCommGroup E] [Finite E] [PPower p E]

abbrev read (M : PhysicalModel p G) (x : DShell p D) : State G (wire D).lab :=
  M.read (wire D) x

/-- The two directions of heating/cooling needed in the cable. -/
structure Fires (M : PhysicalModel p G) : Prop where
  heat (D E : ALab finiteKit) [PPower p D] [PPower p E] :
    ∃ ξ : Tits (State G (D.lab.prod E.lab)),
      ∀ (x : DShell p (D × E)), IsShell x → ∀ t, 0 ≤ t → Cable.Box t x →
        ξ.ray (read M x) t = read M (left x) ⊗ₑ warm (read M (right x)) t ∧
        ξ.busemann 0 (read M x) = - lon (read M (right x))
  cool (A : Lab finiteKit) :
    ∃ ξ : Tits (State G A), ∀ x t, 0 ≤ t →
      ξ.ray x t = warm x (-t) ∧ ξ.busemann 0 x = lon x

namespace Receiver

structure Channel (S : Receiver P V Z) (M : PhysicalModel p G) (T : ℝ)
    (x : Z → DShell p D) : Prop where
  valid : ∀ z, IsShell (x z)
  box : ∀ z, Cable.Box T (x z)
  pass : S.Pass (fun z => read M (x z))

variable {S : Receiver P V Z} {M : PhysicalModel p G}

lemma Channel.prod [ShellAPI] (v : M.Valid w)
    {x : Z → DShell p D} {y : Z → DShell p E}
    (hx : S.Channel M T x) (hy : S.Channel M T y) :
    S.Channel M T (fun z => direct (x z) (y z)) where
  valid z := (hx.valid z).direct (hy.valid z)
  box z := (hx.box z).direct (hy.box z)
  pass := (S.both.mpr ⟨hx.pass,hy.pass⟩).congr (fun z =>
    (v.direct (wire D) (wire E) (hx.valid z) (hy.valid z)).symm)

lemma Channel.turn [ShellAPI] (v : M.Valid w)
    {x : Z → DShell p D} (hx : S.Channel M T x) (e : D ≃+ E) :
    S.Channel M T (fun z => project (e : D →+ E) (x z)) where
  valid z := (hx.valid z).project e.surjective
  box z := (hx.box z).project e.surjective
  pass := (hx.pass.push (isoGate (D := wire D) (E := wire E) e)).congr (fun z =>
    (v.project (wire D) (wire E) e (hx.valid z)).symm)

lemma read_agree [ShellAPI] (v : M.Valid w) {x y : DShell p D} (hx : IsShell x)
    (e : Set.EqOn x y (slit p)) : read M x = read M y := by
  have hr : (physical p D).rank x y = 0 := by
    apply Eq.trans _ (Geometry.rank_self (g := physical p D) hx)
    have r : Set.EqOn x x (slit p) := fun _ _ => rfl
    exact congrArg₂ (· + ·) (gapOn_congr r e.symm) (gapOn_congr e.symm r)
  have hy := hx.congr e
  have hz := (Geometry.dSq_eq_zero_iff (g := physical p D) hx hy).mpr hr
  have d : dist (read M x) (read M y)^2 = 0 :=
    ((v.laws (wire D)).dSq hx hy).trans
      (show w * (physical p D).dSq x y = 0 by rw [hz,mul_zero])
  simpa using d

lemma Channel.congr [ShellAPI] (v : M.Valid w) {x y : Z → DShell p D}
    (hx : S.Channel M T x) (e : ∀ z, Set.EqOn (x z) (y z) (slit p)) :
    S.Channel M T y where
  valid z := (hx.valid z).congr (e z)
  box z := (hx.box z).congr (e z)
  pass := hx.pass.congr (fun z => read_agree v (hx.valid z) (e z))

lemma Pass.cool (fires : Fires M) (hT : 0 ≤ T) {A : Lab finiteKit}
    {x : Z → State G A} (h : S.Pass (fun z => warm (x z) T))
    (hc : ∀ z z', lon (x z) = lon (x z')) : S.Pass x := by
  obtain ⟨ξ,hξ⟩ := fires.cool A
  refine (h.ray ξ ?_ T).congr (fun z => by rw [(hξ _ _ hT).1, warm_neg])
  intro z z'
  rw [(hξ _ _ hT).2, (hξ _ _ hT).2, lon_warm, lon_warm, hc z z']

lemma Channel.grade [ShellAPI] (v : M.Valid w) (fires : Fires M) (hT : 0 ≤ T)
    {x : Z → DShell p (D × E)} (hx : S.Channel M T x)
    (hc : Cable.Shared (fun z => right (x z))) :
    S.Channel M T (fun z => left (x z)) ∧ S.Channel M T (fun z => right (x z)) := by
  have sh (z z') : lon (read M (right (x z))) = lon (read M (right (x z'))) := by
    refine ((v.laws (wire E)).lon (hx.valid z).right).trans ?_
    exact (congrArg (w * ·) (hc z z')).trans ((v.laws (wire E)).lon (hx.valid z').right).symm
  obtain ⟨ξ,hh⟩ := fires.heat (wire D) (wire E)
  have hot z := hh (x z) (hx.valid z) T hT (hx.box z)
  have bill (z z') := (hot z).2.trans ((congrArg Neg.neg (sh z z')).trans (hot z').2.symm)
  obtain ⟨l,r⟩ := S.both.mp ((hx.pass.ray ξ bill T).congr (fun z => (hot z).1))
  exact ⟨⟨fun z => (hx.valid z).left, fun z => (hx.box z).left, l⟩,
    ⟨fun z => (hx.valid z).right, fun z => (hx.box z).right,r.cool fires hT sh⟩⟩

variable (S) in
def cable [ShellAPI] (v : M.Valid w) (fires : Fires M) (hT : 0 ≤ T) : Cable p Z T where
  Good x := S.Channel M T x
  time := hT
  valid := Channel.valid
  box := Channel.box
  congr := Channel.congr v
  fix hx hb := ⟨fun _ => hx,fun _ => hb,S.steady _⟩
  prod := Channel.prod v
  turn e hx := hx.turn v e
  grade := Channel.grade v fires hT

end Receiver
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
