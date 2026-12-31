module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Pulse
public import OAI.NumberTheory.Langlands.Lab.Pack
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Composing dyadic parts for a ferry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open EN Lab

variable {K : LabelKit} {G : Geo K} {a b : Gang K}
variable {ι : Type*} [Fintype ι] {c : ι → Gang K}
variable {R : RateAtlas K} {A : Lab finiteKit} {w : PosReal}

def Gang.rate (R : RateAtlas K) (w : PosReal) (A : Lab finiteKit) : Gang K where
  seat n := R (cutRate w n) A
  split n := R.join (cutRate_add w n) A

def Gang.duo (a b : Gang K) : Gang K where
  seat n := (a.seat n).prod (b.seat n)
  split n := (Gate.shuffle ..).trans ((a.split n).prod (b.split n))

def Gang.pack (c : ι → Gang K) : Gang K where
  seat n := Lab.pack (fun i => (c i).seat n)
  split n := ((Parts.pack _).prod (Parts.pack _)).congrGate
    (Parts.pack _) (fun i => (c i).split n)

structure Chord (G : Geo K) (a : Gang K) where
  atRate : ∀ n, State G (a.seat n)
  dyad (n) : push (a.split n) (atRate (n+1) ⊗ₑ atRate (n+1)) = atRate n

def Chord.rate (w : PosReal) (x : R.Family G A) : Chord G (.rate R w A) where
  atRate n := repeated (x (cutRate w n))
  dyad n := congrArg repeated (x.coherence (cutRate_add w n))

def Chord.duo (x : Chord G a) (y : Chord G b) : Chord G (a.duo b) where
  atRate n := x.atRate n ⊗ₑ y.atRate n
  dyad n := by
    dsimp [Gang.duo]
    rw [push_trans, push_shuffle, push_prod, x.dyad, y.dyad]

def Chord.pack (x : ∀ i, Chord G (c i)) : Chord G (.pack c) where
  atRate n := tensPi (Parts.pack _) (fun i => (x i).atRate n)
  dyad n := by
    dsimp [Gang.pack]
    rw [← tensPi_prod, push_tensPi]
    simp_rw [Chord.dyad]

namespace Receiver

variable {I J Z : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {P : Pool G U} {S : Receiver.{0} P V Z}

def Coherent (S : Receiver.{0} P V Z) (x : Z → Chord G a) (fee : ℝ) : Prop :=
  ∀ n, S.Heard (fun z => (x z).atRate n) fee

namespace Coherent

variable {x : Z → Chord G a} {y : Z → Chord G b} {f g : ℝ}

lemma mono (h : S.Coherent x f) (le : f ≤ g) : S.Coherent x g :=
  fun n => Bridge.Reach.mono (h n) le

lemma static (x : Chord G a) : S.Coherent (fun _ => x) 0 :=
  fun n => (S.bridge.steady (x.atRate n)).reach

lemma duo (h : S.Coherent x f) (k : S.Coherent y g) :
    S.Coherent (fun z => (x z).duo (y z)) (f+g) :=
  fun n => Bridge.Reach.tens (h n) (k n)

lemma pack {z : ∀ i, Z → Chord G (c i)} {fee : ι → ℝ}
    (h : ∀ i, S.Coherent (z i) (fee i)) :
    S.Coherent (fun t => Chord.pack (fun i => z i t)) (∑ i, fee i) := by
  intro n
  exact Bridge.reachPi (xx := fun j i => (z i (S.l j)).atRate n)
    (yy := fun j i => (z i (S.r j)).atRate n) (Parts.pack _) (fun i => h i n)

lemma rate {z : Z → R.Family G A}
    (h : ∀ v : PosReal, v.val ≤ w.val →
      (S.pull (R v)).Heard (fun t => z t v) f) :
    S.Coherent (fun t => Chord.rate w (z t)) f := by
  intro n
  apply (S.pull_heard (R (cutRate w n)) _ _).mp
  apply h
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (half_le_self (cutRate w n).property.le).trans ih

end Coherent

def trip (ray : Z → ℝ → State G (a.seat 0)) (chord : ℝ → Z → Chord G a)
    (z : Z) : Trip G a where
  ray := ray z
  ship t := (chord t z).atRate

lemma ferry {ray : Z → ℝ → State G (a.seat 0)} {chord : ℝ → Z → Chord G a} {δ : ℝ}
    (good : ∀ z, Sail (ray z))
    (near : ∀ z t, 0 < t → dist ((chord t z).atRate 0) (ray z t) ≤ δ*t)
    (hear : ∀ t, 0 < t → S.Coherent (chord t) ((δ*t)^2)) :
    S.bridge.Ferry (trip ray chord ∘ S.l) (trip ray chord ∘ S.r) δ := by
  have sound z : (trip ray chord z).Sound δ :=
    ⟨good z, fun _ _ _ => Chord.dyad .., near z⟩
  exact ⟨fun _ => sound _,fun _ => sound _,hear⟩

end Receiver
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
