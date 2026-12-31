module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise

/-!
# Earnings conditions

Motion guard for P5 positive specialization tests. Checks **all** marked
contexts when all vertices are live. Unlike packet contexts these are
terms at the marker-scale normalization, irrespective of tester-economic bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

/-- A motion cost test takes a hop (including its pedestal), a starting grade,
vertex yaws, and layer; returns an annual charge. There's also a guard on hops,
e.g., edge coefficients should be licensed. -/
structure Dose (M : Machine I) (D : Type) where
  score {n : ℕ} (i : I) (q : Hop M i n) (base : Grade) (yaw : Vtx n → D) (k : ℕ) : ℝ
  ok {n : ℕ} (i : I) (q : Hop M i n) : Prop

variable (s : Station I)

structure BadgeCube
    (width : Vtx n → Qty) (q : Motion M n) (base : I → Grade)
    (m : I → Marker) (A : Vtx n → I → Tokens) : Prop where
  open_ (v) : s.Open (A v)
  foot (v) : Band.Foot s (width v) (A v) m
  anchored : ∀ᶠ i in s.U.f, ∀ v, deg (A v i) = base i + (q i).gain v


@[instance_reducible]
def band (q : Motion M n) : Motion M (n+1) :=
  fun i => {
    ped := (q i).ped
    gain := fun v => (q i).gain (Fin.tail v)
    act := fun k _ _ h => (q i).act k (fun _ => h _)
  }

@[instance_reducible]
def levelMotion (M : Machine I) (n : ℕ) : Motion M n :=
  fun _ => {
    ped := tUnit _
    gain := fun _ => 0
    act := fun _ _ _ _ => Ent.id _ _ (Atom.unit ..)
  }

def Sound (q : Motion M n) := ∀ᶠ i in s.U.f, (q i).Sound

namespace Dose


def Plays (a : Dose M D) (s : Station I)
    (width : Vtx n → Qty) (yaw : Vtx n → D) (q : Motion M n) (k : ℕ) :=
  (∀ᶠ i in s.U.f, a.ok i (q i)) ∧
  ∀ base m A, BadgeCube s width q base m A →
    Tendsto (fun i => a.score i (q i) (base i) yaw k / s.unit m i) s.U.f (𝓝 0)

variable [AddCommGroup D]

def Earns (a : Dose M D) (s : Station I) (h : Heading D ι)
    (fee : Entry I D) (q : Motion M n) :=
  Sound s q →
  ∀ x b, (∀ v : Vtx n, h.live (x + level v • fee.width) (b + level v • fee.yaw)) →
    ∀ k, a.Plays s (fun v => x + level v • fee.width) (fun v => b + level v • fee.yaw) q k


def After (a : Dose M D) (s : Station I) (h : Heading D ι)
    (fee : Entry I D) (q : Motion M n) (d : D) (x : Qty) (b : D) :=
  Sound s q →
  Band.Covers h.live n d x b fee.width fee.yaw →
    ∀ k, 3 ≤ k → a.Plays s (fun v => x + Band.steps v • fee.width)
      (Band.yaw d b fee.yaw) (band q) k

def Relief (a : Dose M D) (s : Station I) (h : Heading D ι)
    (d : Fin n → D) :=
  ∀ x b, (∀ v, h.live x (b + wane d v)) →
    ∀ k, a.Plays s (fun _ => x) (fun v => b + wane d v) (levelMotion M n) k

end Dose

variable {s} {a : Dose M D} {q q' : Motion M n}
  {h : Heading D ι} {fee : Entry I D}

theorem Sound.congr (p : Sound s q) (e : ∀ᶠ i in s.U.f, q i = q' i) : Sound s q' := by
  filter_upwards [p, e] with i pi ei
  rw [← ei]
  exact pi

theorem Dose.Plays.congr {width : Vtx n → Qty} {yaw : Vtx n → D} {k : ℕ}
    (p : a.Plays s width yaw q k) (e : ∀ᶠ i in s.U.f, q i = q' i) :
    a.Plays s width yaw q' k := by
  constructor
  · filter_upwards [p.1, e] with i pi ei
    exact ei ▸ pi
  · intro base m A badge
    have badge' : BadgeCube s width q base m A := { badge with
      anchored := by
        filter_upwards [badge.anchored, e] with i hi ei
        rw [ei]
        exact hi }

    refine (p.2 _ _ _ badge').congr' ?_
    filter_upwards [e] with i ei
    exact congrArg (fun q => a.score i q (base i) yaw k / s.unit m i) ei

variable [AddCommGroup D]

theorem Dose.Earns.congr (p : a.Earns s h fee q) (e : ∀ᶠ i in s.U.f, q i = q' i) :
    a.Earns s h fee q' :=
  fun hq x b live k => (p (hq.congr (e.mono fun _ => Eq.symm)) x b live k).congr e

theorem Dose.After.congr {d b : D} {x : Qty}
    (p : a.After s h fee q d x b) (e : ∀ᶠ i in s.U.f, q i = q' i) :
    a.After s h fee q' d x b := by
  intro hq live k hk
  apply (p (hq.congr (e.mono fun _ => Eq.symm)) live k hk).congr
  filter_upwards [e] with i ei
  unfold band
  rw [ei]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
