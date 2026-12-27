module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Based
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Testing total lattices on slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
open _root_.CategoryTheory CategoryTheory Category Limits Probe SharedCat P3 Vol

variable {P : Probe} {R S : ℤ → P.RAb}

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

abbrev Jars (s : Paired.Sums R) := ∀ n, Subobject (s n).pt

variable (p : ℕ) (s : Paired.Sums R)

abbrev jars_tot (L : Jars s) := tot (fun n => (L n : P.RAb))

variable {i : ZMod 2}

def test (L : Jars s) (n : ℤ) (h : (n : ZMod 2) = i) :
    jars_tot s L i ⟶ (s n).pt :=
  tot.π _ n h ≫ (L n).arrow

def hd (L : Jars s) (n : ℤ) (h : (n : ZMod 2) = i) :
    jars_tot s L i ⟶ R n :=
  test s L n h ≫ (s n).snd

def echo (L : Jars s) (n : ℤ) (h : (n : ZMod 2)+1 = i) :
    jars_tot s L i ⟶ R n :=
  test s L (n+1) (by simp [h]) ≫ Paired.πecho s n

/-- Replace the lattice in degree zero. -/
def pad (L : Jars s) {W : P.RAb} (w : W ⟶ (s 0).pt) : Jars s :=
  Function.update L 0 (imageSubobject w)

variable (t : Paired.Sums S)

/-- Slot map induced by a lane map. -/
abbrev laneMap (f : ∀ n, R n ⟶ S n) (n : ℤ) :=
  (s n).map (t n) (f (n-1)) (f n)

variable {p s t} {L : Jars s} {A : P.RAb}

lemma test_ext {a b : A ⟶ jars_tot s L i}
    (e : ∀ n h, a ≫ test s L n h = b ≫ test s L n h) : a = b := by
  apply tot.ext; intro n h
  rw [← cancel_mono (L n).arrow, assoc, assoc]
  exact e n h

lemma test_rational (c : ∀ n, Frac.IsLocal (some p) (s n).pt)
    {a b : A ⟶ Q p (jars_tot s L i)}
    (e : ∀ n h, a ≫ (F p).map (test s L n h) = b ≫ (F p).map (test s L n h)) :
    a = b := by
  apply Frac.joint_mono (fun n : Idx i => test s L n.1 n.2)
    (fun _ _ h => Parity.test_ext fun n hn => h ⟨n, hn⟩) _ a b (fun _ => e _ _)
  intro n
  have := (c n.1).isIso_ι
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
