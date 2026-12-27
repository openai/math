module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.RealImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Calibrated field lattices

The archimedean object has a real Banach structure with balls
given by real labels of bounded diameter.
For lifted fields of finite width this yields an integral lattice
with rank equal to the width.
-/

namespace BSD.Probe.Stone.Privacy
open P3.Vol

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
variable {S q : B.Privacy}

theorem exists_banach (h : q ≤ S) :
    ∃ b : Banach ℝ (S.RGroup q : P.RAb),
      ∀ r, b.ball r = (q.Rball r).preimage (S.RGroup q).arrow := by
  exact ⟨(fieldBan h).gauge,fieldBan_ball h⟩

def Quantized (S q : B.Privacy) (s : ℝ) : Prop :=
  IsLatticeMap (S.incl q) ∧ dim (S.RGroup q : P.RAb) = s

@[instance_reducible]
def arch (S : B.Privacy) {q : B.Privacy} (h : q ≤ S) : Ban ℝ P where
  obj := S.RGroup q
  gauge := (exists_banach h).choose

lemma arch_ball (h : q ≤ S) (r : ℝ) :
    (S.arch h).ball r = (q.Rball r).preimage (S.RGroup q).arrow :=
  (exists_banach h).choose_spec r

@[instance_reducible]
def lattice (S : B.Privacy) {q : B.Privacy} {s : ℝ}
    (h : q ≤ S) (hs : S.Quantized q s) : Lat P where
  disc := S.group q ℤ
  arch := S.arch h
  incl := S.incl q
  isLatticeMap := hs.1

variable {s : ℝ} (h : q ≤ S) (hs : S.Quantized q s)

lemma lattice_dim : (S.lattice h hs).dim = s := hs.2

lemma lattice_disc : (S.lattice h hs).disc = (S.group q ℤ : P.RAb) := rfl

lemma lattice_arch : (S.lattice h hs).arch = S.arch h := rfl

lemma lattice_incl : (S.lattice h hs).incl = S.incl q := rfl

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
