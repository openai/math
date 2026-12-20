module

public import OAI.NumberTheory.BSD.C07.Spin.Turns
public import OAI.NumberTheory.BSD.C12.Test.GenAPI

/-!
# Many turns

A dance is a sequence of turns along the same load,
with pairwise concurrence.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {S T U : ArithSys} {E : Geo}

namespace Load

structure Dance (V : Load S T) (m : ℕ → Motion V.g)
    (P : Probes E S.A.G) (f : ℕ → UQuat → UQuat) : Prop where
  rank : V.J.vol = 1
  turns (i) : V.Turns (m i) P (f i)
  concurrent {i j} (h : i ≠ j) :
    (m i).Concurrent (m j) E S.k.G.toScalars T.k.G.toScalars

variable [MarkAPI] [VoiceBuildAPI] [Probes.API]
variable {V : Load S T} {W : Load T U} {P : Probes E S.A.G}

theorem Dance.compose (hP : P.Good S.k.G) {m n f g}
    (hn : W.Dance n (V.push P) g)
    (hm : V.Dance m P f) (hf : ∀ i, Measurable (f i)) :
    (W.comp V).Dance (fun i => Load.compose (n i) (m i)) P (g * f) where
  rank := by rw [vol_comp_J, hm.rank, hn.rank, one_mul]
  turns i := Turns.compose hP (hn.turns i) (hm.turns i) (hf i)
  concurrent {i j} h := concurrent_compose
    (hn.turns i).standard (hn.turns j).standard (hm.turns i).standard (hm.turns j).standard
    (hn.concurrent h) (hm.concurrent h)

theorem exists_dance_sector [Probes.ShortAPI] (hP : P.Good S.k.G)
    (rank : V.J.vol = 1) {q m} (hm : V.Spins m P q) (B k) :
    ∃ n, V.Dance n P (fun i => if i = k then sector B q else 1) := by
  let n i := if i = k then m.patch B (.still V.g) else .still V.g
  have hn i : V.Turns (n i) P (if i = k then sector B q else 1) := by
    dsimp [n]
    split
    · exact Turns.sector hP rank hm B
    · exact V.turns_still rank hP
  have off i (hi : i ≠ k) : n i = Motion.still V.g := ite_eq_right hi
  refine ⟨n, rank, hn, ?_⟩
  intro i j h
  by_cases hj : j = k
  · subst j
    rw [off i h]
    exact Motion.Concurrent.symm ((hn k).standard.valid.concurrent_still V.linear)
  · rw [off j hj]
    exact (hn i).standard.valid.concurrent_still V.linear

end Load

/-- The basic single-quaternion theorem, separated here from
its implementation. -/
def CanSpin : Prop :=
  ∀ {E : Geo} {S : ArithSys} {P : Probes E S.A.N}, P.Good S.k.N →
  ∀ q, ∃ (T : ArithSys) (V : Load S T), ∃ m, V.J.vol = 1 ∧ V.Spins m P.gen q

def CanDance (f : ℕ → UQuat → UQuat) : Prop :=
  ∀ {E : Geo} {S : ArithSys} {P : Probes E S.A.N}, P.Good S.k.N →
    ∃ (T : ArithSys) (V : Load S T), ∃ m, V.Dance m P.gen f

namespace CanDance

variable [MarkAPI] [VoiceBuildAPI] [Probes.API]

theorem mul (f g) (h : CanDance f) (k : CanDance g) (hf : ∀ i, Measurable (f i)) :
    CanDance (g * f) := by
  intro E S P hP
  obtain ⟨T,V,m,hm⟩ := h hP
  have hQ : (P.push V.ext.F.N).Good T.k.N :=
    hP.api.good_of_link (P.pushLink V.ext.F.N) V.ext.linear.N
      (fun X => AddFun.Vol.vol_obj X)
  obtain ⟨U,W,n,hn⟩ := k hQ
  change W.Dance n (V.push P.gen) g at hn
  exact ⟨U,W.comp V,_,Load.Dance.compose hP.gen hn hm hf⟩

theorem sector [Probes.ShortAPI] (h : CanSpin) (j B q) :
    CanDance (fun i => if i = j then sector B q else 1) := by
  intro E S P hP
  obtain ⟨T,V,m,rank,hm⟩ := h hP q
  exact ⟨T,V,Load.exists_dance_sector hP.gen rank hm B j⟩

end CanDance
end OAI.NumberTheory.BSD.Spin
