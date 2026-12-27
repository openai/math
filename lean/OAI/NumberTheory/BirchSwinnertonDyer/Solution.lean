module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Caliber
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Bandstand
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tree


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat

variable {C : Type 1} [SmallCategory C] [Abelian C]

lemma Gauge.present {l : C → ℝ} (h : Gauge l) :
    ∃ _ : Length C, Length.Complete C ∧ l = len := by
  let : Length C := Length.ofLen
    { toFun := l
      zero' := fun {X} => (h.zero X).mpr
      nonneg' := h.nonneg
      iso' := h.iso
      exact' := h.exact _ }
    (fun {X} => (h.zero X).mp)
  refine ⟨inferInstance,Length.Complete.of_completeSpace ?_,rfl⟩
  intro X
  let m : MetricSpace (Subobject X) := inferInstance
  obtain ⟨n,d,t⟩ := h.complete X
  have e : n = m := MetricSpace.ext (by ext; exact d _ _)
  subst n
  exact t

variable [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
  {S : Stack (Cp p) M W}

lemma Gauss.melody (h : Gauss S) :
    ∃ k, Elementary S k ∧ ∀ i, Song k i := by
  obtain ⟨τ,S',h',width,eq⟩ := h.extend
  have k := h'.laws.elementary
  refine ⟨S'.keys, { k with width := width, limit := ?_ }, h'.song (width.symm ▸ h.wide)⟩
  intro i μ a s hs g
  refine (k.limit i μ a s hs g).congr fun r => ?_
  rw [eq]
  intro ν
  unfold oneTest
  dsimp
  split
  · exact ⟨r, by simp⟩
  · exact ⟨0, Rat.cast_zero.symm⟩

lemma Gauss.song (h : Gauss S) {k} (e : Elementary S k) (i) : Song k i := by
  obtain ⟨_,k,s⟩ := h.melody
  rw [e.unique k]
  exact s i

theorem recovery (C : Type 1) [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
    (p : Nat.Primes) : Recovery (timbre p) (len : C → ℝ) where
  tree S h μ _ hi := h.tree μ hi
  keys S h := by
    obtain ⟨k,e,_⟩ := h.melody
    exact ⟨k,e,fun _ e' => (e.unique e').symm⟩
  solve S h k e := plays e (e.width.symm ▸ h.wide) (h.song e)
  intertwine S h k e i a ha _ _ _ S' h' k' e' i' a' ha' f m :=
    intertwines (h.song e i).sound (h'.song e' i').sound ha ha' m

end BSDSpec.Timepiece.Reed

namespace BSD.P3.Timepiece
open BSDSpec.Timepiece.Reed

/-- Recovery from Gauss length data. -/
public theorem reed (p : Nat.Primes) : Result (caliber p) := by
  refine ⟨algebraic_dense,Primed.witness p,timbre p,dissonant p,
    fun C _ _ l h => ?_⟩
  obtain ⟨_,_,rfl⟩ := h.present
  exact recovery C p

end BSD.P3.Timepiece

end OAI.NumberTheory.BirchSwinnertonDyer
