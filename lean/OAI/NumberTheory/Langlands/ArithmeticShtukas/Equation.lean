module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BlockIdentity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Start
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Marked
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionDefs

/-!
# Satake charge equation from block trace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Config

open Extensions

variable (g)

omit [Evaluators K] in
lemma start_amp (x : Fin g.n → ZF K g.ι) :
    g.amp (g.highLag (g.start x)) =
      weight (fun z => z.1.toAdd) x := by
  rw [highLag, amp_high, weight]
  suffices (∑ j, (g.start x j).1.toAdd) = ∑ i, (x i).1.toAdd by rw [this]
  rw [← Equiv.sum_comp g.d.pos, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g.block]
  · simp [start_pos, ZF.subtype_apply]
  · intro b _ hb
    simp [start_pos, hb]
  · simp

lemma twitch_pos (d : Donor K) (f : ZF K g.ι)
    (hf : ZF.subtype K g.ι f = d.F ^ g.cyclesAt d g.σ₀)
    (i : Fin g.n) (a : ℤ) :
    g.twitch d (g.d.pos (g.block,i)) a = g.start (Pi.mulSingle i (f ^ a)) := by
  change g.twitch d (g.pos i) a = _
  rw [twitch, turnsAt_single, highLetter_pos, start_single, map_zpow, hf]
  funext j
  by_cases h : j = g.pos i
  · simp [h, mul_comm a, zpow_mul]
  · simp [h]

lemma powerSum_block (roots : Donor K → g.Emb → Fin g.n → ℂˣ) (d a) :
    g.powerSum roots d g.block a =
      (Finset.univ.val.map (fun j => (roots d g.σ₀ j : ℂ))).zpowerSum a := by
  rw [powerSum, Multiset.zpowerSum, Multiset.map_map]
  simp only [Lists.root, get_block]
  rfl

end Config

lemma BlockIdentity.equation {X : Type*} {y : X → ℂ}
    {act : X → (g.d.High → TimeGroup K) → X}
    {S : Finset Nat.Primes} {roots : Donor K → g.Emb → Fin g.n → ℂˣ}
    (h : BlockIdentity g S roots y act)
    {R f} (hf : g.Marked S roots R f) :
    ChargeIdentity y (reading (weight (fun z => z.1.toAdd))
      (fun x h => act x (g.start h)) y) R f := by
  obtain ⟨d, hd, hf, rfl⟩ := hf
  intro x a
  rw [← g.powerSum_block, ← h d hd x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.twitch_pos d f hf i]
  dsimp only [reading]
  rw [g.start_amp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
