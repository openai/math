module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dose
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stage

/-!
# Trial geometry at a stage

Apply dose geometry to a vertical frame (after any resliced year),
with either free or tied last-axis lag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter RX

variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable {I J K O : Type}

namespace RX

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] in
lemma VSpan.wide {p : Nat.Primes} [Finite J] {U : UFrame I}
    {x : J} {ls} {z} {n : I → Mark p} {d} (s : VSpan U x ls z n d)
    (f : (J → ℤ) → ℝ) :
    ∀ᶠ i in U.f, f (ls i) ≤ (n i).w := by
  obtain ⟨dp, Q, _, pace, eq⟩ := s
  have high := pace (fun k q _ => f k ≤ q * d)
    (Eventually.of_forall fun k =>
      (eventually_ge_atTop (f k / d)).mono fun _ h =>
        Eventually.of_forall fun _ => (div_le_iff₀ dp).mp h)
  filter_upwards [high, eq] with i h e
  rwa [e.1]

def months {V : UFrame O} {U : UFrame I}
    (b : V.Branch U) (D : UFrame O) : D.Branch (b.after D) where
  base := b.base
  over := b.over
  back := b.back
  eventually_iff := b.eventually_after_iff

end RX

namespace Agora

variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)
variable {V : UFrame O} {U : UFrame I} (b : V.Branch U)
variable (n : Bool → I → Mark d.p)

abbrev lagRx (J : Type) [Finite J] :=
  ((W.T.levelLock S).prod (Option J)).Spec (W.tuneF d h)

abbrev hitsLag [Finite J] (k) (σ : W.lagRx d h S J) :=
  (W.mic d h S hs).r.Lags 1 k σ

variable {z : I → Cyc.Pt d.p} {duration : O → ℝ}

section
variable [Finite J] {x : J} (ls : I → J → ℤ)

variable (width : ∀ i, (n false i).w = (n true i).w)
variable (span : ∀ o, VSpan (b.over o) x ls z (n true) (duration o))

include width span

private theorem late_span [Finite K] (e : K → J) (he : Function.Injective e)
    (σ : O → (J → ℤ) → W.lagRx d h S K) (o : O) :
    W.Late d h S (b.over o) (n false) (fun i => ls i ∘ e)
      (fun i => σ (b.base i) (ls i)) := by
  obtain ⟨dp, Q, _, pace, eq⟩ := span o
  refine ⟨⟨fun k => pace.escapes.high (e k), fun _ _ h => pace.escapes.sep (he.ne h)⟩, ?_⟩
  intro price
  filter_upwards [(span o).wide (price ∘ σ o), b.back o] with i h p
  rw [p, width]
  exact h

theorem landing_span (y : J)
    (σ : O → (J → ℤ) → W.lagRx d h S J)
    (hit : ∀ o k, W.hitsLag d h S hs k (σ o k))
    (base : ∀ i, (n false i).z.1.1 = Cyc.base d.p (ls i y)) :
    W.Landing d h S hs U (n false) y ls (fun i => σ (b.base i) (ls i)) := by
  refine ⟨ls, fun i => hit _ _, ?_, Eventually.of_forall (fun _ _ _ => rfl),
    Eventually.of_forall base⟩
  have late := W.late_span d h S b n ls width span id Function.injective_id σ
  constructor
  · exact ⟨fun j _ h => b.eventually_iff.mpr
      (Eventually.of_forall fun o => (late o).1.high j h),
      fun _ _ h _ k => b.eventually_iff.mpr (Eventually.of_forall fun o => (late o).1.sep h k)⟩
  · exact fun price => b.eventually_iff.mpr (Eventually.of_forall fun o => (late o).2 price)
end

variable {N : ℕ} (s : Stage N)

theorem touchdown_span
    (ls : I → Fin (s.size+1) → ℤ)
    (width : ∀ i, (n false i).w = (n true i).w)
    (span : ∀ o, VSpan (b.over o) s.tail.castSucc ls z (n true) (duration o))
    (σ : O → (Fin (s.size+1) → ℤ) → W.lagRx d h S s.Packet)
    (hit : ∀ o k, W.hitsLag d h S hs (k ∘ Fin.castSucc) (σ o k))
    (base : ∀ i, (n false i).z.1.1 = Cyc.base d.p (ls i s.tail.castSucc)) :
    W.Touchdown d h S hs U (n false) (Fin.last s.size) ls (Option.map s.merge)
      (fun i => σ (b.base i) (ls i)) b := by
  refine ⟨_, fun i => hit _ _, Eventually.of_forall
    (W.late_span d h S b n ls width span Fin.castSucc (Fin.castSucc_injective _) σ),
    Eventually.of_forall ?_, Eventually.of_forall ?_⟩
  · rintro i (_|j) hne
    · rfl
    · induction j using Fin.lastCases with
      | last => contradiction
      | cast i => simp
  · simpa using base

end Agora

end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open FundamentalCurve LatticeModifications WireSys

variable {N : ℕ} (s : Stage N)

abbrev grow : s.Axis ↪ Option (Fin (s.size + 1)) :=
  ⟨Option.map Fin.castSucc, by
    rintro (_|i) (_|j) <;> simp⟩

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
variable (r : (L.prod (Option (Fin (s.size + 1)))).Spec (L.prod s.Axis))

def Pleat : Prop :=
  ∀ j {X} (x : L.unary.pred X), r.sp (L.axis j x) = L.axis (j.map s.merge) x

theorem Pleat.binds (p : Pleat s r) :
    Binds (Fin.last s.size) (grow s) (Option.map s.merge) r := by
  have left : Function.LeftInverse (Option.map s.merge) (grow s) := by
    rintro (_|i)
    · rfl
    · exact congrArg some (s.merge_castSucc i)
  refine ⟨?_, left, p, ?_⟩
  · intro j
    constructor
    · rintro ⟨(_|i), rfl⟩
      · simp [grow]
      · simp [grow]
    · rintro h
      rcases j with (_|j)
      · exact ⟨none,rfl⟩
      induction j using Fin.lastCases with
      | last => contradiction
      | cast i => exact ⟨some i,rfl⟩
  · let a := r.comp (L.reindex (grow s)).spec
    have sub : (⨆ j, (L.axis j).range) ≤ a.eqLocus (Emb.id _) := by
      refine iSup_le fun j => Emb.range_le_iff.mpr fun x => ?_
      change r.sp (L.reindex (grow s) (L.axis j x)) = L.axis j x
      rw [L.reindex_axis, p, left j]
    have e := a.ext_of_attain_top (Emb.id _) (L.generated _) (fun _ _ h => sub h)
    intro X x
    exact congrArg (·.sp x) e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
