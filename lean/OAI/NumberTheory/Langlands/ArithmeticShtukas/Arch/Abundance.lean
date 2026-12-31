module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ore.EraOre
public import OAI.NumberTheory.Langlands.Recording.HasReadPerm.ReadPermAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Colors
import OAI.NumberTheory.Langlands.Separation.Entry
import OAI.NumberTheory.Langlands.Stock.Fuse.FusePull

/-!
# Armament for replay

`armed` handles the passage to a palette's rainbow wires given
the source slots have a quarry. Resulting `Plenty` is the operand
in Partner.Armed.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open Recording Filter

/-- Abundance matching the Replay partner armament criterion. -/
@[expose] def Plenty (E : Ac.{0}) [Abel E] [Measured E] : Prop :=
  (∃ X : E, 0 < len E X ∧ len E X < 1) ∧
  ∃ (C : Ac.{0}) (_ : Abel C) (_ : Measured C) (_ : LengthComplete C)
    (F : AF C E) (k : ℝ), 0 < k ∧ F.Exact ∧
    (∀ X, len E (F X) = k * len C X) ∧
    ∃ H, 1 ≤ H ∧ ∀ᶠ b in atTop, ReadPerm C (Places b) (Sectors b) b H

open Separation

variable [HasReadPerm.{0}]

lemma plenty {E : Ac.{0}} [Abel E] [Measured E] (h : Ore E) : Plenty E := by
  obtain ⟨C,a,m,l,q,s,F,f⟩ := h
  obtain ⟨ex,len⟩ := AF.scales_one_iff.mp f
  constructor
  · obtain ⟨D,d,u⟩ := ((eventually_gt_atTop 1).and (s 1 one_pos)).exists
    have d' : 1 < (D : ℝ) := by exact_mod_cast d
    obtain ⟨X,_,lenX,_⟩ := u ∅ (by simpa using Real.log_nonneg d'.le) (by simp)
    refine ⟨F X, ?_⟩
    rw [len,lenX]
    exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr d'⟩
  · refine ⟨C,a,m,l,F,1,one_pos,ex, fun X => (len X).trans (one_mul _).symm,?_⟩
    have uw : UniformWeak (fun E _ _ _ _ => ∀ s d a m, WeakAt C s d a m → WeakAt E s d a m) := by
      refine ⟨1/200, by norm_num, fun δ d => ⟨δ^2 / 2, by positivity, ?_⟩⟩
      filter_upwards [entry_sep s δ d] with m hm
      intro E _ _ _ _ h
      exact h _ _ _ _ hm
    obtain ⟨H,ge,r⟩ := HasReadPerm.get _ uw
    exact ⟨H,ge,r.mono fun _ hr => hr C (fun _ _ _ _ x => x)⟩

open Galley Laureate SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
  {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {g : Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}

theorem armed (p : Prize Λ g base core) (h : Quarry x) :
    Plenty (rainbow p).wired :=
  plenty (Ore.add (W := x.Ws) (W' := rainbow p) h (p.add.pull x.t))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
