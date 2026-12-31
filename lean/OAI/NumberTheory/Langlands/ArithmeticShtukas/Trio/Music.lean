module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Weave
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Warm

/-!
# Raising the unary construction
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [HavePrior] [WindowCore]

omit [GenericKit] [HavePrior] [WindowCore] in
open Cyc in
lemma patch_zero (p : Nat.Primes) : patch p 0 = {1} := by
  have : Subsingleton (ZMod ((p:ℕ)^0)) := by rw [pow_zero]; infer_instance
  ext g
  rw [mem_patch,Finset.mem_singleton, Subsingleton.elim (trunc p 0 g) 1,wrap_one,eq_comm]

theorem slots [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Raising] (c : Trio) :
    ∃ (I : Type) (U : UFrame I), U.CI ∧ c.guitar.pod.HasSlots U := by
  obtain ⟨m,ci⟩ := c.makeMill
  exact ⟨_,_,ci,Raising.raise c.close (patch_zero _) c.v.warm.law c.v.separates m.laws⟩

theorem raiment [HaveAtlas] (rise : ∀ [Serre.Available.{0}] [Brew], Raising) :
    Raiment where
  slots := by
    intro _ _ _ B _ _ T _ _ C _ _ _ _ _ _ _ _ _ _ _ A _ G F d s f L v chorus staged rhythm
    obtain ⟨a,av,au⟩ := HaveAtlas.valid T
    obtain ⟨q,hq⟩ := exists_ne d.p
    have : Raising := rise
    exact slots {
      B := B
      T := T
      C := C
      A := A
      G := G
      F := F
      d := d
      s := s
      f := f
      L := L
      v := v
      chorus := chorus
      staged := staged
      atlas := a
      rhythm := rhythm a
      q := q
      travel := hq }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
