module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Fleur
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Tally

/-!
# Treasury: circle

Punctured strict volume computation and the full lattice/index
recipe for the Gaussian circle. Here we move the calculation in
Rose to the cocycle, counts and fees presentation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury

open Common Hodge
open Rose hiding index
open Shoot BSDSpec.Samples P6.SampleSpec

local notation "V₀" => profile Y.obj

variable (p : Nat.Primes)

lemma rose_cob (i : Unit) : (V₀).cob p (fun _ => 1) = (ms i).z p := by
  change _ = mark.z p
  rw [← mark.bow_z, ← mark_split]
  let f := (Y.obj.matRep p).zInc
  have u : f (fun _ => 1) = fun _ => 1 := funext fun _ => map_one (algebraMap ℤ_[p] ℚ_[p])
  exact (congrArg Subtype.val (f.Z1_coboundary _) |>.trans (by rw [u]; rfl)).symm

open BSDSpec.Ports.Treasury

lemma rose_pieces :
    ∃ v, Pieces atlas V₀ (1 / 8) circleFactor p (fun _ : Unit => (V₀).cob p 1) v ∧
      ExpColumn atlas V₀ (actual p) (fun _ => -iotaD p / BDR.t p) (v ()) := by
  choose x hx using fun i => CRep.H1.mk_surjective (Y.obj.bub p (tanBasis p i))
  refine ⟨fun i g => x i g, ?_, ?_⟩
  · have hz : (fun _ : Unit => (V₀).cob p 1) = fun i => (ms i).z p :=
      funext (rose_cob p)
    have h := available (Finset.mem_singleton_self two) p
    rw [hz]
    refine pieces (h := h) (hp := Finset.mem_insert_self ..) (f := flow) (M := ms)
      (x := x) (t := tanBasis p) ?_ (fun i => (hx i).symm) raft_diag ?_
    · rw [one_div, padicValRat.inv]
      exact strict_exponent (Finset.mem_insert_self ..) h
    · intro q hq
      exact raft_off hq
  · rw [← col_u, column_iff]
    exact ⟨x (), by rw [hx, coe_tanBasis]; rfl, rfl⟩

lemma rose_index (S : Finset Nat.Primes) :
    index (1 / 8) circleFactor S = Rose.index S := by
  ext p
  rw [Rose.index_eq, index, factor, mul_comm, ← mul_div_assoc, mul_one]
  rfl

lemma rose_volume (S : Finset Nat.Primes) :
    (2 * Real.pi) * ∏' p : Nat.Primes, (p.val : ℝ) ^ index (1 / 8) circleFactor S p =
      Real.pi / 4 * ∏ p ∈ S, (1 - (ZMod.χ₄ p.val : ℝ) / p.val) := by
  rw [rose_index, ← det_per, ← abs_of_pos det_per_pos]
  rw [← V, V_eq]
  simp_rw [euler]
  push_cast
  rfl

public theorem circle :
    Circle atlas (profile Primary.tate.gauss.obj) iQbar := by
  choose u hp hc using rose_pieces
  refine ⟨LFunction_one, u, ?_, fun p => ⟨actual p, hc p⟩⟩
  refine punctured ⟨by positivity, by positivity, fun p => ⟨euler_pos p, euler_pos p⟩⟩
    hp low_c ?_ ?_ (fun _ => rose_volume _)
  · intro S hs p ps
    exact ⟨crisDet_c p (fun e => ps ((Subtype.ext e : p = two) ▸ hs)), rfl⟩
  · intro S
    rw [rose_index]
    exact finiteSupport_index S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury
