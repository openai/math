module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Message
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.FiniteExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins

/-!
# Kummer pulse feeding the local column

The pulse here takes a scalar finite pin to several components on an
archimedean band. It has a test through wire lifts at one auxiliary
prime, simultaneously at the finite and archimedean positions.
We obtain just the supply of these needed for low horizontal seeds:
at that auxiliary prime the wire lift restricts to a multiple, chosen
independently of test precision, of our prescribed invariant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open Common P2 P3 Columns Log SharedCat


namespace Msg

variable (m : Msg) (R : Realization) [R.World]

abbrev traceVec (d : ℕ) (q : Nat.Primes) (n : ℕ) :=
  PadicInt.toZModPow n ∘ m.vi q d

structure Mill (x s : ℝ) (d : ℕ) (q : Nat.Primes) where
  H : ℕ
  pos : 0 < H
  ne : q ≠ m.p
  spec : ∀ l : ℕ, (m.shape → ZMod l) → Prop
  pulse : FinMill m.A.obj R.plot (R.sWire x) m.p PhasePlace.transport s spec
  ok (n : ℕ) : spec _ (m.traceVec (H * d) q n)

open Filter Topology Hodge
open scoped Analytic

variable {Y : GS ℚ} [Y.IsSplitSemiAV] (M : OneMotive Y .one)
    (p : Nat.Primes) (h : M.point () ∈ Y.boundedAt p)

include h in
private lemma multiple {V} (hv : V ∈ 𝓝 (0 : Y.pts (Cp p))) (d : ℕ) :
    ∃ H : ℕ, 0 < H ∧ Y.extend ℚ (Cp p) (M.points (Pi.single () ((H*d : ℕ) : ℤ))) ∈ V := by
  have z : Continuous (fun x : Y.pts (Cp p) => d • x) := continuous_const_smul _
  obtain ⟨H,he,hx⟩ := M.exists_tiny_multiple p () h _
    ((z.tendsto 0) (show V ∈ _ by simpa))
  refine ⟨H, Nat.pos_of_ne_zero he, ?_⟩
  rw [show Pi.single () ((H*d : ℕ) : ℤ) = d • Pi.single (M := fun _ : Shape.one => ℤ) () H by
        ext ⟨⟩; simp [mul_comm], map_nsmul,map_nsmul]
  exact hx


private lemma norm_q (q : Nat.Primes) (hq : q ≠ p) :
    ‖(q.val : Cp p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes p.2 q.2).mpr (fun e => hq (Subtype.ext e.symm))


include h in
lemma mill_low (f : FormIn M.primary p) (k : f.Safe)
    (hf : f.v = fun ℓ => M.primAway p ℓ ()) (s : ℝ) (hs : 0 < s) :
    let m : Msg := f.msg k
    ∀ᶠ q in cofinite, ∀ d, m.Paid d → ∀ x, Nonempty (m.Mill R x s d q) := by
  intro m
  obtain ⟨U,hU,g⟩ := M.tiny_primAway p
  filter_upwards [eventually_cofinite_ne p,M.eventually_coe_primAwayInt p,g] with q ne i t d hd x
  obtain ⟨V,hv,e⟩ := finitePulse R x M p _ PhasePlace.continuous_transport
    (Cp p) (cpProlong p) (norm_q p) PhasePlace.norm_read s hs U hU
  obtain ⟨H,hH,hh⟩ := multiple M p h hv d
  obtain ⟨pulse⟩ := e _ hh
  refine ⟨H,hH,ne,_,pulse,fun n v b u j => ?_⟩
  have eq : m.vi q (H*d) j = ((H*d : ℕ) : ℤ_[q]) * M.primAwayInt p q () j := by
    apply PadicInt.ext
    rw [(hd.mul H).coe_vi ne,PadicInt.coe_mul,PadicInt.coe_natCast]
    exact congrArg _ ((congrFun (congrFun hf q) j).trans (congrFun (i _ h) j).symm)
  refine (t _ h n _ v b u j).trans ?_
  simp only [traceVec, Function.comp_apply,eq,map_mul,map_natCast,Int.cast_natCast]

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
