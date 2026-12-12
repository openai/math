module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Input
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Tier
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field
import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# Closure field for availability
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

section
variable [M : World] [Arith M]

abbrev vault (S : Set (★ℂ)) : Subfield (★ℂ) := (ReturnEstimates.acl S).toSubfield

lemma vault_closed (S : Set (★ℂ)) : IsAlgClosed (vault S) := by
  change IsAlgClosed (IntermediateField.adjoin ℚ S).acl
  infer_instance

lemma vault_mem {S : Set (★ℂ)} {x} (h : x ∈ S) : x ∈ vault S :=
  IntermediateField.le_acl (IntermediateField.adjoin ℚ S)
    (IntermediateField.subset_adjoin ℚ S h)

-- via Fields.Core as e.g. Fault.ObstacleProof
open IntermediateField in
lemma vault_trdeg {S : Set (★ℂ)} (h : S.Finite) :
    Algebra.trdeg ℚ (vault S) < Cardinal.aleph0 := by
  have := h.fintype
  change Algebra.trdeg ℚ (adjoin ℚ S).acl < _
  refine (bot_relDegree (adjoin ℚ S).acl).symm.trans_lt ?_
  refine (relDegree_le_mk (a:=Subtype.val (p:=(· ∈ S))) ?_).trans_lt (by simp)
  rw [adjoinSet_eq,bot_sup_eq,Subtype.range_val]

lemma window {k : ★ℝ} (hu : Huge k) {c : ℝ} (hc : c < 1) :
    ∃ α b₀ b₁, IntervalOK k α b₀ b₁ ∧ c < st α := by
  obtain ⟨x,hx,x1⟩ := exists_between (max_lt hc zero_lt_one)
  obtain ⟨α,a,rfl⟩ := exists_st (M:=M) x
  obtain ⟨y,hy,y1⟩ := exists_between (max_lt
    (show (1 + st α)/2 < 1 by linarith) (show (7:ℝ)/10 < 1 by norm_num))
  obtain ⟨b,t,rfl⟩ := exists_st (M:=M) y
  obtain ⟨z,hz,z1⟩ := exists_between y1
  obtain ⟨d,w,rfl⟩ := exists_st (M:=M) z
  rw [max_lt_iff] at hx hy
  exact ⟨_,_,_,⟨hu,a,t,w,hx.2,hy.1,hy.2,hz,z1⟩,hx.1⟩

structure FieldBounds {I : Ix} (L : PacketBook I) (k : ★ℝ) (c : ℝ) (S : Set (★ℂ)) : Prop where
  fix_i : ☆(∀ i (p : HodgeBounds.Pick L i), p.aut Complex.I = Complex.I)
  inv : Cost k c (☆L.δ)⁻¹
  entry {x} : x ∈ S → ReturnEstimates.isAlg x ∧ Cost k c ((☆L.δ)⁻¹ * ReturnEstimates.height x)
end

lemma ledger_ok : ∀ᵂ M, ∀ {I : Ix} [Nonempty I.E] [Finite I.E]
    {L : PacketBook I} {k : ★ℝ}, Huge k → ∀ {c S}, FieldBounds L k c S →
    ∀ {α}, Limited α → c < st α → PacketBounds I L k α (vault S) := by
  eventually M =>
  intro I n f L k hk c S h α a t
  have d : 0 < ☆L.δ := by transfer; exact L.pos
  refine ⟨n,f,?_,h.fix_i,?_⟩
  · have z := Subpower.add (Subpower.one hk) hk.subpower_log hk
    have w := h.inv.mul z.cost (by positivity) hk
    rw [add_zero] at w
    exact (inv_mul_le_iff₀ d).mp (w.lt_rpow hk a t).le
  intro x hx
  let l : ReturnEstimates.Tier := ⟨fun _ => True, fun z => Cost k c ((☆L.δ)⁻¹ * z)⟩
  have g : ReturnEstimates.Sound l := by
    refine ⟨⟨trivial,by intros; trivial,by intros; trivial⟩,?_,by intros; trivial⟩
    change ReturnEstimates.HeightRange (fun z => Cost k c ((☆L.δ)⁻¹ * z))
    constructor
    · simpa only [mul_one] using h.inv
    · intro _ _ v w
      rw [mul_add]; exact v.add w hk
    · intro _ _ v _ b
      exact v.of_le (mul_le_mul_of_nonneg_left b (by positivity))
  obtain ⟨u,-,r⟩ := ‡ReturnEstimates.paid_acl g S
    (fun y hy => ⟨(h.entry hy).1,trivial,(h.entry hy).2⟩) x hx
  refine ⟨?_, (inv_mul_le_iff₀ d).mp (Cost.lt_rpow r hk a t).le⟩
  transfer [u]
  exact mem_algebraicClosure_iff.mp u

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
