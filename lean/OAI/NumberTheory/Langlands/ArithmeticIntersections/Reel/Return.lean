module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Round
public import OAI.NumberTheory.Langlands.EncoreLive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Play.Spot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Archive
public import OAI.NumberTheory.Langlands.FBLMSConv
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.Stiles
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain

/-!
Ordinary FB derivative clause.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open Arith

lemma Archive.Valid.fullRank {B : Base} {A : Archive B} (h : A.Valid) : FullRank B.R := by
  intro d hd
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let := (A p).central
  let a : PosReal := ⟨d,hd⟩
  exact ⟨_, (h p).law.rank_eq a (.length a)⟩

section
variable {R : Arith}

lemma tors_complete [R.Complete] (v : R.Place) : LengthComplete v.Tors := by
  constructor
  intro X s hs
  have r (S : Sb X) :
      rk (v.forgetSb S) = v.weight * (len _).sb S := by
    rw [rk_sb, Length.sb, ← v.len_forget, Place.weight_mul_len]
    apply deg_iso
    exact (v.forgetSb S).incl_monic.iso (v.torsSub.incl_exact.map_monic S.incl_monic)
      (by rw [Sb.range_incl]; exact (v.forget_sub S).symm)
  have gap (S T : Sb X) :
      dist (v.forgetSb S) (v.forgetSb T) = v.weight * (len _).sbDist S T := by
    change rdist _ _ = _
    rw [rdist_eq, ← map_sup, ← map_inf, r, r, ← mul_sub]; rfl
  have c : CauchySeq (fun n => v.forgetSb (s n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    simpa [gap, lt_div_iff₀' v.weight_pos] using hs _ (div_pos he v.weight_pos)
  obtain ⟨T,hT⟩ := cauchySeq_tendsto_of_complete c
  obtain ⟨S,rfl⟩ := v.forgetSb.surjective T
  refine ⟨S,fun ε he => ?_⟩
  simpa only [gap, mul_lt_mul_iff_right₀ v.weight_pos] using
    Metric.tendsto_atTop.mp hT _ (mul_pos v.weight_pos he)
end

open Jensen

variable [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
  {B : Base} [SlopeTensor B.R] {m : Marking B} {p : Nat.Primes} [(B.prime p).Central]
  [IsAlgClosed (Tilt p (Cp p))]
  {S : Study (Tilt p (Cp p))}
  [GraphedAPI] [EvalSampleKit.{0}]
  [hBF : ∀ (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C], BFSingAPI C]

variable [EvalSimplex]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]

omit [SlopeTensor B.R] [(B.prime p).Central] in
theorem encore
    (morph : Mic (B.prime p) C)
    (j : m.JointAt p) (s : m.SoundAt p) (a : S.Admissible)
    {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D]
    (F : Play C D) :
    ∃ G, Stile.Closed S.region G ∧
      ∀ U A x, x ∈ m.ordinary p S U A →
        (fun z => morph.emb (x z)) ∈ F.cast (G U) (morph.rows.row A) := by
  let M := morph.play F
  have h : Stile S.region (fun U => graphed M.emb U (m.ordinary p S U)) :=
    { anti := fun o d o' sub => graphed_mono _ sub
        (s.ordinary_anti ⟨a,o,d⟩ ⟨a,o',sub.trans d⟩ sub)
      onOpen := fun o d =>
        M.live j s (fun e => e.sample) (fun _ => FB.convolution _) ⟨a,o,d⟩ }
  obtain ⟨G,le,c⟩ := h.extend
  exact ⟨G,c,fun U _ _ hx => le U _ (mem_graphed M.emb hx)⟩

open Rack

variable [Serre.Available.{0}] [LocalLimitsKit.{0,0}] [GenericKit.{0}]
  [NatTransferWorks.{0,0}] [TransferAPI.{0,0}] [BT.AptAPI.{0}]

omit [SlopeTensor B.R] [(B.prime p).Central] in
theorem encore_expr [LengthComplete C] (morph : Mic (B.prime p) C) (r : Stocked C)
    (j : m.JointAt p) (s : m.SoundAt p)
    {U} (d : S.Domain U) :
    ∃ g, ExprComparison g U ∧
      ∀ A x, x ∈ m.ordinary p S U A →
        (fun z => morph.emb (x z)) ∈ g (morph.rows.row A) := by
  apply with_slot r
  intros D _ _ _ _ _ _ _ _ F
  obtain ⟨G,c,k⟩ := encore (hBF := hBF) morph j s d.1 F
  exact ⟨_, F.comparison d.isOpen (c.onOpen d.isOpen d.3), k U⟩

theorem ordinary_expr
    [B.R.Complete] (r : FullRank B.R)
    (j : m.JointAt p) (s : m.SoundAt p)
    {U} (d : S.Domain U) :
    letI := tors_complete (B.prime p)
    ∃ g, ExprComparison g U ∧
      ∀ A x, x ∈ m.ordinary p S U A →
        (fun z => (B.prime p).formalEmbedding (x z)) ∈ g ((B.prime p).formalRows.row A) := by
  let := tors_complete (B.prime p)
  exact encore_expr (hBF := hBF) (Mic.first _) (stocked _ r) j s d

/-- After a local extension, one has symbolic comparisons under the new ordinary
measurement, with arbitrary new static data. By `mul_to_play`, just
`LocalTensor` with length preservation suffices. No need to make
restriction of evaluations measure preserving between successive extensions.

For thermal continuation as well, use `encore` and `with_slot`. -/
theorem extended_expr [LengthComplete C]
    (p' : Play (B.prime p).Tors C)
    (r : FullRank B.R) (j : m.JointAt p) (s : m.SoundAt p)
    {U} (d : S.Domain U) :
    ∃ g, ExprComparison g U ∧
      ∀ A x, x ∈ m.ordinary p S U A →
        (fun z => p'.emb ((B.prime p).formalEmbedding (x z))) ∈
          g (p'.rows.row ((B.prime p).formalRows.row A)) :=
  encore_expr (hBF := hBF) ((Mic.first _).play p') ((stocked _ r).play p') j s d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
