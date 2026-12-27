module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-!
# Lift differences on the multiplication canopy

Hear a Betti class via a primitive upstairs and read on any two lifts;
the resulting difference values are determined by lifting period loops.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Plate Sing CategoryTheory _root_.Matrix Matrix P6.Spray
open scoped Analytic

noncomputable section

section
variable {K : Type} [Field K] {B : Vista K}

/-- A geometric primitive upstairs gives a nibble. -/
lemma exists_hears {X : QP K} (P : Canopy B X) {A : Type} [CommRing A]
    {a : Betti (B.pt X) A} (hz : bPull P.continuous A a = 0) :
    ∃ T, P.Hears T a := by
  obtain ⟨c,hc,rfl⟩ := DG.exists_cl _ a
  rw [DG.Hom.H_cl, DG.cl_eq_zero] at hz
  obtain ⟨b,hb⟩ := hz
  have read {s t} (p : PathQ s t) :
      evalPath (p.push P.continuous) c hc = atPt t b - atPt s b := by
    rw [← evalPath_pull]
    exact (evalPath_congr (hc' := (Co _ A).cycle_d b) p hb.symm).trans (evalPath_d ..)
  let T : Nibble B P.p A := {
    val y z _ := atPt y b - atPt z b
    cocycle _ _ := sub_add_sub_cancel ..
    move {y z} hy hz e := by
      let p : Path (y 0) (y 1) := ⟨⟨_,hy⟩,rfl,rfl⟩
      let q : Path (z 0) (z 1) := ⟨⟨_,hz⟩,rfl,rfl⟩
      have h : (PathQ.mk p).push P.continuous =
          ((PathQ.mk q).push P.continuous).cast (e 0) (e 1) :=
        congrArg PathQ.mk (show p.map _ = (q.map _).cast _ _ from Path.ext (funext e))
      have h' := congrArg (fun r ↦ evalPath r c hc) h
      rw [evalPath_cast, read, read] at h'
      linear_combination - h' }
  refine ⟨T,Canopy.Hears.of_path fun x y z hy hz p ↦ ?_⟩
  exact (evalLoop_of_pull P.continuous hy hz (.mk p) hc hb).trans (neg_sub ..).symm

variable (E : EC ℚ) [CharZero K] (B) (N : ℕ) [NeZero N]

/-- Multiplication cover. -/
@[expose] public def leafCanopy : Canopy B (E.qp.bc (algebraMap ℚ K)) where
  Y := _
  p := (E.ladder N).bc (algebraMap ℚ K)
  cov := by
    have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have h : (E.ladder N).IsEtCover :=
      ⟨E.nsmul_finite hn, E.nsmul_etale N (isUnit_iff_ne_zero.mpr hn)⟩
    exact h.bc _
  surj := E.surjective_nsmul (B.emb.comp (algebraMap ℚ K)) N

local notation "b" => B.emb.comp (algebraMap ℚ K)
local notation "A" => ZMod N

public lemma exists_mast_hears (z : E.cofShape → A) :
    ∃ T, (E.leafCanopy B N).Hears T (E.port b A z) := by
  apply exists_hears
  refine (E.bPull_nsmul b N (E.deg_port ..)).trans ?_
  rw [← Nat.cast_smul_eq_nsmul A, ZMod.natCast_self, zero_smul]

variable {E N B}

public lemma mast_value {z : E.cofShape → A} {T}
    (hears : (E.leafCanopy B N).Hears T (E.port b A z))
    (u v : E.pt b) (x) (h : v - u = E.endB b N x) {e} :
    -T.val u v e = z ⬝ᵥ E.luff.castInt A *ᵥ (Int.castRingHom A ∘ x) := by
  -- Move this pair to one starting at zero, to which the
  -- period loop calculation applies.
  let w : Vet (E.leafCanopy B N) (0 : E.pt b) := ⟨(0 : E.pt b), show N • (0 : E.pt b) = 0 by simp⟩
  let w' : Vet (E.leafCanopy B N) (0 : E.pt b) := ⟨E.endB b N x,E.nsmul_endB ..⟩
  have : T.val u v e = w.echo w' T := by
    have := E.pathConnected_pt b
    let r := PathConnectedSpace.somePath u 0
    let s : Path v (E.endB b N x) := ⟨⟨_,continuous_const.add r.continuous⟩,
      (show E.endB b N x + r 0 = v from by rw [r.source,← h]; abel),
      (show _ + r 1 = _ from by rw [r.target,add_zero])⟩
    refine T.path r s ?_
    intro t
    change N • r t = N • (E.endB b N x + r t)
    rw [smul_add, E.nsmul_endB, zero_add]
  obtain ⟨p,hp,q,hq⟩ := E.lift_perLoop b N x w.v w'.v rfl rfl
  have e' : w.project w' q = p := Path.ext (funext hq)
  rw [this, ← hears _ w w' q]
  erw [e',hp,E.evalLoop_port]

variable {p : Nat.Primes} {n : ℕ}
local notation "r" => PadicInt.toZModPow (p := p.val) n

/-- The negative nibble on a step by p-adic torsion. -/
public lemma mast_read {z : E.cofShape → ℤ_[p]} {T}
    (hears : (E.leafCanopy B (p.val ^ n)).Hears T (E.port b _ (r ∘ z)))
    (u v : E.pt b) (x)
    (h : v - u = E.map qbarComplex.toRingHom (Subsingleton.elim ..) (E.tateCofEquiv p x n))
    {e} :
    -T.val u v e = r (z ⬝ᵥ E.luff.castInt ℤ_[p] *ᵥ x) := by
  let t (j : E.cofShape) : ℤ := (r (x j)).val
  have ht j : r (x j) = t j := by simp [t]
  rw [E.tateCofEquiv_eval p ht, E.map_endpointB] at h
  rw [E.mast_value hears u v t h, RingHom.map_dotProduct]
  congr 1
  have mat : (E.luff.castInt ℤ_[p]).map r = E.luff.castInt _ := by ext; simp
  have mul := funext ((r).map_mulVec (E.luff.castInt ℤ_[p]) x)
  rw [mat, show r ∘ x = Int.castRingHom _ ∘ t from funext ht] at mul
  exact mul.symm

end

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
