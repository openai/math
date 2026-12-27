module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Notes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Projector

/-!
# Projector for a CM-divisible subgroup
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace Song

variable [Palette] (p : Nat.Primes)
    {K : Type} [Field K] [CharZero K]
    (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)

local notation "O" => Gauss ℤ_[p]
local notation "drop" => gRed p
variable (H : AddSubgroup (refE.pts (AlgebraicClosure K)))
variable (hd : ∀ x ∈ H, ∀ m : ℕ, 0 < m → ∃ y : refE.pts (AlgebraicClosure K), y ∈ H ∧ m • y = x)
variable (hc : ∀ x ∈ H, ∀ z : Gauss ℤ, cmEt e.toRatAlgHom z x ∈ H)

open IsCompact
include hd in
private lemma extend_note {n : ℕ} {a : O} (ha : note p e n a ∈ H) :
    ∃ b : O, drop n b = drop n a ∧ ∀ m, note p e m b ∈ H := by
  let s (m : ℕ) : Set O := {b | drop n b = drop n a ∧ note p e m b ∈ H}
  have am : Antitone s := by
    intro m l h b hb
    refine ⟨hb.1, ?_⟩
    rw [← smul_note p e (Nat.sub_add_cancel h)]
    exact H.nsmul_mem hb.2 _
  have ne (m) : (s m).Nonempty := by
    obtain ⟨y,hy,ey⟩ := hd _ ha (p.val ^ m) (pow_pos p.prop.pos _)
    obtain ⟨b,rfl⟩ := (note_range p e (m+n) y).mpr (by
      rw [add_comm, pow_add,mul_smul,ey,← note_range p e]
      exact ⟨a,rfl⟩)
    refine ⟨b, am (Nat.le_add_right m n) ⟨(note_inj p e n).mp ?_, hy⟩⟩
    rwa [← smul_note p e (rfl : m+n = _)]
  have cl (m) : IsClosed (s m) := by
    refine (isClosed_eq (continuous_gRed p n) continuous_const).inter ?_
    simp only [note_def]
    exact (isClosed_discrete {x | refE.mapPts e.toRatAlgHom (tor _ x) ∈ H}).preimage (continuous_gRed p m)
  obtain ⟨b,hb⟩ := nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun _ => am (Nat.le_succ _)) ne (cl 0).isCompact cl
  rw [Set.mem_iInter] at hb
  exact ⟨b,(hb n).1,fun m => (hb m).2⟩

include hd hc in
theorem carve :
    ∃ w : O, w * w = w ∧
      ∀ n a, note p e n a ∈ H ↔ drop n (w * a) = drop n a := by
  let I : Ideal O :=
    { carrier := {x | ∀ n, note p e n x ∈ H}
      add_mem' := fun hx hy n => by rw [map_add]; exact H.add_mem (hx n) (hy n)
      zero_mem' := fun _ => by rw [map_zero]; exact H.zero_mem
      smul_mem' := by
        intro a x hx n
        obtain ⟨z,hz⟩ := gCast_mod_surjective _ (drop n a)
        rw [(note_inj p e n).mpr (show drop n (a • x) = drop n (gCast _ z * x) by
          rw [smul_eq_mul,map_mul,map_mul,gRed_cast,hz]), ← cm_note]
        exact hc _ (hx n) _ }
  obtain ⟨w,hww,hw⟩ := ideal_carve p I (fun y hy n => by
    rw [← smul_note p e (rfl : 1+n = _), pow_one, ← map_nsmul, nsmul_eq_mul]
    exact hy _)
  refine ⟨w,hww, fun n a => ⟨fun ha => ?_,fun eq => ?_⟩⟩
  · obtain ⟨b,eb,hb⟩ := extend_note p e H hd ha
    rw [map_mul,← eb, ← map_mul,(hw b).mp hb]
  · rw [← (note_inj ..).mpr eq]
    exact (hw _).mpr (by rw [← mul_assoc,hww]) n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
