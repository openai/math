module

public import OAI.GroupTheory.Langlands.GC.RealProof.Arch
public import OAI.GroupTheory.Langlands.GC.LocalKum
import OAI.NumberTheory.Langlands.TeichmullerRepresentatives
public import OAI.GroupTheory.Langlands.GC.Mu.MuDual
import OAI.NumberTheory.Langlands.UnramRadical
import OAI.NumberTheory.Langlands.DegreeTest
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective

/-!
# Local motion on the roots
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {E : Type} [NontriviallyNormedField E] [LocalFld E]
    {p : ℕ} [hp : Fact p.Prime]

theorem finite_moves [IsUltrametricDist E] (ne : (resChar E).val ≠ p) :
    ∃ g x, (roots E p).ρ (g ^ (p - 1)) x ≠ x := by
  have m := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero
    (ne_of_gt (one_pos.trans (one_lt_pow₀ (one_lt_resCard E) m.ne')))
  have hd : 0 < d := Nat.succ_lt_succ_iff.mp
    (ed ▸ one_lt_pow₀ (one_lt_resCard E) m.ne')
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt d hp.out.one_lt
  obtain ⟨x,hx,_⟩ := Mu.good (K := E) p (dvd_refl (p^k))
  let g := AbsGal.aFrob E
  refine ⟨g,x,fun h ↦ ?_⟩
  have ex := congrArg Mu.val h
  rw [Mu.val_act] at ex
  have zx : Mu.val x ^ p^k = 1 := by
    rw [← Mu.val_nsmul,← hx,addOrderOf_nsmul_eq_zero,Mu.val_zero]
  have nx : ‖Mu.val x‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne (p^k))).mp
    rw [← norm_pow,zx,norm_one,one_pow]

  have t : FrobTest E ↑(p - 1) (g ^ (p-1)) :=
    (AbsGal.degree_test ..).mp (by simp [g])
  have close := t (Mu.val x) nx.le
  rw [ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast,ex,ed] at close
  let X : integers (AlgClosure E) := ⟨Mu.val x,nx.le⟩
  have e : X = X ^ (d+1) := by
    apply integers.eq_of_pow (n := p^k)
    · rw [← map_natCast (algebraMap (resField E) (resField (AlgClosure E))),map_ne_zero,
        Ne,CharP.cast_eq_zero_iff _ (resChar E).val]
      exact fun u ↦ ne ((Nat.prime_dvd_prime_iff_eq (resChar E).prop hp.out).mp
        ((resChar E).prop.dvd_of_dvd_pow u))
    · change ‖Mu.val x ^ (d+1)‖ = 1
      rw [norm_pow,nx,one_pow]
    · rw [integers.residue_eq,dist_eq_norm_sub]; exact close
    · apply Subtype.ext
      change Mu.val x ^ p^k = (Mu.val x ^ (d+1)) ^ p^k
      rw [← pow_mul,mul_comm,pow_mul,zx,one_pow]
  have e' : x = (d+1) • x := Mu.ext (by rw [Mu.val_nsmul]; exact congrArg Subtype.val e)
  rw [add_smul,one_smul] at e'
  have z : d • x = 0 := add_right_cancel (e'.symm.trans (zero_add _).symm)
  exact hk.not_ge (hx ▸ Nat.le_of_dvd hd (addOrderOf_dvd_of_nsmul_eq_zero z))

open CFT

theorem arch_moves [IsArch E] [LocalFormation]
    {M : GMod (AbsGal E)} (c : KSeq p M) [Nontrivial (M.H 2)] :
    ∃ g x, (roots E p).ρ (g ^ (p - 1)) x ≠ x := by
  obtain ⟨y,hy⟩ := exists_ne (0 : M.H 2)
  obtain ⟨S,hS,j⟩ := Layer.descend (c.i.H 2 y)
  obtain ⟨L,_,_,f,hf,le⟩ := Layer.local_small hS
  obtain ⟨a,ha⟩ := j f le
  have k : Nat.card f.Δ • c.val y = 0 := by
    rw [KSeq.val, AddMonoidHom.comp_apply,← ha,f.invariant_inflate hf,f.card]
    exact congrArg Multiplicative.toAdd
      ((LocalFormation.laws.isInvariant f.gal hf).map_pow_eq_one a)
  have z : c.val y ≠ 0 := (map_ne_zero_iff _ c.val_injective).mpr hy
  have e : addOrderOf (c.val y) = p :=
    ((Nat.dvd_prime hp.out).mp (addOrderOf_dvd_of_nsmul_eq_zero (c.val_killed y))).resolve_left
      (fun h ↦ z (by simpa only [h,one_smul] using addOrderOf_nsmul_eq_zero (c.val y)))
  have d : p ≤ Nat.card f.Δ := e ▸ Nat.le_of_dvd Nat.card_pos
    (addOrderOf_dvd_of_nsmul_eq_zero k)
  have : Nontrivial f.Δ := (Finite.one_lt_card_iff_nontrivial).mp (hp.out.one_lt.trans_le d)
  obtain ⟨s,hs⟩ := exists_ne (1 : f.Δ)
  obtain ⟨g,rfl⟩ := f.surj s
  have hg : g ≠ 1 := by rintro rfl; exact hs (map_one _)
  have bp : p ≤ 2 := by
    simpa using d.trans (Nat.card_le_card_of_surjective (fun b : Bool ↦
      if b then f.q g else f.q 1) (fun x ↦ by
        obtain ⟨t,rfl⟩ := f.surj x
        rcases RealProof.all hg t with rfl|rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩))
  obtain rfl := le_antisymm bp hp.out.two_le
  obtain ⟨x,hx,_⟩ := Mu.good (K := E) 2 (dvd_refl (2^2))
  refine ⟨g,x,?_⟩
  rw [show 2 - 1 = (1 : ℕ) from rfl,pow_one,RealProof.neg hg]
  intro k
  have u : 2 • x = 0 := (two_smul ℕ x).trans (by exact neg_eq_iff_add_eq_zero.mp k)
  exact (by decide : ¬ (2^2 : ℕ) ∣ 2) (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero u)

end OAI.GroupTheory.Langlands.GC
