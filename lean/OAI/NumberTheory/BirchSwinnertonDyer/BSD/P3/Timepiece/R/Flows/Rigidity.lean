module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Layers

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R
open Common Hodge Cyc WeilGroup

variable {p : Nat.Primes}



variable {C D : Cell p} {f : C.M →+ D.M} {l : ℝ} {k : ℕ}

namespace Flows

open scoped Pointwise

/-- Commutator, with separate scalars on source and target. -/
private def comm (f : C.M →+ D.M) (r s : Ax p) : C.M →+ D.M where
  toFun y := f (r • y) - s • f y
  map_zero' := by simp
  map_add' _ _ := by simp only [smul_add,map_add]; abel

private theorem comm_apply (f : C.M →+ D.M) (r s : Ax p) (y) :
    comm f r s y = f (r • y) - s • f y := rfl

private theorem comm_flows (P : Flows l k f) (r s : Ax p) :
    Flows l k (comm f r s) where
  pos := P.pos
  lat hx := Submodule.sub_mem _
    (P.lat (Submodule.smul_mem _ r hx))
    (Submodule.smul_mem _ _ (P.lat hx))
  move hx z i hi _ _ hm hn lt := by
    rw [comm_apply, smul_comm]
    exact Submodule.sub_mem _
      (P.move (Submodule.smul_mem _ _ hx) z i hi hm hn lt)
      (Submodule.smul_mem _ _ (P.move hx z i hi hm hn lt))

private def shrink (f : C.M →+ D.M) : C.M →+ D.M where
  toFun x := (p:Ax p) • f x
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]

private theorem shrink_flows (P : Flows l k f) : Flows l k (shrink f) where
  pos := P.pos
  lat hx := Submodule.smul_mem _ _ (P.lat hx)
  move hx z i hi _ _ hm hn lt := Submodule.smul_mem _ _ (P.move hx z i hi hm hn lt)

variable (source : C.Complete) (target : D.Complete) (P : Flows l k f)
include source target P

private theorem power (ih : Rigid l (shrink f)) {q : ℤ} (hl : l = (p:ℝ)^q)
    {x : C.M} {d e} (hx : x ∈ C.L d e)
    (a : TiltInt p) (b : TiltInt p) (hb : (TiltInt.phi ^ q) a = b) :
    f (X a ^ (p:ℕ) • x) = X b ^ (p:ℕ) • f x := by
  let D₁ := comm f (X a) (X b)
  have thin : Thin l k D₁ := by
    refine ⟨comm_flows P _ _, source, target, ?_⟩
    intro y d e hy
    unfold D₁
    rw [comm_apply, smul_sub, smul_comm, sub_eq_zero]
    have h := ih.aligned hl (AInf.teich a) hy
    rw [AInf.phi_zpow_teich, hb] at h
    exact h
  have formula (n : ℕ) :
      f (X a ^ (n+1) • x) =
        X b ^ (n+1) • f x + X b ^ n • ((↑(n+1 : ℕ) : Ax p) • D₁ x) := by
    induction n generalizing x with
    | zero => simp [D₁, comm_apply]
    | succ n hn =>
      rw [pow_succ, mul_smul, hn (Submodule.smul_mem _ _ hx),
        thin.aligned hl dense_ratio hx, hb]
      unfold D₁
      simp only [comm_apply]
      module
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero p.2.ne_zero
  change _ = n+1 at hn
  rw [hn, formula, ← hn, thin.dead hx, smul_zero, add_zero]

private theorem promote (ih : Rigid l (shrink f)) : Rigid l f where
  off h := by
    have thin : Thin l k f := ⟨P, source, target, fun _ _ _ hx => ih.off h hx⟩
    intro x a b
    exact thin.off ⊥ h
  aligned {q} hl z x _ _ hx := by
    obtain ⟨a,w,rfl⟩ : ∃ a w, z = AInf.teich a + (p:AInf p)*w := by
      have h : (p:AInf p) ∣ z - AInf.teich (AInf.red z) := by
        simp [← AInf.red_eq_zero]
      obtain ⟨w,e⟩ := h
      exact ⟨_,w, (sub_eq_iff_eq_add'.mp e)⟩
    simp only [map_add, add_smul, map_mul, map_natCast, AInf.phi_zpow_teich]
    apply congrArg₂ (· + ·)
    · obtain ⟨a,rfl⟩ := TiltInt.phi.surjective a
      change f (X _ • x) = X _ • f x
      rw [TiltInt.phi_apply, map_pow, map_pow, map_pow]
      exact power source target P ih hl hx _ _ rfl
    · rw [mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (Ax p),
        mul_comm, mul_smul]
      exact ih.aligned hl w hx

/-- Propagation forces vanishing or Frobenius semilinearity, for bounded
p-exponent on lattice output. -/
theorem rigid (n : ℕ) (hn : Dead f ((p:Ax p)^n)) : Rigid l f := by
  induction n generalizing f with
  | zero =>
    simp only [Dead, pow_zero, one_smul] at hn
    exact ⟨fun _ _ _ _ hx => hn hx, fun _ _ _ _ _ hx => by
      rw [hn hx, hn (Submodule.smul_mem _ _ hx), smul_zero]⟩
  | succ n ih =>
    apply promote source target P
    apply ih (shrink_flows P)
    intro x d e hx
    change _ • (p:Ax p) • f x = 0
    rw [← mul_smul, ← pow_succ]
    exact hn hx

end Flows
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R
