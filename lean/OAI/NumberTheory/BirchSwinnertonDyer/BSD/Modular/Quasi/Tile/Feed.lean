module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Interpolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin

/-!
From short symbols to p-adic approximations via the Tile formula.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Tile
open Auto

variable {p : Nat.Primes} {K : Level} {s : Spec} {a : ℕ → ℤ}
variable {c r : ℕ} {X : Raw (PMod p)}

private theorem tuned (h : Short p K s.S s.U a c X) : Tuned s X :=
  ⟨h.central, fun q t => (h.designated q t).1, fun q t u => (h.spherical q t u).1⟩

private theorem stripe_eigen (ha : Eigen s.S s.U a) (h : Short p K s.S s.U a c X)
    (k : Khat) (n) :
    stripe s X k n = a n • (4 • eval X left right k) := by
  have l := laws (tuned h) k
  rw [← l.one]
  apply ha.determine _ l.delete
  intro q t n
  have e : operator s q X = a q • X := by
    rw [operator]
    split
    · exact (h.designated q ‹_›).2
    · exact (h.spherical q t ‹_›).2
  rw [← l.hecke q t n,e,stripe_smul]; rfl

private theorem primitive (hr : p.val^r • X ≠ 0) :
    ∃ k : Khat, p.val^r • eval X left right k ≠ 0 := by
  by_contra! h
  apply hr
  apply Raw.edge_ext
  simpa [eval] using h

private theorem generator (y : PMod p) (hyr : p.val^r • y ≠ 0)
    (hy : p.val^(r+1) • y = 0) :
    ∃ a : ℤ_[p], IsUnit a ∧ y = a • PMod.gen (r+1) := by
  obtain ⟨a,rfl⟩ := (PMod.killed_iff ..).mp hy
  refine ⟨_, ?_,rfl⟩
  apply (mod_nonzero_iff_unit _).mp
  intro h
  obtain ⟨b,rfl⟩ := (mod_eq_zero _).mp h
  apply hyr
  rw [mul_comm _ b,mul_smul,Nat.cast_smul_eq_nsmul,PMod.gen_succ,
    smul_comm _ b,PMod.pow_gen,smul_zero]

private theorem normalize (hp : Odd p.val) (hr : p.val^r • X ≠ 0) (hz : p.val^(r+1) • X = 0) :
    ∃ (k : Khat) (z : ℤ_[p]), z • (4 • eval X left right k) = PMod.gen (r+1) := by
  obtain ⟨k,hk⟩ := primitive hr
  have e : p.val^(r+1) • eval X left right k = 0 :=
    congrArg (fun Y => eval Y left right k) hz
  obtain ⟨x,u,e⟩ := generator _ hk e
  have ne : dyad ≠ p := by
    rintro rfl
    rw [Nat.odd_iff] at hp
    contradiction
  have u₂ : IsUnit (2:ℤ_[p]) := by simpa [dyad] using unit_prime ne
  have u₄ : IsUnit ((4:ℕ):ℤ_[p]) := by convert u₂.mul u₂ using 1; norm_num
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp (u₄.mul u)
  refine ⟨k,z,?_⟩
  rw [e, ← Nat.cast_smul_eq_nsmul (R:=ℤ_[p]), ← mul_smul _ x, ← mul_smul, hz,one_smul]

private theorem approx (hp : Odd p.val) (hpS : p ∈ s.S) (ha : Eigen s.S s.U a)
    (h : Short p K s.S s.U a c X) (hr : p.val^r • X ≠ 0) (hz : p.val^(r+1) • X = 0) :
    ∃ w ∈ Piece ℚ_[p] (stride s K) (r+1+c),
      ∀ n, ‖tile w n - a n‖ ≤ ‖(p.val:ℚ_[p])‖^(r+1) := by
  obtain ⟨k,z,e⟩ := normalize hp hr hz
  obtain ⟨w,hw,t⟩ := paint_poly (tuned h) hpS h.deleted hz h.shallow k
  let d := (p.val:ℚ_[p])^(r+1)
  have ne : d ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
  let w' := (z:ℚ_[p]) • w
  refine ⟨d • w', Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hw), fun n => ?_⟩
  have u : PMod.proj p (tile w n) = stripe s X k n := by
    rw [stripe,funext t]
    exact (tile_map (PMod.proj p).toAddMonoidHom w n).symm
  have v : PMod.proj p (tile w' n) = PMod.proj p ((a n) / d) := by
    rw [show w' = (z:ℚ_[p]) • w by rfl, tile_smul, Pi.smul_apply]
    change PMod.proj p (z • tile w n) = _
    rw [map_smul,u,stripe_eigen ha h,smul_comm z (a n), e,PMod.gen, ← map_zsmul,
      zsmul_eq_mul,div_eq_mul_inv]
  rw [← sub_eq_zero, ← map_sub, PMod.proj_eq_zero] at v
  rw [tile_smul, Pi.smul_apply, smul_eq_mul, ← norm_pow]
  change ‖d*tile w' n - ↑(a n)‖ ≤ ‖d‖
  rw [← mul_div_cancel₀ (a n:ℚ_[p]) ne, ← mul_sub,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) v

public theorem feed (p : Nat.Primes) (hp : Odd p.val) (K : Level) (S U : Finset Nat.Primes)
    (hpS : p ∈ S) (a : ℕ → ℤ) (ha : Eigen S U a)
    (C : ℕ) (short : ∀ r : ℕ, ∃ x : Raw (PMod p),
      p.val^r • x ≠ 0 ∧ p.val^(r+1) • x = 0 ∧ Short p K S U a (C * (r+1)) x) :
    ∃ N : ℕ, 0 < N ∧ ∃ D : ℕ, ∀ r : ℕ, ∃ b : ℕ → ℚ_[p],
      (∀ n, ‖b n - a n‖ ≤ ‖(p.val:ℚ_[p])‖^(r+1)) ∧
      ∀ σ : ℚ_[p] →+* ℂ, ∃ f ∈ V N (D * (r+1)), QSeries 1 f (fun n => σ (b n)) := by
  let s : Spec := ⟨S,U,ha.two,ha.disjoint⟩
  refine ⟨2*stride s K^2, mul_pos (by decide) (pow_pos (NeZero.pos _) _), 2+4*(1+C), fun r => ?_⟩
  obtain ⟨X,hr,hz,h⟩ := short r
  obtain ⟨w,hw,t⟩ := approx (s:=s) hp hpS ha h hr hz
  refine ⟨tile w,t,fun σ => ?_⟩
  obtain ⟨f,hf,qf,-⟩ := series two_stride (Piece.map hw σ)
  refine ⟨f,V.mono ?_ hf,?_⟩
  · nlinarith
  · convert qf using 1
    exact funext fun n => (tile_map σ.toAddMonoidHom w n).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
