module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Notes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Local torsion system with its connected projector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace Song

open scoped LocalNorm
variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "O" => Gauss ℤ_[p]
local notation "drop" => gRed p
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)

variable (p e) in
structure Rod where
  H : AddSubgroup (refE.pts Ka)
  idm : O
  idm_sq : idm * idm = idm
  fixes (g : G) : rest g ∈ gSub
  inertia {g : G} (hg : g ∈ localInertia K) : (1-idm) * β g = 1-idm
  note_mem_iff (n : ℕ) (a : O) : note p e n a ∈ H ↔ drop n (idm * a) = drop n a
  gal_mem {x} (hx : x ∈ H) (g : G) : gal g • x ∈ H
  cm_mem {x} (hx : x ∈ H) (w : Gauss ℤ) : cmEt e.toRatAlgHom w x ∈ H
  div_mem {x} (hx : x ∈ H) {n : ℕ} (hn : 0 < n) : ∃ y ∈ H, n • y = x
  tors {x} (hx : x ∈ H) {n : ℕ} (hn : ¬ p.val ∣ n) (ht : n • x = 0) : x = 0

lemma Rod.badge_safe (B : Rod p e) {d : ℕ} [NeZero d] {q : Primes}
    (hp : p ≠ q) (hd : q.val ∣ d) {n : ℕ} (hn : n.Coprime d) (a : Paint d) :
    n • refE.mapPts e.toRatAlgHom (badge a) ∉ B.H := by
  intro h
  obtain ⟨k,hk⟩ := hd
  have := B.H.nsmul_mem h k
  rw [smul_comm, ← map_nsmul, badge_drop (hk.trans (mul_comm ..))] at this
  have := B.tors this (n := q.val) (fun z =>
    hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp z)))
    (by rw [smul_comm, ← map_nsmul, (smul_badge_eq_zero ..).mpr dvd_rfl, map_zero, smul_zero])
  rw [← map_nsmul, map_eq_zero_iff _ (refE.mapPts_injective _)] at this
  exact smul_badge_ne q.prop.one_lt _ (hn.of_dvd_right ⟨k,hk⟩) this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
