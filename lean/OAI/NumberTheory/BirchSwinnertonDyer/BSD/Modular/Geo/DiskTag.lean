module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.TidyQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Fresh

/-!
# The q-series map to disk fractions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E GF
open scoped LaurentSeries

namespace Width

variable {U V : Level} {t : G} {d : ℕ} (w : Width U t d)

private lemma factor (q : Nat.Primes) : ∃ g : E U →ₐ[ℂ] DiskFrac q,
    ∀ f, DiskFrac.complexLaur (g f) = w.series f :=
  factor_through _ _ DiskFrac.complexLaur_injective (fun f => fraction_q q (w.hasQ f))

/-- q-expansion over the disk. -/
@[no_expose]
def disk (q : Nat.Primes) : E U →ₐ[ℂ] DiskFrac q :=
  (w.factor q).choose

lemma complexLaur_disk (q : Nat.Primes) (f : E U) :
    DiskFrac.complexLaur (w.disk q f) = w.series f :=
  (w.factor q).choose_spec f

lemma disk_q (q : Nat.Primes) (f : E U) :
    (eval t f).mer.HasQ d (DiskFrac.complexLaur (w.disk q f)) := by
  rw [complexLaur_disk]
  exact w.hasQ f

lemma equal_disk {q : Nat.Primes} {f : E U} {z : DiskFrac q}
    (h : (eval t f).mer.HasQ d (DiskFrac.complexLaur z)) :
    w.disk q f = z :=
  DiskFrac.complexLaur_injective ((w.disk_q q f).unique h)

lemma disk_zero (q : Nat.Primes) (f : E U) :
    w.disk q f = 0 ↔ eval t f = 0 := by
  rw [← w.series_zero, ← w.complexLaur_disk q, map_eq_zero DiskFrac.complexLaur]

lemma disk_pull (h : U ≤ V) (q : Nat.Primes) (f : E V) :
    w.disk q (pull h f) = (w.mono h).disk q f :=
  w.equal_disk (by rw [eval_pull]; exact (w.mono h).disk_q q f)

lemma disk_mul (n : ℕ) [NeZero n] (q : Nat.Primes) (f : E U) :
    (w.mul n).disk q f = DiskFrac.dilate n (w.disk q f) :=
  (w.mul n).equal_disk (by
    rw [DiskFrac.complexLaur_dilate]
    exact (w.disk_q q f).dilate n)

lemma norm_eq {n : ℕ} (w' : Width U t n) (q : Nat.Primes) (f : E U) :
    ‖w.disk q f‖ = ‖w'.disk q f‖ := by
  have : NeZero d := ⟨w.pos.ne'⟩
  have : NeZero n := ⟨w'.pos.ne'⟩
  rw [← DiskFrac.norm_dilate n (w.disk q f), ← DiskFrac.norm_dilate d (w'.disk q f)]
  congr 1
  apply DiskFrac.complexLaur_injective
  rw [DiskFrac.complexLaur_dilate,DiskFrac.complexLaur_dilate]
  exact expansions (w.disk_q q f) (w'.disk_q q f)

end Width

namespace Cusp

variable (q : Nat.Primes) (d : ℕ) [NeZero d]

def invSeries : ℂ⸨X⸩ :=
  dilate d (F.qexp 1 F.j)⁻¹

lemma inv_good : Good (invSeries d) d := by
  simpa [invSeries] using F.good_j.inv.dilate d

/-- The expansion of 1/j, as a power series over the disk. -/
@[no_expose]
def J : DiskPos q :=
  (good_pos q (Int.natCast_nonneg d) (inv_good d)).choose

lemma J_laurent : Disk.laurent (algebraMap _ (Disk q) (J q d)) = invSeries d :=
  (good_pos q (Int.natCast_nonneg d) (inv_good d)).choose_spec

lemma J_complexLaur :
    DiskFrac.complexLaur (algebraMap _ (DiskFrac q) (J q d)) = invSeries d := by
  rw [IsScalarTower.algebraMap_apply _ (Disk q), DiskFrac.complexLaur_disk', J_laurent]

lemma J_coeff (i : ℕ) :
    (DiskPos.coeff i (J q d) : Cp q) = atPlace q ((invSeries d).coeff i) := by
  rw [← J_laurent q, Disk.laurent_coeff, DiskPos.coeff_toDisk]

lemma J_coeff_zero : DiskPos.coeff 0 (J q d) = 0 := Subtype.ext (by
  rw [J_coeff, (inv_good d).zero (by exact_mod_cast NeZero.pos d), map_zero]
  rfl)

lemma J_coeff_d : DiskPos.coeff d (J q d) = 1 := Subtype.ext (by
  rw [J_coeff, (inv_good d).coeff, map_one]
  rfl)

lemma J_center : DiskPos.center (J q d) = 0 := by
  rw [DiskPos.center_eq, J_coeff_zero, map_zero]

lemma J_dilate :
    algebraMap _ (Disk q) (J q d) = Disk.dilate d (algebraMap _ _ (J q 1)) := by
  apply Disk.laurent_inj
  rw [Disk.laurent_dilate, J_laurent,J_laurent,invSeries,invSeries]
  congr 1
  ext i
  rw [dilate_coeff]; simp

lemma J_fresh : Fresh q (algebraMap _ (DiskFrac q) (J q d)) := by
  apply fresh_of_sub (DiskFrac.norm_posDisk_le _)
  intro a _
  rw [IsScalarTower.algebraMap_apply _ (Disk q),
    IsScalarTower.algebraMap_apply (Cp q) (Disk q) (DiskFrac q),
    ← map_sub,DiskFrac.norm_disk]
  refine le_trans ?_ (Disk.norm_coeff_le _ d)
  rw [map_sub, DiskPos.coeff_toDisk,J_coeff_d,Disk.coeff_algebraMap,_root_.ite_eq_right (NeZero.ne _),sub_zero]
  change 1 ≤ ‖(1 : Cp q)‖
  rw [norm_one]

end Cusp

namespace Width

variable {U : Level} {k : Khat} {d : ℕ} (w : Width U (includeG k) d)

lemma disk_j_inv (q : Nat.Primes) [NeZero d] :
    (w.disk q (j U))⁻¹ = algebraMap _ (DiskFrac q) (Cusp.J q d) := by
  apply DiskFrac.complexLaur_injective
  rw [map_inv₀, complexLaur_disk, series_j, Cusp.J_complexLaur, Cusp.invSeries,map_inv₀]

lemma fresh (q : Nat.Primes) : Fresh q (w.disk q (j U)) := by
  have : NeZero d := ⟨w.pos.ne'⟩
  rw [← inv_inv (w.disk q (j U)),disk_j_inv]
  exact (Cusp.J_fresh q d).inv

end Width
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
