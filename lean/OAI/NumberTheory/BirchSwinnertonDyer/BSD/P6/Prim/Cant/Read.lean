module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Timber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayTheta

/-!
# The reading at augmentation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

open scoped West

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L


variable (hp : p.val ≠ 2) (τ : Branch p) (χ : Ch p) (o : Gauge)
local notation "T" => close hp τ χ
local notation "M" => (4*p.val)

theorem through_close : Through T M := by
  intro g h hg hh e
  rw [close_pos hp τ χ hg, close_pos hp τ χ hh, ← pour_chip, e, pour_chip]

variable {hp τ χ o} {u : Gauss ℤ} {N : Γ → Gauss ℤ_[p]}

private theorem height_one : height p gConductor 1 = M := by
  simp [height,gConductor_ref]

theorem Record.verse_close (h : Record p o T 1 N)
    (hu : Cleans p u) (g) :
    factor T o • (toll T u * N g) =
      ∑ a : Paint M, o.k p g (dye u a) • (χ.val (pour p a)).val := by
  rw [h.reads hu, one_smul,
    moment_eq _ _ (fit hu) (Nat.succ_pos 0) (by rw [height_one]; exact through_close hp τ χ),
    height_one, pkt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [close_pos hp τ χ (read_mem a), ← pour_chip, chip_read, Algebra.smul_def, mul_comm]
  rfl

theorem Record.pitch (h : Record p o T 1 N)
    (hu : Quarter p u) (g) :
    rent o T u 1 • N g =
      ∑ d, o.k p g ((spin hp).symm d (rayTheta hu)) • (χ.val d).val := by
  have ht : Sight p T gConductor := ((part_seed hp τ χ).sight_duo τ _).move (continuous_gMap (Tight.continuous bow))
  have gd {a} (ha : Cleans p a) : Good a M := height_one ▸ (fit ha).good 1
  have hx (a : Paint M) := dark o (gd hu.clean) a
  have hy (a : Paint M) := dark o (gd hu.clean.star) a
  rw [rent,mul_smul,map_one,one_mul, Algebra.smul_def (gTrace _), gTrace_in,
    ← ht.toll_star (fit hu.clean), add_mul,smul_add,
    h.verse_close hu.clean, h.verse_close hu.clean.star, ← Finset.sum_add_distrib,
    ← Finset.sum_fiberwise_of_maps_to (g := pour p) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [spin_rayTheta, ← (Gauge.k_prod p _ _ (fun a => (hx a).mul (hy a)) g).1, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Gauge.k_add p (hx a) (hy a), (Finset.mem_filter.mp ha).2, add_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
