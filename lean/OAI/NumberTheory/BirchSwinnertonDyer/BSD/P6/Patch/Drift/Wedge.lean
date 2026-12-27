module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Cloud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Drift.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Ends

/-!
The patched wedge with an extra formal variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {τ : Branch p}
    {σ : RepMat Γ ι (PowerSeries (Λ p))} {v : ι → ℤ_[p]} {z : Γ → ι → PowerSeries (Λ p)}

open scoped MvPowerSeries.WithPiTopology

namespace Drift

variable {m n : Finset Tape} (d : Drift S τ σ v z)

open PowerSeries

section
variable {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)]

def pack (x : (i : ι) → PowerSeries (R i)) : PowerSeries ((i : ι) → R i) :=
  PowerSeries.mk (fun k i => coeff k (x i))

variable [∀ i, TopologicalSpace (R i)] [∀ i, Tight (R i)] [∀ i, Algebra ℤ_[p] (R i)]
  {A : Type} [CommRing A] [TopologicalSpace A] [Tight A] [Algebra ℤ_[p] A]

/-- Applying e.g. ferry coefficientwise commutes with evaluation,
without needing continuity on the product. Use a difference quotient. -/
private theorem eval_pack (r : Option ℕ) (x : (i : ι) → PowerSeries (R i))
    (f : ((i : ι) → R i) →+* A) :
    evalY p r _ (map f (pack x)) = f (fun i => evalY p r _ (x i)) := by
  choose y hy using fun i => dvd_sub_evalY p r _ (x i)
  have ev i z : map (Pi.evalRingHom R i) (pack z) = z i := by
    ext
    simp [pack]
  have eqn : pack x - C (fun i => evalY p r _ (x i)) =
      (X - (dotY p r : PowerSeries ((i : ι) → R i))) * pack y := by
    refine (show ∀ u v : PowerSeries ((i : ι) → R i),
        (∀ i, map (Pi.evalRingHom R i) u = map (Pi.evalRingHom R i) v) → u = v from by
      intro u v h
      ext k i
      simpa using congrArg (coeff k) (h i)) _ _ (fun i => ?_)
    simp [ev, hy i]
  exact eq_of_dvd_sub _ _ _ ⟨map f (pack y), by simpa using congrArg (map f) eqn⟩

end

def seedY (hm : Mobile p m) (g : G) (i : ι) : BoardY p m :=
  map hm.ferry (pack (fun j => d.entry (Patch.slice m j) (g j) i))

theorem eval_seedY {r : ℕ} (w : d.View r) (hm : Mobile p m) (g i) :
    evalY p (some r) _ (d.seedY hm g i) = w.euler.seed m g i := by
  unfold seedY
  rw [eval_pack, Euler.seed_eq _ hm]
  simp_rw [w.eval_entry]

theorem trim_seedY (g i) :
    map (trimTo p ∅) (d.seedY (Mobile.empty p) g i) = z (blur g) i := by
  refine evalY_ext p (lambda_ne p) (d.view fun r w => ?_)
  rw [← map_evalY, d.eval_seedY w, Euler.seed_init]

abbrev trip {r : ℕ} (w : d.View r) : Voyage S w.rep τ (fun _ => 1) (Fin 2) :=
  w.euler.duo d.dim w.frame v w.betti

def pair (hm : Mobile p m) : Fin 2 → G × ι → BoardY p m :=
  ![uncurry (post (d.sailY m) (algebraMap ℤ_[p] (BoardY p m) ∘ v)), uncurry (d.seedY hm)]

theorem eval_wedge {r : ℕ} (w : d.View r) (hm : Mobile p m) (u) :
    evalY p (some r) _ (wedge (d.pair hm) u) = wedge ((d.trip w).cols m) u := by
  simp [wedge_fin_two, pair, trip, Euler.duo, uncurry, d.eval_seedY w,
    map_post, d.eval_sailY w.eval_rep, comp_def, evalY_algebraMap]

theorem norm (hn : Mobile p n) (e : m ⊆ n) (u) :
    map (dropTo p e) (wedge (d.pair hn) u) =
      (∏ q ∈ n \ m, d.costY m q) * wedge (d.pair (hn.subset e)) u := by
  refine d.extY (fun r w => ?_)
  simp only [← map_evalY, map_mul, map_prod, d.eval_wedge w, d.eval_costY w.eval_rep]
  exact (d.trip w).norm hn e u

/-! ### Descent -/

include d in
theorem size : Fintype.card (Fin 2) = Fintype.card ι := by rw [d.dim, Fintype.card_fin]

def Target (hm : Mobile p m) : Prop :=
  ∀ D, Flat (arena S m) (d.sailY m) D →
    Pay (cloud p d.Vertical _) (wedge (d.pair hm)) D.psi

theorem descend (hn : Mobile p n) (e : m ⊆ n)
    (costs : ∀ q ∈ n \ m, cost d.slice τ m q ≠ 0)
    (up : d.Target hn) :
    d.Target (hn.subset e) := by
  have nc : (∏ q ∈ n \ m, d.costY m q) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun q hq he => costs q hq ?_)
    rw [← d.eval_costY d.eval_none, he, map_zero]
  have : UniqueFactorizationMonoid (BoardY p m) :=
    (MPS.cut (R := Λ p) (Equiv.refl (Unit ⊕ m))).toMulEquiv.uniqueFactorizationMonoid inferInstance
  intro D f
  obtain ⟨E, fe⟩ := (d.tourY hn).exists_flat
  have low := fe.map (map_surjective _ (dropTo_surjective p e))
  rw [d.drop_sailY] at low
  obtain ⟨a, ha⟩ := low.enlarge f (d.tourY (hn.subset e)) (hn.valid d.mem)
    (arena_mono S e) d.size
  rw [hn.arena_sdiff] at ha
  exact (up E fe).descend _ (map_cloud (dropTo p e)) (u := a) nc (d.norm hn e)
    (fun u => by rw [← E.psi_map, ha, mul_assoc]; rfl)

theorem of_empty (up : d.Target (Mobile.empty p))
    {D : Screen _ _} (model : Model S σ D) :
    Pay (cloud p d.Vertical _)
      (wedge ![uncurry (post σ (algebraMap ℤ_[p] (PowerSeries (Λ p)) ∘ v)), uncurry z])
      D.psi := by
  obtain ⟨E, fe⟩ := (d.tourY (Mobile.empty p)).exists_flat
  have low := fe.map (map_surjective _ (trimTo_surjective p ∅))
  rw [d.trim_sailY, arena_empty] at low
  obtain ⟨a, ha, b, hb⟩ := up E fe
  let c := map (trimTo p ∅) a
  suffices ∃ h, D.Credit
      ![uncurry (post σ (algebraMap ℤ_[p] (PowerSeries (Λ p)) ∘ v)), c • uncurry z] h by
    obtain ⟨h, hh⟩ := this
    refine ⟨c, map_cloud _ a ha, h, fun u => ?_⟩
    rw [← hh]
    simp [wedge_fin_two]
    ring
  simp_rw [← Screen.credit_fog]
  refine (model.flat d.ready d.mem).credit low d.size
    (a := map (trimTo p ∅) b) ?_
  intro u
  rw [E.psi_map, ← map_mul, ← hb]
  simp [c, pair, wedge_fin_two, uncurry, map_post, d.trim_sailY,
    d.trim_seedY, comp_def, padic_into_tight]
  rw [mul_sub, mul_left_comm, mul_assoc]
  rfl

end Drift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
