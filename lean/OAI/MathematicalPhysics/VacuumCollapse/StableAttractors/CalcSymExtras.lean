module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# More symbol operations

* Hyperfinite sums, including a no-loss form for small cardinality
* Isotropic bounds
* `Fits.postSym`, etc., alternate composition elaboration order:
  can help when the inner map has expensive defeqs
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {E F ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {k : ℕ∞} {s : ℋ (Finset I)} {f : ℋ (I → E → F)}

theorem UCAt.summands (h : ∀ i : ℋ I, Ev (i ∈ s) → UCAt k (f i) x)
    (n : ℕ) (hn : n ≤ k) : Ev (∀ i ∈ s, CAt n (f i) x) :=
  Ev.forall_imp.mpr fun i hi => h i hi n hn

theorem UCAt.hsum (h : ∀ i : ℋ I, Ev (i ∈ s) → UCAt k (f i) x) :
    UCAt k (fun y => ∑ i ∈ s, f i y) x :=
  fun n hn => (UCAt.summands h n hn).mono fun hz => ContDiffAt.sum hz

variable [Axes E ι]

theorem UCAt.pds_hsum (h : ∀ i : ℋ I, Ev (i ∈ s) → UCAt k (f i) x)
    (w : List ι) (hw : w.length ≤ k) :
    Ev (StableAttractors.pds w (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 x] fun y => ∑ i ∈ s, StableAttractors.pds w (f i) y) := by
  evt [UCAt.summands h w.length hw] with hs
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, CAt w.length (f i) y :=
    (eventually_all_finset _).mpr fun i hi => (hs i hi).ev_nat
  exact he.mono fun y => pds_sum w

namespace Gauge

variable {P : Gauge} {c : ℋ (ι → ℝ)} {m : Mask ι} {a : ℋ ℝ}

/-- Summand-dependent weights. -/
theorem Sym.hsum {b : ℋ (I → ℝ)}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → P.Sym k (f i) x c (b i) m) :
    P.Sym k (fun y => ∑ i ∈ s, f i y) x c (∑ i ∈ s, |b i|) m := by
  have hu (i : ℋ I) (hi : Ev (i ∈ s)) := (h i hi).uc
  refine ⟨UCAt.hsum hu, fun w hw hm => ?_⟩
  have hs := Dom.hsum (f := fun i => StableAttractors.pds w (f i) x)
    (w := fun i => b i * (w.map c).prod)
    (fun i hi => (h i hi).bound w hw hm)
  refine (hs.mono ?_).congr ((UCAt.pds_hsum hu w hw).mono fun e => e.eq_of_nhds.symm)
  evt []
  simp only [abs_mul, ← Finset.sum_mul, abs_abs, le_refl]

theorem Sym.hsum_card
    (h : ∀ i : ℋ I, Ev (i ∈ s) → P.Sym k (f i) x c a m) :
    P.Sym k (fun y => ∑ i ∈ s, f i y) x c (s.card * a) m := by
  refine (Sym.hsum (b := fun _ => a) h).mono (Dom.refl.mono ?_)
  evt []
  rw [Finset.sum_const, nsmul_eq_mul, abs_mul, abs_mul, abs_abs]

theorem Sym.hsum_one (hs : P.Dom (s.card : ℋ ℝ) 1)
    (h : ∀ i : ℋ I, Ev (i ∈ s) → P.Sym k (f i) x c a m) :
    P.Sym k (fun y => ∑ i ∈ s, f i y) x c a m :=
  (Sym.hsum_card h).mono (by simpa only [one_mul] using hs.mul_right a)

section Isotropic

variable {u : ℋ (E → F)} {b : ℋ ℝ}

theorem Sym.of_iso_cost (hu : UCAt k u x)
    (h : ∀ w : List ι, w.length ≤ k → w ∈ m →
      P.Dom (StableAttractors.pds w u x) (a * b ^ w.length)) :
    P.Sym k u x (fun _ => b) a m :=
  ⟨hu, fun w hw hm => by simpa only [List.map_const', List.prod_replicate] using h w hw hm⟩

theorem Sym.bound_iso (h : P.Sym k u x (fun _ => b) a m)
    (w : List ι) (hw : w.length ≤ k) (hm : w ∈ m := by exact True.intro) :
    P.Dom (StableAttractors.pds w u x) (a * b ^ w.length) := by
  simpa only [List.map_const', List.prod_replicate] using h.bound w hw hm

theorem Sym.of_one_cost (hu : UCAt k u x)
    (h : ∀ w : List ι, w.length ≤ k → w ∈ m → P.Dom (StableAttractors.pds w u x) a) :
    P.Sym k u x (fun _ => 1) a m :=
  ⟨hu, fun w hw hm => by simpa only [List.prod_map_one, mul_one] using h w hw hm⟩

theorem Sym.bound_one (h : P.Sym k u x (fun _ => 1) a m)
    (w : List ι) (hw : w.length ≤ k) (hm : w ∈ m := by exact True.intro) :
    P.Dom (StableAttractors.pds w u x) a := by
  simpa only [List.prod_map_one, mul_one] using h.bound w hw hm

end Isotropic

variable {κ γ G : Type} [Axes F κ] [Fintype κ] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : ℋ (E → F)} {v : ℋ (F → G)} {d : ℋ (κ → ℝ)}

@[elab_without_expected_type]
theorem Fits.postSym (hu : P.Fits k u x c d m) (hv : P.Sym k v (u x) d a) :
    P.Sym k (fun y => v (u y)) x c a m :=
  hv.comp hu

@[elab_without_expected_type]
theorem Fits.postDrift (hu : P.Fits k u x c d m) (hv : P.Drift k v (u x) d a) :
    P.Drift k (fun y => v (u y)) x c a m :=
  hv.comp hu

@[elab_without_expected_type]
theorem Fits.postFits [Axes G γ] {b : ℋ (γ → ℝ)}
    (hu : P.Fits k u x c d m) (hv : P.Fits k v (u x) d b) :
    P.Fits k (fun y => v (u y)) x c b m :=
  hv.comp hu

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
